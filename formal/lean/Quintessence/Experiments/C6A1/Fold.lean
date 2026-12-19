import Quintessence.C6.Values6

/-!
# C6-A1 (lazy `delete_range` RocksDB on C-6): the lazy fold is the read function, and the
# byte-head digits computed with `div`/`mod` are RocksDB's `PutFixed64`

Status: **Machine-checked, in general** (no `sorry`, no added axiom, no `native_decide`).
Spec: `foundations/candidates/C-6.3.md` Δ-A1 and freeze condition C6-A1;
`validation/real-structures/rocksdb/SPEC.md` §1.2 (the operator), §3.1 (the read function).

The merge operator and the read function `walk` are repeated **verbatim** from
`Validation/Real/RocksDB/Merge.lean` and `Validation/Real/RocksDB/Read.lean` (those files are
checked standalone and are not built into `.olean`s). Nothing here is about cost.

What is proved:
* `walk_eq_lazy` — SPEC §3.1's read function (newest first, stack operands until a base) equals
  the **lazy fold** the C-6 `get` computes: if no operand lies above the base, the base value as
  stored; otherwise `enc(dec(base) + Σ dec(dᵢ))` over the operands above the base. So `get` needs
  only the **sum** of the operands' decoded integers (each decoded by its own `merge` under a
  byte witness, without reading the current value) plus one encode.
* `opsAbove_flatten`, `baseOf_flatten` — over a history split into runs (newest run first), the
  operands above the base and the base are those of the **probed runs**: every run up to and
  including the first run that holds a base for the key (SPEC §4.8's stopping rule).
* `digits_eq_enc` — the eight terms `(n mod 2⁶⁴) div 256ⁱ mod 256`, `i < 8`, are the bytes of
  `enc n` (8-byte little-endian), so a 256-row head `Byte(j, one-byte string)` read at these
  eight terms and concatenated in `i` order outputs `enc n`.
* `term_digit` — the same digits computed by C-6's `divV`/`modV` (floor semantics,
  `C6/Values6.lean`) on a non-negative `Int`.
-/

namespace Quintessence.Experiments.C6A1.Fold

open Quintessence.C43 (Val)
open Quintessence.C6 (divV modV)

/-! ## The operator (verbatim from `Merge.lean`) -/

abbrev Bytes := List Nat

def W : Nat := 18446744073709551616

def encN : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => (n % 256) :: encN k (n / 256)

def enc (n : Nat) : Bytes := encN 8 n

def decLE : Bytes → Nat
  | [] => 0
  | b :: t => b + 256 * decLE t

def dec (s : Bytes) : Nat := if s.length = 8 then decLE s else 0

def decO : Option Bytes → Nat
  | none => 0
  | some s => dec s

def mergeOp (e : Option Bytes) (v : Bytes) : Bytes := enc (decO e + dec v)

def foldOps : Option Bytes → List Bytes → Option Bytes
  | b, [] => b
  | b, d :: ds => foldOps (some (mergeOp b d)) ds

theorem encN_length (k n : Nat) : (encN k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encN, ih]

theorem decLE_encN (k n : Nat) : decLE (encN k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [encN, decLE, Nat.mod_one]
  | succ k ih =>
    simp only [encN, decLE, ih, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]

theorem dec_enc (n : Nat) : dec (enc n) = n % W := by
  simp [dec, enc, encN_length, decLE_encN, W]

theorem encN_mod (k n : Nat) : encN k (n % 256 ^ k) = encN k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [encN]
    have h1 : n % 256 ^ (k + 1) % 256 = n % 256 := by
      rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd n (Nat.dvd_mul_left 256 (256 ^ k))
    have h2 : n % 256 ^ (k + 1) / 256 = n / 256 % 256 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [h1, h2, ih]

theorem enc_mod (n : Nat) : enc (n % W) = enc n := by
  have : W = 256 ^ 8 := by decide
  simp only [enc, this, encN_mod]

theorem enc_congr {n m : Nat} (h : n % W = m % W) : enc n = enc m := by
  rw [← enc_mod n, h, enc_mod]

def sumDec : List Bytes → Nat
  | [] => 0
  | d :: ds => dec d + sumDec ds

theorem sumDec_append (l₁ l₂ : List Bytes) : sumDec (l₁ ++ l₂) = sumDec l₁ + sumDec l₂ := by
  induction l₁ with
  | nil => simp [sumDec]
  | cons a t ih => simp only [List.cons_append, sumDec, ih]; omega

theorem foldOps_value : ∀ (ds : List Bytes) (b : Option Bytes), ds ≠ [] →
    foldOps b ds = some (enc (decO b + sumDec ds))
  | [], _, h => absurd rfl h
  | [d], b, _ => by simp [foldOps, mergeOp, sumDec]
  | d :: d' :: ds, b, _ => by
    rw [foldOps, foldOps_value (d' :: ds) _ (by simp)]
    congr 1
    apply enc_congr
    simp only [decO, mergeOp, dec_enc, sumDec]
    cases b <;> simp only [decO, W] <;> omega

/-! ## The read function (verbatim from `Read.lean`) -/

inductive Cmd
  | put (k : Nat) (v : Bytes)
  | del (k : Nat)
  | sdel (k : Nat)
  | merge (k : Nat) (d : Bytes)
  | rdel (b e : Nat)
  deriving DecidableEq, Repr

/-- The read function of SPEC §3.1 over a newest-first list, with the operand stack `acc`
(oldest first). -/
def walk (k : Nat) : List Cmd → List Bytes → Option Bytes
  | [], acc => foldOps none acc
  | c :: cs, acc =>
    match c with
    | .put k' v => if k' = k then foldOps (some v) acc else walk k cs acc
    | .del k' => if k' = k then foldOps none acc else walk k cs acc
    | .sdel k' => if k' = k then foldOps none acc else walk k cs acc
    | .merge k' d => if k' = k then walk k cs (d :: acc) else walk k cs acc
    | .rdel b e => if b ≤ k ∧ k < e then foldOps none acc else walk k cs acc

/-! ## The lazy fold -/

/-- Does this command end the operand stack for `k` (a base: `Put`, `Del`, `SDel` of `k`, or a
range tombstone covering `k`)? -/
def isBase (k : Nat) : Cmd → Bool
  | .put k' _ | .del k' | .sdel k' => decide (k' = k)
  | .merge _ _ => false
  | .rdel b e => decide (b ≤ k ∧ k < e)

/-- The operands of `k` above its base, newest first. -/
def opsAbove (k : Nat) : List Cmd → List Bytes
  | [] => []
  | c :: cs =>
    if isBase k c then []
    else match c with
      | .merge k' d => if k' = k then d :: opsAbove k cs else opsAbove k cs
      | _ => opsAbove k cs

/-- The base's value: `some v` for `Put v`; `none` for `Del`, `SDel`, a covering range
tombstone, or no base. -/
def baseOf (k : Nat) : List Cmd → Option Bytes
  | [] => none
  | c :: cs =>
    if isBase k c then (match c with | .put _ v => some v | _ => none)
    else baseOf k cs

def hasBase (k : Nat) : List Cmd → Bool
  | [] => false
  | c :: cs => isBase k c || hasBase k cs

/-- **What the C-6 `get` computes**: no operand → the base as stored; otherwise
`enc(dec base + Σ dec dᵢ)` (the observer computes the `mod 2⁶⁴` and the eight digits). -/
def lazyRead (k : Nat) (l : List Cmd) : Option Bytes :=
  if opsAbove k l = [] then baseOf k l
  else some (enc (decO (baseOf k l) + sumDec (opsAbove k l)))

theorem walk_eq_lazy_gen (k : Nat) : ∀ (l : List Cmd) (acc : List Bytes),
    walk k l acc =
      if opsAbove k l ++ acc = [] then baseOf k l
      else some (enc (decO (baseOf k l) + sumDec (opsAbove k l ++ acc)))
  | [], acc => by
    cases acc with
    | nil => simp [walk, foldOps, opsAbove, baseOf]
    | cons d ds =>
      simp only [walk, opsAbove, baseOf, List.nil_append, reduceCtorEq, ite_false]
      exact foldOps_value _ _ (by simp)
  | c :: cs, acc => by
    cases c with
    | put k' v =>
      by_cases h : k' = k
      · subst h
        cases acc with
        | nil => simp [walk, foldOps, opsAbove, baseOf, isBase]
        | cons d ds =>
          simp only [walk, opsAbove, baseOf, isBase, decide_true, ite_true, List.nil_append,
            reduceCtorEq, ite_false]
          exact foldOps_value _ _ (by simp)
      · simp only [walk, opsAbove, baseOf, isBase, h, decide_false, ite_false,
          Bool.false_eq_true]
        exact walk_eq_lazy_gen k cs acc
    | del k' =>
      by_cases h : k' = k
      · subst h
        cases acc with
        | nil => simp [walk, foldOps, opsAbove, baseOf, isBase]
        | cons d ds =>
          simp only [walk, opsAbove, baseOf, isBase, decide_true, ite_true, List.nil_append,
            reduceCtorEq, ite_false]
          exact foldOps_value _ _ (by simp)
      · simp only [walk, opsAbove, baseOf, isBase, h, decide_false, ite_false,
          Bool.false_eq_true]
        exact walk_eq_lazy_gen k cs acc
    | sdel k' =>
      by_cases h : k' = k
      · subst h
        cases acc with
        | nil => simp [walk, foldOps, opsAbove, baseOf, isBase]
        | cons d ds =>
          simp only [walk, opsAbove, baseOf, isBase, decide_true, ite_true, List.nil_append,
            reduceCtorEq, ite_false]
          exact foldOps_value _ _ (by simp)
      · simp only [walk, opsAbove, baseOf, isBase, h, decide_false, ite_false,
          Bool.false_eq_true]
        exact walk_eq_lazy_gen k cs acc
    | rdel b e =>
      by_cases h : b ≤ k ∧ k < e
      · cases acc with
        | nil => simp [walk, foldOps, opsAbove, baseOf, isBase, h]
        | cons d ds =>
          simp only [walk, opsAbove, baseOf, isBase, h, decide_true, ite_true, List.nil_append,
            reduceCtorEq, ite_false, and_self]
          exact foldOps_value _ _ (by simp)
      · simp only [walk, opsAbove, baseOf, isBase, h, decide_false, ite_false,
          Bool.false_eq_true]
        exact walk_eq_lazy_gen k cs acc
    | merge k' d =>
      by_cases h : k' = k
      · subst h
        have ih := walk_eq_lazy_gen k' cs (d :: acc)
        simp only [walk, opsAbove, baseOf, isBase, ite_true, Bool.false_eq_true, ite_false]
        rw [ih]
        simp only [List.cons_append, reduceCtorEq, ite_false, List.append_eq_nil_iff, and_false]
        congr 3
        simp only [sumDec_append, sumDec]
        omega
      · simp only [walk, opsAbove, baseOf, isBase, h, ite_false, Bool.false_eq_true]
        exact walk_eq_lazy_gen k cs acc

/-- **The read function is the lazy fold.** -/
theorem walk_eq_lazy (k : Nat) (l : List Cmd) : walk k l [] = lazyRead k l := by
  rw [walk_eq_lazy_gen]; simp [lazyRead]

/-! ## Runs: the probed prefix -/

theorem opsAbove_append (k : Nat) : ∀ (l₁ l₂ : List Cmd),
    opsAbove k (l₁ ++ l₂) = if hasBase k l₁ then opsAbove k l₁ else opsAbove k l₁ ++ opsAbove k l₂
  | [], l₂ => by simp [hasBase, opsAbove]
  | c :: cs, l₂ => by
    have ih := opsAbove_append k cs l₂
    cases hb : isBase k c with
    | true => simp [opsAbove, hasBase, hb]
    | false =>
      cases c with
      | merge k' d =>
        by_cases h : k' = k
        · subst h
          simp only [List.cons_append, opsAbove, isBase, hasBase, Bool.false_or, ih,
            Bool.false_eq_true, ite_false, ite_true]
          cases hasBase k' cs <;> simp
        · simp only [List.cons_append, opsAbove, hb, hasBase, Bool.false_or, h, ih,
            Bool.false_eq_true, ite_false]
      | put k' v => simp only [List.cons_append, opsAbove, hb, hasBase, Bool.false_or, ih,
            Bool.false_eq_true, ite_false]
      | del k' => simp only [List.cons_append, opsAbove, hb, hasBase, Bool.false_or, ih,
            Bool.false_eq_true, ite_false]
      | sdel k' => simp only [List.cons_append, opsAbove, hb, hasBase, Bool.false_or, ih,
            Bool.false_eq_true, ite_false]
      | rdel b e => simp only [List.cons_append, opsAbove, hb, hasBase, Bool.false_or, ih,
            Bool.false_eq_true, ite_false]

theorem baseOf_append (k : Nat) : ∀ (l₁ l₂ : List Cmd),
    baseOf k (l₁ ++ l₂) = if hasBase k l₁ then baseOf k l₁ else baseOf k l₂
  | [], l₂ => by simp [hasBase, baseOf]
  | c :: cs, l₂ => by
    have ih := baseOf_append k cs l₂
    cases hb : isBase k c with
    | true => simp [baseOf, hasBase, hb]
    | false =>
      simp only [List.cons_append, baseOf, hb, hasBase, Bool.false_or, ih, Bool.false_eq_true,
        ite_false]

/-- The operands of the probed runs (newest run first): every run up to and including the
first one holding a base for `k`. -/
def probedOps (k : Nat) : List (List Cmd) → List Bytes
  | [] => []
  | r :: rs => if hasBase k r then opsAbove k r else opsAbove k r ++ probedOps k rs

def probedBase (k : Nat) : List (List Cmd) → Option Bytes
  | [] => none
  | r :: rs => if hasBase k r then baseOf k r else probedBase k rs

theorem opsAbove_flatten (k : Nat) : ∀ rs : List (List Cmd), opsAbove k rs.flatten = probedOps k rs
  | [] => rfl
  | r :: rs => by
    simp only [List.flatten_cons, opsAbove_append, probedOps, opsAbove_flatten k rs]

theorem baseOf_flatten (k : Nat) : ∀ rs : List (List Cmd), baseOf k rs.flatten = probedBase k rs
  | [] => rfl
  | r :: rs => by
    simp only [List.flatten_cons, baseOf_append, probedBase, baseOf_flatten k rs]

/-- The read over runs is the lazy fold over the probed runs. -/
theorem walk_runs (k : Nat) (rs : List (List Cmd)) :
    walk k rs.flatten [] =
      if probedOps k rs = [] then probedBase k rs
      else some (enc (decO (probedBase k rs) + sumDec (probedOps k rs))) := by
  rw [walk_eq_lazy, lazyRead, opsAbove_flatten, baseOf_flatten]

/-! ## The byte head: digits by `div`/`mod` -/

theorem encN_digits (k : Nat) : ∀ n : Nat,
    encN k n = (List.range k).map (fun i => n / 256 ^ i % 256) := by
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n
    rw [List.range_succ_eq_map, encN, ih]
    simp only [List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm 256 (256 ^ i)]

/-- **The eight byte-head terms give `enc n`.** -/
theorem digits_eq_enc (n : Nat) :
    (List.range 8).map (fun i => n % W / 256 ^ i % 256) = enc n := by
  rw [← enc_mod n, enc, encN_digits]

/-- The digit terms evaluated by C-6's `divV`/`modV` (floor semantics) on a non-negative `Int`. -/
theorem term_digit (m i : Nat) :
    modV (divV (modV (.int (m : Int)) (.int (W : Int))) (.int ((256 ^ i : Nat) : Int))) (.int 256)
      = .int ((m % W / 256 ^ i % 256 : Nat) : Int) := by
  have hW : (W : Int) ≠ 0 := by decide
  have hp : ((256 ^ i : Nat) : Int) ≠ 0 := by
    have : 0 < 256 ^ i := Nat.pow_pos (by decide)
    omega
  have h1 : modV (.int (m : Int)) (.int (W : Int)) = .int ((m % W : Nat) : Int) := by
    simp only [modV, hW, ite_false, Val.int.injEq]
    rw [← Int.ofNat_fdiv]
    simp only [W]
    omega
  have h2 : divV (.int ((m % W : Nat) : Int)) (.int ((256 ^ i : Nat) : Int))
      = .int ((m % W / 256 ^ i : Nat) : Int) := by
    simp only [divV, hp, ite_false, Val.int.injEq]
    rw [← Int.ofNat_fdiv]
  have h3 : modV (.int ((m % W / 256 ^ i : Nat) : Int)) (.int 256)
      = .int ((m % W / 256 ^ i % 256 : Nat) : Int) := by
    generalize m % W / 256 ^ i = x
    simp only [modV]
    rw [if_neg (by decide)]
    have e : Int.fdiv (x : Int) 256 = ((x / 256 : Nat) : Int) := (Int.ofNat_fdiv _ 256).symm
    rw [e]
    congr 1
    omega
  rw [h1, h2, h3]

#print axioms walk_eq_lazy
#print axioms walk_runs
#print axioms digits_eq_enc
#print axioms term_digit

end Quintessence.Experiments.C6A1.Fold
