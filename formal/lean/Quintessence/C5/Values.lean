import Quintessence.C43.Logic

/-!
# C-5.4 Δ8 / FS-1.3: the value algebra Β₅(H), and Fix 61's order `≤_val`

Status: **Definitions + machine-checked lemmas** (phase 1 of the C-5 machine model).
Spec: `foundations/candidates/C-5.4.md` (draft 5) (C-5.4's Δ numbering is C-5.2's and C-5.3's; M-2), Δ1 (FS-1.1 last bullet), Δ8 (FS-1.3),
Δ7 / Fix 61 (`≤_val`).

Values are C-4.12's `C43.Val` unchanged (no new sort: `·`, `++`, `ser`, `H` produce `Int`
and `Str` values). `Str` is C43's byte string `List UInt8`; so the parameter `H` is modelled
as `H : Str → Str` (bytes to bytes), **not** Lean `String → String`.

* `mulV`, `catV`, `serV`, `hashV H`: the new value-building operations. Each is `⊥` on `⊥`,
  on wrong sorts, and so on every `Ident` and `Prin` (Δ8 "Value-building operations").
* `leb`: minimal unsigned LEB128 (Fix 49), by structural recursion on a fuel argument so
  that the kernel can evaluate it in concrete runs.
* `AdmH H`: FS-1.3's length condition `ℓ_H = 32`. FS-1.3's **cost** condition on `H`
  (`c′_H·hc_u(v)` word operations) is **not** modelled (no word-RAM in this phase). No
  theorem below assumes `AdmH`: every result is for **every** `H : Str → Str`.

Machine-checked here:
* `build_bot_of_identPrin` — every value-building operation (`+ − · len ++ ser H`) gives `⊥`
  when an argument is an `Ident` or a `Prin` (Y-1/Δ1);
* `ops_ren_invariant` — every Β₅ operation other than `=` is invariant under **every**
  renaming of Idents, injective or not (so none of them reads an Ident: Δ1's
  "no Β₅ operation other than `=` reads an Ident or a Prin");
* `eqV_ren_iff` — `=` is invariant under every **injective** renaming (it reads equality
  only), and `eqV_ident` — `=` stays total on Idents (Y-1: `principal = $1` style atoms are
  not lost);
* `leVal_total`, `leVal_antisymm`, `leVal_trans`, `leVal_refl` — Fix 61's `≤_val` is a total
  order on the non-entity storable values (`Bool`, `Int`, `Str`, `Prin`) (NO-9, first half).
-/

set_option linter.unusedVariables false

namespace Quintessence.C5

open Quintessence.C43

/-! ## Δ8: the new operations -/

/-- `v · v′`: the integer product if both are `Int`, else `⊥`. -/
def mulV : Val → Val → Val
  | .int a, .int b => .int (a * b)
  | _, _ => .bot

/-- `v ++ v′`: concatenation of byte strings if both are `Str`, else `⊥`. -/
def catV : Val → Val → Val
  | .str a, .str b => .str (a ++ b)
  | _, _ => .bot

/-- LEB128 digits with fuel (structural, kernel-reducible). With fuel `> n` it is the
minimal unsigned LEB128 encoding of `n`: 7 bits per byte, low group first, high bit set on
every byte but the last. -/
def lebAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (n % 128 + 128) :: lebAux fuel (n / 128)

/-- **Fix 49** `leb(k)`: the minimal unsigned LEB128 encoding of `k ∈ ℕ`. -/
def leb (n : Nat) : List UInt8 := lebAux (n + 1) n

/-- **`ser(v) := leb(|v|) ‖ v`** if `v : Str` (Fix 49); `⊥` otherwise, in particular on
`Int` and `Bool` (R12 N-6(b)). -/
def serV : Val → Val
  | .str s => .str (leb s.length ++ s)
  | _ => .bot

/-- **`H(v)`**: `H` applied to `v` if `v : Str`; `⊥` otherwise. -/
def hashV (H : Str → Str) : Val → Val
  | .str s => .str (H s)
  | _ => .bot

/-- FS-1.3 `ℓ_H = 32` (Fix 50). The cost condition (Fix 54) is not modelled. -/
structure AdmH (H : Str → Str) : Prop where
  len32 : ∀ v, (H v).length = 32

/-- The `=` atom's value test, as in C-4.12 FS-4.3: true iff neither side is `⊥` and the two
values are equal. -/
def eqV (a b : Val) : Bool := !a.isBot && !b.isBot && decide (a = b)

theorem leb_zero : leb 0 = [0] := rfl
theorem leb_127 : leb 127 = [127] := rfl
theorem leb_128 : leb 128 = [128, 1] := rfl
theorem leb_300 : leb 300 = [172, 2] := rfl

/-! ## Δ1 (Y-1): only `=` reads an Ident or a Prin -/

/-- An `Ident` or a `Prin` value. -/
def identPrin : Val → Bool
  | .id _ | .prin _ => true
  | _ => false

/-- **Δ8, value-building operations are `⊥` on Ident and Prin** (both argument positions). -/
theorem build_bot_of_identPrin (H : Str → Str) (v w : Val) (h : identPrin v = true) :
    addV v w = .bot ∧ addV w v = .bot ∧ subV v w = .bot ∧ subV w v = .bot ∧
    mulV v w = .bot ∧ mulV w v = .bot ∧ catV v w = .bot ∧ catV w v = .bot ∧
    lenV v = .bot ∧ serV v = .bot ∧ hashV H v = .bot := by
  cases v <;> simp [identPrin] at h <;> cases w <;> simp [addV, subV, mulV, catV, lenV, serV, hashV]

/-- **Every Β₅ operation other than `=` is invariant under every renaming of Idents**
(not only injective ones). Value-building operations have results of sort `Int`/`Str` or
`⊥`, which renaming fixes, and they are `⊥` whenever an argument is an Ident; `<` is false on
Idents. -/
theorem ops_ren_invariant (H : Str → Str) (π : Nat → Nat) (a b : Val) :
    addV (a.ren π) (b.ren π) = addV a b ∧ subV (a.ren π) (b.ren π) = subV a b ∧
    mulV (a.ren π) (b.ren π) = mulV a b ∧ catV (a.ren π) (b.ren π) = catV a b ∧
    lenV (a.ren π) = lenV a ∧ serV (a.ren π) = serV a ∧ hashV H (a.ren π) = hashV H a ∧
    ltV (a.ren π) (b.ren π) = ltV a b := by
  cases a <;> cases b <;> simp [Val.ren, addV, subV, mulV, catV, lenV, serV, hashV, ltV]

/-- The new operations commute with renaming (the form used by the evaluator proofs). -/
theorem mulV_ren (π : Nat → Nat) (a b : Val) : mulV (a.ren π) (b.ren π) = (mulV a b).ren π := by
  cases a <;> cases b <;> rfl
theorem catV_ren (π : Nat → Nat) (a b : Val) : catV (a.ren π) (b.ren π) = (catV a b).ren π := by
  cases a <;> cases b <;> rfl
theorem serV_ren (π : Nat → Nat) (a : Val) : serV (a.ren π) = (serV a).ren π := by
  cases a <;> rfl
theorem hashV_ren (H : Str → Str) (π : Nat → Nat) (a : Val) :
    hashV H (a.ren π) = (hashV H a).ren π := by
  cases a <;> rfl

/-- **`=` reads only equality**: invariant under every injective renaming. -/
theorem eqV_ren_iff (π : Nat → Nat) (hπ : ∀ a b, π a = π b → a = b) (a b : Val) :
    eqV (a.ren π) (b.ren π) = eqV a b := by
  cases a <;> cases b <;> simp [eqV, Val.ren, Val.isBot] <;> exact ⟨hπ _ _, fun h => h ▸ rfl⟩

/-- **`=` stays total on Idents and principals (Y-1/E-8)**: `i = i` is true, `i = j` is
decided by equality. -/
theorem eqV_ident (i j : Nat) : eqV (.id i) (.id j) = decide (i = j) := by
  simp [eqV, Val.isBot]
theorem eqV_prin (i j : Nat) : eqV (.prin i) (.prin j) = decide (i = j) := by
  simp [eqV, Val.isBot]

/-- The non-injective renaming `π = fun _ => 0` is **not** invisible to `=`: two distinct
Idents become equal. So `=` is the one operation that reads Idents. -/
theorem eqV_reads_ident : eqV ((Val.id 1).ren (fun _ => 0)) ((Val.id 2).ren (fun _ => 0)) = true ∧
    eqV (.id 1) (.id 2) = false := by decide

/-! ## Fix 61: the cost-side total order `≤_val` on non-entity storable values -/

/-- Sort rank: `Bool < Int < Str < Prin`; `none` for every other value. -/
def rankV : Val → Option Nat
  | .bool _ => some 0
  | .int _ => some 1
  | .str _ => some 2
  | .prin _ => some 3
  | _ => none

/-- A non-entity storable value (the domain of `≤_val`). -/
def nonEnt (v : Val) : Bool := (rankV v).isSome

/-- Strict `<_val`: by sort first; within a sort `false < true`, FS-1.3's `<` on `Int` and
`Str` (`ltV`), and on `Prin` the order of the fixed injection `Prin → ℕ` (the identity in
this model, principals being `Nat`). -/
def ltVal : Val → Val → Bool
  | .bool a, .bool b => !a && b
  | .int a, .int b => ltV (.int a) (.int b)
  | .str a, .str b => ltV (.str a) (.str b)
  | .prin a, .prin b => decide (a < b)
  | a, b => match rankV a, rankV b with
    | some i, some j => decide (i < j)
    | _, _ => false

/-- **Fix 61 `≤_val`** := `<_val ∨ =`. -/
def leVal (a b : Val) : Bool := ltVal a b || decide (a = b)

theorem str_tri (a b : Str) : a < b ∨ a = b ∨ b < a := by
  by_cases h1 : a < b
  · exact Or.inl h1
  · by_cases h2 : b < a
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (List.le_antisymm (List.not_lt.1 h2) (List.not_lt.1 h1)))

theorem leVal_refl (a : Val) : leVal a a = true := by simp [leVal]

/-- **NO-9 (first half): `≤_val` is total** on non-entity storable values. -/
theorem leVal_total (a b : Val) (ha : nonEnt a = true) (hb : nonEnt b = true) :
    leVal a b = true ∨ leVal b a = true := by
  cases a <;> cases b <;> simp [nonEnt, rankV] at ha hb <;>
    simp [leVal, ltVal, ltV, rankV]
  case bool.bool x y => cases x <;> cases y <;> simp
  case int.int x y => omega
  case str.str x y => rcases str_tri x y with h | h | h <;> simp [h]
  case prin.prin x y => omega

/-- `≤_val` is antisymmetric. -/
theorem leVal_antisymm (a b : Val) (h1 : leVal a b = true) (h2 : leVal b a = true) : a = b := by
  cases a <;> cases b <;> simp [leVal, ltVal, ltV, rankV] at h1 h2 ⊢
  case bool.bool x y => cases x <;> cases y <;> simp_all
  case int.int x y => omega
  case str.str x y =>
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (List.lt_trans h1 h2) (List.lt_irrefl _)
      · exact h2.symm
    · exact h1
  case prin.prin x y => omega
  all_goals omega

theorem ltVal_trans (a b c : Val) (h1 : ltVal a b = true) (h2 : ltVal b c = true) :
    ltVal a c = true := by
  cases a <;> cases b <;> cases c <;> simp [ltVal, ltV, rankV] at h1 h2 ⊢
  all_goals first | omega | exact List.lt_trans h1 h2 | simp_all

/-- `≤_val` is transitive. -/
theorem leVal_trans (a b c : Val) (h1 : leVal a b = true) (h2 : leVal b c = true) :
    leVal a c = true := by
  simp only [leVal, Bool.or_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (ltVal_trans a b c h1 h2)
    · exact Or.inl h1
  · exact h2

end Quintessence.C5
