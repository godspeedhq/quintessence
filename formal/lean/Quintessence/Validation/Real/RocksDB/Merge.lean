/-!
# Real-structure test R-3 (RocksDB): the `UInt64AddOperator` merge laws, S-level

Status: standalone S-level model of `validation/real-structures/rocksdb/SPEC.md` §1.2 (does not
import the C-5 machine). Byte strings are `List Nat` (each element a byte when it comes from
`enc`). `enc n` is the 8-byte little-endian encoding of `n mod 2⁶⁴` (`PutFixed64`), `dec s` is
`DecodeFixed64 s` if `|s| = 8` and `0` otherwise ([U64] `DecodeInteger`: "If value is corrupted,
treat it as 0"). `mergeOp e v` is `UInt64AddOperator::Merge` ([U64]); `foldOps base ops` applies
the operands oldest first, and returns `base` unchanged when there is no operand.

Also here: the **witnessed guard** a C-5.6 operation would use instead of `Str ↔ Int` and `mod`
(L-12): eight bytes below 256 with `n = Σ bᵢ·256ⁱ`, and a carry bit for the wrap.
-/

namespace Quintessence.Validation.Real.RocksDB.Merge

abbrev Bytes := List Nat

def W : Nat := 18446744073709551616

theorem W_eq : W = 2 ^ 64 := by decide

/-- `k` little-endian bytes of `n` (the low `k` bytes). -/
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

/-- `UInt64AddOperator::Merge(key, existing, value)` ([U64]). -/
def mergeOp (e : Option Bytes) (v : Bytes) : Bytes := enc (decO e + dec v)

/-- FullMerge: operands applied oldest first; no operand returns the base as stored. -/
def foldOps : Option Bytes → List Bytes → Option Bytes
  | b, [] => b
  | b, d :: ds => foldOps (some (mergeOp b d)) ds

/-- PartialMerge of an `AssociativeMergeOperator`: `Merge(key, &left, right)` ([MO]). -/
def partialMerge (a b : Bytes) : Bytes := mergeOp (some a) b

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

/-- **The fold formula** (SPEC §1.2): with at least one operand, FullMerge is
`enc((dec base + Σ dec dᵢ) mod 2⁶⁴)`. -/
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

/-- **Grouping does not matter** (PartialMerge of two adjacent operands, anywhere). -/
theorem partial_ok (b : Option Bytes) (l₁ l₂ : List Bytes) (x y : Bytes) :
    foldOps b (l₁ ++ partialMerge x y :: l₂) = foldOps b (l₁ ++ x :: y :: l₂) := by
  rw [foldOps_value _ _ (by simp), foldOps_value _ _ (by simp)]
  congr 1
  apply enc_congr
  simp only [sumDec_append, sumDec, partialMerge, mergeOp, decO, dec_enc]
  generalize decO b = c
  simp only [W]
  omega

/-- Concrete laws of SPEC §1.2 / obligation 2. -/
theorem laws :
    -- wrap-around: 7 + (2⁶⁴ − 1) ≡ 6
    mergeOp (some (enc 7)) (enc (W - 1)) = enc 6 ∧
    -- enc (2⁶⁴ − 1) ⊕ enc 2 = enc 1
    mergeOp (some (enc (W - 1))) (enc 2) = enc 1 ∧
    -- no base: 0 + 5
    foldOps none [enc 5] = some (enc 5) ∧
    -- malformed base ("zz") counts 0
    foldOps (some [122, 122]) [enc 1] = some (enc 1) ∧
    -- malformed operand counts 0
    foldOps (some (enc 4)) [[1, 2, 3]] = some (enc 4) ∧
    -- a malformed base with no operand is returned as stored (not normalised)
    foldOps (some [122, 122]) [] = some [122, 122] ∧
    -- the operator is not idempotent: replaying an operand changes the value
    foldOps (some (enc 6)) [enc 1, enc 1] ≠ foldOps (some (enc 6)) [enc 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## The witnessed guard of an L₅ operation (L-12 work-around)

`byteGuard s n` is what a guard can check in Β₅ with a witness `(b₀, …, b₇)`: the string is the
concatenation of eight one-byte strings from a constant table (here: eight list elements below
256), and `n = Σ bᵢ·256ⁱ` with constant powers. It characterises `enc` exactly. -/

def byteGuard (s : Bytes) (n : Nat) : Prop :=
  ∃ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Nat,
    s = [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇] ∧
    b₀ < 256 ∧ b₁ < 256 ∧ b₂ < 256 ∧ b₃ < 256 ∧ b₄ < 256 ∧ b₅ < 256 ∧ b₆ < 256 ∧ b₇ < 256 ∧
    n = b₀ + 256 * (b₁ + 256 * (b₂ + 256 * (b₃ + 256 * (b₄ + 256 * (b₅ + 256 * (b₆ + 256 * b₇))))))

theorem byteGuard_iff (s : Bytes) (n : Nat) : byteGuard s n ↔ (n < W ∧ s = enc n) := by
  constructor
  · rintro ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, rfl, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [W]; omega
    · simp only [enc, encN, List.cons.injEq, and_true]
      omega
  · rintro ⟨hn, rfl⟩
    refine ⟨n % 256, n / 256 % 256, n / 256 / 256 % 256, n / 256 / 256 / 256 % 256,
      n / 256 / 256 / 256 / 256 % 256, n / 256 / 256 / 256 / 256 / 256 % 256,
      n / 256 / 256 / 256 / 256 / 256 / 256 % 256,
      n / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256, rfl, ?_⟩
    simp only [W] at hn
    omega

/-- The carry guard for the wrap: with `x, d < 2⁶⁴`, a witness `c ∈ {0, 1}` and the Β₅ guard
`r + c·2⁶⁴ = x + d ∧ r < 2⁶⁴` determine `r = (x + d) mod 2⁶⁴`. -/
theorem carry_guard (x d r c : Nat) (hx : x < W) (hd : d < W) :
    (c ≤ 1 ∧ r + c * W = x + d ∧ r < W) ↔ (r = (x + d) % W ∧ c = (x + d) / W) := by
  simp only [W] at hx hd ⊢
  omega

#print axioms foldOps_value
#print axioms partial_ok
#print axioms laws
#print axioms byteGuard_iff
#print axioms carry_guard

end Quintessence.Validation.Real.RocksDB.Merge
