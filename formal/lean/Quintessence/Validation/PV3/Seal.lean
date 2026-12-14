/-!
# Stage D round 2, blind invention B2-3 (polynomial-sealed block store): the invention's algebra

Status: **Machine-checked**: general theorems over `ℤ` (every `r`, every array, every run), and the
invention's small model `p = 7` (closed computations). No imports beyond Lean core. No `sorry`,
`admit`, `axiom` or `native_decide`. Result file: `validation/results/round2/PB2-3.md`.

This file checks the *subject*, not the foundation. Field elements are integers read modulo `p`;
`σ` is kept exactly (reduction mod `p` commutes with `+` and `·`, so a check "`≡ 0 (mod p)`" on the
exact values is the field check).

* `seal_append`, `seal_set`: the O(1) seal updates of `append` and `update` are exact.
* **The residue is invariant** (`res_append`, `res_update`): for honest `append`/`update`, whatever
  value `update` reads, `E := σ − Seal_r(b)` is unchanged; a tamper at position `i` adds
  `(old − new)·r^i` (`res_tamper`). Hence `run_res`: after any run, `E` is the sum of the tamper
  deltas, and `verify` passes iff that sum vanishes mod `p`.
* **Consequence, contrary to the invention's text** (`no_absorption`, `small_no_absorption`): an
  `update(i, x)` that reads a tampered `b_i` does **not** absorb the tampering; the residue
  `(old − t)·r^i` stays, and for `r ≢ 0` it alone makes `verify` fail. The invention says the
  new `σ` "absorbs the tampering at position `i`" and lists its detection as "not guaranteed".
* The small model (`small_seal`, `small_detect`) and the root bound for `p = 7`, `n ≤ 3`, checked
  exhaustively (`roots_le_n2`, `roots_le_n3`): every non-zero `δ` has at most `n` roots `r`.
* Adaptivity (`scaled_passes`): once a tamper `δ` has passed, any multiple `c·δ` passes for the
  same `r`. Taint-on-fail ends the game at the first failure, and the residue is the cumulative
  tamper, so the first non-zero tamper is the only one chosen without information on `r`.
-/

namespace Quintessence.Validation.PV3

/-- `Seal_r(b) = Σ_{i=1..n} b_i·r^i`, by Horner (`b_1` first). -/
def sealv (r : Int) : List Int → Int
  | [] => 0
  | x :: b => r * (x + sealv r b)

theorem seal_append (r : Int) (b : List Int) (x : Int) :
    sealv r (b ++ [x]) = sealv r b + x * r ^ (b.length + 1) := by
  induction b with
  | nil => simp [sealv, Int.pow_succ]; rw [Int.mul_comm]
  | cons y b ih =>
    simp only [List.cons_append, sealv, ih, List.length_cons]
    rw [Int.pow_succ r (b.length + 1)]
    have k1 : r * (x * r ^ (b.length + 1)) = x * (r ^ (b.length + 1) * r) := by
      rw [← Int.mul_assoc, Int.mul_comm r x, Int.mul_assoc, Int.mul_comm r (r ^ (b.length + 1))]
    have k2 := Int.mul_add r y (sealv r b + x * r ^ (b.length + 1))
    have k3 := Int.mul_add r (sealv r b) (x * r ^ (b.length + 1))
    have k4 := Int.mul_add r y (sealv r b)
    omega

/-- `update` at 0-based index `i` (the invention's position `i + 1`). -/
theorem seal_set (r : Int) : ∀ (b : List Int) (i : Nat) (x : Int), i < b.length →
    sealv r (b.set i x) = sealv r b + (x - b[i]!) * r ^ (i + 1)
  | [], _, _, h => by simp at h
  | y :: b, 0, x, _ => by
    simp [sealv, Int.pow_succ, Int.mul_add, Int.sub_mul]
    rw [Int.mul_comm x r, Int.mul_comm y r]; omega
  | y :: b, i + 1, x, h => by
    have ih := seal_set r b i x (by simpa using h)
    simp only [List.set_cons_succ, sealv, ih, List.getElem!_cons_succ]
    rw [Int.pow_succ r (i + 1)]
    have k1 : r * ((x - b[i]!) * r ^ (i + 1)) = (x - b[i]!) * (r ^ (i + 1) * r) := by
      rw [← Int.mul_assoc, Int.mul_comm r (x - b[i]!), Int.mul_assoc, Int.mul_comm r (r ^ (i + 1))]
    have k2 := Int.mul_add r y (sealv r b + (x - b[i]!) * r ^ (i + 1))
    have k3 := Int.mul_add r (sealv r b) ((x - b[i]!) * r ^ (i + 1))
    have k4 := Int.mul_add r y (sealv r b)
    omega

/-! ## The residue `E = σ − Seal_r(b)` -/

def res (r σ : Int) (b : List Int) : Int := σ - sealv r b

/-- Honest `append(x)`: `σ := σ + x·r^{n+1}`, `b := b ++ [x]`. -/
theorem res_append (r σ : Int) (b : List Int) (x : Int) :
    res r (σ + x * r ^ (b.length + 1)) (b ++ [x]) = res r σ b := by
  unfold res; rw [seal_append]; omega

/-- Honest `update(i, x)` reading **any** value `y` at position `i` (honest or tampered):
`σ := σ + (x − y)·r^i`, `b := b[i ↦ x]`. If `b_i = y` the residue is unchanged. -/
theorem res_update (r σ : Int) (b : List Int) (i : Nat) (x : Int) (hi : i < b.length) :
    res r (σ + (x - b[i]!) * r ^ (i + 1)) (b.set i x) = res r σ b := by
  unfold res; rw [seal_set r b i x hi]; omega

/-- A tamper of position `i` to `t` changes the residue by `(b_i − t)·r^i`. -/
theorem res_tamper (r σ : Int) (b : List Int) (i : Nat) (t : Int) (hi : i < b.length) :
    res r σ (b.set i t) = res r σ b + (b[i]! - t) * r ^ (i + 1) := by
  unfold res; rw [seal_set r b i t hi]
  rw [show (t - b[i]!) * r ^ (i + 1) = -((b[i]! - t) * r ^ (i + 1)) by
    rw [← Int.neg_mul]; congr 1; omega]
  omega

/-- **No absorption.** Tamper position `i` from `v` to `t`, then `update(i, x)` reads `t`. The
residue after the update equals the residue right after the tamper: `(v − t)·r^i` remains. -/
theorem no_absorption (r : Int) (b : List Int) (i : Nat) (t x : Int) (hi : i < b.length) :
    let σ := sealv r b
    let b' := b.set i t
    let σ' := σ + (x - b'[i]!) * r ^ (i + 1)
    res r σ' (b'.set i x) = (b[i]! - t) * r ^ (i + 1) := by
  intro σ b' σ'
  have hi' : i < b'.length := by simp [b', hi]
  have h1 := res_update r σ b' i x hi'
  have h2 := res_tamper r σ b i t hi
  have h0 : res r σ b = 0 := by simp [res, σ]
  simp only [σ'] at h1 ⊢
  rw [h1, h2, h0]; omega

/-! ## Runs: the residue is the sum of the tamper deltas -/

inductive Ev where
  | append (x : Int)
  | update (i : Nat) (x : Int)
  | tamper (i : Nat) (t : Int)

/-- One event on `(σ, b)`: honest operations update the seal from the value they read;
a tamper changes only the untrusted array. Out-of-range positions are ignored. -/
def stepE (r : Int) : Int × List Int → Ev → Int × List Int
  | (σ, b), .append x => (σ + x * r ^ (b.length + 1), b ++ [x])
  | (σ, b), .update i x => if i < b.length then (σ + (x - b[i]!) * r ^ (i + 1), b.set i x) else (σ, b)
  | (σ, b), .tamper i t => if i < b.length then (σ, b.set i t) else (σ, b)

/-- The residue change of one event: zero for honest events. -/
def delta (r : Int) : Int × List Int → Ev → Int
  | _, .append _ => 0
  | _, .update _ _ => 0
  | (_, b), .tamper i t => if i < b.length then (b[i]! - t) * r ^ (i + 1) else 0

theorem res_step (r : Int) (s : Int × List Int) (e : Ev) :
    res r (stepE r s e).1 (stepE r s e).2 = res r s.1 s.2 + delta r s e := by
  obtain ⟨σ, b⟩ := s
  cases e with
  | append x => simp only [stepE, delta]; rw [res_append]; omega
  | update i x =>
    simp only [stepE, delta]
    split
    · rename_i h; rw [res_update r σ b i x h]; omega
    · simp
  | tamper i t =>
    simp only [stepE, delta]
    split
    · rename_i h; rw [res_tamper r σ b i t h]
    · simp

def runE (r : Int) (s : Int × List Int) : List Ev → Int × List Int
  | [] => s
  | e :: es => runE r (stepE r s e) es

def deltas (r : Int) (s : Int × List Int) : List Ev → Int
  | [] => 0
  | e :: es => delta r s e + deltas r (stepE r s e) es

/-- After any run from a sealed state, `σ − Seal_r(b)` is exactly the sum of the tamper deltas;
honest `append`/`update` never change it. `verify` passes iff this sum is `≡ 0 (mod p)`. -/
theorem run_res (r : Int) (s : Int × List Int) (es : List Ev) :
    res r (runE r s es).1 (runE r s es).2 = res r s.1 s.2 + deltas r s es := by
  induction es generalizing s with
  | nil => simp [runE, deltas]
  | cons e es ih => simp only [runE, deltas]; rw [ih, res_step]; omega

/-- Adaptivity: a multiple of a passing tamper passes too (same `r`). -/
theorem scaled_passes (p c D : Int) (h : D % p = 0) : (c * D) % p = 0 := by
  rw [Int.mul_emod, h]; simp

/-! ## The invention's small model: `p = 7`, `r = 3`, `b = (1, 2)` -/

theorem small_seal : sealv 3 [1, 2] % 7 = 0 := by decide

/-- Tamper `(1, 2) → (1, 5)`: residue `3·r² = 27 ≡ 6 ≢ 0`, detected. -/
theorem small_detect : (res 3 (sealv 3 [1, 2]) [1, 5]) % 7 = 1 ∧ (sealv 3 [1, 5] - sealv 3 [1, 2]) % 7 = 6 := by
  decide

/-- Tamper `b₂ = 2 → 5`, then `update(2, 4)` reads 5: `σ' = 0 + (4 − 5)·9 ≡ 5`, while
`Seal(1, 4) ≡ 4`: `verify` fails. The tampering was not absorbed. -/
theorem small_no_absorption :
    (sealv 3 [1, 2] + (4 - 5) * 3 ^ 2) % 7 = 5 ∧ sealv 3 [1, 4] % 7 = 4 := by decide

/-- Root counts in `F_7`: every non-zero `δ` of length `n ≤ 3` has at most `n` roots. -/
def polyMod (δ : List Int) (r : Int) : Int := sealv r δ % 7

def nRoots (δ : List Int) : Nat := ((List.range 7).filter fun (r : Nat) => polyMod δ (Int.ofNat r) = 0).length

def vecs : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => (vecs n).flatMap fun v => (List.range 7).map fun (a : Nat) => (Int.ofNat a) :: v

theorem roots_le_n2 : (vecs 2).all (fun δ => δ.all (· = 0) || decide (nRoots δ ≤ 2)) = true := by decide +kernel
theorem roots_le_n3 : (vecs 3).all (fun δ => δ.all (· = 0) || decide (nRoots δ ≤ 3)) = true := by decide +kernel

/-- `r = 0` is a root of every difference polynomial (no constant term): the bound `n/p` is
reached only through it and `n − 1` others; e.g. `δ = (1, 1)` has roots `{0, 6}`. -/
theorem roots_example : (List.range 7).filter (fun (r : Nat) => polyMod [1, 1] (Int.ofNat r) = 0) = [0, 6] := by decide

#print axioms seal_set
#print axioms run_res
#print axioms no_absorption
#print axioms roots_le_n3
#print axioms small_no_absorption

end Quintessence.Validation.PV3
