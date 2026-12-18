/-!
# V3-I2: Twin-Inverse Permutation Store TIPS(n) — S-level model

Status: challenge-specific, standalone (does **not** import the C-5 machine). It is the S-level
(FS-13) semantics of `validation/results/round3/V3-I2.md`. No `sorry`, no `native_decide`.

The concrete state is the pair of word arrays `π, σ` (functions `ℕ → ℕ` read on `[0, n)`; a word
outside `[0, n)` plays the role of any out-of-range word, negative ones included). `Q n p s` is the
quiescent invariant P1 ∧ P2, written two-sided.

* `swap_Q` (PO1): a completed swap preserves `Q`.
* `torn_swap` (PO2): for each crash point `w ∈ {0,…,4}` (number of the writes W1..W4 that
  persisted), the repair rule R yields exactly the old state (`w ≤ 1`) or the new one (`w ≥ 2`).
* `single_cell_not_bij`, `repair_pi_cell`, `repair_sigma_any` (PO3 and the integrity semantics);
  `ex_misrepair` (the stated non-guarantee).
* `transpose_values_left` (PO6): `transpose_values(x, y)` gives `(x y) ∘ π`.
* `po4_n4`, `po5_n4`: PO4 and PO5 checked exhaustively for `n = 4` (all 24 permutations, all 6
  transpositions); general PO4/PO5 are classical facts, not proved here.
* `ex_*`: the example run.
-/

namespace Quintessence.Validation.V3.I2

def upd (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun x => if x = k then v else f x

/-- Quiescent invariant: P1 (π a bijection of `[n]`) and P2 (`σ = π⁻¹`), two-sided. -/
def Q (n : Nat) (p s : Nat → Nat) : Prop :=
  (∀ i < n, p i < n ∧ s (p i) = i) ∧ (∀ x < n, s x < n ∧ p (s x) = x)

def isBij (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ i < n, f i < n) ∧ (∀ i < n, ∀ j < n, f i = f j → i = j)

instance (n : Nat) (f : Nat → Nat) : Decidable (isBij n f) := by unfold isBij; infer_instance

/-- The inverse used by R: for `x`, the first `i < n` with `f i = x`. -/
def invOf (n : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  ((List.range n).find? (fun i => f i == x)).getD 0

/-- The durable arrays after the first `w` writes of `swap(i, j)`: W1 `π[i] := b`, W2 `π[j] := a`,
W3 `σ[a] := j`, W4 `σ[b] := i`. -/
def writes (p s : Nat → Nat) (i j w : Nat) : (Nat → Nat) × (Nat → Nat) :=
  let a := p i
  let b := p j
  let p1 := upd p i b
  let p2 := upd p1 j a
  let s3 := upd s a j
  let s4 := upd s3 b i
  match w with
  | 0 => (p, s)
  | 1 => (p1, s)
  | 2 => (p2, s)
  | 3 => (p2, s3)
  | _ => (p2, s4)

def swapA (p s : Nat → Nat) (i j : Nat) : (Nat → Nat) × (Nat → Nat) := writes p s i j 4

/-- Repair rule R. -/
def R (n : Nat) (p s : Nat → Nat) : Option ((Nat → Nat) × (Nat → Nat)) :=
  if isBij n p then some (p, invOf n p)
  else if isBij n s then some (invOf n s, s)
  else none

/-- Agreement of two array pairs on `[0, n)`. -/
def Agree (n : Nat) (x y : (Nat → Nat) × (Nat → Nat)) : Prop :=
  (∀ i < n, x.1 i = y.1 i) ∧ (∀ i < n, x.2 i = y.2 i)

/-! ## The inverse -/

theorem invOf_eq {n : Nat} {f : Nat → Nat} {x y : Nat} (hy : y < n) (hfy : f y = x)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) : invOf n f x = y := by
  unfold invOf
  cases h : (List.range n).find? (fun i => f i == x) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp [hfy]) (h y (List.mem_range.mpr hy))
  | some i =>
    have hp := List.find?_some h
    have hm := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp at hp
    simp only [Option.getD_some]
    exact hinj i hm y hy (by rw [hp, hfy])

theorem Q_bij_p {n : Nat} {p s : Nat → Nat} (h : Q n p s) : isBij n p :=
  ⟨fun i hi => (h.1 i hi).1, fun i hi j hj e => by
    have := (h.1 i hi).2; have := (h.1 j hj).2; rw [e] at *; omega⟩

theorem Q_bij_s {n : Nat} {p s : Nat → Nat} (h : Q n p s) : isBij n s :=
  ⟨fun i hi => (h.2 i hi).1, fun i hi j hj e => by
    have := (h.2 i hi).2; have := (h.2 j hj).2; rw [e] at *; omega⟩

theorem Q_inv_p {n : Nat} {p s : Nat → Nat} (h : Q n p s) : ∀ x < n, invOf n p x = s x :=
  fun x hx => invOf_eq (h.2 x hx).1 (h.2 x hx).2 (Q_bij_p h).2

theorem Q_inv_s {n : Nat} {p s : Nat → Nat} (h : Q n p s) : ∀ i < n, invOf n s i = p i :=
  fun i hi => invOf_eq (h.1 i hi).1 (h.1 i hi).2 (Q_bij_s h).2

/-! ## PO1: a completed swap preserves P1 and P2 -/

theorem swap_Q {n : Nat} {p s : Nat → Nat} (h : Q n p s) {i j : Nat} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : Q n (swapA p s i j).1 (swapA p s i j).2 := by
  have hai := (h.1 i hi); have hbj := (h.1 j hj)
  have hab : p i ≠ p j := by intro e; apply hij; have := hai.2; rw [e] at this; omega
  have hp' : ∀ k, (swapA p s i j).1 k = if k = j then p i else if k = i then p j else p k := by
    intro k; simp only [swapA, writes, upd]
  have hs' : ∀ x, (swapA p s i j).2 x = if x = p j then i else if x = p i then j else s x := by
    intro x; simp only [swapA, writes, upd]
  constructor
  · intro k hk
    rw [hp', hs']
    by_cases hkj : k = j
    · rw [if_pos hkj, if_neg hab, if_pos rfl]; exact ⟨hai.1, hkj.symm⟩
    · rw [if_neg hkj]
      by_cases hki : k = i
      · rw [if_pos hki, if_pos rfl]; exact ⟨hbj.1, hki.symm⟩
      · have hk1 : p k ≠ p i := fun e => hki (by have := (h.1 k hk).2; rw [e, hai.2] at this; omega)
        have hk2 : p k ≠ p j := fun e => hkj (by have := (h.1 k hk).2; rw [e, hbj.2] at this; omega)
        rw [if_neg hki, if_neg hk2, if_neg hk1]; exact h.1 k hk
  · intro x hx
    rw [hs', hp']
    by_cases hxb : x = p j
    · rw [if_pos hxb, if_neg hij, if_pos rfl]; exact ⟨hi, hxb.symm⟩
    · rw [if_neg hxb]
      by_cases hxa : x = p i
      · rw [if_pos hxa, if_pos rfl]; exact ⟨hj, hxa.symm⟩
      · have hs1 : s x ≠ i := fun e => hxa (by have := (h.2 x hx).2; rw [e] at this; omega)
        have hs2 : s x ≠ j := fun e => hxb (by have := (h.2 x hx).2; rw [e] at this; omega)
        rw [if_neg hxa, if_neg hs2, if_neg hs1]; exact h.2 x hx

/-! ## PO2: torn-swap recovery -/

/-- R restores the old state whenever π is not a bijection and σ is the old inverse. -/
theorem R_restore_pi {n : Nat} {p s p' : Nat → Nat} (h : Q n p s) (hnb : ¬ isBij n p') :
    ∃ r, R n p' s = some r ∧ Agree n r (p, s) := by
  refine ⟨(invOf n s, s), ?_, ?_⟩
  · simp [R, hnb, Q_bij_s h]
  · exact ⟨fun i hi => Q_inv_s h i hi, fun _ _ => rfl⟩

/-- R keeps π and rebuilds σ whenever π is a bijection with inverse `s'`. -/
theorem R_keep_pi {n : Nat} {p s s' : Nat → Nat} (h : Q n p s') :
    ∃ r, R n p s = some r ∧ Agree n r (p, s') := by
  refine ⟨(p, invOf n p), ?_, ?_⟩
  · simp [R, Q_bij_p h]
  · exact ⟨fun _ _ => rfl, fun x hx => Q_inv_p h x hx⟩

theorem torn_swap {n : Nat} {p s : Nat → Nat} (h : Q n p s) {i j : Nat} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (w : Nat) :
    ∃ r, R n (writes p s i j w).1 (writes p s i j w).2 = some r ∧
      Agree n r (if w ≤ 1 then (p, s) else swapA p s i j) := by
  have hQ' := swap_Q h hi hj hij
  match w with
  | 0 => exact R_keep_pi h
  | 1 =>
    have hnb : ¬ isBij n (upd p i (p j)) := by
      intro hb
      have := hb.2 i hi j hj (by simp [upd, hij, Ne.symm hij])
      exact hij this
    exact R_restore_pi h hnb
  | 2 => exact R_keep_pi hQ'
  | 3 => exact R_keep_pi hQ'
  | w + 4 => exact R_keep_pi hQ'

/-! ## PO3 and the integrity semantics -/

theorem single_cell_not_bij {n : Nat} {p s : Nat → Nat} (h : Q n p s) {k v : Nat} (hk : k < n)
    (hv : v ≠ p k) : ¬ isBij n (upd p k v) := by
  intro hb
  by_cases hvn : v < n
  · have hk' := h.2 v hvn
    have hne : s v ≠ k := fun e => hv (by rw [← e, hk'.2])
    have := hb.2 (s v) hk'.1 k hk (by simp [upd, hne, hk'.2])
    exact hne this
  · exact hvn (by have := hb.1 k hk; simpa [upd] using this)

/-- A single corrupted cell of π is repaired exactly. -/
theorem repair_pi_cell {n : Nat} {p s : Nat → Nat} (h : Q n p s) {k v : Nat} (hk : k < n)
    (hv : v ≠ p k) : ∃ r, R n (upd p k v) s = some r ∧ Agree n r (p, s) :=
  R_restore_pi h (single_cell_not_bij h hk hv)

/-- Any corruption confined to σ (any number of cells) is repaired exactly. -/
theorem repair_sigma_any {n : Nat} {p s s' : Nat → Nat} (h : Q n p s) :
    ∃ r, R n p s' = some r ∧ Agree n r (p, s) := R_keep_pi h

/-! ## PO6: `transpose_values(x, y) = swap(σ[x], σ[y])` is left multiplication by `(x y)` -/

def tr (x y z : Nat) : Nat := if z = x then y else if z = y then x else z

theorem transpose_values_left {n : Nat} {p s : Nat → Nat} (h : Q n p s) {x y : Nat}
    (hx : x < n) (hy : y < n) :
    ∀ k < n, (swapA p s (s x) (s y)).1 k = tr x y (p k) := by
  intro k hk
  have hpx := (h.2 x hx).2; have hpy := (h.2 y hy).2
  simp only [swapA, writes, upd, tr, hpx, hpy]
  by_cases hky : k = s y
  · subst hky; simp [hpy]
    by_cases hyx : y = x
    · simp [hyx]
    · simp [hyx]
  · by_cases hkx : k = s x
    · subst hkx; simp [hky, hpx]
    · have h1 : p k ≠ x := fun e => hkx (by rw [← e]; exact ((h.1 k hk).2).symm)
      have h2 : p k ≠ y := fun e => hky (by rw [← e]; exact ((h.1 k hk).2).symm)
      simp [hky, hkx, h1, h2]

/-! ## Observations and `sort` (computable, on lists) -/

def toL (n : Nat) (f : Nat → Nat) : List Nat := (List.range n).map f
def ofL (l : List Nat) : Nat → Nat := fun i => l.getD i 0

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- Length of the cycle of `x` (least `k ≥ 1` with `f^k x = x`, within `n`). -/
def cycLen (n : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  ((List.range n).map (· + 1)).find? (fun k => iter f k x == x) |>.getD 0

def orbitMin (n : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  ((List.range (cycLen n f x)).map (fun k => iter f k x)).foldl min x

def cycleCount (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range n).filter (fun x => orbitMin n f x == x)).length

/-- `cycle_type()`: cycle lengths in non-increasing order. -/
def insertDesc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if b ≤ a then a :: b :: l else b :: insertDesc a l
def cycleType (n : Nat) (f : Nat → Nat) : List Nat :=
  (((List.range n).filter (fun x => orbitMin n f x == x)).map (cycLen n f)).foldr insertDesc []

/-- `sign() = (−1)^(n − #cycles)`, as `true` for +1. -/
def signPos (n : Nat) (f : Nat → Nat) : Bool := (n - cycleCount n f) % 2 == 0

def order (n : Nat) (f : Nat → Nat) : Nat := (cycleType n f).foldl Nat.lcm 1

/-- I2's `sort`: for `x = 0..n−1`, if `π[x] ≠ x` then `swap(x, σ[x])`; returns the swap count. -/
def sortGo (n : Nat) : Nat → (Nat → Nat) × (Nat → Nat) → Nat → ((Nat → Nat) × (Nat → Nat)) × Nat
  | 0, st, c => (st, c)
  | k + 1, st, c =>
    let x := n - (k + 1)
    if st.1 x = x then sortGo n k st c
    else sortGo n k (swapA st.1 st.2 x (st.2 x)) (c + 1)
def sortP (n : Nat) (p s : Nat → Nat) : ((Nat → Nat) × (Nat → Nat)) × Nat := sortGo n n (p, s) 0

inductive Check where
  | Clean | RepairablePi | RepairableSigma | Unrecoverable
deriving DecidableEq, Repr

/-- `check()`: Repairable(σ) = π a bijection but σ ≠ π⁻¹ (R step 1 changes σ);
Repairable(π) = π not a bijection, σ one (R step 2). Declared reading. -/
def check (n : Nat) (p s : Nat → Nat) : Check :=
  if isBij n p then (if toL n s = toL n (invOf n p) then .Clean else .RepairableSigma)
  else if isBij n s then .RepairablePi else .Unrecoverable

/-! ## PO4 and PO5, exhaustively for n = 4 -/

def allLists : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (allLists k).flatMap (fun l => (List.range 4).map (fun a => a :: l))

def perms4 : List (List Nat) := (allLists 4).filter (fun l => decide (isBij 4 (ofL l)))

def pairs4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

/-- PO4 on S₄: every swap with `i ≠ j` flips the sign and changes the number of cycles by ±1. -/
def po4ok : Bool :=
  perms4.all fun l => pairs4.all fun (i, j) =>
    let p := ofL l
    let q := (swapA p (invOf 4 p) i j).1
    (signPos 4 q != signPos 4 p) &&
      (cycleCount 4 q + 1 == cycleCount 4 p || cycleCount 4 q == cycleCount 4 p + 1)

/-- PO5 on S₄: `sort` ends at the identity, with exactly `n − #cycles` swaps. -/
def po5ok : Bool :=
  perms4.all fun l =>
    let p := ofL l
    let r := sortP 4 p (invOf 4 p)
    (toL 4 r.1.1 == [0, 1, 2, 3]) && (toL 4 r.1.2 == [0, 1, 2, 3]) && (r.2 == 4 - cycleCount 4 p)

theorem perms4_card : perms4.length = 24 := by decide
theorem po4_n4 : po4ok = true := by decide
theorem po5_n4 : po5ok = true := by decide

/-! ## Example run (I2), n = 4 -/

def idA : Nat → Nat := fun i => i
def e1 := swapA idA idA 0 1
def e2 := swapA e1.1 e1.2 1 2

theorem ex_swaps : toL 4 e1.1 = [1, 0, 2, 3] ∧ toL 4 e1.2 = [1, 0, 2, 3] ∧
    toL 4 e2.1 = [1, 2, 0, 3] ∧ toL 4 e2.2 = [2, 0, 1, 3] := by decide
theorem ex_obs : cycleType 4 e2.1 = [3, 1] ∧ signPos 4 e2.1 = true ∧ order 4 e2.1 = 3 ∧
    e2.1 1 = 2 ∧ e2.2 0 = 2 := by decide
/-- Crash after W1 of `swap(0, 3)` (`a = 1`, `b = 3`): R rolls back. -/
theorem ex_crash :
    toL 4 (writes e2.1 e2.2 0 3 1).1 = [3, 2, 0, 3] ∧
    (R 4 (writes e2.1 e2.2 0 3 1).1 (writes e2.1 e2.2 0 3 1).2).map
      (fun r => (toL 4 r.1, toL 4 r.2)) = some ([1, 2, 0, 3], [2, 0, 1, 3]) := by decide
/-- Corruption `σ[2] := 3`: `check() = Repairable(σ)`; `scrub()` restores σ. -/
theorem ex_corrupt :
    check 4 e2.1 (upd e2.2 2 3) = .RepairableSigma ∧
    (R 4 e2.1 (upd e2.2 2 3)).map (fun r => (toL 4 r.1, toL 4 r.2)) =
      some ([1, 2, 0, 3], [2, 0, 1, 3]) := by decide
theorem ex_sort : toL 4 (sortP 4 e2.1 e2.2).1.1 = [0, 1, 2, 3] ∧ (sortP 4 e2.1 e2.2).2 = 2 := by decide
/-- The stated non-guarantee: two corrupted π cells that leave a bijection are kept silently. -/
theorem ex_misrepair :
    check 4 (upd (upd e2.1 0 2) 1 1) e2.2 = .RepairableSigma ∧
    (R 4 (upd (upd e2.1 0 2) 1 1) e2.2).map (fun r => (toL 4 r.1, toL 4 r.2)) =
      some ([2, 1, 0, 3], [2, 1, 0, 3]) := by decide

end Quintessence.Validation.V3.I2

#print axioms Quintessence.Validation.V3.I2.swap_Q
#print axioms Quintessence.Validation.V3.I2.torn_swap
#print axioms Quintessence.Validation.V3.I2.repair_pi_cell
#print axioms Quintessence.Validation.V3.I2.repair_sigma_any
#print axioms Quintessence.Validation.V3.I2.transpose_values_left
#print axioms Quintessence.Validation.V3.I2.po4_n4
#print axioms Quintessence.Validation.V3.I2.po5_n4
#print axioms Quintessence.Validation.V3.I2.ex_crash
