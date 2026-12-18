/-!
# Real-structure test R-1 (TPC-C): the stock lemma (SPEC obligation 5), S level

Status: standalone; imports nothing from the C-5 machine. It is a statement about the
specification `validation/real-structures/relational-tpcc/SPEC.md` §5.1, not about a template.

TPC-C 2.4.2.2: "If the retrieved value for S_QUANTITY exceeds OL_QUANTITY by 10 or more, then
S_QUANTITY is decreased by OL_QUANTITY; otherwise S_QUANTITY is updated to
(S_QUANTITY - OL_QUANTITY)+91."

* `step_range`: with `10 ≤ s ≤ 100` (check K8) and `1 ≤ q ≤ 10` (check K4), one step stays in
  `10..100`.
* `run_spec`: any sequence of such steps stays in `10..100` and keeps the residue of
  `s − Σ q` modulo 91.
* `run_perm`: the final quantity of an item that occurs on several lines of one order does not
  depend on the order of those lines.
-/

namespace Quintessence.Validation.Real.TPCC.Stock

/-- New-Order's stock rule (TPC-C 2.4.2.2). -/
def step (s q : Int) : Int := if s ≥ q + 10 then s - q else s - q + 91

theorem step_range (s q : Int) (hs : 10 ≤ s ∧ s ≤ 100) (hq : 1 ≤ q ∧ q ≤ 10) :
    10 ≤ step s q ∧ step s q ≤ 100 := by
  unfold step; split <;> omega

theorem step_mod (s q : Int) : (step s q + q) % 91 = s % 91 := by
  unfold step; split <;> omega

/-- Apply the lines' quantities in order. -/
def run (s : Int) : List Int → Int
  | [] => s
  | q :: qs => run (step s q) qs

def sumL : List Int → Int
  | [] => 0
  | q :: qs => q + sumL qs

theorem run_spec (qs : List Int) (hq : ∀ q ∈ qs, 1 ≤ q ∧ q ≤ 10) :
    ∀ s, 10 ≤ s ∧ s ≤ 100 →
      (10 ≤ run s qs ∧ run s qs ≤ 100) ∧ (run s qs + sumL qs) % 91 = s % 91 := by
  induction qs with
  | nil => intro s hs; simp only [run, sumL]; omega
  | cons q qs ih =>
    intro s hs
    have hq0 := hq q (by simp)
    have ih' := ih (fun x hx => hq x (by simp [hx])) (step s q) (step_range s q hs hq0)
    have hm := step_mod s q
    simp only [run, sumL]
    refine ⟨ih'.1, ?_⟩
    have h2 := ih'.2
    omega

/-- Two values in `10..100` with the same residue modulo 91 are equal. -/
theorem unique_rep (a b : Int) (ha : 10 ≤ a ∧ a ≤ 100) (hb : 10 ≤ b ∧ b ≤ 100)
    (h : a % 91 = b % 91) : a = b := by
  omega

theorem sumL_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) : sumL l₁ = sumL l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumL, ih]
  | swap x y l => simp only [sumL]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- Order independence (SPEC obligation 5). -/
theorem run_perm (s : Int) (hs : 10 ≤ s ∧ s ≤ 100) {qs qs' : List Int} (hp : qs.Perm qs')
    (hq : ∀ q ∈ qs, 1 ≤ q ∧ q ≤ 10) : run s qs = run s qs' := by
  have hq' : ∀ q ∈ qs', 1 ≤ q ∧ q ≤ 10 := fun q h => hq q (hp.mem_iff.mpr h)
  have a := run_spec qs hq s hs
  have b := run_spec qs' hq' s hs
  have e := sumL_perm hp
  apply unique_rep _ _ a.1 b.1
  have a2 := a.2
  have b2 := b.2
  omega

/-! Instances from the example run (SPEC §10, step 1) and a repeated item. -/
example : run 12 [4] = 99 := by decide
example : run 30 [2] = 28 := by decide
example : run 15 [5, 5] = 96 ∧ run 20 [3, 8] = run 20 [8, 3] := by decide

end Quintessence.Validation.Real.TPCC.Stock

#print axioms Quintessence.Validation.Real.TPCC.Stock.run_perm
#print axioms Quintessence.Validation.Real.TPCC.Stock.run_spec
