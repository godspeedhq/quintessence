import Quintessence.C412.CostSpec
import Quintessence.C412.Gen
import Quintessence.C410.Congr
import Quintessence.C411.Alloc

/-!
# M10-1 transfer, part 1: what changing only the cost changes (`L0C` → `L0E`)

Status: **Machine-checked.**

`L0E = { L0C with cost := costC }` (`Cost.lean`). `CostSwap L1 L2` says two logics agree on every
field except `cost`. For such logics:

* `metaCommit_costSwap`, `metaCommitRL_costSwap`, `applyOps_costSwap`, `admissible_costSwap`,
  `trig_costSwap`, `scope_costSwap`, `live_costSwap`: FS-6 and every pre-step-9 part of FS-7 are
  **cost-blind** (cost is read only by `budgetHit`, FS-7 step 9, for guards with `g ≠ self`);
* `core9_costSwap_*`, `invoke_costSwap_kind`: an invocation's result is the same under `L1` and
  `L2` unless it is `ok` or `veto` under one of them (only step 9 differs);
  `invoke_costSwap_ok`: on `ok`, the payload is the same or the other logic vetoes;
* `invoke_costSwap`: **equality**, when every guard of σ whose scope meets `code.W` is a `self`
  guard or has the same cost under both logics;
* `invoke_inadmissible_costSwap`, **`admAllocE_iff`**: the FS-0 allocator class read with
  `invoke L0E` is C411's `AdmAllocC` (M10-2 is unchanged by M10-1);
* at the logics: `costSwap_L0E_L0C`; `metaCommitRL_L0E : metaCommitRL L0E = metaCommitRL L0C`;
  `invoke_L0E_of_tcFree`: on states where every non-`self` guard meeting `W` is TC-free,
  `invoke L0E = invoke L0C`;
* `Cex.l0e_step_differs` is **not** claimed: the run classes of `L0C` and `L0E` can differ (a
  non-`self` TC guard whose budget verdict flips), so results quantifying over all runs are
  re-proved, not transported (`AccE*.lean`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412

open Quintessence.C43 hiding BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf invoke_core zsOf outsOf
  Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48

/-- Two logics agree on every field except `cost`. -/
def CostSwap (L1 L2 : Logic Formula Query) : Prop :=
  L1.eval = L2.eval ∧ L1.evalQ = L2.evalQ ∧ L1.refs = L2.refs ∧ L1.refsQ = L2.refsQ ∧
  L1.idents = L2.idents ∧ L1.identsQ = L2.identsQ ∧ L1.outSorts = L2.outSorts ∧ L1.arity = L2.arity ∧
  L1.progOK = L2.progOK ∧ L1.progOKQ = L2.progOKQ ∧ L1.cvocab = L2.cvocab ∧ L1.stateC = L2.stateC

theorem costSwap_L0E_L0C : CostSwap L0E L0C :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem costSwap_symm {L1 L2 : Logic Formula Query} (h : CostSwap L1 L2) : CostSwap L2 L1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm,
    h11.symm, h12.symm⟩

section Swap
variable {L1 L2 : Logic Formula Query}

/-- Replace `L1` by `L2`'s fields except `cost`. -/
theorem costSwap_eq (h : CostSwap L1 L2) : L1 = { L2 with cost := L1.cost } := by
  obtain ⟨e1, c1, q1, r1, rq1, i1, iq1, o1, a1, p1, pq1, cv1, st1⟩ := L1
  obtain ⟨e2, c2, q2, r2, rq2, i2, iq2, o2, a2, p2, pq2, cv2, st2⟩ := L2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rfl

theorem scope_costSwap (h : CostSwap L1 L2) : scope L1 = scope L2 := by
  funext κ; unfold scope; rw [h.2.2.1]

theorem live_costSwap (h : CostSwap L1 L2) : live L1 = live L2 := by
  rw [costSwap_eq h]; rfl

theorem applyOp_costSwap (h : CostSwap L1 L2) (p : Nat) (ws : WS Formula Query)
    (op : MetaOp Formula Query) : applyOp L1 p ws op = applyOp L2 p ws op := by
  rw [costSwap_eq h]; cases op <;> rfl

theorem applyOps_costSwap (h : CostSwap L1 L2) (p : Nat) :
    ∀ (ws : WS Formula Query) (ops : List (MetaOp Formula Query)) (i : Nat),
      applyOps L1 p ws ops i = applyOps L2 p ws ops i
  | ws, [], i => rfl
  | ws, op :: ops, i => by
    simp only [applyOps, applyOp_costSwap h]
    cases applyOp L2 p ws op with
    | none => rfl
    | some ws' => exact applyOps_costSwap h p ws' ops (i + 1)

theorem admissible_costSwap (h : CostSwap L1 L2) : admissible L1 = admissible L2 := by
  rw [costSwap_eq h]; rfl

theorem installFails_costSwap (h : CostSwap L1 L2) : installFails L1 = installFails L2 := by
  rw [costSwap_eq h]; rfl

theorem trig_costSwap (h : CostSwap L1 L2) : trig L1 = trig L2 := by
  rw [costSwap_eq h]; rfl

theorem firstFail_costSwap (h : CostSwap L1 L2) : firstFail L1 = firstFail L2 := by
  rw [costSwap_eq h]; rfl

theorem mintReqs_costSwap (h : CostSwap L1 L2) : mintReqs L1 = mintReqs L2 := by
  rw [costSwap_eq h]; rfl

theorem deltaFacts_costSwap (h : CostSwap L1 L2) : deltaFacts L1 = deltaFacts L2 := by
  rw [costSwap_eq h]; rfl

/-- **FS-6 is cost-blind.** -/
theorem metaCommit_costSwap (h : CostSwap L1 L2) : metaCommit L1 = metaCommit L2 := by
  funext σ p ops
  unfold metaCommit
  rw [applyOps_costSwap h, installFails_costSwap h]

theorem metaCommitRL_costSwap (h : CostSwap L1 L2) :
    Quintessence.C49.metaCommitRL L1 = Quintessence.C49.metaCommitRL L2 := by
  funext σ p ops M
  unfold Quintessence.C49.metaCommitRL Quintessence.C45.metaCommit5
  simp only [applyOps_costSwap h, installFails_costSwap h]

/-! ### FS-7: only step 9 reads the cost -/

section Code
variable (code : Code Formula Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf : Nat × List Val → Nat) (F : List FactL)

theorem TofL_costSwap (h : CostSwap L1 L2) : TofL L1 code p args w F = TofL L2 code p args w F := by
  unfold TofL; rw [mintReqs_costSwap h]
theorem ZofL_costSwap (h : CostSwap L1 L2) : ZofL L1 code p args w zf F = ZofL L2 code p args w zf F := by
  unfold ZofL; rw [TofL_costSwap code p args w F h]
theorem zsOfL_costSwap (h : CostSwap L1 L2) : zsOfL L1 code p args w zf F = zsOfL L2 code p args w zf F := by
  unfold zsOfL; rw [ZofL_costSwap code p args w zf F h]
theorem P1ofL_costSwap (h : CostSwap L1 L2) : P1ofL L1 code p args w zf F = P1ofL L2 code p args w zf F := by
  unfold P1ofL; rw [ZofL_costSwap code p args w zf F h]
theorem FpOfL_costSwap (h : CostSwap L1 L2) : FpOfL L1 code p args w zf F = FpOfL L2 code p args w zf F := by
  unfold FpOfL delOfL insOfL; rw [deltaFacts_costSwap h, P1ofL_costSwap code p args w zf F h]
theorem dmOfL_costSwap (h : CostSwap L1 L2) : dmOfL L1 code p args w zf F = dmOfL L2 code p args w zf F := by
  unfold dmOfL; rw [FpOfL_costSwap code p args w zf F h]
theorem dpOfL_costSwap (h : CostSwap L1 L2) : dpOfL L1 code p args w zf F = dpOfL L2 code p args w zf F := by
  unfold dpOfL; rw [FpOfL_costSwap code p args w zf F h]
theorem HOfL_costSwap (h : CostSwap L1 L2) : HOfL L1 code p o args w zf F = HOfL L2 code p o args w zf F := by
  unfold HOfL; rw [dmOfL_costSwap code p args w zf F h, dpOfL_costSwap code p args w zf F h]
theorem IOfL_costSwap (h : CostSwap L1 L2) : IOfL L1 code p args w zf F = IOfL L2 code p args w zf F := by
  unfold IOfL; rw [dpOfL_costSwap code p args w zf F h, zsOfL_costSwap code p args w zf F h]
theorem outsOfL_costSwap (h : CostSwap L1 L2) : outsOfL L1 code p args w zf F = outsOfL L2 code p args w zf F := by
  unfold outsOfL; rw [FpOfL_costSwap code p args w zf F h, P1ofL_costSwap code p args w zf F h, h.2.1]

end Code

/-- `core9` with the same inputs except `B`, `V`: the results agree unless one is `ok`/`veto`. -/
theorem core9_BV {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V B' V' : List Nat}
    {F' : List FactL} {alloc : List Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    {r : Res Formula Query} (hr : core9 wsh tb allA ff fr H I B V F' alloc Z outs = r)
    (hok : ∀ σ' Z' o', r ≠ .ok σ' Z' o') (hv : ∀ B0 V0, r ≠ .veto B0 V0) :
    core9 wsh tb allA ff fr H I B' V' F' alloc Z outs = r := by
  subst hr
  cases wsh; · rfl
  cases tb
  case true => rfl
  cases allA; · rfl
  cases ff
  case some => rfl
  cases fr; · rfl
  have e : ∀ B V : List Nat, core9 true false true none true H I B V F' alloc Z outs =
      if H ≠ [] then .sealed H else if I ≠ [] then .dead I else if B ≠ [] ∨ V ≠ [] then .veto B V
      else .ok ⟨F', alloc⟩ Z outs := fun _ _ => rfl
  rw [e] at hok hv ⊢; rw [e]
  by_cases h1 : H ≠ []
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1] at hok hv ⊢; rw [if_neg h1]
  by_cases h2 : I ≠ []
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2] at hok hv ⊢; rw [if_neg h2]
  by_cases h3 : B ≠ [] ∨ V ≠ []
  · rw [if_pos h3] at hv; exact absurd rfl (hv _ _)
  · rw [if_neg h3] at hok; exact absurd rfl (hok _ _ _)

theorem core9_BV_ok {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V B' V' : List Nat}
    {F' : List FactL} {alloc : List Nat} {Z Z1 : List (Nat × List Val × Nat)} {outs o1 : List (List (List Val))}
    {σ1 : StL} (hr : core9 wsh tb allA ff fr H I B V F' alloc Z outs = .ok σ1 Z1 o1) :
    core9 wsh tb allA ff fr H I B' V' F' alloc Z outs = .ok σ1 Z1 o1 ∨
      core9 wsh tb allA ff fr H I B' V' F' alloc Z outs = .veto B' V' := by
  cases wsh; · cases hr
  cases tb
  case true => cases hr
  cases allA; · cases hr
  cases ff
  case some => cases hr
  cases fr; · cases hr
  have e : ∀ B V : List Nat, core9 true false true none true H I B V F' alloc Z outs =
      if H ≠ [] then .sealed H else if I ≠ [] then .dead I else if B ≠ [] ∨ V ≠ [] then .veto B V
      else .ok ⟨F', alloc⟩ Z outs := fun _ _ => rfl
  rw [e] at hr; rw [e]
  by_cases h1 : H ≠ []
  · rw [if_pos h1] at hr; cases hr
  rw [if_neg h1] at hr ⊢
  by_cases h2 : I ≠ []
  · rw [if_pos h2] at hr; cases hr
  rw [if_neg h2] at hr ⊢
  by_cases h3 : B ≠ [] ∨ V ≠ []
  · rw [if_pos h3] at hr; cases hr
  rw [if_neg h3] at hr
  by_cases h4 : B' ≠ [] ∨ V' ≠ []
  · right; rw [if_pos h4]
  · left; rw [if_neg h4]; exact hr

/-- **Only step 9 depends on the cost**: if `invoke L1` returns anything other than `ok`/`veto`,
`invoke L2` returns the same. -/
theorem invoke_costSwap_kind (h : CostSwap L1 L2) {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {r : Res Formula Query}
    (hr : invoke L1 σ p o args w zf = r) (hok : ∀ σ' Z' o', r ≠ .ok σ' Z' o') (hv : ∀ B0 V0, r ≠ .veto B0 V0) :
    invoke L2 σ p o args w zf = r := by
  cases hop : findOp σ.F o with
  | none => unfold invoke at hr ⊢; rw [hop] at hr ⊢; exact hr
  | some code =>
    rw [invoke_coreL L1 code p o args w zf σ hop] at hr
    rw [invoke_coreL L2 code p o args w zf σ hop, ← firstFail_costSwap h, ← admissible_costSwap h,
      ← zsOfL_costSwap code p args w zf σ.F h, ← HOfL_costSwap code p o args w zf σ.F h,
      ← IOfL_costSwap code p args w zf σ.F h, ← FpOfL_costSwap code p args w zf σ.F h,
      ← ZofL_costSwap code p args w zf σ.F h, ← outsOfL_costSwap code p args w zf σ.F h]
    exact core9_BV hr hok hv

/-- On `ok` under `L1`, `L2` gives the same `ok` or a veto. -/
theorem invoke_costSwap_ok (h : CostSwap L1 L2) {σ σ' : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (hr : invoke L1 σ p o args w zf = .ok σ' Z outs) :
    invoke L2 σ p o args w zf = .ok σ' Z outs ∨ ∃ B V, invoke L2 σ p o args w zf = .veto B V := by
  cases hop : findOp σ.F o with
  | none => unfold invoke at hr; rw [hop] at hr; cases hr
  | some code =>
    rw [invoke_coreL L1 code p o args w zf σ hop] at hr
    rw [invoke_coreL L2 code p o args w zf σ hop, ← firstFail_costSwap h, ← admissible_costSwap h,
      ← zsOfL_costSwap code p args w zf σ.F h, ← HOfL_costSwap code p o args w zf σ.F h,
      ← IOfL_costSwap code p args w zf σ.F h, ← FpOfL_costSwap code p args w zf σ.F h,
      ← ZofL_costSwap code p args w zf σ.F h, ← outsOfL_costSwap code p args w zf σ.F h]
    rcases core9_BV_ok (B' := BOfL L2 code p o args w zf σ.F) (V' := VOfL L2 code p o args w zf σ.F) hr with e | e
    · exact Or.inl e
    · exact Or.inr ⟨_, _, e⟩

theorem invoke_inadmissible_costSwap (h : CostSwap L1 L2) {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} :
    invoke L1 σ p o args w zf = .inadmissible ↔ invoke L2 σ p o args w zf = .inadmissible :=
  ⟨fun e => invoke_costSwap_kind h e (fun _ _ _ => nofun) (fun _ _ => nofun),
   fun e => invoke_costSwap_kind (costSwap_symm h) e (fun _ _ _ => nofun) (fun _ _ => nofun)⟩

/-! ### Equality when the triggered non-`self` guards cost the same -/

theorem vetoB_costSwap (h : CostSwap L1 L2) {F F' dm dp : List FactL} {p o : Nat}
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ F → touches (scope L2 κ) (dm ++ dp) = true → g ≠ SELF →
      L1.cost κ (conS F F' dm dp) (conParams p o) = L2.cost κ (conS F F' dm dp) (conParams p o)) :
    vetoB L1 F F' dm dp p o = vetoB L2 F F' dm dp p o := by
  unfold vetoB
  rw [trig_costSwap h]
  congr 2
  apply C410.filter_congr'
  intro x hx
  obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
  unfold budgetHit
  by_cases hg : x.2.1 = SELF
  · simp [hg]
  · rw [hT _ _ _ _ hm ht hg, scope_costSwap h]

theorem vetoV_costSwap (h : CostSwap L1 L2) {F F' dm dp : List FactL} {p o : Nat}
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ F → touches (scope L2 κ) (dm ++ dp) = true → g ≠ SELF →
      L1.cost κ (conS F F' dm dp) (conParams p o) = L2.cost κ (conS F F' dm dp) (conParams p o)) :
    vetoV L1 F F' dm dp p o = vetoV L2 F F' dm dp p o := by
  unfold vetoV
  rw [trig_costSwap h]
  congr 2
  apply C410.filter_congr'
  intro x hx
  obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
  unfold violHit budgetHit
  by_cases hg : x.2.1 = SELF
  · simp [hg, h.1]
  · rw [hT _ _ _ _ hm ht hg, scope_costSwap h, h.1]

/-- **`invoke` cost congruence**: equal results when every non-`self` guard of σ whose scope meets
`code.W` costs the same under both logics. -/
theorem invoke_costSwap (h : CostSwap L1 L2) {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code)
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (∃ x ∈ scope L2 κ, x ∈ code.W) → g ≠ SELF →
      ∀ S P, L1.cost κ S P = L2.cost κ S P) :
    invoke L1 σ p o args w zf = invoke L2 σ p o args w zf := by
  rw [invoke_coreL L1 code p o args w zf σ hop, invoke_coreL L2 code p o args w zf σ hop,
    firstFail_costSwap h, admissible_costSwap h,
    zsOfL_costSwap code p args w zf σ.F h, HOfL_costSwap code p o args w zf σ.F h,
    IOfL_costSwap code p args w zf σ.F h, FpOfL_costSwap code p args w zf σ.F h,
    ZofL_costSwap code p args w zf σ.F h, outsOfL_costSwap code p args w zf σ.F h]
  have hT' : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      touches (scope L2 κ) (dmOfL L2 code p args w zf σ.F ++ dpOfL L2 code p args w zf σ.F) = true → g ≠ SELF →
      ∀ S P, L1.cost κ S P = L2.cost κ S P := by
    intro c q g κ hm ht hg
    obtain ⟨f, hf, hfs⟩ := List.any_eq_true.1 ht
    have hfW := C410.dmdp_head (fun f hf => C410.deltaFacts_head hf) (fun f hf => C410.deltaFacts_head hf) hf
    exact hT c q g κ hm ⟨f.head, by simpa using hfs, hfW⟩ hg
  have eB : BOfL L1 code p o args w zf σ.F = BOfL L2 code p o args w zf σ.F := by
    unfold BOfL
    rw [FpOfL_costSwap code p args w zf σ.F h, dmOfL_costSwap code p args w zf σ.F h,
      dpOfL_costSwap code p args w zf σ.F h]
    exact vetoB_costSwap h (fun c q g κ hm ht hg => hT' c q g κ hm ht hg _ _)
  have eV : VOfL L1 code p o args w zf σ.F = VOfL L2 code p o args w zf σ.F := by
    unfold VOfL
    rw [FpOfL_costSwap code p args w zf σ.F h, dmOfL_costSwap code p args w zf σ.F h,
      dpOfL_costSwap code p args w zf σ.F h]
    exact vetoV_costSwap h (fun c q g κ hm ht hg => hT' c q g κ hm ht hg _ _)
  rw [eB, eV]

end Swap

/-! ## At `L0E` and `L0C` -/

theorem metaCommit_L0E : metaCommit L0E = metaCommit L0C := metaCommit_costSwap costSwap_L0E_L0C

/-- **The corrected-cost machine's meta-commit is the L0C machine's** (FS-6 reads no cost). -/
theorem metaCommitRL_L0E : Quintessence.C49.metaCommitRL L0E = Quintessence.C49.metaCommitRL L0C :=
  metaCommitRL_costSwap costSwap_L0E_L0C

theorem scope_L0E : scope L0E = scope L0C := scope_costSwap costSwap_L0E_L0C
theorem live_L0E : live L0E = live L0C := live_costSwap costSwap_L0E_L0C

/-- `invoke L0E = invoke L0C` when every non-`self` guard meeting `W` is TC-free. -/
theorem invoke_L0E_of_tcFree {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code)
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (∃ x ∈ scope L0C κ, x ∈ code.W) → g ≠ SELF →
      C48.tcFree κ = true) :
    invoke L0E σ p o args w zf = invoke L0C σ p o args w zf :=
  invoke_costSwap costSwap_L0E_L0C hop (fun c q g κ hm hx hg S P =>
    L0E_cost_eq_of_tcFree (hT c q g κ hm hx hg) S P)

/-- **The FS-0 allocator class on the corrected-cost machine** (`invoke L0E`). -/
def AdmAllocE (A : Allocator) : Prop :=
  (∀ σ p ops, admissibleMR σ ops (A.mc σ p ops) = true) ∧
  ∀ σ p o args w, invoke L0E σ p o args w (A.inv σ p o args w) ≠ .inadmissible

/-- **M10-1 does not change the allocator class**: `AdmAllocE = C411.AdmAllocC`. -/
theorem admAllocE_iff (A : Allocator) : AdmAllocE A ↔ C411.AdmAllocC A := by
  unfold AdmAllocE C411.AdmAllocC
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun σ p o args w e => h2 σ p o args w ((invoke_inadmissible_costSwap costSwap_L0E_L0C).2 e)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun σ p o args w e => h2 σ p o args w ((invoke_inadmissible_costSwap costSwap_L0E_L0C).1 e)⟩

/-- Non-vacuity of the class on the corrected-cost machine. -/
theorem admAllocE_A0C : AdmAllocE C411.Alloc0C := (admAllocE_iff _).2 C411.admAllocC_A0C

end Quintessence.C412
