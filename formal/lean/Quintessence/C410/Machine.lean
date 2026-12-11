import Quintessence.C410.Congr
import Quintessence.C44.Model

/-!
# C-4.10 transfer, part 2: the corrected machine under Model-C4.4's names (F-023)

Status: **Machine-checked.**

The C44 accommodation proofs (`kinv`, `func_inv`, `tinv`, `ginv`, `trinv`, `a*_core`, …) are
written against Model-C4.4's `Step`/`Steps`/`Reachable` and a handful of lemmas about them
(`inv_uniq`, `inv_type'`, `frozen_steps`, `frozen_noninterference`, `steps_perm_op`, …). This
file states **the same lemmas, with the same names and the same statements (`scope L0`,
`live L0`), for the corrected machine** `StepL L0C` (F-022's `StepC`), all derived from C44's
logic-generic `…G` invariants. The ports in `C410/KMap.lean`, `C410/TB.lean`, `C410/GR.lean`,
`C410/TR.lean` are then the C44 proofs re-run in a namespace where these names resolve here.

`metaCommitR` here is the corrected machine's meta-commit `metaCommitRL L0C`; `AdmC` is FS-2.8's
"admitted with some choice" over `invoke L0C` and `metaCommitRL L0C`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C410

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL stepL_stepG stepsL_stepsG
  reachL_reachG L0C_qsound runScriptL instantiateL A4L A3L A2RL A5RL AccRL AccRC)
open Quintessence.C44 (StepG StepsG ReachG goodG_reachable typed_reachableG frozen_stepsG inv_frozenG
  frozen_noninterferenceG steps_perm_opG perm_opG inv_consentG never_remintedG steps_perm_grant_irrevG
  perm_grant_irrevG inv_sealG)

/-! ## Shape lemmas for `live`, `scope` -/

theorem live_shape {L1 L2 : Logic Formula Query} (h : SameShape L1 L2) : live L1 = live L2 := by
  obtain ⟨e1, c1, q1, r1, rq1, i1, iq1, o1, a1, p1, pq1, cv1, st1⟩ := L1
  obtain ⟨e2, c2, q2, r2, rq2, i2, iq2, o2, a2, p2, pq2, cv2, st2⟩ := L2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

theorem live_L0C : live L0C = live L0 := live_shape sameShape_L0C

/-! ## The machine -/

/-- The corrected machine's meta-commit (FS-6 over `L0C`, resolved placeholders, `install`
over operation indices). -/
abbrev metaCommitR : St → Nat → List MetaOpR → List Nat → MRes Formula Query := metaCommitRL L0C
abbrev Step : St → St → Prop := StepL L0C
abbrev Steps : St → St → Prop := StepsL L0C
abbrev Reachable : St → Prop := ReachableL L0C

theorem metaCommitR_ok {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M') :
    ∃ ops', resolveR ops M = .ok ops' ∧ metaCommit L0C σ p ops' = .ok σ' M' ∧ M' = M ∧
      admissibleMR σ ops M = true := by
  unfold metaCommitR metaCommitRL at h
  split at h
  · cases h
  rename_i hadm
  split at h
  · cases h
  rename_i ops' hres
  have hadm' : admissibleMR σ ops M = true := by simpa using hadm
  rw [Quintessence.C45.metaCommit5_eq] at h
  have h' := Quintessence.C45.liftIdx_ok.1 h
  refine ⟨ops', hres, h', ?_, hadm'⟩
  obtain ⟨ws, _, _, hM, _, _⟩ := metaCommit_ok_shape h'
  rw [hM]; exact resolveGoR_mints ops [] 0 M ops' hres (admissibleMR_iff.1 hadm').2

/-- An admitted corrected-machine step is a `StepG L0C` step. -/
theorem step_stepG {σ σ' : St} (h : Step σ σ') : StepG L0C σ σ' := stepL_stepG h
theorem steps_stepsG {σ σ' : St} (h : Steps σ σ') : StepsG L0C σ σ' := stepsL_stepsG h
theorem reach_reachG {σ : St} (h : Reachable σ) : ReachG L0C σ := reachL_reachG h

theorem Steps.trans {a b c : St} (h1 : Steps a b) (h2 : Steps b c) : Steps a c := by
  induction h2 with
  | refl => exact h1
  | tail _ s ih => exact .tail ih s

theorem Steps.single {a b : St} (h : Step a b) : Steps a b := .tail (.refl _) h
theorem Reachable.step {σ σ' : St} (h : Reachable σ) (s : Step σ σ') : Reachable σ' := StepsL.tail h s
theorem reachable_steps {σ σ' : St} (h : Reachable σ) (s : Steps σ σ') : Reachable σ' := Steps.trans h s
theorem reachable_genesis : Reachable genesis := StepsL.refl _

theorem good_of_reach {σ : St} (h : Reachable σ) : Good L0C σ.F σ.alloc := goodG_reachable (reach_reachG h)

theorem inv_type {σ : St} (h : Reachable σ) : Typed σ.F := typed_reachableG L0C_qsound (reach_reachG h)
theorem inv_uniq {σ : St} (h : Reachable σ) : Uniq σ.F := (good_of_reach h).uniq

theorem inv_type' {σ : St} (h : Reachable σ) :
    ∀ hd vs, Fact.user hd vs ∈ σ.F → ∃ q m s, relOf σ.F hd = some (q, m, s) ∧ sortsMatch s vs = true := by
  intro hd vs hm
  obtain ⟨q, m, s, hr, hs⟩ := inv_type h hd vs hm
  exact ⟨q, m, s, (relOf_iff (inv_uniq h)).2 hr, hs⟩

theorem inv_typedFact {σ : St} (h : Reachable σ) : ∀ f ∈ σ.F, typedFact σ.F f = true := by
  intro f hf
  cases f with
  | user hd vs => obtain ⟨q, m, s, h1, h2⟩ := inv_type' h hd vs hf; exact typedFact_iff.2 ⟨q, m, s, h1, h2⟩
  | _ => rfl

theorem inv_id {σ : St} (h : Reachable σ) : ∀ i ∈ live L0 σ.F, i ∈ σ.alloc := by
  rw [← live_L0C]; exact (good_of_reach h).liveA

theorem inv_ent {σ : St} (h : Reachable σ) :
    ∀ f ∈ σ.F, f.isUser = true → ∀ v ∈ f.vals,
      (∃ q m s, Fact.rel v q m s ∈ σ.F) ∨ (v ∉ genesisIds ∧ ∀ f' ∈ σ.F, f'.subj ≠ some v) :=
  (good_of_reach h).ent

theorem defined_of_present {σ : St} (h : Reachable σ) :
    (∀ r p m s, Fact.rel r p m s ∈ σ.F → relOf σ.F r = some (p, m, s)) ∧
    (∀ o p c, Fact.op o p c ∈ σ.F → opOf σ.F o = some (p, c)) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ.F → guardOf σ.F c = some (q, g, κ)) ∧
    (∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ.F →
      grantOf σ.F g = some ⟨a, b, H, k, b0, b1, rev⟩) := by
  have hU := inv_uniq h
  exact ⟨fun _ _ _ _ hm => (relOf_iff hU).2 hm, fun _ _ _ hm => (opOf_iff hU).2 hm,
    fun _ _ _ _ hm => (guardOf_iff hU).2 hm, fun _ _ _ _ _ _ _ _ hm => (grantOf_iff hU).2 hm⟩

theorem never_reminted {σ σ' : St} (hr : Reachable σ) (h : Steps σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  never_remintedG (reach_reachG hr) (steps_stepsG h)

theorem inv_seal {σ σ' : St} (hs : Step σ σ') {f : FactL} (hu : f.isUser = true)
    (hc : ¬ (f ∈ σ'.F ↔ f ∈ σ.F)) :
    ∃ p o args w zf Z outs, invoke L0C σ p o args w zf = .ok σ' Z outs ∧ Fact.seal f.head o ∈ σ.F :=
  inv_sealG (step_stepG hs) hu hc

theorem inv_frozen {σ σ' : St} (hr : Reachable σ) (hs : Step σ σ') {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q code, h ∈ scope L0 code →
      (Fact.guard c q SELF code ∈ σ'.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
    (∀ g a b H k b0 b1 rev, h ∈ H →
      Fact.grant g a b H k b0 b1 rev ∈ σ'.F → Fact.grant g a b H k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F → g ≠ SELF →
      ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σ.F ∧ ∀ x ∈ scope L0 code, x ∈ H) := by
  have := inv_frozenG (reach_reachG hr) (step_stepG hs) hrel
  rw [scope_L0C] at this
  exact this

theorem frozen_steps {σ σ1 : St} (hr : Reachable σ) {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ.F) (h1 : Steps σ σ1) :
    Fact.rel h a .frozen s ∈ σ1.F ∧ (∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F) :=
  let ⟨_, h2, h3, _⟩ := frozen_stepsG (reach_reachG hr) hrel (steps_stepsG h1)
  ⟨h2, h3⟩

theorem frozen_noninterference {σr σ : St} (hr : Reachable σr)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σr.F) (hs : Steps σr σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → h ∈ scope L0 κ →
      (g = SELF ∧ Fact.guard c q g κ ∈ σr.F) ∨
      (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σr.F ∧ h ∈ H) := by
  have := frozen_noninterferenceG (reach_reachG hr) hrel (steps_stepsG hs)
  rw [scope_L0C] at this
  exact this

theorem perm_op {σ σ' : St} (hs : Step σ σ') : ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F :=
  perm_opG (step_stepG hs)

theorem steps_perm_op {σ σ' : St} (hs : Steps σ σ') : ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F :=
  steps_perm_opG (steps_stepsG hs)

theorem steps_perm_grant_irrev {σ σ' : St} (hs : Steps σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F :=
  steps_perm_grant_irrevG (steps_stepsG hs)

theorem inv_consent {σ : St} (h : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      (g = SELF ∧ ∀ x ∈ scope L0 κ, owns σ.F q x = true) ∨
      (g ≠ SELF ∧ ∃ e : GrantP, grantOf σ.F g = some e ∧ e.b = q ∧ ∀ x ∈ scope L0 κ, x ∈ e.H) := by
  have := inv_consentG (reach_reachG h)
  rw [scope_L0C] at this
  exact this

/-! ## Admitted commits with some choice, over the corrected machine -/

/-- FS-2.8 "admitted with some admissible choice", on the corrected machine. -/
def AdmC (σ : St) : Commit → St → Outs → Prop
  | .inv p o args w, σ', outs => ∃ zf Z, invoke L0C σ p o args w zf = .ok σ' Z outs
  | .mc p ops, σ', outs => (∃ M, metaCommitR σ p ops M = .ok σ' M) ∧ outs = []

theorem admC_of_runC {A : Allocator} {σ σ' : St} {κ : Commit} {outs : Outs}
    (h : runCL L0C (metaCommitRL L0C) A σ κ = some (σ', outs)) : AdmC σ κ σ' outs := by
  cases κ with
  | inv p o args w =>
    simp only [runCL] at h
    split at h
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, Z, hI⟩
    · cases h
  | mc p ops =>
    simp only [runCL] at h
    split at h
    · rename_i σ1 M1 hM
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, _, hM', _⟩ := metaCommitR_ok hM
      subst hM'
      exact ⟨⟨_, hM⟩, rfl⟩
    · cases h

theorem step_of_admC {σ σ' : St} {κ : Commit} {outs : Outs} (h : AdmC σ κ σ' outs) : Step σ σ' := by
  cases κ with
  | inv p o args w => obtain ⟨zf, Z, h⟩ := h; exact .inv p o args w zf Z outs h
  | mc p ops => obtain ⟨⟨M, h⟩, _⟩ := h; exact .mc p ops M h

theorem steps_of_kreach {A : Allocator} {τ : Mode} {p : Nat} {VK : List Nat} {σ₀ σ : St}
    (h : KReachRL L0C (metaCommitRL L0C) A τ p VK σ₀ σ) : Steps σ₀ σ := by
  induction h with
  | refl => exact .refl _
  | step _ _ hr ih => exact .tail ih (step_of_admC (admC_of_runC hr))

/-- Meta-commits leave user facts unchanged (corrected machine). -/
theorem meta_rows {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M) (m : Nat) (t : List Val) :
    Fact.user m t ∈ σ'.F ↔ Fact.user m t ∈ σ.F := by
  obtain ⟨ops', _, h1, _⟩ := metaCommitR_ok h
  exact meta_user h1 _ rfl

/-- An admitted invocation is well shaped for the code it found (any logic). -/
theorem wellShaped_of_okG {L : Logic Formula Query} {σ σ' : St} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs}
    {code : Code Formula Query} (hop : findOp σ.F o = some code) (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    wellShaped code args w = true := by
  obtain ⟨code', _, _, hI⟩ := invoke_ok h
  have := hI.hop
  have e : code = code' := by rw [hop] at this; exact Option.some.inj this
  subst e
  exact hI.hshape

/-- The convenient form of `invoke_congr` for a code whose `opOK` holds. -/
theorem invoke_congr_ok {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (hok : opOK (.installOp 0 code) = true)
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (∃ x ∈ scope L0 κ, x ∈ code.W) → AgreeF0 κ) :
    invoke L0C σ p o args w zf = invoke L0 σ p o args w zf :=
  have h := opAgree_of_opOK _ hok
  invoke_congr hop h.1 h.2 hT

/-! ## Meta-commits of a template's batch, and A4 -/

/-- A batch whose every installed guard agrees has the same result under `L0C` and `L0`. -/
theorem metaCommit_congr_ops {σ : St} {p : Nat} {ops : List (MetaOp Formula Query)}
    (hA : ∀ op ∈ ops, OpAgree op) : metaCommit L0C σ p ops = metaCommit L0 σ p ops := by
  apply metaCommit_congr
  intro ws hws e he
  rw [Quintessence.C45.applyOps_newGuards hws] at he
  simp only [List.nil_append, List.mem_flatMap] at he
  obtain ⟨op, hop, he⟩ := he
  cases op with
  | installGuard c φ g =>
    simp only [Quintessence.C45.opGuards, List.mem_singleton] at he
    subst he
    exact hA _ hop _ _
  | _ => simp [Quintessence.C45.opGuards] at he

theorem metaCommitRL_congr {σ : St} {p : Nat} {ops : List MetaOpR} {M : List Nat}
    {ops' : List (MetaOp Formula Query)} (hres : resolveR ops M = .ok ops') (hA : ∀ op ∈ ops', OpAgree op) :
    metaCommitRL L0C σ p ops M = metaCommitRL L0 σ p ops M := by
  unfold metaCommitRL
  rw [hres]
  simp only [Quintessence.C45.metaCommit5_eq, metaCommit_congr_ops hA]

/-- A one-commit meta-commit script runs identically under `L0C` and `L0`. -/
theorem runScriptL_mc1 {A : Allocator} {slots : List (Nat × Nat × Nat)} {σ : St} {θ : Theta} {c : SCommit}
    {p : Nat} {ops : List MetaOpR} (hok : slotsOK slots θ c.idents = true)
    (hren : SCommit.ren (instS slots θ) c = .mc p ops)
    (h : metaCommitRL L0C σ p ops (A.mc σ p ops) = metaCommitRL L0 σ p ops (A.mc σ p ops)) :
    runScriptL L0C (metaCommitRL L0C) A slots σ θ [c] = runScriptL L0 (metaCommitRL L0) A slots σ θ [c] := by
  simp only [runScriptL, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hren, h]

/-- **A4 transfers** when every renamed observer query agrees (`TmplTCAgree`'s second part). -/
theorem a4L_of_a4 {S : P2.Spec} {K : Tmpl S} {θ : Theta} {reach : St → Prop}
    (hQ : ∀ q, AgreeQ (Query.ren (K.inst θ) (K.Q q))) (h : A4 K θ reach) :
    Quintessence.C49.A4L K L0C θ reach := by
  intro σ hs q arg hsort hids
  rw [show L0C.evalQ (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ q arg)) =
    L0.evalQ (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ q arg)) from hQ q _ _]
  exact h σ hs q arg hsort hids

end Quintessence.C410
