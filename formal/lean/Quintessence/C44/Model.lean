import Quintessence.C44.Gen
import Quintessence.C43.MetaSetext
import Quintessence.C43.Dependence

/-!
# Model-C4.4: step relation, reachability, and the re-checked core targets (F-012)

Status: **Machine-checked.** No `sorry`, no axiom beyond `propext`, `Quot.sound`,
`Classical.choice`.

**Model-C4.4** (C-4.4 §4): Model-C4.3 with the FS-6 placeholder repair
`metaCommitR` (F-011, `C43/Phase2/Repair.lean`) as **the** meta-commit semantics.

* `C44.Step σ σ′`: an admitted invocation (`invoke L0`, unchanged), or an admitted
  repaired meta-commit `metaCommitR σ p ops M = ok σ′ M` (FS-6 with placeholders
  at every Ident position, including inside MO2 codes and MO5 constraints).
* `C44.Reachable σ := C44.Steps genesis σ`.

Every Model-C4.3 commit is a Model-C4.4 commit with the same result
(`step_of_c43`, from `metaCommitR_base`), so every Model-C4.3-reachable state is
Model-C4.4-reachable (`reachable_of_c43`). Conversely every Model-C4.4 step is a
`StepG L0` step (`step_stepG`), so every invariant proved over `StepG` in
`Gen.lean` holds on Model-C4.4.

The theorems below carry the **part-B names** of C-4.4 §4.0 and are stated on
Model-C4.4's own `Reachable`/`Step`/`Steps`, with no hypothesis absent from §4.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Quintessence.C44

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## The step relation of Model-C4.4 -/

/-- **Model-C4.4 step** (FS-2.8): one admitted commit, by any principal, with an
admissible allocator choice. Meta-commits are FS-6 **as repaired** (`metaCommitR`). -/
inductive Step : St → St → Prop where
  | inv {σ σ'} (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
      (h : invoke L0 σ p o args w zf = .ok σ' Z outs) : Step σ σ'
  | mc {σ σ'} (p : Nat) (ops : List MetaOpR) (M : List Nat)
      (h : metaCommitR σ p ops M = .ok σ' M) : Step σ σ'

inductive Steps : St → St → Prop where
  | refl (σ) : Steps σ σ
  | tail {σ σ' σ''} : Steps σ σ' → Step σ' σ'' → Steps σ σ''

/-- **Model-C4.4 reachability** (FS-8 "reachable"). -/
def Reachable (σ : St) : Prop := Steps genesis σ

theorem Steps.trans {a b c : St} (h1 : Steps a b) (h2 : Steps b c) : Steps a c := by
  induction h2 with
  | refl => exact h1
  | tail _ s ih => exact .tail ih s

theorem Steps.single {a b : St} (h : Step a b) : Steps a b := .tail (.refl _) h

theorem Steps.head {a b c : St} (h1 : Step a b) (h2 : Steps b c) : Steps a c :=
  Steps.trans (.single h1) h2

theorem Reachable.step {σ σ' : St} (h : Reachable σ) (s : Step σ σ') : Reachable σ' := Steps.tail h s

theorem reachable_steps {σ σ' : St} (h : Reachable σ) (s : Steps σ σ') : Reachable σ' := Steps.trans h s

theorem reachable_genesis : Reachable genesis := Steps.refl _

/-- C-0-ALLOC for Model-C4.4. -/
theorem step_iff {σ σ' : St} :
    Step σ σ' ↔ (∃ p o args w zf Z outs, invoke L0 σ p o args w zf = .ok σ' Z outs) ∨
      (∃ p ops M, metaCommitR σ p ops M = .ok σ' M) := by
  constructor
  · rintro (⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩)
    · exact Or.inl ⟨p, o, args, w, zf, Z, outs, h⟩
    · exact Or.inr ⟨p, ops, M, h⟩
  · rintro (⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩)
    · exact .inv p o args w zf Z outs h
    · exact .mc p ops M h

/-- Every Model-C4.4 step is a resolved step. -/
theorem step_stepG {σ σ' : St} (h : Step σ σ') : StepG L0 σ σ' := by
  cases h with
  | inv p o args w zf Z outs h => exact .inv p o args w zf Z outs h
  | mc p ops M h =>
    obtain ⟨ops', _, h1, _⟩ := metaCommitR_ok h
    exact .mc p ops' M h1

theorem steps_stepsG {σ σ' : St} (h : Steps σ σ') : StepsG L0 σ σ' := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (step_stepG s)

theorem reach_reachG {σ : St} (h : Reachable σ) : ReachG L0 σ := steps_stepsG h

theorem step_stepX {σ σ' : St} (h : Step σ σ') : StepX σ σ' := by
  cases h with
  | inv p o args w zf Z outs h => exact Or.inl ⟨p, o, args, w, zf, Z, outs, h⟩
  | mc p ops M h =>
    obtain ⟨ops', _, h1, _⟩ := metaCommitR_ok h
    exact Or.inr ⟨p, ops', M, h1⟩

/-- Every Model-C4.3 commit is a Model-C4.4 commit with the same result. -/
theorem step_of_c43 {σ σ' : St} (h : C43.Step L0 σ σ') : Step σ σ' := by
  cases h with
  | inv p o args w zf Z outs h => exact .inv p o args w zf Z outs h
  | mc p ops M h => exact .mc p (ops.map .base) M (by rw [metaCommitR_base]; exact h)

theorem steps_of_c43 {σ σ' : St} (h : C43.Steps L0 σ σ') : Steps σ σ' := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (step_of_c43 s)

/-- Every Model-C4.3-reachable state is Model-C4.4-reachable. -/
theorem reachable_of_c43 {σ : St} (h : C43.Reachable L0 σ) : Reachable σ := steps_of_c43 h

/-- The FS-8 invariant bundle `Good` holds in every Model-C4.4-reachable state. -/
theorem good_of_reach {σ : St} (h : Reachable σ) : Good L0 σ.F σ.alloc := goodG_reachable (reach_reachG h)

theorem step_good {σ σ' : St} (h : Step σ σ') (hG : Good L0 σ.F σ.alloc) :
    Good L0 σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L0 σ.F σ'.F σ.alloc :=
  stepG_good (step_stepG h) hG

/-! ## MC-T1 (B-T1a, B-T1b) -/

/-- **MC-T1(a) (`inv_meta`) on Model-C4.4.** -/
theorem inv_meta :
    (∀ σ : St, Reachable σ →
      (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
      (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
      (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L0 code, isMetaHead x = false) ∧
      (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false)) ∧
    (∀ (σ σ' : St) (p : Nat) (ops : List MetaOpR) (M M' : List Nat),
      metaCommitR σ p ops M = .ok σ' M' → ∀ f : FactL, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F)) ∧
    (∀ (σ σ' : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))),
      invoke L0 σ p o args w zf = .ok σ' Z outs → ∀ g : FactL, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F)) :=
  ⟨fun _ h => MetaInv_reachableG (reach_reachG h),
   fun _ _ _ _ _ _ h f hf => by obtain ⟨_, _, h, _⟩ := metaCommitR_ok h; exact meta_user h f hf,
   fun _ _ _ _ _ _ _ _ _ h g hg => invoke_nonuser h hg⟩

/-- **Inv-TYPE** (`Typed`) on Model-C4.4. -/
theorem inv_type {σ : St} (h : Reachable σ) : Typed σ.F := typed_reachableG L0_qsound (reach_reachG h)

/-- **Inv-UNIQ (MC-T2).** -/
theorem inv_uniq {σ : St} (h : Reachable σ) : Uniq σ.F := (good_of_reach h).uniq

/-- **MC-T1(b) (`inv_type'`) on Model-C4.4.** -/
theorem inv_type' {σ : St} (h : Reachable σ) :
    ∀ hd vs, Fact.user hd vs ∈ σ.F → ∃ q m s, relOf σ.F hd = some (q, m, s) ∧ sortsMatch s vs = true := by
  intro hd vs hm
  obtain ⟨q, m, s, hr, hs⟩ := inv_type h hd vs hm
  exact ⟨q, m, s, (relOf_iff (inv_uniq h)).2 hr, hs⟩

/-- C-2.2-TYPE / MC-T1(b) in the `typedFact` form. -/
theorem inv_typedFact {σ : St} (h : Reachable σ) : ∀ f ∈ σ.F, typedFact σ.F f = true := by
  intro f hf
  cases f with
  | user hd vs => obtain ⟨q, m, s, h1, h2⟩ := inv_type' h hd vs hf; exact typedFact_iff.2 ⟨q, m, s, h1, h2⟩
  | _ => rfl

/-! ## MC-T2 (B-T2-id, -ent, -uniq, -fresh, -noaba, -nores) -/

/-- **Inv-ID (MC-T2).** -/
theorem inv_id {σ : St} (h : Reachable σ) : ∀ i ∈ live L0 σ.F, i ∈ σ.alloc := (good_of_reach h).liveA

/-- **Inv-ENT (MC-T2), state form.** -/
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

/-- **Inv-FRESH (MC-T2), repaired meta-commits, every state** (no reachability
hypothesis). The invocation half is C43's `inv_fresh_invoke` (unchanged). -/
theorem inv_fresh_meta {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M') :
    ∀ z ∈ M', z ∉ live L0 σ.F ∧ z ∉ σ.alloc := by
  obtain ⟨_, _, _, rfl, hadm⟩ := metaCommitR_ok h
  intro z hz
  have := ((admissibleMR_iff.1 hadm).1.2) z hz
  exact ⟨this.2.1, this.1⟩

/-- **Inv-NOABA (MC-T2)**: `Alloc` grows along every Model-C4.4 run. -/
theorem never_reminted {σ σ' : St} (hr : Reachable σ) (h : Steps σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  never_remintedG (reach_reachG hr) (steps_stepsG h)

/-- **Inv-NOABA (MC-T2)**, repaired meta-commits: the minted list is duplicate
free, outside the pre-state's `Alloc`, and in the post-state's. -/
theorem minted_once_meta {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M') :
    M'.Nodup ∧ ∀ z ∈ M', z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  obtain ⟨ops', hres, hmc, rfl, hadm⟩ := metaCommitR_ok h
  obtain ⟨ws, hws, rfl, hM, _, _⟩ := metaCommit_ok hmc
  have hA := admissibleMR_iff.1 hadm
  refine ⟨hA.1.1, fun z hz => ⟨(hA.1.2 z hz).1, ?_⟩⟩
  rw [applyOps_alloc hws]
  first | exact List.mem_append_right _ hz | (rw [← hM]; exact List.mem_append_right _ hz)

/-- **Inv-NORES (MC-T2).** -/
theorem no_resurrection {σ σ' : St} (hr : Reachable σ) (h : Steps σ σ') {i : Nat} (ha : i ∈ σ.alloc)
    (hg : i ∉ genesisIds) (hl : i ∉ live L0 σ.F) : i ∉ live L0 σ'.F :=
  no_resurrectionG (reach_reachG hr) (steps_stepsG h) ha hg hl

/-! ## MC-T2b(b′, c) for repaired meta-commits (B-T2b-bm, B-T2b-c) -/

/-- **MC-T2b(b′), repaired meta-commits (`meta_setextR`)**, every pair of states. -/
theorem meta_setextR {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    MResEquiv (metaCommitR σ1 p ops M) (metaCommitR σ2 p ops M) := by
  unfold metaCommitR admissibleMR
  rw [admissible_seteq (σ1 := σ1) (σ2 := σ2) hF hA (litsR ops) (zs1 := M) (zs2 := M) (List.Perm.refl _)]
  split
  · trivial
  split
  · rfl
  · exact metaCommit_setext hF hA p _

/-- **MC-T2b(c), invocations**, on Model-C4.4. -/
theorem same_state_same_result {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : Reachable σ1) (_h2 : Reachable σ2) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv (invoke L0 σ1 p o args w zf) (invoke L0 σ2 p o args w zf) :=
  invoke_setext hF hA p o args w zf

/-- **MC-T2b(c), repaired meta-commits**, on Model-C4.4. -/
theorem same_state_same_result_meta {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : Reachable σ1) (_h2 : Reachable σ2) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    MResEquiv (metaCommitR σ1 p ops M) (metaCommitR σ2 p ops M) :=
  meta_setextR hF hA p ops M

/-! ## MC-T3 (B-T3-seal, B-T3-frz, B-T3-perm) -/

/-- **Inv-SEAL (MC-T3)** on Model-C4.4 (every step, any state). -/
theorem inv_seal {σ σ' : St} (hs : Step σ σ') {f : FactL} (hu : f.isUser = true)
    (hc : ¬ (f ∈ σ'.F ↔ f ∈ σ.F)) :
    ∃ p o args w zf Z outs, invoke L0 σ p o args w zf = .ok σ' Z outs ∧ Fact.seal f.head o ∈ σ.F :=
  inv_sealG (step_stepG hs) hu hc

/-- **Inv-FROZEN (MC-T3)** on Model-C4.4. -/
theorem inv_frozen {σ σ' : St} (hr : Reachable σ) (hs : Step σ σ') {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q code, h ∈ scope L0 code →
      (Fact.guard c q SELF code ∈ σ'.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
    (∀ g a b H k b0 b1 rev, h ∈ H →
      Fact.grant g a b H k b0 b1 rev ∈ σ'.F → Fact.grant g a b H k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F → g ≠ SELF →
      ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σ.F ∧ ∀ x ∈ scope L0 code, x ∈ H) :=
  inv_frozenG (reach_reachG hr) (step_stepG hs) hrel

/-- **MC-T3 corollary (R2-T1 blocked)** on Model-C4.4. -/
theorem frozen_writer_set_fixed {σ σ1 σ2 : St} (hr : Reachable σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : Steps σ σ1) (h2 : Step σ1 σ2) {f : FactL} (hu : f.isUser = true)
    (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke L0 σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal h o ∈ σ.F :=
  frozen_writer_set_fixedG (reach_reachG hr) hrel (steps_stepsG h1) (step_stepG h2) hu hh hc

/-- Along a Model-C4.4 run from a reachable state, a frozen head keeps its writer
set, own guards, and grants. -/
theorem frozen_steps {σ σ1 : St} (hr : Reachable σ) {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ.F) (h1 : Steps σ σ1) :
    Fact.rel h a .frozen s ∈ σ1.F ∧ (∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F) :=
  let ⟨_, h2, h3, _⟩ := frozen_stepsG (reach_reachG hr) hrel (steps_stepsG h1)
  ⟨h2, h3⟩

/-- **FS-3 permanence (`OP`)**, every step. -/
theorem perm_op {σ σ' : St} (hs : Step σ σ') : ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F :=
  perm_opG (step_stepG hs)

/-- **FS-3 permanence (irrevocable `GRANT`)**, every step. -/
theorem perm_grant_irrev {σ σ' : St} (hs : Step σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F :=
  perm_grant_irrevG (step_stepG hs)

theorem steps_perm_op {σ σ' : St} (hs : Steps σ σ') : ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F :=
  steps_perm_opG (steps_stepsG hs)

theorem steps_perm_grant_irrev {σ σ' : St} (hs : Steps σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F :=
  steps_perm_grant_irrevG (steps_stepsG hs)

/-- `REL` facts are never deleted (Model-C4.4 step). -/
theorem step_rel_mono {σ σ' : St} (hs : Step σ σ') :
    ∀ r q m s, Fact.rel r q m s ∈ σ.F → Fact.rel r q m s ∈ σ'.F :=
  stepX_rel_mono (step_stepX hs)

/-! ## MC-T5(b), MC-T21(c) (B-T5b, B-T21c) -/

/-- **Inv-STATE (MC-T5(b))** on Model-C4.4. -/
theorem inv_state {σ : St} (hr : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      eval κ (idS σ.F) (metaParams q) = true :=
  inv_stateG (reach_reachG hr)

/-- **MC-T21(c)** on Model-C4.4. -/
theorem inv_state_holds {σ : St} (hr : Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0.stateC κ = true) :
    L0.eval κ (idS σ.F) (metaParams q) = true :=
  inv_state_holdsG (reach_reachG hr) hm hst

/-! ## MC-T7, MC-T9′ (B-T7, B-T9a–c): via `metaCommitR_base` -/

/-- **MC-T7 (sovereignty), every state**, for the repaired meta-commit. -/
theorem sovereignty (σ : St) {g : Nat} {e : GrantP}
    (hg : grantOf σ.F g = some e) (hrev : e.rev = true) :
    ∃ σ', metaCommitR σ e.a [.base (.revoke (.lit g))] [] = .ok σ' [] ∧
      (∀ c q κ, Fact.guard c q g κ ∉ σ'.F) ∧
      (∀ a' b' H' k' b0' b1' rev', Fact.grant g a' b' H' k' b0' b1' rev' ∉ σ'.F) ∧
      (∀ f ∈ σ.F, f ∉ σ'.F → (∃ a' b' H' k' b0' b1' rev', f = .grant g a' b' H' k' b0' b1' rev') ∨
        ∃ c q κ, f = .guard c q g κ) ∧
      (∀ f ∈ σ'.F, f ∈ σ.F) ∧
      σ'.alloc = σ.alloc := by
  have := C43.sovereignty L0 σ hg hrev
  rwa [← metaCommitR_base] at this

/-- **MC-T9′(a)** for the repaired meta-commit, every state. -/
theorem removal_admitted (σ : St) {c q g : Nat} {κ : Formula}
    (hf : guardOf σ.F c = some (q, g, κ))
    (hok : g ≠ SELF ∨ ∀ x ∈ scope L0 κ, hasMode σ.F x .frozen = false) :
    metaCommitR σ q [.base (.removeGuard (.lit c))] [] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] := by
  have := C43.removal_admitted L0 σ hf hok
  rwa [← metaCommitR_base] at this

/-- **MC-T9′(b)** for the repaired meta-commit, every state. -/
theorem removal_by_grantor (σ : St) {c q g p : Nat} {κ : Formula}
    (hf : guardOf σ.F c = some (q, g, κ)) (hg : g ≠ SELF) {e : GrantP} (he : grantOf σ.F g = some e)
    (hrev : e.rev = true) {x : Nat} (hx : x ∈ scope L0 κ) (hxH : x ∈ e.H) (hown : owns σ.F p x = true) :
    metaCommitR σ p [.base (.removeGuard (.lit c))] [] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] := by
  have := C43.removal_by_grantor L0 σ hf hg he hrev hx hxH hown
  rwa [← metaCommitR_base] at this

/-- **MC-T9′(c) (`no_store_wide_brick`)**: every state has a Model-C4.4 step that
changes it. -/
theorem no_store_wide_brick (σ : St) : ∃ σ', Step σ σ' ∧ σ' ≠ σ := by
  obtain ⟨σ', h1, h2⟩ := C43.no_store_wide_brick L0 σ
  exact ⟨σ', step_of_c43 h1, h2⟩

/-! ## MC-T8′(a, b, f, g) (B-T8a, B-T8b, B-T8f, B-T8g-i, B-T8g-ii) -/

/-- **Inv-CONSENT (MC-T8′(a))** on Model-C4.4. -/
theorem inv_consent {σ : St} (h : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      (g = SELF ∧ ∀ x ∈ scope L0 κ, owns σ.F q x = true) ∨
      (g ≠ SELF ∧ ∃ e : GrantP, grantOf σ.F g = some e ∧ e.b = q ∧ ∀ x ∈ scope L0 κ, x ∈ e.H) :=
  inv_consentG (reach_reachG h)

/-- MC-T7, no orphaned veto, on Model-C4.4. -/
theorem no_orphaned_veto {σ : St} (h : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → g ≠ SELF → (grantOf σ.F g).isSome :=
  no_orphaned_vetoG (reach_reachG h)

/-- **MC-T8′(b)** for the core running L₀, on Model-C4.4. -/
theorem foreign_verdict_dependence_L0 {σ : St} (hr : Reachable σ) {c q g : Nat}
    {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF) {e : GrantP}
    (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    L0.eval κ S P = L0.eval κ S' P ∧ L0.cost κ S P = L0.cost κ S' P :=
  foreign_verdict_dependenceG L0_local (reach_reachG hr) hm hg hgr P hag

/-- **MC-T8′(f) (frozen non-interference)** on Model-C4.4. -/
theorem frozen_noninterference {σr σ : St} (hr : Reachable σr)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σr.F) (hs : Steps σr σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → h ∈ scope L0 κ →
      (g = SELF ∧ Fact.guard c q g κ ∈ σr.F) ∨
      (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σr.F ∧ h ∈ H) :=
  frozen_noninterferenceG (reach_reachG hr) hrel (steps_stepsG hs)

/-- **Inv-GPG (MC-T8′(g)(i))** on Model-C4.4. -/
theorem inv_gpg {σ : St} (h : Reachable σ) :
    ∀ c q g κ c' q' κ', Fact.guard c q g κ ∈ σ.F → Fact.guard c' q' g κ' ∈ σ.F → g ≠ SELF →
      c = c' ∧ q = q' ∧ κ = κ' :=
  (good_of_reach h).gpg

/-- **MC-T8′(g)(ii) exposure bound, admitted invocations**, on Model-C4.4. -/
theorem exposure_bound {σ σ' : St} (hr : Reachable σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0 σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L0.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) :=
  exposure_boundG (reach_reachG hr) h pK VK

/-! ## MC-T25 (B-T25) -/

/-- MC-T25(b) on a Model-C4.4-reachable state. -/
theorem atom_illsorted_false_reachable {σ : St} (hr : Reachable σ) {D : List Val}
    {N : Nat} {P : Params} {r : Ref} {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)}
    {q : Nat} {m : Mode} {ss : List Srt} (hrel : relOf σ.F r.head = some (q, m, ss))
    (hbad : sortsMatch ss (ts.map (evalT P env)) = false) :
    evalD D N (stS σ.F) P (.rel r ts) env ρ = false := by
  apply atom_illsorted_false (ss := ss) _ hbad
  intro t ht
  have ht' : Fact.user r.head t ∈ σ.F := mem_rows.1 ht
  obtain ⟨q', m', s', hr', hs'⟩ := inv_type' hr _ _ ht'
  rw [hrel] at hr'; cases hr'; exact hs'

end Quintessence.C44
