import Quintessence.C412.Gen
import Quintessence.C410.Core

/-!
# C-4.12, §4.3 item 26 (part 1): MC-T1(a), MC-T3 and MC-T9′(c) **for every logic `L`**

Status: **Machine-checked.**

Every statement here is about F-022's parameterised machine `C49.StepL L` / `StepsL L` /
`ReachableL L` (`invoke L`, `metaCommitRL L`) for an **arbitrary** logic `L` (machine rule (b)),
so it covers the L0C machine (`L = C48.L0C`, `C410.Step`), the L0 machine (`L = L0`,
`C49.stepL_L0_iff`) and the corrected-cost logic `C412.L0E` alike. The proofs go through C44's
logic-generic `…G` invariants (`C49.stepL_stepG`).

* `metaCommitRL_ok_meta` — an `ok` of `metaCommitRL L` is an `ok` of `metaCommit L` (resolved batch).
* `inv_metaL` — **MC-T1(a)** (Model-C4.5 `C45.inv_meta`, the full conjunction), `scope L` for `scope L0`;
  `inv_metaC` — its `L0C` instance with `scope L0`, verbatim C45's statement over `C410`.
* `frozen_writer_set_fixedL`, `perm_grant_irrevL`, `step_rel_monoL` (+ `steps_` forms) — **MC-T3**.
* `no_store_wide_brickL` — **MC-T9′(c)**: from every state some admitted commit changes the state.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2 (St MetaOpR admissibleMR resolveR litsR admissibleMR_iff)
open Quintessence.C48
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL stepL_stepG stepsL_stepsG reachL_reachG)
open Quintessence.C44 (StepG StepsG ReachG)

section Generic
variable {L : Logic Formula Query}

/-- An `ok` of `metaCommitRL L` is an `ok` of the resolved `metaCommit L`. -/
theorem metaCommitRL_ok_meta {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitRL L σ p ops M = .ok σ' M') :
    ∃ ops', resolveR ops M = .ok ops' ∧ metaCommit L σ p ops' = .ok σ' M' ∧ admissibleMR σ ops M = true := by
  unfold metaCommitRL at h
  split at h
  · cases h
  rename_i hadm
  split at h
  · cases h
  rename_i ops' hres
  rw [Quintessence.C45.metaCommit5_eq] at h
  exact ⟨ops', hres, Quintessence.C45.liftIdx_ok.1 h, by simpa using hadm⟩

/-- **MC-T1(a) (`inv_meta`) for every logic** — C45's `inv_meta` over `StepL L`. -/
theorem inv_metaL :
    (∀ σ : St, ReachableL L σ →
      (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
      (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
      (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L code, isMetaHead x = false) ∧
      (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false)) ∧
    (∀ (σ σ' : St) (p : Nat) (ops : List MetaOpR) (M M' : List Nat),
      metaCommitRL L σ p ops M = .ok σ' M' → ∀ f : FactL, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F)) ∧
    (∀ (σ σ' : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))),
      invoke L σ p o args w zf = .ok σ' Z outs → ∀ g : FactL, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F)) :=
  ⟨fun σ h => Quintessence.C44.MetaInv_reachableG (reachL_reachG h),
   fun _ _ _ _ _ _ h f hf => by obtain ⟨_, _, h, _⟩ := metaCommitRL_ok_meta h; exact meta_user h f hf,
   fun _ _ _ _ _ _ _ _ _ h g hg => invoke_nonuser h hg⟩

/-- **MC-T3, frozen writer set, for every logic.** -/
theorem frozen_writer_set_fixedL {σ σ1 σ2 : St} (hr : ReachableL L σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : StepsL L σ σ1) (h2 : StepL L σ1 σ2) {f : FactL} (hu : f.isUser = true)
    (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke L σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal h o ∈ σ.F :=
  Quintessence.C44.frozen_writer_set_fixedG (reachL_reachG hr) hrel (stepsL_stepsG h1) (stepL_stepG h2) hu hh hc

/-- **MC-T3 permanence: irrevocable grants are never deleted**, every step, every logic. -/
theorem perm_grant_irrevL {σ σ' : St} (hs : StepL L σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F :=
  Quintessence.C44.perm_grant_irrevG (stepL_stepG hs)

/-- **`REL` facts are never deleted**, every step, every logic. -/
theorem step_rel_monoL {σ σ' : St} (hs : StepL L σ σ') :
    ∀ r q m s, Fact.rel r q m s ∈ σ.F → Fact.rel r q m s ∈ σ'.F := by
  cases hs with
  | inv p o args w zf Z outs h => intro r q m s hm; exact (invoke_nonuser h rfl).2 hm
  | mc p ops M h =>
    obtain ⟨_, _, h, _⟩ := metaCommitRL_ok_meta h
    exact meta_rel_mono h

theorem steps_rel_monoL {σ σ' : St} (hs : StepsL L σ σ') :
    ∀ r q m s, Fact.rel r q m s ∈ σ.F → Fact.rel r q m s ∈ σ'.F := by
  induction hs with
  | refl => exact fun _ _ _ _ h => h
  | tail _ s ih => exact fun r q m s' h => step_rel_monoL s r q m s' (ih r q m s' h)

theorem lt_succ_fold' (l : List Nat) : ∀ x ∈ l, x < l.foldr max 0 + 1 := by
  intro x hx
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · have := Nat.le_max_left x (l.foldr max 0); omega
    · have := ih h; have := Nat.le_max_right a (l.foldr max 0); omega

/-- **MC-T9′(c) (no store-wide brick) for every logic**: from every state, the registration of a
fresh nullary head by principal 0 is an admitted step that changes the state. -/
theorem no_store_wide_brickL (σ : St) : ∃ σ', StepL L σ σ' ∧ σ' ≠ σ := by
  let z := (σ.alloc ++ live L0 σ.F ++ live L σ.F).foldr max 0 + 1
  have hz2 : z ∉ σ.alloc ++ live L0 σ.F ++ live L σ.F := fun hz => Nat.lt_irrefl z (lt_succ_fold' _ z hz)
  have hz : z ∉ σ.alloc := fun h => hz2 (List.mem_append_left _ (List.mem_append_left _ h))
  have hzl0 : z ∉ live L0 σ.F := fun h => hz2 (List.mem_append_left _ (List.mem_append_right _ h))
  refine ⟨⟨σ.F ++ [.rel z 0 .owner []], σ.alloc ++ [z]⟩, StepL.mc 0 [.base (.register [[]] .owner)] [z] ?_, ?_⟩
  · have hadm : admissibleMR σ [.base (.register [[]] .owner)] [z] = true := by
      simp [admissibleMR, admissible, fresh, litsR, MetaOpR.nMints, MetaOpP.nMints, hz, hzl0,
        MetaOpR.litIdents, MetaOpP.litIdents, litsP]
    have hres : resolveR [.base (.register [[]] .owner)] [z] = .ok [.register [z] [[]] .owner] := rfl
    unfold metaCommitRL
    rw [hadm, hres]
    simp [Quintessence.C45.metaCommit5, admissibleM, applyOps, applyOp, fresh, hz, MetaOp.mints, installFails,
      Quintessence.C45.guardIdx]
  · intro he
    have := congrArg (fun s : St => s.alloc.length) he
    simp at this

end Generic

/-! ## The L0C instances, verbatim C45's statements over `C410` -/

/-- **MC-T1(a) on the L0C machine**, C45's `inv_meta` with `C410.Reachable`, `C410.metaCommitR`,
`invoke L0C` (and `scope L0`, equal to `scope L0C`). -/
theorem inv_metaC :
    (∀ σ : St, Quintessence.C410.Reachable σ →
      (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
      (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
      (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L0 code, isMetaHead x = false) ∧
      (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false)) ∧
    (∀ (σ σ' : St) (p : Nat) (ops : List MetaOpR) (M M' : List Nat),
      Quintessence.C410.metaCommitR σ p ops M = .ok σ' M' → ∀ f : FactL, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F)) ∧
    (∀ (σ σ' : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))),
      invoke L0C σ p o args w zf = .ok σ' Z outs → ∀ g : FactL, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F)) := by
  have h := inv_metaL (L := L0C)
  rw [Quintessence.C410.scope_L0C] at h
  exact h

theorem frozen_writer_set_fixedC {σ σ1 σ2 : St} (hr : Quintessence.C410.Reachable σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : Quintessence.C410.Steps σ σ1) (h2 : Quintessence.C410.Step σ1 σ2) {f : FactL} (hu : f.isUser = true)
    (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke L0C σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal h o ∈ σ.F :=
  frozen_writer_set_fixedL hr hrel h1 h2 hu hh hc

theorem perm_grant_irrevC {σ σ' : St} (hs : Quintessence.C410.Step σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F :=
  perm_grant_irrevL hs

theorem step_rel_monoC {σ σ' : St} (hs : Quintessence.C410.Step σ σ') :
    ∀ r q m s, Fact.rel r q m s ∈ σ.F → Fact.rel r q m s ∈ σ'.F :=
  step_rel_monoL hs

theorem no_store_wide_brickC (σ : St) : ∃ σ', Quintessence.C410.Step σ σ' ∧ σ' ≠ σ :=
  no_store_wide_brickL σ

end Quintessence.C412
