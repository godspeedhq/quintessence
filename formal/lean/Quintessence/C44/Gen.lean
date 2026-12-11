import Quintessence.C43.Targets
import Quintessence.C43.Frame
import Quintessence.C43.Phase2.Repair

/-!
# Model-C4.4, generic part: the resolved step relation `StepG` and the core invariants

Status: **Machine-checked** (F-012). No `sorry`, no axiom.

Model-C4.4 (C-4.4 §4) is Model-C4.3 with the FS-6 placeholder repair
(`metaCommitR`, F-011) as **the** meta-commit semantics. Every admitted
`metaCommitR` commit is an admitted *resolved* `metaCommit` (`metaCommitR_ok`),
and so is every admitted Model-C4.3 commit (`metaCommitP_ok`). This file defines
the relation `StepG L` (any admitted invocation, or any admitted resolved
meta-commit, for every logic `L`) and re-proves on it every core invariant of
`C43/{Identity, Preservation, Sealing, Sovereignty, Targets, Frame}` that mentions
`Step`, `Steps` or `Reachable`.

The proofs are the C43 proofs, mechanically transported: the only change is that
the meta-commit case no longer unwraps `metaCommitP` (the step already carries
the resolved `metaCommit`). Names carry a `G` suffix. `Model.lean` instantiates
them for Model-C4.4's own step relation (`C44.Step`, over `metaCommitR`), which is
contained in `StepG L0` (`step_stepG`).

This file does not edit any C43 file; it only imports them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C44

open Quintessence.C43

section Generic
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- Any admitted invocation, or any admitted **resolved** meta-commit (every Ident
written; the allocator's choice is the batch's `MetaOp.mints`). -/
inductive StepG (L : Logic Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | inv {σ σ'} (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
      (h : invoke L σ p o args w zf = .ok σ' Z outs) : StepG L σ σ'
  | mc {σ σ'} (p : Nat) (ops : List (MetaOp Fm Qm)) (M : List Nat)
      (h : metaCommit L σ p ops = .ok σ' M) : StepG L σ σ'

inductive StepsG (L : Logic Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | refl (σ) : StepsG L σ σ
  | tail {σ σ' σ''} : StepsG L σ σ' → StepG L σ' σ'' → StepsG L σ σ''

def ReachG (L : Logic Fm Qm) (σ : State Fm Qm) : Prop := StepsG L genesis σ

theorem stepG_good {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : StepG L σ σ')
    (hG : Good L σ.F σ.alloc) :
    Good L σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L σ.F σ'.F σ.alloc := by
  cases h with
  | inv p o args w zf Z outs h => exact invoke_good h hG
  | mc p ops M h => exact meta_good h hG

theorem StepsG.good {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : StepsG L σ σ')
    (hG : Good L σ.F σ.alloc) : Good L σ'.F σ'.alloc := by
  induction h with
  | refl => exact hG
  | tail _ hs ih => exact (stepG_good hs ih).1

theorem goodG_reachable {L : Logic Fm Qm} {σ : State Fm Qm} (h : ReachG L σ) :
    Good L σ.F σ.alloc :=
  StepsG.good h (good_genesis L)

theorem StepsG.trans {L : Logic Fm Qm} {a b c : State Fm Qm} (h1 : StepsG L a b) (h2 : StepsG L b c) :
    StepsG L a c := by
  induction h2 with
  | refl => exact h1
  | tail _ s ih => exact .tail ih s

/-- Model-C4.3's step relation is contained in `StepG`. -/
theorem stepG_of_step {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : Step L σ σ') : StepG L σ σ' := by
  cases h with
  | inv p o args w zf Z outs h => exact .inv p o args w zf Z outs h
  | mc p ops M h =>
    obtain ⟨ops', _, h1, _⟩ := metaCommitP_ok h
    exact .mc p ops' M h1

theorem inv_idG {L : Logic Fm Qm} {σ : State Fm Qm} (h : ReachG L σ) : ∀ i ∈ live L σ.F, i ∈ σ.alloc :=
  (goodG_reachable h).liveA

theorem StepsG.alloc_mono {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : StepsG L σ σ')
    (hG : Good L σ.F σ.alloc) : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun x hx => hx
  | tail hs st ih => exact fun x hx => (stepG_good st (hs.good hG)).2.1 x (ih x hx)

/-- **Inv-NORES (MC-T2).** "For `i ∈ Alloc_t \ Gen`: `i ∉ live(F_t)` ⇒
`i ∉ live(F_u)` for every `u ≥ t`." -/
theorem no_resurrectionG {L : Logic Fm Qm} {σ σ' : State Fm Qm}
    (hr : ReachG L σ) (h : StepsG L σ σ') {i : Nat} (ha : i ∈ σ.alloc)
    (hg : i ∉ genesisIds) (hl : i ∉ live L σ.F) : i ∉ live L σ'.F := by
  have hG := goodG_reachable hr
  induction h with
  | refl => exact hl
  | @tail σ1 σ2 hs st ih =>
    intro hl2
    have hG1 := hs.good hG
    rcases (stepG_good st hG1).2.2 i hl2 with h1 | h1 | h1
    · exact ih h1
    · exact h1 (StepsG.alloc_mono hs hG i ha)
    · exact hg h1


/-- **MC-T1, Inv-META on Model-C4.2.** In every reachable state, for every logic and
principal behaviour: no principal owns a meta head; no installed program names
one in `W ∪ Rd`; no installed constraint names one; every registered head is
allocated; no user fact has a meta head. (Meta-commits change no user fact:
`meta_user`; invocations change no meta fact: `invoke_nonuser`.) -/
theorem MetaInv_reachableG {L : Logic Fm Qm} {σ : State Fm Qm} (h : ReachG L σ) :
    (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
    (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L code, isMetaHead x = false) ∧
    (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false) := by
  have hG := goodG_reachable h
  refine ⟨fun r q m s hm => ⟨not_meta_of_not_gen (hG.subjA _ hm r rfl).2, (hG.subjA _ hm r rfl).1⟩,
    hG.opM, hG.guardM, fun f hf hu => ?_⟩
  obtain ⟨q, m, s, hr⟩ := hG.userR f hf hu
  exact not_meta_of_not_gen (hG.subjA _ hr _ rfl).2


theorem typed_stepG {L : Logic Fm Qm} (hQ : QSound L) {σ σ' : State Fm Qm} (h : StepG L σ σ')
    (hG : Good L σ.F σ.alloc) (hT : Typed σ.F) : Typed σ'.F := by
  cases h with
  | mc p ops M h =>
    intro hh vs hm
    obtain ⟨q, m, s, hr, hs⟩ := hT hh vs ((meta_user h _ rfl).1 hm)
    exact ⟨q, m, s, meta_rel_mono h _ _ _ _ hr, hs⟩
  | inv p o args w zf Z outs h =>
    obtain ⟨code, del, ins, hI⟩ := invoke_ok h
    obtain ⟨qo, hopf⟩ := findOp_mem hI.hop
    have relE : ∀ r q m s, (Fact.rel r q m s : Fact Fm Qm) ∈ σ'.F ↔ Fact.rel r q m s ∈ σ.F :=
      fun r q m s => invoke_nonuser h rfl
    intro hh vs hm
    rw [hI.hF, mem_applyΔ] at hm
    rcases hm with ⟨hm, _⟩ | hm
    · obtain ⟨q, m, s, hr, hs⟩ := hT hh vs hm
      exact ⟨q, m, s, (relE _ _ _ _).2 hr, hs⟩
    · rw [hI.hins, mem_deltaFacts] at hm
      obtain ⟨e, he, _, _, vs', hvs, heq⟩ := hm
      simp only [Fact.user.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨q, m, s, hr, ho⟩ := hG.opS _ _ _ hopf e (List.mem_append_right _ he)
      refine ⟨q, m, s, (relE _ _ _ _).2 hr, hQ _ _ _ _ _ ho ?_ ⟨p, rfl⟩ vs hvs⟩
      have := hI.hshape
      simp only [wellShaped, Bool.and_eq_true] at this
      exact this.1

/-- **MC-T1, Inv-TYPE**, for every logic whose queries are sort-sound (L₀:
`L0_qsound`). -/
theorem typed_reachableG {L : Logic Fm Qm} (hQ : QSound L) {σ : State Fm Qm} (h : ReachG L σ) :
    Typed σ.F := by
  have : ∀ σ1 σ2, StepsG L σ1 σ2 → Good L σ1.F σ1.alloc → Typed σ1.F → Typed σ2.F := by
    intro σ1 σ2 hs
    induction hs with
    | refl => exact fun _ h => h
    | tail hs1 hs2 ih =>
      intro hG hT
      exact typed_stepG hQ hs2 (StepsG.good hs1 hG) (ih hG hT)
  exact this _ _ h (good_genesis L) (by intro h vs hm; simp [genesis] at hm)


/-- **Inv-SEAL (FS-8, MC-T3).** "A commit changes `F|{h}` only if it is an
invocation of some `o` with `SEAL(h, o)` in its pre-state." -/
theorem inv_sealG {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : StepG L σ σ') {f : Fact Fm Qm}
    (hu : f.isUser = true) (hc : ¬ (f ∈ σ'.F ↔ f ∈ σ.F)) :
    ∃ p o args w zf Z outs, invoke L σ p o args w zf = .ok σ' Z outs ∧ Fact.seal f.head o ∈ σ.F := by
  cases hs with
  | mc p ops M h =>
    exact absurd (meta_user h f hu) hc
  | inv p o args w zf Z outs h =>
    refine ⟨p, o, args, w, zf, Z, outs, h, ?_⟩
    obtain ⟨code, del, ins, hI⟩ := invoke_ok h
    have hmem : f ∈ σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F)) := by
      by_cases h1 : f ∈ σ.F
      · have h2 : f ∉ σ'.F := fun h2 => hc ⟨fun _ => h1, fun _ => h2⟩
        exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
      · have h2 : f ∈ σ'.F := Classical.byContradiction fun h2 =>
          hc ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 h1⟩
        exact List.mem_append_right _ (List.mem_filter.2 ⟨h2, by simpa using h1⟩)
    have := hI.hsealed f hmem
    simpa [sealedBy] using this

/-- **Inv-FROZEN (FS-8, MC-T3).** Let `h` be a frozen head registered in a
reachable state σ (so after `regc(h)`). For every admitted commit `σ → σ′`, by any
principal `p`, including `h`'s owner: "`{o : SEAL(h, o)}` is constant; the own
guards whose scope contains `h` are constant; no grant with `h ∈ H` is created;
existing grants with `h ∈ H` disappear only through MO8" (only `revoke` deletes
`GRANT` facts); and every new guard was installed by the committing principal,
own or under a grant to it that already existed and whose `H` contains the
guard's scope. -/
theorem inv_frozenG {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hr : ReachG L σ)
    (hs : StepG L σ σ') {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q code, h ∈ scope L code →
      (Fact.guard c q SELF code ∈ σ'.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
    (∀ g a b H k b0 b1 rev, h ∈ H →
      Fact.grant g a b H k b0 b1 rev ∈ σ'.F → Fact.grant g a b H k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F → g ≠ SELF →
      ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σ.F ∧ ∀ x ∈ scope L code, x ∈ H) := by
  have hG := goodG_reachable hr
  cases hs with
  | inv p o args w zf Z outs h' =>
    have E : ∀ g : Fact Fm Qm, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F) := fun g hg =>
      invoke_nonuser h' hg
    exact ⟨fun o => E _ rfl, fun c q code _ => E _ rfl,
      fun g a b H k b0 b1 rev _ hm => (E _ rfl).1 hm,
      fun c q g code hm hn => absurd ((E _ rfl).1 hm) hn⟩
  | mc p ops M h' =>
    obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h'
    have hP0 : FrozenP L h ⟨σ.F, σ.alloc, [], []⟩ :=
      ⟨(hasMode_iff hG.uniq).2 ⟨a, s, hrel⟩, (hG.subjA _ hrel h rfl).1, by simp, hG⟩
    obtain ⟨_, hR⟩ := applyOps_induct (L := L) (p := p) (P := FrozenP L h) (R := FrozenR L h p)
      (frozenR_refl L h p) (fun _ _ _ => frozenR_trans) (fun ws op ws' hP hop => op_frozen hP hop)
      ops _ 0 ws hP0 hws
    refine ⟨hR.seals, hR.own, hR.grants, fun c q g code hm hn hg => ?_⟩
    obtain ⟨rfl, hq⟩ := hR.newGuards c q g code hm hn
    rcases hq with hq | hq
    · exact absurd hq hg
    · exact hq

/-- Along any run from a reachable state where `h` is frozen, `h` stays frozen,
its writer set is constant, its own guards are constant, and every grant with
`h ∈ H` was already present. -/
theorem frozen_stepsG {L : Logic Fm Qm} {σ σ1 : State Fm Qm} (hr : ReachG L σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) (h1 : StepsG L σ σ1) :
    ReachG L σ1 ∧ Fact.rel h a .frozen s ∈ σ1.F ∧
      (∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F) ∧
      (∀ c q code, h ∈ scope L code →
        (Fact.guard c q SELF code ∈ σ1.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
      (∀ g a b H k b0 b1 rev, h ∈ H →
        Fact.grant g a b H k b0 b1 rev ∈ σ1.F → Fact.grant g a b H k b0 b1 rev ∈ σ.F) := by
  induction h1 with
  | refl => exact ⟨hr, hrel, fun _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ h => h⟩
  | @tail τ1 τ2 _ st ih =>
    obtain ⟨hr1, hrel1, hs1, ho1, hg1⟩ := ih
    obtain ⟨fs, fo, fg, _⟩ := inv_frozenG hr1 st hrel1
    refine ⟨StepsG.tail hr1 st, ?_, fun o => (fs o).trans (hs1 o),
      fun c q code hh => (fo c q code hh).trans (ho1 c q code hh),
      fun g a b H k b0 b1 rev hh hm => hg1 _ _ _ _ _ _ _ _ hh (fg _ _ _ _ _ _ _ _ hh hm)⟩
    cases st with
    | inv p o args w zf Z outs h' => exact (invoke_nonuser h' rfl).2 hrel1
    | mc p ops M h' =>
      exact meta_rel_mono h' _ _ _ _ hrel1

/-- **MC-T3 corollary (R2-T1 blocked in frozen mode).** From any reachable state
in which `h` is frozen, along every run by any principals, every commit that
changes `F|{h}` is an invocation of a program in the writer set of `h` as it was
in that state. -/
theorem frozen_writer_set_fixedG {L : Logic Fm Qm} {σ σ1 σ2 : State Fm Qm} (hr : ReachG L σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : StepsG L σ σ1) (h2 : StepG L σ1 σ2) {f : Fact Fm Qm} (hu : f.isUser = true)
    (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke L σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal h o ∈ σ.F := by
  obtain ⟨_, _, hs1, _⟩ := frozen_stepsG hr hrel h1
  obtain ⟨p, o, args, w, zf, Z, outs, hinv, hseal⟩ := inv_sealG h2 hu hc
  rw [hh] at hseal
  exact ⟨p, o, args, w, zf, Z, outs, hinv, (hs1 o).1 hseal⟩

/-- **MC-T8′(f) (frozen non-interference).** Let `σ_r` be a reachable state in
which `h` is a registered frozen head (for example the state at the end of
`regc(h)`). In every state σ reachable from `σ_r`, every `GUARD(c, q, g, κ)` with
`h ∈ scope(κ)` is either an own guard (`g = self`) that was present in `σ_r`, or a
guard under a grant `g` whose `GRANT(g, a, q, H, …)` with `h ∈ H` was present in
`σ_r`. Taking `σ_r` to be the post-state of `regc(h)`, and since no grant with
`h ∈ H` is created after `regc(h)` (`inv_frozenG`), such a grant was created in
`regc(h)` (or the meta-commit minting `h` is `regc(h)` itself, which is the only
commit that can create a grant naming `h`). -/
theorem frozen_noninterferenceG {L : Logic Fm Qm} {σr σ : State Fm Qm} (hr : ReachG L σr)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σr.F) (hs : StepsG L σr σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → h ∈ scope L κ →
      (g = SELF ∧ Fact.guard c q g κ ∈ σr.F) ∨
      (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σr.F ∧ h ∈ H) := by
  induction hs with
  | refl =>
    intro c q g κ hm hh
    rcases (goodG_reachable hr).consent c q g κ hm with ⟨hg, _⟩ | ⟨hg, a, H, k, b0, b1, rev, hgr, hsc⟩
    · exact Or.inl ⟨hg, hm⟩
    · exact Or.inr ⟨hg, a, H, k, b0, b1, rev, hgr, hsc h hh⟩
  | @tail τ1 τ2 hs1 st ih =>
    intro c q g κ hm hh
    obtain ⟨hr1, hrel1, _, ho1, hg1⟩ := frozen_stepsG hr hrel hs1
    obtain ⟨_, fo, _, fnew⟩ := inv_frozenG hr1 st hrel1
    by_cases hin : Fact.guard c q g κ ∈ τ1.F
    · exact ih c q g κ hin hh
    · by_cases hg : g = SELF
      · subst hg
        exact absurd ((fo c q κ hh).1 hm) hin
      · obtain ⟨a', H, k, b0, b1, rev, hgr, hsc⟩ := fnew c q g κ hm hin hg
        exact Or.inr ⟨hg, a', H, k, b0, b1, rev, hg1 _ _ _ _ _ _ _ _ (hsc h hh) hgr, hsc h hh⟩


/-- **Inv-CONSENT (FS-8, MC-T8′(a)), with `scope ⊆ H`.** "For every present
`GUARD(c, q, g, κ)`: if `g = self`, then `q` owns every head in `scope(c)`;
otherwise `GRANT[g] = GRANT(g, a, q, H, …)` is defined and `scope(c) ⊆ H`." -/
theorem inv_consentG {L : Logic Fm Qm} {σ : State Fm Qm} (h : ReachG L σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      (g = SELF ∧ ∀ x ∈ scope L κ, owns σ.F q x = true) ∨
      (g ≠ SELF ∧ ∃ e : GrantP, grantOf σ.F g = some e ∧ e.b = q ∧ ∀ x ∈ scope L κ, x ∈ e.H) := by
  have hG := goodG_reachable h
  intro c q g κ hm
  rcases hG.consent c q g κ hm with ⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩
  · exact Or.inl ⟨h1, fun x hx => (owns_iff hG.uniq).2 (h2 x hx)⟩
  · exact Or.inr ⟨h1, ⟨a, q, H, k, b0, b1, rev⟩, (grantOf_iff hG.uniq).2 h2, rfl, h3⟩

/-- **MC-T7, no orphaned veto.** In every reachable state, every guard under a
grant has its grant defined (MO8 cascades). -/
theorem no_orphaned_vetoG {L : Logic Fm Qm} {σ : State Fm Qm} (h : ReachG L σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → g ≠ SELF → (grantOf σ.F g).isSome := by
  intro c q g κ hm hg
  rcases inv_consentG h c q g κ hm with ⟨h1, _⟩ | ⟨_, e, he, _⟩
  · exact absurd h1 hg
  · rw [he]; rfl

/-! ## MC-T8′(b) -/

/-- **MC-T8′(b) (verdict dependence).** "For a guard under grant `g` in a
reachable state, two constraint structures that agree on every reference to a
head in `H_g` give the same verdict and the same `E₀^{64}`" (any logic with
FS-4.4 locality; L₀: `L0_local`). -/
theorem foreign_verdict_dependenceG {L : Logic Fm Qm} (hL : Local L) {σ : State Fm Qm}
    (hr : ReachG L σ) {c q g : Nat} {κ : Fm} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF)
    {e : GrantP} (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    L.eval κ S P = L.eval κ S' P ∧ L.cost κ S P = L.cost κ S' P := by
  apply hL
  intro r hr'
  apply hag
  have hx : r.head ∈ scope L κ := List.mem_map_of_mem hr'
  rcases inv_consentG hr c q g κ hm with ⟨h1, _⟩ | ⟨_, e', he', _, h2⟩
  · exact absurd h1 hg
  · rw [hgr] at he'; cases he'; exact h2 _ hx


/-- **FS-3 permanence: `OP` facts are never deleted** (every step, any state). -/
theorem perm_opG {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : StepG L σ σ') :
    ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F := by
  intro o q c hm
  cases hs with
  | inv p o' args w zf Z outs h => exact (invoke_nonuser h rfl).2 hm
  | mc p ops M h =>
    exact meta_keeps h (fun f => ∃ o q c, f = .op o q c)
      (fun ws op ws' h1 f ⟨o, q, c, he⟩ hf => by subst he; exact op_perm_op h1 o q c hf) _ ⟨o, q, c, rfl⟩ hm

/-- **FS-3 permanence: an irrevocable `GRANT` is never deleted** (every step, any
state). -/
theorem perm_grant_irrevG {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : StepG L σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F := by
  intro g a b H k b0 b1 hm
  cases hs with
  | inv p o' args w zf Z outs h => exact (invoke_nonuser h rfl).2 hm
  | mc p ops M h =>
    exact meta_keeps h (fun f => ∃ g a b H k b0 b1, f = .grant g a b H k b0 b1 false)
      (fun ws op ws' h1 f ⟨g, a, b, H, k, b0, b1, he⟩ hf => by
        subst he; exact op_grant_irrev h1 g a b H k b0 b1 hf) _ ⟨g, a, b, H, k, b0, b1, rfl⟩ hm

theorem steps_perm_opG {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : StepsG L σ σ') :
    ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F := by
  induction hs with
  | refl => exact fun _ _ _ h => h
  | tail _ h2 ih => exact fun o q c h => perm_opG h2 o q c (ih o q c h)

theorem steps_perm_grant_irrevG {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : StepsG L σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F := by
  induction hs with
  | refl => exact fun _ _ _ _ _ _ _ h => h
  | tail _ h2 ih => exact fun g a b H k b0 b1 h => perm_grant_irrevG h2 g a b H k b0 b1 (ih g a b H k b0 b1 h)

/-! ## MC-T8′(g): Inv-GPG -/

/-- **Inv-GPG (MC-T8′(g)).** In every reachable state, for every `g ≠ self`, at
most one fact `GUARD(·, ·, g, ·)`. -/
theorem inv_gpgG {L : Logic Fm Qm} {σ : State Fm Qm} (h : ReachG L σ) :
    ∀ c q g κ c' q' κ', Fact.guard c q g κ ∈ σ.F → Fact.guard c' q' g κ' ∈ σ.F → g ≠ SELF →
      c = c' ∧ q = q' ∧ κ = κ' :=
  (goodG_reachable h).gpg


theorem never_remintedG {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hr : ReachG L σ)
    (h : StepsG L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  StepsG.alloc_mono h (goodG_reachable hr)


end Generic

/-- **MC-T8′(g) exposure bound, admitted invocations.** For every reachable σ,
every admitted invocation `σ → σ′`, and every `K = (p_K, V_K)`: the sum of
`E₀^{64}` over the members of `𝒢` with `g ∈ G_K` is at most
`Σ_{g ∈ G_K} fuel_g(δ_g)`. (For vetoed invocations the statement is false:
`exposure_every_invocation_false`.) -/
theorem exposure_boundG {σ σ' : StL} (hr : ReachG L0 σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0 σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L0.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) := by
  have hG := goodG_reachable hr
  generalize hdm : σ.F.filter (fun f => decide (f ∉ σ'.F)) = dm
  generalize hdp : σ'.F.filter (fun f => decide (f ∉ σ.F)) = dp
  -- members: triggered guards with g ∈ G_K, g ≠ self
  have memI : ∀ e ∈ memG σ.F dm dp (GK σ.F pK VK),
      (∃ q, Fact.guard e.1 q e.2.1 e.2.2 ∈ σ.F ∧ touches (scope L0 e.2.2) (dm ++ dp) = true) ∧
      e.2.1 ∈ GK σ.F pK VK ∧ e.2.1 ≠ SELF := by
    intro e he
    unfold memG at he
    rw [mem_dedup, List.mem_filter, decide_eq_true_eq] at he
    refine ⟨mem_trig.1 he.1, he.2, fun hs => ?_⟩
    obtain ⟨b, H, k, b0, b1, rev, hf, _⟩ := mem_GK.1 he.2
    have := (hG.subjA _ hf e.2.1 rfl).2
    rw [hs] at this; exact this (by simp [genesisIds, SELF])
  -- per-member bound
  have step1 : ∀ e ∈ memG σ.F dm dp (GK σ.F pK VK),
      L0.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o) ≤ fuel σ.F e.2.1 (deltaG σ.F dm dp e.2.1) := by
    intro e he
    obtain ⟨⟨q, hm, ht⟩, _, hs⟩ := memI e he
    have hfr := (fuel_respected h hm (by rw [hdm, hdp]; exact ht)).1 hs
    rw [hdm, hdp] at hfr
    have hd : deltaG σ.F dm dp e.2.1 = deltaC (scope L0 e.2.2) dm dp := by
      unfold deltaG
      cases hfd : (trig L0 σ.F dm dp).find? (fun x => decide (x.2.1 = e.2.1)) with
      | none =>
        exfalso
        exact List.find?_eq_none.1 hfd e (mem_trig.2 ⟨q, hm, ht⟩) (by simp)
      | some e' =>
        have h1 := List.find?_some hfd
        simp only [decide_eq_true_eq] at h1
        obtain ⟨q', hm', _⟩ := mem_trig.1 (List.mem_of_find?_eq_some hfd)
        rw [h1] at hm'
        have := (hG.gpg _ _ _ _ _ _ _ hm' hm hs).2.2
        simp only; rw [this]
    rw [hd]; exact hfr
  calc sumL (memG σ.F dm dp (GK σ.F pK VK)) (fun e => L0.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o))
      ≤ sumL (memG σ.F dm dp (GK σ.F pK VK)) (fun e => fuel σ.F e.2.1 (deltaG σ.F dm dp e.2.1)) := by
        exact sumL_mono step1
    _ = sumL ((memG σ.F dm dp (GK σ.F pK VK)).map (fun e => e.2.1)) (fun g => fuel σ.F g (deltaG σ.F dm dp g)) := by
        rw [sumL_map]; rfl
    _ ≤ _ := by
        apply sumL_le_of_subset
        · apply nodup_map_on _ (nodup_dedup _)
          intro x hx y hy hxy
          obtain ⟨⟨q1, hm1, _⟩, _, hs1⟩ := memI x hx
          obtain ⟨⟨q2, hm2, _⟩, _, _⟩ := memI y hy
          rw [hxy] at hm1 hs1
          obtain ⟨e1, _, e3⟩ := hG.gpg _ _ _ _ _ _ _ hm1 hm2 hs1
          obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
          simp only at e1 e3 hxy; subst e1 e3 hxy; rfl
        · exact nodup_dedup _
        · intro g hg
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
          exact (memI e he).2.1


/-- **Inv-STATE (FS-8, MC-T5(b)).** In every reachable state of the core running
L₀, every installed state constraint (own or under a grant) holds on the
identity transition with its installer as principal, from installation until
removal. -/
theorem inv_stateG {σ : State Formula Query} (hr : ReachG L0 σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      eval κ (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', StepsG L0 genesis σ' → ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F →
      κ.stateC = true → eval κ (idS σ'.F) (metaParams q) = true from this σ hr
  intro σ' hs
  induction hs with
  | refl => intro c q g κ hm; simp [genesis] at hm
  | @tail σ1 σ2 _ st ih =>
    intro c q g κ hm hst
    have hst' := hst
    simp only [Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at hst'
    obtain ⟨⟨hpost, hprin⟩, hinvk⟩ := hst'
    cases st with
    | mc p ops M h =>
      by_cases hold : Fact.guard c q g κ ∈ σ1.F
      · rw [← ih c q g κ hold hst]
        refine (eval_congr (post_seteq hpost fun x => ?_) (PRel.refl _) 64).1
        exact rows_seteq fun vs => ((meta_user h _ rfl).symm)
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g κ hm hold
        exact hev
    | inv p o args w zf Z outs h =>
      have hold : Fact.guard c q g κ ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      by_cases ht : touches (scope L0 κ) (σ1.F.filter (fun f => decide (f ∉ σ2.F)) ++
          σ2.F.filter (fun f => decide (f ∉ σ1.F))) = true
      · have hev := (fuel_respected h hold ht).2
        have e1 : eval κ (idS σ2.F) (metaParams q) =
            eval κ (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (metaParams q) :=
          (eval_congr (S := conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (S' := idS σ2.F)
            (post_seteq hpost fun x => SetEq.refl (rows σ2.F x)) (PRel.refl _) 64).1
        rw [e1, ← eval_params hprin hinvk _ (P := metaParams q) (P' := conParams p o) rfl rfl rfl]
        exact hev
      · rw [← ih c q g κ hold hst]
        refine (eval_congr (fun r hr => ?_) (PRel.refl _) 64).1
        have hp := List.all_eq_true.1 hpost r hr
        cases r with
        | post x =>
          have hx : x ∈ scope L0 κ := List.mem_map.2 ⟨_, hr, rfl⟩
          refine rows_seteq fun vs => ⟨fun h1 => ?_, fun h1 => ?_⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_right _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
        | _ => simp [isPost] at hp

/-- **MC-T21(c).** For every reachable σ, every installed state constraint holds
in `F` (alias of `inv_stateG`). -/
theorem inv_state_holdsG {σ : State Formula Query} (hr : ReachG L0 σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0.stateC κ = true) :
    L0.eval κ (idS σ.F) (metaParams q) = true :=
  inv_stateG hr c q g κ hm hst


end Quintessence.C44
