import Quintessence.C5.ThGOp
import Quintessence.C5.Vec5

/-!
# RC-29: B-T8f-cor (MC-T8′(f), A0(v) corollary, `frozen_guards_constant`) on C-5's machine (phase 9)

Status: **Machine-checked.** Spec: `foundations/candidates/C-5.4.md` §3.3 RC-29 (MC-T8′(f), its
corollary, (g)(i); C-4.12 row B-T8f-cor: `C413.FrozenE.frozen_guards_constantE`,
`frozen_guards_constant_accE`, `frozen_guards_constant_accE₂`, `frozen_guards_constantE_nonvacuous`).
Port of `C413/FrozenE.lean` onto C-5's machine, generic in the logic; the proof reads only
`G.inv_consent`, `G.inv_frozen`, `G.frozen_steps`, `G.frozen_noninterference` (phase 6 ports).
Reachable Γ, as C-4.12 (L-74).

* `self_guard_persists5`, **`frozen_guards_constant5`** (state form);
* `runC5_steps`, `runScript5_steps`, `kreach5_steps` (script runs and K-reachable runs are runs);
* **`frozen_guards_constant_acc5`**, `frozen_guards_constant_acc5₂` (A0 with τ = frozen, ν = strict,
  every allocator, every K-reachable state);
* **non-vacuity** `frozen_guards_constant_nonvacuous5`: a reachable L₅/E₅ state with a frozen head
  that carries a `self` guard naming it, and a strict grant, meets the hypotheses. Building it
  needs a batch placeholder **inside the constraint** (FS-6 item 37, phase-9 repair of spec issue
  32): the literal form is `inadmissible`, a later batch is `unauthorized` (`frozen_self_guard_literal5`).
  C-4.12's own witness is `K_map` (RC-23, not ported).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct SELF Mode Kind GrantP genesisIds)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

namespace G

theorem self_guard_persists5 {L : Logic5 Fm Qm} {σ₀ σ : State Fm Qm} (hr : Reachable L σ₀) {h a : Nat}
    {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ₀.F) (hs : Steps L σ₀ σ) {c q : Nat} {κ : Fm}
    (hh : h ∈ scope L κ) (hm : Fact.guard c q SELF κ ∈ σ₀.F) : Fact.guard c q SELF κ ∈ σ.F :=
  ((frozen_steps hr hrel hs).2.2.2.1 c q κ hh).2 hm

/-- **`frozen_guards_constant` on C-5** (MC-T8′(f) corollary, state form): with every head of `VK`
frozen and owned by `pK` at a reachable σ₀, and no grant of σ₀ covering a head of `VK`, every
guard whose scope meets `VK` is present at a later state iff it is present at σ₀, and it is a
`self` guard. -/
theorem frozen_guards_constant5 {L : Logic5 Fm Qm} {σ₀ σ : State Fm Qm} (hr : Reachable L σ₀) {pK : Nat}
    {VK : List Nat} (hvk : ∀ h ∈ VK, ∃ s, Fact.rel h pK .frozen s ∈ σ₀.F)
    (hstrict : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ₀.F → ∀ h ∈ H, h ∉ VK)
    (hs : Steps L σ₀ σ) :
    ∀ c q g κ, (∃ h ∈ VK, h ∈ scope L κ) →
      (Fact.guard c q g κ ∈ σ.F ↔ Fact.guard c q g κ ∈ σ₀.F) ∧
      (Fact.guard c q g κ ∈ σ.F → g = SELF) := by
  intro c q g κ ⟨h, hV, hh⟩
  obtain ⟨s, hrel⟩ := hvk h hV
  have self0 : Fact.guard c q g κ ∈ σ₀.F → g = SELF := by
    intro hm
    rcases inv_consent hr c q g κ hm with ⟨hg, _⟩ | ⟨_, e, he, _, hsub⟩
    · exact hg
    · exact absurd hV (hstrict g e.a e.b e.H e.kind e.b0 e.b1 e.rev (grantOf_mem he) h (hsub h hh))
  have fwd : Fact.guard c q g κ ∈ σ.F → Fact.guard c q g κ ∈ σ₀.F := by
    intro hm
    rcases frozen_noninterference hr hrel hs c q g κ hm hh with ⟨_, h0⟩ | ⟨_, a, H, k, b0, b1, rev, hgr, hH⟩
    · exact h0
    · exact absurd hV (hstrict g a q H k b0 b1 rev hgr h hH)
  refine ⟨⟨fwd, fun hm => ?_⟩, fun hm => self0 (fwd hm)⟩
  have hg := self0 hm
  subst hg
  exact self_guard_persists5 hr hrel hs hh hm

end G

/-! ## Script runs and K-reachable runs are runs -/

theorem runC5_steps {L : Logic5 Fm Qm} {A : Alloc5 Fm Qm} {σ σ' : State Fm Qm} {κ : Commit5 Fm Qm}
    {outs : List (List (List Val))} {ms : List Nat} (h : runC5 L A σ κ = some (σ', outs, ms)) :
    Steps L σ σ' := by
  cases κ with
  | inv p o args w =>
    simp only [runC5] at h
    split at h
    · rename_i σ1 Z o1 hI
      cases h
      exact .tail (.refl _) (.inv p o args w _ _ _ hI)
    · cases h
  | mc p ops =>
    simp only [runC5] at h
    split at h
    · rename_i σ1 M hM
      cases h
      obtain ⟨-, -, -, rfl, -⟩ := G.metaCommitP_ok hM
      exact .tail (.refl _) (.mc p ops _ hM)
    · cases h

theorem Steps.trans5 {L : Logic5 Fm Qm} {a b c : State Fm Qm} (h1 : Steps L a b) (h2 : Steps L b c) :
    Steps L a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

theorem runScript5_steps {L : Logic5 Fm Qm} {A : Alloc5 Fm Qm} :
    ∀ (cs : List (Theta5 → Commit5 Fm Qm)) (σ : State Fm Qm) (θ θ' : Theta5) (σ' : State Fm Qm),
    runScript5 L A σ θ cs = some (θ', σ') → Steps L σ σ'
  | [], σ, θ, θ', σ', h => by
    simp only [runScript5, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact .refl _
  | c :: cs, σ, θ, θ', σ', h => by
    simp only [runScript5] at h
    split at h
    · rename_i σ1 o1 ms hc
      exact Steps.trans5 (runC5_steps hc) (runScript5_steps cs _ _ _ _ h)
    · cases h

theorem kreach5_steps {L : Logic5 Fm Qm} {A : Alloc5 Fm Qm} {allowed : State Fm Qm → Commit5 Fm Qm → Prop}
    {σ₀ σ : State Fm Qm} (h : KReach5 L A allowed σ₀ σ) : Steps L σ₀ σ := by
  induction h with
  | refl => exact .refl _
  | step _ _ hr ih => exact Steps.trans5 ih (runC5_steps hr)

theorem reachable_of_steps5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (h : Reachable L σ) (hs : Steps L σ σ') :
    Reachable L σ' := Steps.trans5 h hs

/-- **`frozen_guards_constant_acc` on C-5**: A0 with τ = frozen, ν = strict, reachable Γ, every
allocator's instantiation, every K-reachable state (any `allowed` relation). -/
theorem frozen_guards_constant_acc5 {S : Quintessence.C43.P2.Spec} {L : Logic5 Fm Qm} {K : TmplOp5 Fm Qm S}
    {Γ : State Fm Qm} (hΓ : Reachable L Γ) {A : Alloc5 Fm Qm} {θ : Theta5} {σ₀ : State Fm Qm}
    (hI : instantiate5 L Γ K.toTmpl5 A = some (θ, σ₀)) (h0 : K.A0_5 θ Γ σ₀ .frozen .strict)
    {allowed : State Fm Qm → Commit5 Fm Qm → Prop} {σ : State Fm Qm} (hσ : KReach5 L A allowed σ₀ σ) :
    ∀ c q g κ, (∃ h ∈ K.VK θ, h ∈ scope L κ) →
      (Fact.guard c q g κ ∈ σ.F ↔ Fact.guard c q g κ ∈ σ₀.F) ∧
      (Fact.guard c q g κ ∈ σ.F → g = SELF) :=
  G.frozen_guards_constant5 (reachable_of_steps5 hΓ (runScript5_steps K.script Γ [] θ σ₀ hI))
    (fun h hV => (h0.vk h hV).1) (fun g a b H k b0 b1 rev hm => h0.strictG rfl g a b H k b0 b1 rev hm)
    (kreach5_steps hσ)

theorem frozen_guards_constant_acc5₂ {S : Quintessence.C43.P2.Spec} {L : Logic5 Fm Qm} {K : TmplOp5 Fm Qm S}
    {Γ : State Fm Qm} (hΓ : Reachable L Γ) {A : Alloc5 Fm Qm} {θ : Theta5} {σ₀ : State Fm Qm}
    (hI : instantiate5 L Γ K.toTmpl5 A = some (θ, σ₀)) (h0 : K.A0_5 θ Γ σ₀ .frozen .strict)
    {allowed : State Fm Qm → Commit5 Fm Qm → Prop} {σ₁ σ₂ : State Fm Qm}
    (h1 : KReach5 L A allowed σ₀ σ₁) (h2 : KReach5 L A allowed σ₀ σ₂) :
    ∀ c q g κ, (∃ h ∈ K.VK θ, h ∈ scope L κ) →
      (Fact.guard c q g κ ∈ σ₁.F ↔ Fact.guard c q g κ ∈ σ₂.F) := fun c q g κ hk =>
  ((frozen_guards_constant_acc5 hΓ hI h0 h1 c q g κ hk).1).trans
    ((frozen_guards_constant_acc5 hΓ hI h0 h2 c q g κ hk).1).symm

/-! ## Non-vacuity on L₅/E₅ (needs FS-6 item 37) -/

namespace Vec

/-- `¬∃x. S7^post(x)`: the frozen head stays empty; `S7 = 1007` is a slot bound to `#(0,0)`. -/
def κS7 : Formula := .neg (.ex 0 .int (.rel (.post S7) [.var 0]))
/-- The same constraint with the head written as the literal 7. -/
def κ7 : Formula := .neg (.ex 0 .int (.rel (.post 7) [.var 0]))

/-- One batch: register the frozen head 7, install a `self` guard on it (placeholder inside the
constraint), register an owner head 9, grant on `{9}` only (strict for `{7}`). -/
def fgSetup : List (MetaOpP Formula Query) :=
  [.register [[.int]] .frozen, .installGuardS κS7 [(S7, .ph 0 0)] (.lit SELF), .register [[.int]] .owner,
   .grant 2 [.ph 2 0] .transition 100 0 true]

def σfg : St :=
  ⟨[.rel 7 1 .frozen [.int], .guard 8 1 SELF κ7, .rel 9 1 .owner [.int], .grant 10 1 2 [9] .transition 100 0 true],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

theorem fg_step5 : metaCommitP Lv genesis 1 fgSetup [7, 8, 9, 10] = .ok σfg [7, 8, 9, 10] := rfl
theorem σfg_reachable5 : Reachable Lv σfg := .tail (.refl _) (.mc 1 _ _ fg_step5)

/-- Without placeholders inside the constraint the same guard cannot be installed: in the
registering batch the literal 7 makes the mint list inadmissible; later, MO5 refuses it. -/
theorem frozen_self_guard_literal5 :
    metaCommitP Lv genesis 1 [.register [[.int]] .frozen, .installGuard κ7 (.lit SELF)] [7, 8] = .inadmissible ∧
    metaCommitP Lv ⟨[.rel 7 1 .frozen [.int]], [0, 1, 2, 3, 4, 5, 6, 7]⟩ 1 [.installGuard κ7 (.lit SELF)] [8] =
      .unauthorized 0 :=
  ⟨rfl, rfl⟩

/-- **Non-vacuity of B-T8f-cor on C-5/E₅**: the reachable `σfg` meets `frozen_guards_constant5`'s
hypotheses for `VK = {7}`, `pK = 1`, and has a guard whose scope meets `VK`; so along every later
run that guard stays, and no non-`self` guard on 7 ever appears. -/
theorem frozen_guards_constant_nonvacuous5 :
    Reachable Lv σfg ∧ (∀ h ∈ [7], ∃ s, Fact.rel h 1 .frozen s ∈ σfg.F) ∧
    (∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σfg.F → ∀ h ∈ H, h ∉ [7]) ∧
    Fact.guard 8 1 SELF κ7 ∈ σfg.F ∧ 7 ∈ scope Lv κ7 ∧
    ∀ σ, Steps Lv σfg σ → Fact.guard 8 1 SELF κ7 ∈ σ.F := by
  have hvk : ∀ h ∈ [7], ∃ s, Fact.rel h 1 .frozen s ∈ σfg.F := by
    intro h hh; simp only [List.mem_singleton] at hh; subst hh; exact ⟨[.int], by decide⟩
  have hst : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σfg.F → ∀ h ∈ H, h ∉ [7] := by
    intro g a b H k b0 b1 rev hm h hh
    simp only [σfg, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Fact.grant.injEq] at hm
    obtain ⟨-, -, -, rfl, -⟩ := hm
    simp only [List.mem_singleton] at hh ⊢; omega
  have hg : Fact.guard 8 1 SELF κ7 ∈ σfg.F := by decide
  have hsc : 7 ∈ scope Lv κ7 := by decide
  refine ⟨σfg_reachable5, hvk, hst, hg, hsc, fun σ hs => ?_⟩
  exact ((G.frozen_guards_constant5 σfg_reachable5 hvk hst hs 8 1 SELF κ7 ⟨7, by simp, hsc⟩).1).2 hg

end Vec

end Quintessence.C5
