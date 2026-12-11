import Quintessence.C48.TCTransfer
import Quintessence.C45.Model
import Quintessence.C44.Gen

/-!
# M8-1: the Model-C4.5 machine parameterised by the logic, instantiated with `L0C` (C-4.9 obligation 2)

Status: **Definition + machine-checked (machine and generic invariants); transfer of the four
accommodations: open, reduced (see F-022 §2).**

Model-C4.5 is hard-wired to `L0` (`invoke L0` in `Step`, `runC`, `runScript`, `A3`;
`metaCommit5 L0` in `metaCommitR5`; `evalQ` in `A4`). Here every one of these places takes
the logic as a parameter:

* `metaCommitRL L`, `StepL L`, `StepsL L`, `ReachableL L` — FS-2.8's step relation over `L`;
  `stepL_L0_iff`, `reachableL_L0_iff`: at `L = L0` it **is** Model-C4.5's (`C45.Step`).
* `runCL`, `runScriptL`, `instantiateL`, `KReachRL`, `A2RL`, `A3L`, `A4L`, `A5RL`, `AccRL L` —
  FS-14's relation over `L` (A0, A1, T1, T2 and `Σ_S` are the specification's side and read
  no machine logic); `accRL_L0_iff`: at `L = L0` it is `AccR mrun5`.
* `L0C` (F-021) instantiates it: `StepC := StepL L0C`, `AccRC := AccRL L0C (metaCommitRL L0C)`.
* Generic invariants re-proved for `L0C` (re-check rule (4), first half): `stepL_stepG`
  maps every `StepL L` step into C44's logic-generic `StepG L`, so every C44 `…G` invariant
  holds on `L0C`-reachable states: `reachC_good` (Inv-META/UNIQ/CONSENT/ENT/GPG, …),
  `L0C_qsound` and `reachC_typed` (Inv-TYPE), `reachC_frozen` (frozen relations, seals and
  `self` guards over them are constant), `reachC_consent`.
* `Cex.l0c_admission_differs` — **the two machines differ on a reachable state**: from
  `σ_g`, principal 1 registers `V = 7`, then installs a `self` guard
  `[TC_{x,y} y = y](len("ab"), 5) ∧ ¬∃x. V(x)`; Model-C4.5 (`L0`) admits the commit,
  the corrected machine (`L0C`) refuses it with `install([0])`. So the `L0C` run class is
  not the `L0` run class, and the accommodation transfer is not a renaming.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C49

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C44 (StepG StepsG ReachG goodG_reachable typed_reachableG frozen_stepsG inv_consentG)

/-! ## The step relation over a logic -/

/-- **FS-6 meta-commit over `L`** (`metaCommitR5` with `L` for `L0`). -/
def metaCommitRL (L : Logic Formula Query) (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    MRes Formula Query :=
  if !admissibleMR σ ops M then .inadmissible else
  match resolveR ops M with
  | .error i => .unauthorized i
  | .ok ops' => Quintessence.C45.metaCommit5 L σ p ops'

theorem metaCommitRL_L0 : metaCommitRL L0 = Quintessence.C45.metaCommitR5 := rfl

/-- **FS-2.8 step over `L`.** -/
inductive StepL (L : Logic Formula Query) : St → St → Prop where
  | inv {σ σ'} (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
      (h : invoke L σ p o args w zf = .ok σ' Z outs) : StepL L σ σ'
  | mc {σ σ'} (p : Nat) (ops : List MetaOpR) (M : List Nat)
      (h : metaCommitRL L σ p ops M = .ok σ' M) : StepL L σ σ'

inductive StepsL (L : Logic Formula Query) : St → St → Prop where
  | refl (σ) : StepsL L σ σ
  | tail {σ σ' σ''} : StepsL L σ σ' → StepL L σ' σ'' → StepsL L σ σ''

def ReachableL (L : Logic Formula Query) (σ : St) : Prop := StepsL L genesis σ

theorem stepL_L0_iff {σ σ' : St} : StepL L0 σ σ' ↔ Quintessence.C45.Step σ σ' := by
  constructor
  · rintro (⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩)
    · exact .inv p o args w zf Z outs h
    · exact .mc p ops M h
  · rintro (⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩)
    · exact .inv p o args w zf Z outs h
    · exact .mc p ops M h

theorem stepsL_L0_iff {σ σ' : St} : StepsL L0 σ σ' ↔ Quintessence.C45.Steps σ σ' := by
  constructor
  · intro h; induction h with
    | refl => exact .refl _
    | tail _ s ih => exact .tail ih (stepL_L0_iff.1 s)
  · intro h; induction h with
    | refl => exact .refl _
    | tail _ s ih => exact .tail ih (stepL_L0_iff.2 s)

theorem reachableL_L0_iff {σ : St} : ReachableL L0 σ ↔ Quintessence.C45.Reachable σ := stepsL_L0_iff

/-- Every `StepL L` step is a step of C44's logic-generic `StepG L`. -/
theorem stepL_stepG {L : Logic Formula Query} {σ σ' : St} (h : StepL L σ σ') : StepG L σ σ' := by
  cases h with
  | inv p o args w zf Z outs h => exact .inv p o args w zf Z outs h
  | mc p ops M h =>
    unfold metaCommitRL at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i ops' _
        rw [Quintessence.C45.metaCommit5_eq] at h
        exact .mc p ops' _ (Quintessence.C45.liftIdx_ok.1 h)

theorem stepsL_stepsG {L : Logic Formula Query} {σ σ' : St} (h : StepsL L σ σ') : StepsG L σ σ' := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (stepL_stepG s)

theorem reachL_reachG {L : Logic Formula Query} {σ : St} (h : ReachableL L σ) : ReachG L σ := stepsL_stepsG h

/-! ## FS-14 over a logic -/

/-- `runC` over `L`. -/
def runCL (L : Logic Formula Query) (mr : MRun) (A : Allocator) (σ : St) : Commit → Option (St × Outs)
  | .inv p o args w => match invoke L σ p o args w (A.inv σ p o args w) with
    | .ok σ' _ outs => some (σ', outs)
    | _ => none
  | .mc p ops => match mr σ p ops (A.mc σ p ops) with
    | .ok σ' _ => some (σ', [])
    | _ => none

theorem runCL_L0 : runCL L0 = runC := rfl

/-- FS-11.1 script run over `L`. -/
def runScriptL (L : Logic Formula Query) (mr : MRun) (A : Allocator) (slots : List (Nat × Nat × Nat)) :
    St → Theta → List SCommit → Option (Theta × St)
  | σ, θ, [] => some (θ, σ)
  | σ, θ, c :: cs =>
    if !slotsOK slots θ c.idents then none else
    match SCommit.ren (instS slots θ) c with
    | .mc p ops => match mr σ p ops (A.mc σ p ops) with
      | .ok σ' M => runScriptL L mr A slots σ' (θ ++ [M.map some]) cs
      | _ => none
    | .inv p o args w => match invoke L σ p o args w (A.inv σ p o args w) with
      | .ok σ' Z _ =>
        runScriptL L mr A slots σ' (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
      | _ => none

theorem runScriptL_L0 (mr : MRun) (A : Allocator) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (σ : St) (θ : Theta), runScriptL L0 mr A slots σ θ cs = runScript mr A slots σ θ cs := by
  intro cs
  induction cs with
  | nil => intro σ θ; rfl
  | cons c cs ih =>
    intro σ θ
    simp only [runScriptL, runScript]
    cases slotsOK slots θ c.idents
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      cases SCommit.ren (instS slots θ) c with
      | mc p ops => simp only [ih]; split <;> rename_i h <;> simp only [h]
      | inv p o args w => simp only [ih]; split <;> rename_i h <;> simp only [h]

def instantiateL {S : P2.Spec} (L : Logic Formula Query) (mr : MRun) (Γ : St) (K : Tmpl S) (A : Allocator) :
    Option (Theta × St) :=
  runScriptL L mr A K.slots Γ [] K.script

theorem instantiateL_L0 {S : P2.Spec} (mr : MRun) (Γ : St) (K : Tmpl S) (A : Allocator) :
    instantiateL L0 mr Γ K A = instantiate mr Γ K A := runScriptL_L0 mr A K.slots K.script Γ []

inductive KReachRL (L : Logic Formula Query) (mr : MRun) (A : Allocator) (τ : Mode) (pK : Nat) (VK : List Nat)
    (σ₀ : St) : St → Prop
  | refl : KReachRL L mr A τ pK VK σ₀ σ₀
  | step {σ σ' : St} {κ : Commit} {outs : Outs} : KReachRL L mr A τ pK VK σ₀ σ →
      Quintessence.C45.allowedCR τ pK VK A σ κ → runCL L mr A σ κ = some (σ', outs) → KReachRL L mr A τ pK VK σ₀ σ'

theorem kreachRL_L0_iff {mr : MRun} {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {σ₀ σ : St} :
    KReachRL L0 mr A τ pK VK σ₀ σ ↔ Quintessence.C45.KReachR mr A τ pK VK σ₀ σ := by
  constructor
  · intro h; induction h with
    | refl => exact .refl
    | step _ ha hr ih => exact .step ih ha hr
  · intro h; induction h with
    | refl => exact .refl
    | step _ ha hr ih => exact .step ih ha hr

section Conds
variable {S : P2.Spec} (K : Tmpl S) (L : Logic Formula Query)

def A2RL (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, Quintessence.C45.allowedCR τ K.pK (K.VKθ θ) A σ κ → runCL L mr A σ κ = some (σ', outs) →
    (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
    (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
        (K.IsTau θ κ o arg → OutEq ((K.decO o).runO outs) ret)) ∧
    (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg))

def A3L (θ : Theta) (ν : Nu) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ o arg, sortsMatch (S.argS o) arg = true → (∀ i ∈ argIds arg, i ∈ σ.alloc) →
    ((∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) → ∀ p, prinOK S o arg p → ∀ zf,
      (∃ σ' Z outs, invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .ok σ' Z outs) ∨
      invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
      (ν = .upToVeto ∧
        K.vetoByGrant θ σ (invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf))) ∧
    (∀ ℓ, S.ops o (K.alpha θ σ) arg (.fail ℓ) →
      (∀ p w zf, invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf = .inadmissible ∨
        K.lam o ℓ (invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf) ∨
        K.LamW (invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf)) ∧
      (∀ p zf, invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
        K.lam o ℓ (invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf)))

def A4L (θ : Theta) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ q arg, sortsMatch (S.argQ q) arg = true → (∀ i ∈ argIds arg, i ∈ σ.alloc) →
    OutEq ((K.decQ q).runQ (L.evalQ (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ))
      (obsParams (K.inpQ q arg)))) (S.obs q (K.alpha θ σ) arg)

def A5RL (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, Quintessence.C45.allowedCR τ K.pK (K.VKθ θ) A σ κ → runCL L mr A σ κ = some (σ', outs) →
    ∀ e ∈ S.ents (K.alpha θ σ'), e ∉ S.ents (K.alpha θ σ) →
      ∃ o arg s' ret, K.rz θ σ κ = some (o, arg) ∧ S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧
        SEq s' (K.alpha θ σ') ∧ e ∈ S.ents s'

end Conds

/-- **FS-14's relation over a logic `L`** (machine side over `L`; A0, A1, T1, T2 as in `AccR`). -/
def AccRL (L : Logic Formula Query) (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ K : Tmpl S, ∀ A : Allocator, AdmAlloc A →
    ∃ θ σ₀, instantiateL L mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3L K L θ ν (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4L K L θ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A5RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

/-- **At `L = L0` the parameterised relation is Model-C4.5's `AccR`.** -/
theorem accRL_L0_iff {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} :
    AccRL L0 (metaCommitRL L0) τ κ ν Γ S ↔ Quintessence.C45.AccR Quintessence.C45.mrun5 τ κ ν Γ S := by
  have e : ∀ A τ pK VK σ₀, KReachRL L0 (metaCommitRL L0) A τ pK VK σ₀ =
      Quintessence.C45.KReachR Quintessence.C45.mrun5 A τ pK VK σ₀ :=
    fun _ _ _ _ _ => funext fun _ => propext kreachRL_L0_iff
  unfold AccRL Quintessence.C45.AccR
  simp only [e, instantiateL_L0]
  rfl

/-! ## The corrected machine -/

/-- **M8-1's machine**: Model-C4.5 over the corrected logic `L0C`. -/
abbrev StepC := StepL L0C
abbrev ReachableC := ReachableL L0C
/-- **FS-14's relation on the corrected machine.** -/
abbrev AccRC := AccRL L0C (metaCommitRL L0C)

/-- `L0C` is sort-sound for queries (the corrected TC only filters). -/
theorem L0C_qsound : QSound L0C := by
  intro asig q ss S P hO hA hp t ht
  simp only [L0C, L0, Query.outSorts] at hO
  split at hO
  · rename_i hnd
    simp only [L0C, evalQC, List.mem_filter, List.mem_map] at ht
    obtain ⟨⟨a, ⟨ha, _⟩, rfl⟩, hnb⟩ := ht
    exact mapM_sound (fun u s hs hb => term_sound hnd hA hp ha u s hs hb) q.out ss hO hnb
  · cases hO

/-- **Core invariants on the corrected machine** (Inv-META, Inv-UNIQ, Inv-CONSENT, Inv-ENT,
Inv-GPG, liveness, … : C44's `Good`). -/
theorem reachC_good {σ : St} (h : ReachableC σ) : Good L0C σ.F σ.alloc := goodG_reachable (reachL_reachG h)

/-- **Inv-TYPE on the corrected machine.** -/
theorem reachC_typed {σ : St} (h : ReachableC σ) : Typed σ.F := typed_reachableG L0C_qsound (reachL_reachG h)

/-- **Inv-CONSENT on the corrected machine.** -/
theorem reachC_consent {σ : St} (h : ReachableC σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      (g = SELF ∧ ∀ x ∈ scope L0C κ, owns σ.F q x = true) ∨
      (g ≠ SELF ∧ ∃ e : GrantP, grantOf σ.F g = some e ∧ e.b = q ∧ ∀ x ∈ scope L0C κ, x ∈ e.H) :=
  inv_consentG (reachL_reachG h)

/-- **Frozen relations on the corrected machine**: the relation, its seals and the `self`
guards over it are constant along every run (the frame half of MC-T8′ over `L0C`). -/
theorem reachC_frozen {σ σ1 : St} (hr : ReachableC σ) {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ.F) (h1 : StepsL L0C σ σ1) :
    Fact.rel h a .frozen s ∈ σ1.F ∧ (∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F) ∧
      (∀ c q code, h ∈ scope L0C code → (Fact.guard c q SELF code ∈ σ1.F ↔ Fact.guard c q SELF code ∈ σ.F)) :=
  let ⟨_, h2, h3, h4, _⟩ := frozen_stepsG (reachL_reachG hr) hrel (stepsL_stepsG h1)
  ⟨h2, h3, h4⟩

/-! ## The corrected machine is a different machine -/

namespace Cex

/-- `[TC_{x,y} y = y](len("ab"), 5)` (F-018's start-outside-`D` formula). -/
def tcOut : Formula :=
  .tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.len (.const (.str [97, 98]))] [.const (.int 5)]

/-- A `self` constraint over `V = 7`: `tcOut ∧ ¬∃x. V(x)`. -/
def gTC : Formula := .conj tcOut (.neg (.ex 0 .ident (.rel (.pre 7) [.var 0])))

def sV : St := ⟨[.rel 7 1 .owner [.ident]], genesisIds ++ [7]⟩

/-- **The admission of one commit at a reachable state differs between `L0` and `L0C`.**
`sV` is reachable on both machines (principal 1 registers `V = 7`). Installing the `self`
guard `gTC` passes the installation check under `L0` (`tcOut` is true there) and fails it
under `L0C` (`tcOut` is false: the start `2 ∉ D_Int`). -/
theorem l0c_admission_differs :
    metaCommitRL L0 genesis 1 [.base (.register [[.ident]] .owner)] [7] = .ok sV [7] ∧
    metaCommitRL L0C genesis 1 [.base (.register [[.ident]] .owner)] [7] = .ok sV [7] ∧
    metaCommitRL L0 sV 1 [.base (.installGuard gTC (.lit SELF))] [8] =
      .ok ⟨sV.F ++ [.guard 8 1 SELF gTC], sV.alloc ++ [8]⟩ [8] ∧
    metaCommitRL L0C sV 1 [.base (.installGuard gTC (.lit SELF))] [8] = .install [0] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem sV_reachable : ReachableL L0 sV ∧ ReachableC sV :=
  ⟨.tail (.refl _) (.mc 1 _ _ l0c_admission_differs.1), .tail (.refl _) (.mc 1 _ _ l0c_admission_differs.2.1)⟩

end Cex

end Quintessence.C49
