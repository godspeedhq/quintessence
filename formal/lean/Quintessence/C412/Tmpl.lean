import Quintessence.C49.MachineL
import Quintessence.C47.Faith.Tmpl

/-!
# C-4.12: FS-14's A-clauses and K-reachability for **every logic `L`** (rows C-14-RUNS, -KR, -A2..A5)

Status: **Machine-checked.**

C47's `KReach_spec`, `A2_def`, `A3_def` (`A3ac`, `A3b`), `A4_def`, `A5_def` are about Model-C4.5's
`KReachR`/`A2R`/`A3`/`A4`/`A5R` over `invoke L0`/`evalQ`. F-022's parameterised definitions
`C49.KReachRL`, `C49.A2RL`, `C49.A3L`, `C49.A4L`, `C49.A5RL` take the logic `L`; here each spec
lemma is stated **for every `L`** (machine rule (b)), so in particular at `C48.L0C` (and at the
corrected-cost logic). `runs_KReachRL` records that the run class of `KReachRL L` is the
logic-free `C45.allowedCR` (whose cases are C47's `runs_frozen`, `runs_owner`, `runs_owner_ops`,
which read no formula evaluation) composed with `runCL L`. Instances at `L0C`: `*_L0C`.
-/

set_option linter.unusedVariables false

namespace Quintessence.C412.Tmpl

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C49 (KReachRL runCL A2RL A3L A4L A5RL)

/-- **C-14-KR for every logic**: K-reachability is the reflexive-transitive closure of
"one admitted commit, under A's choice, allowed in `Runs_τ`", on the machine over `L`. -/
theorem KReachL_spec (L : Logic Formula Query) (mr : MRun) (A : Allocator) (τ : Mode) (pK : Nat)
    (VK : List Nat) (σ₀ σ : St) :
    KReachRL L mr A τ pK VK σ₀ σ ↔
      Star (fun σ σ' => ∃ κ outs, C45.allowedCR τ pK VK A σ κ ∧ runCL L mr A σ κ = some (σ', outs)) σ₀ σ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | step _ ha hr ih => exact .tail ih ⟨_, _, ha, hr⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => obtain ⟨κ, outs, ha, hr⟩ := hs; exact .step ih ha hr

/-- **C-14-RUNS for every logic**: one `KReachRL L` step is a commit allowed by the logic-free
`C45.allowedCR` (`Runs_frozen`: every commit; `Runs_owner`: the resolved exclusions,
C47's `runs_owner`, `runs_owner_ops`) that `runCL L` admits under A's choice. -/
theorem runs_KReachRL (L : Logic Formula Query) (mr : MRun) (A : Allocator) (τ : Mode) (pK : Nat)
    (VK : List Nat) (σ₀ σ σ' : St) (κ : Commit) (outs : Outs) (h : KReachRL L mr A τ pK VK σ₀ σ)
    (ha : C45.allowedCR τ pK VK A σ κ) (hr : runCL L mr A σ κ = some (σ', outs)) :
    KReachRL L mr A τ pK VK σ₀ σ' := .step h ha hr

/-- `Runs_frozen` over every logic: every commit is allowed. -/
theorem runs_frozenL (L : Logic Formula Query) (mr : MRun) (A : Allocator) (pK : Nat) (VK : List Nat)
    (σ₀ σ σ' : St) (κ : Commit) (outs : Outs) (h : KReachRL L mr A .frozen pK VK σ₀ σ)
    (hr : runCL L mr A σ κ = some (σ', outs)) : KReachRL L mr A .frozen pK VK σ₀ σ' :=
  .step h (Quintessence.C47.Faith.runs_frozen pK VK A σ κ) hr

section Items
variable {S : P2.Spec} (K : Tmpl S) (L : Logic Formula Query)

/-- **C-14-A2 for every logic.** -/
theorem A2L_def (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) :
    A2RL K L θ mr A τ reach ↔
      ∀ σ, reach σ → ∀ κ σ' outs, C45.allowedCR τ K.pK (K.VKθ θ) A σ κ → runCL L mr A σ κ = some (σ', outs) →
        (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
        (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
          ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
            (K.IsTau θ κ o arg → OutEq ((K.decO o).runO outs) ret)) ∧
        (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg)) := Iff.rfl

/-- A3(a) with (c) over `L`, at one `σ, o, arg`. -/
def A3acL (θ : Theta) (ν : Nu) (σ : St) (o : S.Op) (arg : List Val) : Prop :=
  (∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) → ∀ p, prinOK S o arg p → ∀ zf,
    (∃ σ' Z outs, invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .ok σ' Z outs) ∨
    invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
    (ν = .upToVeto ∧ K.vetoByGrant θ σ (invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf))

/-- A3(b) over `L`. -/
def A3bL (θ : Theta) (σ : St) (o : S.Op) (arg : List Val) : Prop :=
  ∀ ℓ, S.ops o (K.alpha θ σ) arg (.fail ℓ) →
    (∀ p w zf, invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf = .inadmissible ∨
      K.lam o ℓ (invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf) ∨
      K.LamW (invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf)) ∧
    (∀ p zf, invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
      K.lam o ℓ (invoke L σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf))

/-- **C-14-A3 for every logic**: (a) with (c), and (b). -/
theorem A3L_def (θ : Theta) (ν : Nu) (reach : St → Prop) :
    A3L K L θ ν reach ↔ ∀ σ, reach σ → ∀ o arg, sortsMatch (S.argS o) arg = true →
      (∀ i ∈ argIds arg, i ∈ σ.alloc) → A3acL K L θ ν σ o arg ∧ A3bL K L θ σ o arg := Iff.rfl

/-- **C-14-A4 for every logic** (observers evaluated with `L.evalQ`; at `L0C`, `evalQC`). -/
theorem A4L_def (θ : Theta) (reach : St → Prop) :
    A4L K L θ reach ↔ ∀ σ, reach σ → ∀ q arg, sortsMatch (S.argQ q) arg = true →
      (∀ i ∈ argIds arg, i ∈ σ.alloc) →
      OutEq ((K.decQ q).runQ (L.evalQ (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ))
        (obsParams (K.inpQ q arg)))) (S.obs q (K.alpha θ σ) arg) := Iff.rfl

/-- **C-14-A5 for every logic.** -/
theorem A5L_def (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) :
    A5RL K L θ mr A τ reach ↔
      ∀ σ, reach σ → ∀ κ σ' outs, C45.allowedCR τ K.pK (K.VKθ θ) A σ κ → runCL L mr A σ κ = some (σ', outs) →
        ∀ e ∈ S.ents (K.alpha θ σ'), e ∉ S.ents (K.alpha θ σ) →
          ∃ o arg s' ret, K.rz θ σ κ = some (o, arg) ∧ S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧
            SEq s' (K.alpha θ σ') ∧ e ∈ S.ents s' := Iff.rfl

/-- At `L0C`, A4 reads the corrected query evaluator. -/
theorem A4L_L0C_def (θ : Theta) (reach : St → Prop) :
    A4L K L0C θ reach ↔ ∀ σ, reach σ → ∀ q arg, sortsMatch (S.argQ q) arg = true →
      (∀ i ∈ argIds arg, i ∈ σ.alloc) →
      OutEq ((K.decQ q).runQ (evalQC (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ))
        (obsParams (K.inpQ q arg)))) (S.obs q (K.alpha θ σ) arg) := Iff.rfl

end Items

end Quintessence.C412.Tmpl
