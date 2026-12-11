import Quintessence.C412.CoreInv
import Quintessence.C47.Faith.Tmpl
import Quintessence.C43.Frame
import Quintessence.C43.Checks

/-!
# C-4.12, §4.3 item 27 (part 3): FS-6's install label, instantiation, fuel exhaustion, MC-T5(a), MC-T25

Status: **Machine-checked.**

For every logic `L` (machine rule (b)):
* `metaCommitRL_install_iffL` — C-6-IC (C45 `metaCommitR5_install_iff`): `metaCommitRL L` returns
  `install(I)` iff the batch is admissible, resolves to `ops′`, the resolved `metaCommit L`
  returns `install(C)`, and `I = guardIdx C 0 ops′` (operation indices).
* `instantiateL_spec` — C-11.1-INST (C47 `instantiate_spec`) for `C49.instantiateL L`.
* `fuel_exhaustionL` — MC-T14′(c) (C43 `fuel_exhaustion`) for `invoke L`, charging `L.cost`.

For the corrected evaluator:
* `frameC` — MC-T5(a) (C43 `frame`) for `evalC` (and `costU`, L0C's cost).
* `eval_total_illsortedC`, `atom_illsorted_falseDC` — MC-T25(a), (b) for `evalC` / `evalDC`.
* `Cex.p9_checksC` — the P9 vector re-run with `evalC`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412

open Quintessence.C43 hiding Step Steps Reachable BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf
  invoke_core zsOf outsOf
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C49 (metaCommitRL runScriptL instantiateL)

section Generic
variable {L : Logic Formula Query}

/-- **C-6-IC for every logic.** -/
theorem metaCommitRL_install_iffL {σ : St} {p : Nat} {ops : List MetaOpR} {M : List Nat} {I : List Nat} :
    metaCommitRL L σ p ops M = .install I ↔
      ∃ ops' C, admissibleMR σ ops M = true ∧ resolveR ops M = .ok ops' ∧
        metaCommit L σ p ops' = .install C ∧ I = Quintessence.C45.guardIdx C 0 ops' := by
  unfold metaCommitRL
  cases hadm : admissibleMR σ ops M
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hr : resolveR ops M with
    | error i => simp
    | ok ops' =>
      simp only [Except.ok.injEq, exists_and_left, exists_eq_left']
      rw [Quintessence.C45.metaCommit5_eq]
      cases metaCommit L σ p ops' <;> simp [Quintessence.C45.liftIdx, eq_comm]

/-- **C-11.1-INST for every logic**: `instantiateL L` runs the script with `runScriptL L`, whose
two clauses are FS-11.1's. -/
theorem instantiateL_spec {S : P2.Spec} (mr : MRun) (Γ : St) (K : Tmpl S) (A : Allocator) :
    instantiateL L mr Γ K A = runScriptL L mr A K.slots Γ [] K.script ∧
    (∀ σ θ, runScriptL L mr A K.slots σ θ [] = some (θ, σ)) ∧
    (∀ σ θ c cs, runScriptL L mr A K.slots σ θ (c :: cs) =
      if !slotsOK K.slots θ c.idents then none else
      match SCommit.ren (instS K.slots θ) c with
      | .mc p ops => match mr σ p ops (A.mc σ p ops) with
        | .ok σ' M => runScriptL L mr A K.slots σ' (θ ++ [M.map some]) cs
        | _ => none
      | .inv p o args w => match invoke L σ p o args w (A.inv σ p o args w) with
        | .ok σ' Z _ => runScriptL L mr A K.slots σ' (θ ++ [clauseIds Z (((findOp σ.F o).map
            (fun c => c.N.length)).getD 0)]) cs
        | _ => none) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **MC-T14′(c) (`fuel_exhaustion`) for every logic.** -/
theorem fuel_exhaustionL {σ : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h2 : wellShaped code args w = true)
    (h3 : tooBig code σ.F args w = false)
    (h4 : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true)
    (h5 : firstFail L code.G (progS σ.F code.Rd) (P0ofL p args w) = none)
    (h6 : admissible L σ (litsI o args w) (zsOfL L code p args w zf σ.F) = true)
    (h7 : HOfL L code p o args w zf σ.F = []) (h8 : IOfL L code p args w zf σ.F = [])
    {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF)
    (ht : touches (scope L κ) (dmOfL L code p args w zf σ.F ++ dpOfL L code p args w zf σ.F) = true)
    (hc : fuel σ.F g (deltaC (scope L κ) (dmOfL L code p args w zf σ.F) (dpOfL L code p args w zf σ.F)) <
      L.cost κ (conS σ.F (FpOfL L code p args w zf σ.F) (dmOfL L code p args w zf σ.F)
        (dpOfL L code p args w zf σ.F)) (conParams p o)) :
    ∃ B V, invoke L σ p o args w zf = .veto B V ∧ c ∈ B := by
  have hB : c ∈ BOfL L code p o args w zf σ.F := by
    unfold BOfL
    refine mem_vetoB.2 ⟨q, g, κ, hm, ht, ?_⟩
    simp only [budgetHit, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hg, hc⟩
  have hne : BOfL L code p o args w zf σ.F ≠ [] := fun h => by rw [h] at hB; cases hB
  refine ⟨BOfL L code p o args w zf σ.F, VOfL L code p o args w zf σ.F, ?_, hB⟩
  rw [invoke_coreL L code p o args w zf σ hop]
  simp [core9, h2, h3, h4, h5, h6, h7, h8, hne]

end Generic

/-! ## The corrected evaluator -/

/-- **MC-T5(a) / FS-9.1 (Frame) for `evalC`** (and `costU`, the cost of `L0C`). -/
theorem frameC {F F' : List FactL} (φ : Formula)
    (hu : ∀ x ∈ φ.refs.map Ref.head, ∀ vs, Fact.user x vs ∈ F ↔ Fact.user x vs ∈ F')
    (P : Params) (u : Nat) :
    evalC φ (stS F') P = evalC φ (stS F) P ∧ costU u φ (stS F') P = costU u φ (stS F) P :=
  Quintessence.C411.evalC_congr (fun r hr => rows_seteq (hu r.head (List.mem_map_of_mem hr))) (PRel.refl P) u

/-- **MC-T25(a) for `evalC`.** -/
theorem eval_total_illsortedC (φ : Formula) (S : Struct) (P : Params) (u : Nat) :
    (∃ b, evalC φ S P = b) ∧ (∃ n, costU u φ S P = n) := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **MC-T25(b) for `evalDC`.** -/
theorem atom_illsorted_falseDC {D : List Val} {N : Nat} {S : Struct} {P : Params} {r : Ref}
    {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)} {ss : List Srt}
    (hS : ∀ t ∈ S r, sortsMatch ss t = true) (hbad : sortsMatch ss (ts.map (evalT P env)) = false) :
    evalDC D N S P (.rel r ts) env ρ = false := by
  simp only [evalDC, atomIn, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (fun hm => by rw [hS _ hm] at hbad; cases hbad)

namespace Cex

open Quintessence.C43.Cex (p9F)

/-- **`Cex.p9_checks` with `evalC`.** -/
theorem p9_checksC :
    evalT (conParams 1 0) env0 (.len (.const (.int 5))) = .bot ∧
    evalC (.lt (.const (.int 1)) (.const (.bool true))) (stS p9F) (conParams 1 0) = false ∧
    evalC (.rel (.post 7) [.const (.int 5)]) (stS p9F) (conParams 1 0) = false ∧
    evalC (.rel (.post 7) [.const (.str [104])]) (stS p9F) (conParams 1 0) = true := by
  decide

end Cex

end Quintessence.C412
