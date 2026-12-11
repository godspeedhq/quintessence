import Quintessence.C410.Machine
import Quintessence.C45.Core

/-!
# C-4.10: which core theorems hold verbatim on the corrected machine (F-023 §3)

Status: **Machine-checked.**

* `metaCommit_congr_noGuard`, `metaCommitRL_congr_noGuard`: a batch that installs no guard has
  the same result on both machines (only `installFails` reads `eval`). Hence the MC-T7/MC-T9′
  statements, which are about `[revoke g]` and `[removeGuard c]` commits, hold **verbatim** on
  the corrected machine: `sovereigntyC`, `removal_admittedC`, `removal_by_grantorC`.
* `Cex.inv_state_fails_C` — **Inv-STATE as stated (`eval`) is false on the corrected machine.**
  From `sV` (reachable on both machines, F-022), principal 1 installs the `self` state
  constraint `κs := ¬tcOut ∧ ¬∃x. V′(x)`. The corrected machine admits it (`evalC tcOut = false`),
  Model-C4.5 refuses it (`install([0])`), and on the resulting `L0C`-reachable state
  `eval κs (idS F) (metaParams 1) = false` while `evalC κs … = true`. So C44/C45's `inv_state`,
  `inv_state_holds`, `inv_state_holds'` do not transfer verbatim: on the corrected machine the
  invariant must be read with the corrected evaluator. Its TC-agreeing instance is proved
  (`C410.Acc2.inv_state_agree`, used by the `K_tb`/`K_gr`/`K_tr` ports).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C410

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C48
open Quintessence.C49 (metaCommitRL ReachableL)

/-! ## Guard-free batches -/

theorem metaCommit_congr_noGuard {σ : St} {p : Nat} {ops : List (MetaOp Formula Query)}
    (h : ∀ op ∈ ops, Quintessence.C45.opGuards op = []) : metaCommit L0C σ p ops = metaCommit L0 σ p ops := by
  apply metaCommit_congr
  intro ws hws e he
  rw [Quintessence.C45.applyOps_newGuards hws] at he
  simp only [List.nil_append, List.mem_flatMap] at he
  obtain ⟨op, hop, he⟩ := he
  rw [h op hop] at he
  cases he

theorem metaCommitRL_congr_noGuard {σ : St} {p : Nat} {ops : List MetaOpR} {M : List Nat}
    {ops' : List (MetaOp Formula Query)} (hres : resolveR ops M = .ok ops')
    (h : ∀ op ∈ ops', Quintessence.C45.opGuards op = []) :
    metaCommitRL L0C σ p ops M = metaCommitRL L0 σ p ops M := by
  unfold metaCommitRL
  rw [hres]
  simp only [Quintessence.C45.metaCommit5_eq, metaCommit_congr_noGuard h]

theorem revoke_C (σ : St) (p g : Nat) :
    metaCommitRL L0C σ p [.base (.revoke (.lit g))] [] = Quintessence.C45.metaCommitR5 σ p [.base (.revoke (.lit g))] [] :=
  metaCommitRL_congr_noGuard rfl (by intro op hop; simp only [List.mem_singleton] at hop; subst hop; rfl)

theorem removeGuard_C (σ : St) (p c : Nat) :
    metaCommitRL L0C σ p [.base (.removeGuard (.lit c))] [] =
      Quintessence.C45.metaCommitR5 σ p [.base (.removeGuard (.lit c))] [] :=
  metaCommitRL_congr_noGuard rfl (by intro op hop; simp only [List.mem_singleton] at hop; subst hop; rfl)

/-- **MC-T7 (sovereignty) on the corrected machine**, verbatim. -/
theorem sovereigntyC (σ : St) {g : Nat} {e : GrantP}
    (hg : grantOf σ.F g = some e) (hrev : e.rev = true) :
    ∃ σ', metaCommitRL L0C σ e.a [.base (.revoke (.lit g))] [] = .ok σ' [] ∧
      (∀ c q κ, Fact.guard c q g κ ∉ σ'.F) ∧
      (∀ a' b' H' k' b0' b1' rev', Fact.grant g a' b' H' k' b0' b1' rev' ∉ σ'.F) ∧
      (∀ f ∈ σ.F, f ∉ σ'.F → (∃ a' b' H' k' b0' b1' rev', f = .grant g a' b' H' k' b0' b1' rev') ∨
        ∃ c q κ, f = .guard c q g κ) ∧
      (∀ f ∈ σ'.F, f ∈ σ.F) ∧
      σ'.alloc = σ.alloc := by
  obtain ⟨σ', h1, _, h2, h3, h4, h5, h6⟩ := Quintessence.C45.sovereignty σ hg hrev
  exact ⟨σ', by rw [revoke_C]; exact h1, h2, h3, h4, h5, h6⟩

/-- **MC-T9′ (removal admitted) on the corrected machine**, verbatim. -/
theorem removal_admittedC (σ : St) {c q g : Nat} {κ : Formula}
    (hf : guardOf σ.F c = some (q, g, κ))
    (hok : g ≠ SELF ∨ ∀ x ∈ scope L0 κ, hasMode σ.F x .frozen = false) :
    metaCommitRL L0C σ q [.base (.removeGuard (.lit c))] [] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] := by
  rw [removeGuard_C]; exact Quintessence.C45.removal_admitted σ hf hok

theorem removal_by_grantorC (σ : St) {c q g p : Nat} {κ : Formula}
    (hf : guardOf σ.F c = some (q, g, κ)) (hg : g ≠ SELF) {e : GrantP} (he : grantOf σ.F g = some e)
    (hrev : e.rev = true) {x : Nat} (hx : x ∈ scope L0 κ) (hxH : x ∈ e.H) (hown : owns σ.F p x = true) :
    metaCommitRL L0C σ p [.base (.removeGuard (.lit c))] [] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] := by
  rw [removeGuard_C]; exact Quintessence.C45.removal_by_grantor σ hf hg he hrev hx hxH hown

theorem no_orphaned_veto {σ : St} (h : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → g ≠ SELF → (grantOf σ.F g).isSome :=
  Quintessence.C44.no_orphaned_vetoG (reach_reachG h)

theorem inv_gpg {σ : St} (h : Reachable σ) :
    ∀ c q g κ c' q' κ', Fact.guard c q g κ ∈ σ.F → Fact.guard c' q' g κ' ∈ σ.F → g ≠ SELF →
      c = c' ∧ q = q' ∧ κ = κ' :=
  (good_of_reach h).gpg

theorem no_resurrection {σ σ' : St} (hr : Reachable σ) (h : Steps σ σ') {i : Nat} (ha : i ∈ σ.alloc)
    (hg : i ∉ genesisIds) (hl : i ∉ live L0 σ.F) : i ∉ live L0 σ'.F := by
  rw [← live_L0C] at hl ⊢
  exact Quintessence.C44.no_resurrectionG (reach_reachG hr) (steps_stepsG h) ha hg hl

/-! ## Inv-STATE, as stated, fails on the corrected machine -/

namespace Cex

/-- `¬tcOut ∧ ¬∃x. V′(x)` over `V = 7` (post-state reference): a state constraint. -/
def κs : Formula := .conj (.neg Quintessence.C49.Cex.tcOut) (.neg (.ex 0 .ident (.rel (.post 7) [.var 0])))

def sS : St := ⟨Quintessence.C49.Cex.sV.F ++ [.guard 8 1 SELF κs], Quintessence.C49.Cex.sV.alloc ++ [8]⟩

theorem κs_admission :
    metaCommitRL L0C Quintessence.C49.Cex.sV 1 [.base (.installGuard κs (.lit SELF))] [8] = .ok sS [8] ∧
    metaCommitRL L0 Quintessence.C49.Cex.sV 1 [.base (.installGuard κs (.lit SELF))] [8] = .install [0] := by
  refine ⟨rfl, rfl⟩

theorem sS_reachableC : Reachable sS :=
  Quintessence.C49.StepsL.tail Quintessence.C49.Cex.sV_reachable.2 (.mc 1 _ _ κs_admission.1)

theorem κs_facts : κs.stateC = true ∧ eval κs (idS sS.F) (metaParams 1) = false ∧
    evalC κs (idS sS.F) (metaParams 1) = true := by
  refine ⟨rfl, rfl, rfl⟩

/-- **Inv-STATE (C44/C45 `inv_state`, stated with `eval`) is false on the corrected machine.** -/
theorem inv_state_fails_C :
    ¬ ∀ σ : St, Reachable σ → ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      eval κ (idS σ.F) (metaParams q) = true := by
  intro h
  have := h sS sS_reachableC 8 1 SELF κs (by simp [sS]) κs_facts.1
  rw [κs_facts.2.1] at this
  cases this

end Cex

end Quintessence.C410
