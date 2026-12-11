import Quintessence.C49.GradeObs

/-!
# U-2: the coop driver commit at `m = 0` (FS-12.12 / [Fix] 20; R8 U-2)

Status: **Machine-checked.**

FS-12.12 gives the coop driver commit as `register([[Bool]] × m, owner)`, `m` the number of
distinct `fresh(k)` of the S-run. For `S_KV`, `m = 0`. MO1 requires `k ≥ 1`, and Lean's
`register` requires `rs ≠ []`.

* `driver_zero_fails` — **the clause as written is ill-defined at `m = 0`**: for every
  state, principal and mint list, `metaCommitR5 σ p (driverScript 0) M` is never `ok`
  (R8 U-2, now machine-checked).
* `driver_zero_unauthorized` — concretely it is `unauthorized(0)` at `σ₀` of `K_map`.
* Repair (minimal, as R8 E2 proposes): `driverCommit m := if m = 0 then none else some
  (driverScript m)` — "if `m ≥ 1`, the first event is the driver commit; if `m = 0` there
  is no driver commit". `hostStart K m` is the state the honest events start from.
* `driver_pos_ok` — consistency with Lean's `register` for `m ≥ 1`: on `K_map`'s `σ₀`, with a fresh mint list of length `m`, the driver commit by a
  principal `p_D` is admitted and registers exactly `m` owner-mode `[bool]` relations
  owned by `p_D` (kernel-checked for `m = 1, 2` at `σ0 7 8 9 10`; the general `m ≥ 1`
  case is not stated here).
* `skv_first_event_defined` — for `S_KV` (`m = 0`), `hostStart` is `σ₀`, and **the first
  event of every non-empty coop S-run is defined**: it is the honest event for `ρ`'s first
  step, which is realised (`coopStep … = (σ₁, true)`), for every allocator choice with
  FS-0's side conditions.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Quintessence.C49
open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc
open Quintessence.C45Cost
open Quintessence.C47Cost

/-- **The clause as written is ill-defined at `m = 0`**: `register([], owner)` is never
admitted, whatever the state, principal or mint list. -/
theorem driver_zero_fails (σ : St) (p : Nat) (M : List Nat) (σ' : St) (M' : List Nat) :
    Quintessence.C45.metaCommitR5 σ p (driverScript 0) M ≠ .ok σ' M' := by
  intro h
  have h1 := Quintessence.C45.metaCommitR5_ok_iff.1 h
  obtain ⟨ops', hres, hmc, _, hadm⟩ := metaCommitR_ok h1
  have hl : M.length = 0 := by
    have := hadm; simp only [admissibleMR, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [driverScript, MetaOpR.nMints, MetaOpP.nMints] using this.2
  have hM : M = [] := List.eq_nil_of_length_eq_zero hl
  subst hM
  have hops : ops' = [.register [] [] .owner] := by
    have : resolveR (driverScript 0) [] = .ok [.register [] [] .owner] := rfl
    rw [this] at hres; cases hres; rfl
  subst hops
  obtain ⟨ws, hap, _⟩ := metaCommit_ok hmc
  simp [applyOps, applyOp] at hap

/-- At `K_map`'s `σ₀` the response is `unauthorized(0)` (operation 0 fails MO1). -/
theorem driver_zero_unauthorized :
    Quintessence.C45.metaCommitR5 (σ0 7 8 9 10) 3 (driverScript 0) [] = .unauthorized 0 := rfl

/-- **Repaired driver commit** (R8 E2): none at `m = 0`. -/
def driverCommit (m : Nat) : Option (List MetaOpR) := if m = 0 then none else some (driverScript m)

/-- The state the honest events of the coop run start from: `σ₀`, after the driver
commit by `p_D` with mint list `M` if there is one. `none` if the driver commit fails. -/
def hostStart (K : CoopT) (pD m : Nat) (M : List Nat) : Option St :=
  match driverCommit m with
  | none => some K.σ₀
  | some ops => match Quintessence.C45.metaCommitR5 K.σ₀ pD ops M with
    | .ok σ' _ => some σ'
    | _ => none

theorem driverCommit_zero : driverCommit 0 = none := rfl

theorem driverCommit_pos {m : Nat} (h : m ≠ 0) : driverCommit m = some (driverScript m) := by
  simp [driverCommit, h]

/-- `m ≥ 1`, concretely: at `K_map`'s `σ₀`, the driver commit with a fresh mint list is
admitted and registers the fresh relations, owned by `p_D = 3`, mode `owner`. -/
theorem driver_pos_ok :
    Quintessence.C45.metaCommitR5 (σ0 7 8 9 10) 3 (driverScript 1) [11] =
      .ok ⟨(σ0 7 8 9 10).F ++ [.rel 11 3 .owner [.bool]], (σ0 7 8 9 10).alloc ++ [11]⟩ [11] ∧
    Quintessence.C45.metaCommitR5 (σ0 7 8 9 10) 3 (driverScript 2) [11, 12] =
      .ok ⟨(σ0 7 8 9 10).F ++ [.rel 11 3 .owner [.bool], .rel 12 3 .owner [.bool]],
        (σ0 7 8 9 10).alloc ++ [11, 12]⟩ [11, 12] := by
  constructor <;> rfl

/-- **First event at `m = 0` is defined** (`S_KV`): with the repaired driver commit the
honest events start at `σ₀`, and for every allocator choice satisfying FS-0's side
conditions and every `S_KV` step `s`, the first event `coopStep K σ₀ s` is realised. -/
theorem skv_first_event_defined {m o1 o2 c : Nat} (hg : Gd m o1 o2 c) (pD : Nat) (M : List Nat)
    (s : SStep) (hs : KVStep s) :
    hostStart (KMapTA m o1 o2 c) pD 0 M = some (σ0 m o1 o2 c) ∧
      (coopStep (KMapTA m o1 o2 c) (σ0 m o1 o2 c) s).2 = true ∧
      induced (KMapTA m o1 o2 c) (σ0 m o1 o2 c) [s] = [s] := by
  have hI := hi_initA hg
  have hS : SimA m (σ0 m o1 o2 c).F [] := sim_initA
  obtain ⟨_, h2, _, _⟩ := event_okA hI hS (u := 1) (w := 1) (Nat.le_refl 1) (Nat.le_refl 1) hs
  refine ⟨rfl, h2, ?_⟩
  simp only [induced, h2, if_true, List.singleton_append]

end Quintessence.C49
