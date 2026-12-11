import Quintessence.C44.Model
import Quintessence.C43.Phase2.Framework

/-!
# Model-C4.5: the C-4.5 edits to Model-C4.4 (F-014)

Status: **Definition + machine-checked lemmas.** No `sorry`, no axiom beyond
`propext`, `Quot.sound`, `Classical.choice`. Nothing in `C43/`, `C44/` or
`Persistence/` is edited; this file only imports them.

**Model-C4.5** (C-4.5 §4, §0.2 item 8) is Model-C4.4 (F-012) with:

* **S1, `install(I)` over operation indices.** `metaCommit5` is FS-6 as C-4.5
  writes it: after the operations, `I := {i : op_i is an MO5 whose guard is in C′}`
  (`guardIdx`, 0-based in Lean); "If `I ≠ ∅` the commit fails with `install(I)`".
  `metaCommitR5` is the repaired (placeholder) form over `metaCommit5`. The
  payload type is unchanged (`MRes.install : List Nat`); only what the list means
  changes (operation indices, not guard Idents).
  `metaCommit5_eq` shows `metaCommit5 = liftIdx ∘ metaCommit` (the admission
  decision and every post-state are Model-C4.4's; `installIdx_ne_nil_iff`: `I ≠ ∅`
  iff `C′ ≠ ∅`).
* **S2, response projection.** `MResp`, `respOf` (`respOf (.ok σ′ M) = .okM M`),
  `Resp`, `respOfI`; neither response type has a field of type `St` (audit
  `resp-no-alloc`).
* **S17, `opExcludedR`**: `opExcluded` evaluated on `resolveR`'s output (via
  `MetaOp.toP`), used by `allowedCR`, `KReachR`, `A2R`, `A5R`, `AccR`.
* **S9/S18, `Tmpl.slotsDisjoint`** (a well-formedness predicate of templates).
* `C45.Step`, `Steps`, `Reachable` (over `metaCommitR5`) and the equivalences
  `step_iff_c44`, `steps_iff_c44`, `reachable_iff_c44`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C45

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## S1: the installation label carries operation indices -/

section Idx
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- The guard an operation mints and records in `newGuards` (MO5 only). -/
def opGuards : MetaOp Fm Qm → List (Nat × Nat × Fm)
  | .installGuard c code g => [(c, g, code)]
  | _ => []

theorem applyOp_newGuards {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ws'.newGuards = ws.newGuards ++ opGuards op := by
  cases op <;> simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [opGuards] <;>
    (try split at h) <;> (try cases h) <;> simp_all

theorem applyOps_newGuards {L : Logic Fm Qm} {p : Nat} :
    ∀ {ops : List (MetaOp Fm Qm)} {ws ws' : WS Fm Qm} {i : Nat},
    applyOps L p ws ops i = .ok ws' → ws'.newGuards = ws.newGuards ++ ops.flatMap opGuards
  | [], ws, ws', i, h => by simp only [applyOps, Except.ok.injEq] at h; subst h; simp
  | op :: ops, ws, ws', i, h => by
    simp only [applyOps] at h
    split at h
    · rename_i ws1 h1
      rw [applyOps_newGuards h, applyOp_newGuards h1, List.flatMap_cons, List.append_assoc]
    · cases h

/-- **`I := {i : op_i is an MO5 whose guard is in C′}`** (FS-6, C-4.5 S1), as the
increasing list of 0-based operation indices (`Lean i = FS i − 1`), starting the
count at `i`. -/
def guardIdx (C : List Nat) : Nat → List (MetaOp Fm Qm) → List Nat
  | _, [] => []
  | i, .installGuard c _ _ :: ops => if c ∈ C then i :: guardIdx C (i + 1) ops else guardIdx C (i + 1) ops
  | i, _ :: ops => guardIdx C (i + 1) ops

/-- spec `guardIdx_mem`: `j ∈ I` iff operation `j` is an MO5 whose guard is in `C′`. -/
theorem guardIdx_mem (C : List Nat) : ∀ (ops : List (MetaOp Fm Qm)) (i j : Nat),
    j ∈ guardIdx C i ops ↔ i ≤ j ∧ ∃ c code g, ops[j - i]? = some (.installGuard c code g) ∧ c ∈ C
  | [], i, j => by simp [guardIdx]
  | op :: ops, i, j => by
    have ih := guardIdx_mem C ops (i + 1) j
    have key : (j ∈ guardIdx C (i + 1) ops) ↔ i + 1 ≤ j ∧
        ∃ c code g, (op :: ops)[j - i]? = some (.installGuard c code g) ∧ c ∈ C := by
      rw [ih]
      constructor
      · rintro ⟨h1, c, code, g, h2, h3⟩
        refine ⟨h1, c, code, g, ?_, h3⟩
        have : j - i = (j - (i + 1)) + 1 := by omega
        rw [this, List.getElem?_cons_succ]; exact h2
      · rintro ⟨h1, c, code, g, h2, h3⟩
        refine ⟨h1, c, code, g, ?_, h3⟩
        have : j - i = (j - (i + 1)) + 1 := by omega
        rw [this, List.getElem?_cons_succ] at h2; exact h2
    cases op with
    | installGuard c0 code0 g0 =>
      simp only [guardIdx]
      by_cases hc : c0 ∈ C
      · simp only [hc, ↓reduceIte, List.mem_cons]
        rw [key]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.le_refl _, c0, code0, g0, by simp, hc⟩
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hj : j = i
          · exact Or.inl hj
          · exact Or.inr ⟨by omega, h2⟩
      · simp only [hc, ↓reduceIte]
        rw [key]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, c, code, g, h2, h3⟩
          refine ⟨?_, c, code, g, h2, h3⟩
          by_cases hj : j = i
          · subst hj; simp at h2; obtain ⟨rfl, rfl, rfl⟩ := h2; exact absurd h3 hc
          · omega
    | _ =>
      simp only [guardIdx]
      rw [key]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, c, code, g, h2, h3⟩
        refine ⟨?_, c, code, g, h2, h3⟩
        by_cases hj : j = i
        · subst hj; simp at h2
        · omega

/-- `I` depends on `C′` only through membership (so set-equal `C′` give equal `I`). -/
theorem guardIdx_congr {C1 C2 : List Nat} (h : ∀ x, x ∈ C1 ↔ x ∈ C2) :
    ∀ (i : Nat) (ops : List (MetaOp Fm Qm)), guardIdx C1 i ops = guardIdx C2 i ops
  | _, [] => rfl
  | i, op :: ops => by
    cases op <;> simp only [guardIdx, guardIdx_congr h (i + 1) ops]
    rename_i c _ _
    by_cases hc : c ∈ C1
    · simp [hc, (h c).1 hc]
    · have : c ∉ C2 := fun h2 => hc ((h c).2 h2)
      simp [hc, this]

theorem guardIdx_nil_iff (C : List Nat) : ∀ (i : Nat) (ops : List (MetaOp Fm Qm)),
    guardIdx C i ops = [] ↔ ∀ e ∈ ops.flatMap opGuards, e.1 ∉ C
  | _, [] => by simp [guardIdx]
  | i, op :: ops => by
    have ih := guardIdx_nil_iff C (i + 1) ops
    cases op with
    | installGuard c code g =>
      simp only [guardIdx, List.flatMap_cons, opGuards, List.mem_append, List.mem_singleton]
      by_cases hc : c ∈ C
      · simp only [hc, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; exact h (c, g, code) (Or.inl rfl) hc
      · simp only [hc, ↓reduceIte, ih]
        constructor
        · rintro h e (rfl | he)
          · exact hc
          · exact h e he
        · intro h e he; exact h e (Or.inr he)
    | _ => simp only [guardIdx, List.flatMap_cons, opGuards, List.nil_append, ih]

/-- `c ∈ C′` (the failing guards) iff it is a guard of `newGuards` that is present and false. -/
theorem mem_installFails {L : Logic Fm Qm} {p : Nat} {ws : WS Fm Qm} {c : Nat} :
    c ∈ installFails L p ws ↔ ∃ e ∈ ws.newGuards, e.1 = c ∧ Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F ∧
      L.eval e.2.2 (idS ws.F) (metaParams p) = false := by
  unfold installFails
  rw [mem_dedup]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨e, ⟨he, h1, h2⟩, rfl⟩; exact ⟨e, he, rfl, h1, h2⟩
  · rintro ⟨e, he, rfl, h1, h2⟩; exact ⟨e, ⟨he, h1, h2⟩, rfl⟩

/-- **`installIdx_ne_nil_iff`**: after the operations of a meta-commit (starting with
no new guards), `I ≠ ∅` iff `C′ ≠ ∅`. So the C-4.5 failure condition is the C-4.4
one: S1 changes the payload, not the admission decision. -/
theorem installIdx_ne_nil_iff {L : Logic Fm Qm} {p : Nat} {σ : State Fm Qm} {ops : List (MetaOp Fm Qm)}
    {ws : WS Fm Qm} (h : applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 = .ok ws) :
    guardIdx (installFails L p ws) 0 ops ≠ [] ↔ installFails L p ws ≠ [] := by
  have hng := applyOps_newGuards h
  simp only [List.nil_append] at hng
  rw [Ne, Ne, guardIdx_nil_iff]
  constructor
  · intro h1 h2; apply h1; intro e _ he; rw [h2] at he; cases he
  · intro h1 h2; apply h1
    match hC : installFails L p ws with
    | [] => rfl
    | c :: _ =>
      have hc : c ∈ installFails L p ws := by rw [hC]; exact List.mem_cons_self
      obtain ⟨e, he, rfl, _, _⟩ := mem_installFails.1 hc
      rw [hng] at he
      exact absurd hc (h2 e he)

/-- **FS-6 meta-commit, C-4.5 form** (S1): as `metaCommit`, with the installation
label `install(I)`, `I` the operation indices of the MO5s whose guards fail. -/
def metaCommit5 (L : Logic Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    MRes Fm Qm :=
  if !admissibleM σ.alloc ops then .inadmissible else
  match applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
  | .error i => .unauthorized i
  | .ok ws =>
    if guardIdx (installFails L p ws) 0 ops ≠ [] then .install (guardIdx (installFails L p ws) 0 ops)
    else .ok ⟨ws.F, ws.alloc⟩ (ops.flatMap MetaOp.mints)

/-- Relabel a Model-C4.4 result: `install(C′)` becomes `install(I)`. -/
def liftIdx (ops : List (MetaOp Fm Qm)) : MRes Fm Qm → MRes Fm Qm
  | .install C => .install (guardIdx C 0 ops)
  | r => r

/-- **`metaCommit5_eq`**: the C-4.5 meta-commit is the C-4.4 one with the label relabelled. -/
theorem metaCommit5_eq (L : Logic Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    metaCommit5 L σ p ops = liftIdx ops (metaCommit L σ p ops) := by
  unfold metaCommit5 metaCommit
  by_cases hadm : admissibleM σ.alloc ops = true
  · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
    | error i => rfl
    | ok ws =>
      simp only
      have hiff := installIdx_ne_nil_iff h
      by_cases hC : installFails L p ws ≠ []
      · simp only [hiff.2 hC, hC, ne_eq, not_false_eq_true, ↓reduceIte, liftIdx]
      · have hI : ¬ guardIdx (installFails L p ws) 0 ops ≠ [] := fun h' => hC (hiff.1 h')
        simp only [hI, hC, ↓reduceIte, liftIdx]
  · simp [hadm, liftIdx]

theorem liftIdx_ok {ops : List (MetaOp Fm Qm)} {r : MRes Fm Qm} {σ' : State Fm Qm} {M : List Nat} :
    liftIdx ops r = .ok σ' M ↔ r = .ok σ' M := by
  cases r <;> simp [liftIdx]

theorem liftIdx_unauthorized {ops : List (MetaOp Fm Qm)} {r : MRes Fm Qm} {i : Nat} :
    liftIdx ops r = .unauthorized i ↔ r = .unauthorized i := by
  cases r <;> simp [liftIdx]

theorem liftIdx_inadmissible {ops : List (MetaOp Fm Qm)} {r : MRes Fm Qm} :
    liftIdx ops r = .inadmissible ↔ r = .inadmissible := by
  cases r <;> simp [liftIdx]

end Idx

/-- **FS-6 meta-commit, repaired and C-4.5 form** (Model-C4.5): placeholder
resolution (F-011), then `metaCommit5`. -/
def metaCommitR5 (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) : MRes Formula Query :=
  if !admissibleMR σ ops M then .inadmissible else
  match resolveR ops M with
  | .error i => .unauthorized i
  | .ok ops' => metaCommit5 L0 σ p ops'

/-- Relabelling of a `metaCommitR` result (identity unless resolution succeeds). -/
def liftIdxR (ops : List MetaOpR) (M : List Nat) (r : MRes Formula Query) : MRes Formula Query :=
  match resolveR ops M with
  | .ok ops' => liftIdx ops' r
  | .error _ => r

/-- **`metaCommitR5_eq`**: Model-C4.5's meta-commit is Model-C4.4's with the
`install` payload relabelled. -/
theorem metaCommitR5_eq (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    metaCommitR5 σ p ops M = liftIdxR ops M (metaCommitR σ p ops M) := by
  unfold metaCommitR5 metaCommitR liftIdxR
  by_cases hadm : admissibleMR σ ops M = true
  · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases resolveR ops M with
    | error i => rfl
    | ok ops' => exact metaCommit5_eq L0 σ p ops'
  · simp only [hadm, Bool.not_false, ↓reduceIte]
    cases resolveR ops M <;> rfl

theorem liftIdxR_ok {ops : List MetaOpR} {M : List Nat} {r : MRes Formula Query} {σ' : St} {M' : List Nat} :
    liftIdxR ops M r = .ok σ' M' ↔ r = .ok σ' M' := by
  unfold liftIdxR; cases resolveR ops M <;> simp [liftIdx_ok]

/-- **The admission decision and the post-states of Model-C4.5 are Model-C4.4's.** -/
theorem metaCommitR5_ok_iff {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat} :
    metaCommitR5 σ p ops M = .ok σ' M' ↔ metaCommitR σ p ops M = .ok σ' M' := by
  rw [metaCommitR5_eq, liftIdxR_ok]

theorem metaCommitR5_unauthorized_iff {σ : St} {p : Nat} {ops : List MetaOpR} {M : List Nat} {i : Nat} :
    metaCommitR5 σ p ops M = .unauthorized i ↔ metaCommitR σ p ops M = .unauthorized i := by
  rw [metaCommitR5_eq]; unfold liftIdxR; cases resolveR ops M <;> simp [liftIdx_unauthorized]

theorem metaCommitR5_inadmissible_iff {σ : St} {p : Nat} {ops : List MetaOpR} {M : List Nat} :
    metaCommitR5 σ p ops M = .inadmissible ↔ metaCommitR σ p ops M = .inadmissible := by
  rw [metaCommitR5_eq]; unfold liftIdxR; cases resolveR ops M <;> simp [liftIdx_inadmissible]

/-- The installation label of Model-C4.5 in terms of Model-C4.4's. -/
theorem metaCommitR5_install_iff {σ : St} {p : Nat} {ops : List MetaOpR} {M : List Nat} {I : List Nat} :
    metaCommitR5 σ p ops M = .install I ↔
      ∃ ops' C, resolveR ops M = .ok ops' ∧ metaCommitR σ p ops M = .install C ∧ I = guardIdx C 0 ops' := by
  rw [metaCommitR5_eq]; unfold liftIdxR
  cases hr : resolveR ops M with
  | error i =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    unfold metaCommitR; split <;> simp [hr]
  | ok ops' =>
    simp only [Except.ok.injEq, exists_and_left, exists_eq_left']
    cases metaCommitR σ p ops M <;> simp [liftIdx, eq_comm]

/-- Any match on the `ok` case gives the same value for Model-C4.4 and Model-C4.5. -/
theorem match_ok_eq {β : Sort _} (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat)
    (f : St → List Nat → β) (d : β) :
    (match metaCommitR5 σ p ops M with | .ok a b => f a b | _ => d) =
      (match metaCommitR σ p ops M with | .ok a b => f a b | _ => d) := by
  cases h4 : metaCommitR σ p ops M with
  | ok a b => rw [metaCommitR5_ok_iff.2 h4]
  | _ =>
    cases h5 : metaCommitR5 σ p ops M with
    | ok a b => rw [metaCommitR5_ok_iff.1 h5] at h4; cases h4
    | _ => rfl

/-! ## The step relation of Model-C4.5 -/

/-- **Model-C4.5 step** (FS-2.8): an admitted invocation, or an admitted C-4.5
meta-commit (`metaCommitR5`). -/
inductive Step : St → St → Prop where
  | inv {σ σ'} (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
      (h : invoke L0 σ p o args w zf = .ok σ' Z outs) : Step σ σ'
  | mc {σ σ'} (p : Nat) (ops : List MetaOpR) (M : List Nat)
      (h : metaCommitR5 σ p ops M = .ok σ' M) : Step σ σ'

inductive Steps : St → St → Prop where
  | refl (σ) : Steps σ σ
  | tail {σ σ' σ''} : Steps σ σ' → Step σ' σ'' → Steps σ σ''

/-- **Model-C4.5 reachability.** -/
def Reachable (σ : St) : Prop := Steps genesis σ

theorem step_iff_c44 {σ σ' : St} : Step σ σ' ↔ C44.Step σ σ' := by
  constructor
  · rintro (⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩)
    · exact .inv p o args w zf Z outs h
    · exact .mc p ops M (metaCommitR5_ok_iff.1 h)
  · rintro (⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩)
    · exact .inv p o args w zf Z outs h
    · exact .mc p ops M (metaCommitR5_ok_iff.2 h)

theorem steps_iff_c44 {σ σ' : St} : Steps σ σ' ↔ C44.Steps σ σ' := by
  constructor
  · intro h; induction h with
    | refl => exact .refl _
    | tail _ s ih => exact .tail ih (step_iff_c44.1 s)
  · intro h; induction h with
    | refl => exact .refl _
    | tail _ s ih => exact .tail ih (step_iff_c44.2 s)

theorem reachable_iff_c44 {σ : St} : Reachable σ ↔ C44.Reachable σ := steps_iff_c44

theorem reachable_eq : Reachable = C44.Reachable := funext fun _ => propext reachable_iff_c44

theorem Steps.trans {a b c : St} (h1 : Steps a b) (h2 : Steps b c) : Steps a c := by
  induction h2 with
  | refl => exact h1
  | tail _ s ih => exact .tail ih s

theorem Steps.single {a b : St} (h : Step a b) : Steps a b := .tail (.refl _) h

theorem Reachable.step {σ σ' : St} (h : Reachable σ) (s : Step σ σ') : Reachable σ' := Steps.tail h s

theorem reachable_steps {σ σ' : St} (h : Reachable σ) (s : Steps σ σ') : Reachable σ' := Steps.trans h s

theorem reachable_genesis : Reachable genesis := Steps.refl _

/-! ## S2: the response projection (FS-16.2) -/

/-- The **response** to a meta-commit: `ok(M)` or the failure label. No field has
type `St` or carries `Alloc` (audit `resp-no-alloc`). -/
inductive MResp where
  | okM (M : List Nat)
  | unauthorized (i : Nat)
  /-- `install(I)`, `I` operation indices -/
  | install (I : List Nat)
  /-- not a core label (model only) -/
  | inadmissible
  deriving DecidableEq, Repr

/-- **`respOf`**: the response projection of a meta-commit result. -/
def respOf : MRes Formula Query → MResp
  | .ok _ M => .okM M
  | .unauthorized i => .unauthorized i
  | .install I => .install I
  | .inadmissible => .inadmissible

/-- The **response** to an invocation: `ok(Z, outs)` or the failure label. -/
inductive Resp where
  | ok (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
  | unknown
  | malformed
  | tooLarge
  | forged
  | fail (label : Str)
  | inadmissible
  | sealed (H : List Nat)
  | dead (I : List Nat)
  | veto (B V : List Nat)
  deriving DecidableEq, Repr

/-- **`respOfI`**: the response projection of an invocation result. -/
def respOfI : Res Formula Query → Resp
  | .ok _ Z outs => .ok Z outs
  | .unknown => .unknown
  | .malformed => .malformed
  | .tooLarge => .tooLarge
  | .forged => .forged
  | .fail l => .fail l
  | .inadmissible => .inadmissible
  | .sealed H => .sealed H
  | .dead I => .dead I
  | .veto B V => .veto B V

/-- spec `respOf_ok`: `respOf (.ok σ′ M) = .okM M` (FS-6 "the response is `ok(M)`"). -/
theorem respOf_ok (σ' : St) (M : List Nat) : respOf (.ok σ' M) = .okM M := rfl

/-- The Idents a meta-commit response carries: only `M` (an `install` payload is a
set of operation indices, not Idents). -/
def MResp.idents : MResp → List Nat
  | .okM M => M
  | _ => []

def valIds (vs : List Val) : List Nat := vs.filterMap Val.ident?

/-- The Idents an invocation response carries. -/
def Resp.idents : Resp → List Nat
  | .ok Z outs => Z.flatMap (fun e => valIds e.2.1 ++ [e.2.2]) ++ outs.flatMap (fun R => R.flatMap valIds)
  | .sealed H => H
  | .dead I => I
  | .veto B V => B ++ V
  | _ => []

/-- Failure responses. -/
def MResp.isFail : MResp → Bool
  | .okM _ => false
  | _ => true

def Resp.isFail : Resp → Bool
  | .ok .. => false
  | _ => true

/-! ## S17: owner-mode exclusions on resolved operations -/

/-- A resolved operation, read back as a (literal) Model-C4.3 operation. -/
def MetaOp.toP : MetaOp Formula Query → MetaOpP Formula Query
  | .register _ sorts mode => .register sorts mode
  | .installOp _ code => .installOp code
  | .seal r o => .seal (.lit r) (.lit o)
  | .unseal r o => .unseal (.lit r) (.lit o)
  | .installGuard _ code g => .installGuard code (.lit g)
  | .removeGuard c => .removeGuard (.lit c)
  | .grant _ b H kind b0 b1 rev => .grant b (H.map .lit) kind b0 b1 rev
  | .revoke g => .revoke (.lit g)
  | .name s r => .name s (.lit r)
  | .unname s => .unname s

/-- **`opExcludedR`** (C-4.5 S17): the FS-14 owner-mode exclusions evaluated on
`resolveR`'s output. A batch that does not resolve is excluded (it fails anyway). -/
def opExcludedR (VK : List Nat) (σ : St) (ops : List MetaOpR) (M : List Nat) : Prop :=
  ∀ ops', resolveR ops M = .ok ops' → ∃ op ∈ ops', opExcluded VK σ (.base (MetaOp.toP op))

/-- FS-14 `Runs_τ` membership with the resolved exclusions (the choice is the
allocator's). -/
def allowedCR (τ : Mode) (pK : Nat) (VK : List Nat) (A : Allocator) (σ : St) : Commit → Prop
  | .mc p ops => τ = .frozen ∨ p ≠ pK ∨ ¬ opExcludedR VK σ ops (A.mc σ p ops)
  | .inv .. => True

/-- **K-reachable** with the resolved exclusions. -/
inductive KReachR (mr : MRun) (A : Allocator) (τ : Mode) (pK : Nat) (VK : List Nat) (σ₀ : St) : St → Prop
  | refl : KReachR mr A τ pK VK σ₀ σ₀
  | step {σ σ' : St} {κ : Commit} {outs : Outs} : KReachR mr A τ pK VK σ₀ σ →
      allowedCR τ pK VK A σ κ → runC mr A σ κ = some (σ', outs) → KReachR mr A τ pK VK σ₀ σ'

section Conds
variable {S : Spec} (K : Tmpl S)

/-- A2 with the resolved exclusions. -/
def A2R (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, allowedCR τ K.pK (K.VKθ θ) A σ κ → runC mr A σ κ = some (σ', outs) →
    (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
    (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
        (K.IsTau θ κ o arg → OutEq ((K.decO o).runO outs) ret)) ∧
    (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg))

/-- A5 with the resolved exclusions. -/
def A5R (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, allowedCR τ K.pK (K.VKθ θ) A σ κ → runC mr A σ κ = some (σ', outs) →
    ∀ e ∈ S.ents (K.alpha θ σ'), e ∉ S.ents (K.alpha θ σ) →
      ∃ o arg s' ret, K.rz θ σ κ = some (o, arg) ∧ S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧
        SEq s' (K.alpha θ σ') ∧ e ∈ S.ents s'

end Conds

/-- **FS-14 correctness relation on Model-C4.5** (`Runs_owner` with resolved exclusions). -/
def AccR (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : Spec) : Prop :=
  ∃ K : Tmpl S, ∀ A : Allocator, AdmAlloc A →
    ∃ θ σ₀, instantiate mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2R K θ mr A τ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3 K θ ν (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4 K θ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A5R K θ mr A τ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

/-- Model-C4.5's meta-commit semantics as an `MRun`. -/
def mrun5 : MRun := metaCommitR5

theorem runC_mrun5 (A : Allocator) (σ : St) (κ : Commit) : runC mrun5 A σ κ = runC mrunR A σ κ := by
  cases κ with
  | inv => rfl
  | mc p ops => exact match_ok_eq σ p ops (A.mc σ p ops) (fun a _ => some (a, [])) none

theorem runScript_mrun5 (A : Allocator) (slots : List (Nat × Nat × Nat)) :
    ∀ (cs : List SCommit) (σ : St) (θ : Theta), runScript mrun5 A slots σ θ cs = runScript mrunR A slots σ θ cs := by
  intro cs
  induction cs with
  | nil => intro σ θ; rfl
  | cons c cs ih =>
    intro σ θ
    simp only [runScript]
    split
    · rfl
    · split
      · rename_i p ops _
        refine (match_ok_eq σ p ops (A.mc σ p ops)
          (fun σ' M => runScript mrun5 A slots σ' (θ ++ [M.map some]) cs) none).trans ?_
        show _ = (match metaCommitR σ p ops (A.mc σ p ops) with
          | .ok σ' M => runScript mrunR A slots σ' (θ ++ [M.map some]) cs | _ => none)
        cases metaCommitR σ p ops (A.mc σ p ops) <;> simp only [ih]
      · rename_i p o args w _
        cases invoke L0 σ p o args w (A.inv σ p o args w) <;> simp only [ih]

theorem instantiate_mrun5 {S : Spec} (Γ : St) (K : Tmpl S) (A : Allocator) :
    instantiate mrun5 Γ K A = instantiate mrunR Γ K A := runScript_mrun5 A K.slots K.script Γ []

theorem kreachR_mrun5_iff {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {σ₀ σ : St} :
    KReachR mrun5 A τ pK VK σ₀ σ ↔ KReachR mrunR A τ pK VK σ₀ σ := by
  constructor
  · intro h; induction h with
    | refl => exact .refl
    | step _ ha hr ih => exact .step ih ha (by rw [← runC_mrun5]; exact hr)
  · intro h; induction h with
    | refl => exact .refl
    | step _ ha hr ih => exact .step ih ha (by rw [runC_mrun5]; exact hr)

/-! ### Frozen mode: the resolved exclusions change nothing -/

theorem allowedCR_frozen {pK : Nat} {VK : List Nat} {A : Allocator} {σ : St} {κ : Commit} :
    allowedCR .frozen pK VK A σ κ := by
  cases κ <;> simp [allowedCR]

theorem allowedC_frozen {pK : Nat} {VK : List Nat} {σ : St} {κ : Commit} : allowedC .frozen pK VK σ κ := by
  cases κ <;> simp [allowedC]

theorem kreach_frozen_iff {mr : MRun} {A : Allocator} {pK : Nat} {VK : List Nat} {σ₀ σ : St} :
    KReachR mr A .frozen pK VK σ₀ σ ↔ KReach mr A .frozen pK VK σ₀ σ := by
  constructor
  · intro h; induction h with
    | refl => exact .refl
    | step _ _ hr ih => exact .step ih allowedC_frozen hr
  · intro h; induction h with
    | refl => exact .refl
    | step _ _ hr ih => exact .step ih allowedCR_frozen hr

theorem kreach_frozen_eq {mr : MRun} {A : Allocator} {pK : Nat} {VK : List Nat} {σ₀ : St} :
    KReachR mr A .frozen pK VK σ₀ = KReach mr A .frozen pK VK σ₀ :=
  funext fun _ => propext kreach_frozen_iff

/-- **In frozen mode, `AccR` is `Acc`** (the S17 edit only concerns owner mode). -/
theorem accR_frozen_iff {mr : MRun} {κ : Kap} {ν : Nu} {Γ : St} {S : Spec} :
    AccR mr .frozen κ ν Γ S ↔ P2.Acc mr .frozen κ ν Γ S := by
  unfold AccR P2.Acc
  simp only [kreach_frozen_eq]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun A hA => ?_⟩
    obtain ⟨θ, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK A hA
    exact ⟨θ, σ₀, h1, h2, h3, fun σ hσ κ σ' outs _ hr => h4 σ hσ κ σ' outs allowedCR_frozen hr, h5, h6,
      fun σ hσ κ σ' outs _ hr => h7 σ hσ κ σ' outs allowedCR_frozen hr, h8, h9, h10⟩
  · rintro ⟨K, hK⟩
    refine ⟨K, fun A hA => ?_⟩
    obtain ⟨θ, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK A hA
    exact ⟨θ, σ₀, h1, h2, h3, fun σ hσ κ σ' outs _ hr => h4 σ hσ κ σ' outs allowedC_frozen hr, h5, h6,
      fun σ hσ κ σ' outs _ hr => h7 σ hσ κ σ' outs allowedC_frozen hr, h8, h9, h10⟩

/-- `Acc` and `AccR` do not see the `install` payload: Model-C4.5's `mrun5` and
Model-C4.4's `mrunR` give the same relation. -/
theorem accR_mrun5_iff {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : Spec} :
    AccR mrun5 τ κ ν Γ S ↔ AccR mrunR τ κ ν Γ S := by
  unfold AccR A2R A5R
  simp only [instantiate_mrun5, runC_mrun5]
  have : ∀ A τ pK VK σ₀, KReachR mrun5 A τ pK VK σ₀ = KReachR mrunR A τ pK VK σ₀ :=
    fun _ _ _ _ _ => funext fun _ => propext kreachR_mrun5_iff
  simp only [this]

/-! ## S9/S18: slot disjointness of templates -/

/-- The slot keys of one repaired operation. -/
def MetaOpR.subKeysOf : MetaOpR → List Nat
  | .base _ => []
  | .installOpS _ sub => subKeys sub
  | .installGuardS _ sub _ => subKeys sub

/-- **`slots_disjoint`** for one batch (C-4.5 S9, S18): the batch-slot keys of every
`installOpS`/`installGuardS` are pairwise distinct, distinct from the script-slot
names, and distinct from the genesis Idents (the only Ident constants an FS⁵ code
may write literally without their being allocated, e.g. `SELF`). Encoding note: a
Lean code carries slot names in place of placeholders, so its literal Idents are
`Code.idents` minus the keys; the disjointness to be checked is therefore that no
key is also an intended literal, i.e. a genesis Ident or a script slot. -/
def batchSlotsDisjoint (scriptSlots : List Nat) (ops : List MetaOpR) : Bool :=
  ops.all fun op => decide ((MetaOpR.subKeysOf op).Nodup) &&
    (MetaOpR.subKeysOf op).all (fun x => !decide (x ∈ scriptSlots) && !decide (x ∈ genesisIds))

/-- **`Tmpl.slotsDisjoint`** (well-formedness of templates, C-4.5 S9, S18). -/
def _root_.Quintessence.C43.P2.Tmpl.slotsDisjoint {S : Spec} (K : Tmpl S) : Prop :=
  ∀ c ∈ K.script, ∀ p ops, c = .mc p ops → batchSlotsDisjoint (K.slots.map Prod.fst) ops = true

end Quintessence.C45
