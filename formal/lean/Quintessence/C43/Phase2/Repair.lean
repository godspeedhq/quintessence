import Quintessence.C43.Spec
import Quintessence.C43.Equivariance

/-!
# Phase 2 (F-011): commits, the FS-6 placeholder repair, and step relations

Status: **Definition + machine-checked lemmas.**

## Why this file exists (F-011 key result K1)

Model-C4.3 (F-009) encodes FS-6 with batch placeholders `#(i′, j)` **only in Ident
argument positions**: every Ident constant inside a code or a constraint is a
literal, hence in `lits(κ)` (FS-0), hence avoided by every admissible mint. A
frozen head can only be sealed during `regc` (MO3), and a program that writes it
must name it in `W` (MO3) and `Rd ⊇ W` must be registered (FS-5.2(1,2)). So the
program must be installed in the head's own registration batch with the head's
Ident written literally in its code, which admissibility forbids. Under that
reading **no frozen head is ever sealed** (`FrozenLit.frozen_never_sealed`), and
every frozen accommodation of a structure with a state-changing operation is
impossible (`FrozenLit.no_frozen_acc_kv`). §3.6 writes `K_map`'s codes inside its
registration batch, so C-4.3's text intends placeholders inside codes.

**Minimal clause repair (FS-6).** "An Ident argument of `op_i` — including an
Ident constant or head name inside a code or a constraint — may be a placeholder
`#(i′, j)` with `i′ < i`." FS-0 already excludes placeholders from `lits(κ)`.

This file models the repaired commit language **as an extension**, without editing
`Core.lean`: `MetaOpR` adds `installOpS code sub` and `installGuardS code sub g`,
where `sub` maps *slot names* used inside the code to placeholders. Resolution
renames the slots (`Code.ren`, `Formula.ren`) and runs the unchanged core
`metaCommit`. Every Model-C4.3 commit is a repaired commit (`metaCommitR_base`), so
the repaired step relation `StepR` contains `Step` (`stepR_of_step`). Proofs about
runs are done over `StepX` (any admitted invocation or any admitted *resolved*
meta-commit), which contains both.

## Commits with the allocator outside (FS-0, FS-14 `Runs_τ(σ₀, A)`)

`Commit` is a commit *as written* (no choice). An `Allocator` supplies the choice
from the current state and the commit (FS-0: "any function from (history,
commit, k) to an admissible choice"; for script and run states the history is
recorded in `Alloc`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43.P2

open Quintessence.C43

abbrev St := State Formula Query
abbrev Outs := List (List (List Val))

/-! ## The repaired meta-operation form (FS-6 repair) -/

/-- Substitution of slot names by resolved Idents (identity elsewhere). -/
def substF (rs : List (Nat × Nat)) : Nat → Nat := fun x =>
  match rs.lookup x with
  | some y => y
  | none => x

inductive MetaOpR where
  /-- a Model-C4.3 operation (placeholders in Ident argument positions only) -/
  | base (op : MetaOpP Formula Query)
  /-- MO2 with placeholders inside the code: slot `x` of `code` stands for `ph` -/
  | installOpS (code : Code Formula Query) (sub : List (Nat × PH))
  /-- MO5 with placeholders inside the constraint -/
  | installGuardS (code : Formula) (sub : List (Nat × PH)) (g : PH)

def MetaOpR.nMints : MetaOpR → Nat
  | .base op => op.nMints
  | .installOpS .. => 1
  | .installGuardS .. => 1

def subKeys (sub : List (Nat × PH)) : List Nat := sub.map Prod.fst
def subLits (sub : List (Nat × PH)) : List Nat := sub.flatMap (fun e => e.2.lits)

/-- FS-0 `lits(κ)` of one repaired operation: the Ident constants of its codes
other than slot names, plus literal placeholders' Idents. -/
def MetaOpR.litIdents : MetaOpR → List Nat
  | .base op => op.litIdents L0
  | .installOpS code sub => (code.idents L0).filter (fun x => !decide (x ∈ subKeys sub)) ++ subLits sub
  | .installGuardS code sub g =>
    (L0.idents code).filter (fun x => !decide (x ∈ subKeys sub)) ++ subLits sub ++ g.lits

def litsR (ops : List MetaOpR) : List Nat := ops.flatMap MetaOpR.litIdents

def resSub (prev : List (List Nat)) (sub : List (Nat × PH)) : Option (List (Nat × Nat)) :=
  sub.mapM (fun e => (e.2.res prev).map (fun y => (e.1, y)))

def resolveOneR (prev : List (List Nat)) (mine : List Nat) : MetaOpR → Option (MetaOp Formula Query)
  | .base op => resolveOne prev mine op
  | .installOpS code sub => match mine with
    | [o] => (resSub prev sub).map fun rs => .installOp o (Code.ren (substF rs) code)
    | _ => none
  | .installGuardS code sub g => match mine with
    | [c] => (resSub prev sub).bind fun rs => (g.res prev).map fun g' =>
        .installGuard c (Formula.ren (substF rs) code) g'
    | _ => none

def resolveGoR (prev : List (List Nat)) : Nat → List MetaOpR → List Nat →
    Except Nat (List (MetaOp Formula Query))
  | _, [], _ => .ok []
  | i, op :: ops, M => match resolveOneR prev (M.take op.nMints) op with
    | none => .error i
    | some op' => match resolveGoR (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) with
      | .ok l => .ok (op' :: l)
      | .error k => .error k

def resolveR (ops : List MetaOpR) (M : List Nat) : Except Nat (List (MetaOp Formula Query)) :=
  resolveGoR [] 0 ops M

def admissibleMR (σ : St) (ops : List MetaOpR) (M : List Nat) : Bool :=
  admissible L0 σ (litsR ops) M && decide (M.length = (ops.map MetaOpR.nMints).sum)

/-- **FS-6 meta-commit, repaired form** (Model-C4.3′). -/
def metaCommitR (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) : MRes Formula Query :=
  if !admissibleMR σ ops M then .inadmissible else
  match resolveR ops M with
  | .error i => .unauthorized i
  | .ok ops' => metaCommit L0 σ p ops'

/-! ### The repaired form extends Model-C4.3 -/

theorem litsR_base (ops : List (MetaOpP Formula Query)) : litsR (ops.map .base) = litsP L0 ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [litsR, List.map_cons, List.flatMap_cons] at *; rw [ih]; rfl

theorem nMints_base (ops : List (MetaOpP Formula Query)) :
    ((ops.map MetaOpR.base).map MetaOpR.nMints).sum = (ops.map MetaOpP.nMints).sum := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih]; rfl

theorem resolveGoR_base : ∀ (ops : List (MetaOpP Formula Query)) (prev : List (List Nat)) (i : Nat)
    (M : List Nat), resolveGoR prev i (ops.map .base) M = resolveGo prev i ops M := by
  intro ops
  induction ops with
  | nil => intro prev i M; rfl
  | cons op ops ih =>
    intro prev i M
    simp only [List.map_cons, resolveGoR, resolveGo, MetaOpR.nMints, resolveOneR]
    cases resolveOne prev (M.take op.nMints) op <;> simp [ih] <;> (cases resolveGo (prev ++ [List.take op.nMints M]) (i + 1) ops (List.drop op.nMints M) <;> rfl)


/-- Every Model-C4.3 meta-commit is a repaired meta-commit with the same result. -/
theorem metaCommitR_base (σ : St) (p : Nat) (ops : List (MetaOpP Formula Query)) (M : List Nat) :
    metaCommitR σ p (ops.map .base) M = metaCommitP L0 σ p ops M := by
  unfold metaCommitR metaCommitP admissibleMR admissibleMP resolveR resolveP
  rw [litsR_base, nMints_base, resolveGoR_base]
  cases resolveGo [] 0 ops M <;> rfl

/-! ### Inversion -/

theorem resolveOneR_mints {prev : List (List Nat)} {mine : List Nat} {op : MetaOpR}
    {op' : MetaOp Formula Query} (h : resolveOneR prev mine op = some op') (hl : mine.length = op.nMints) :
    op'.mints = mine := by
  cases op with
  | base op => exact resolveOne_mints' h hl
  | installOpS code sub =>
    simp only [resolveOneR] at h; split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h
  | installGuardS code sub g =>
    simp only [resolveOneR] at h; split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h

theorem resolveGoR_mints : ∀ (ops : List MetaOpR) (prev : List (List Nat)) (i : Nat)
    (M : List Nat) (ops' : List (MetaOp Formula Query)), resolveGoR prev i ops M = .ok ops' →
    M.length = (ops.map MetaOpR.nMints).sum → ops'.flatMap MetaOp.mints = M := by
  intro ops
  induction ops with
  | nil =>
    intro prev i M ops' h hl
    simp only [resolveGoR, Except.ok.injEq] at h; subst h
    simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hl; subst hl; rfl
  | cons op ops ih =>
    intro prev i M ops' h hl
    simp only [resolveGoR] at h
    split at h
    · cases h
    · rename_i op' hop
      split at h
      · rename_i l hl'
        cases h
        simp only [List.map_cons, List.sum_cons] at hl
        have h1 : (M.take op.nMints).length = op.nMints := by simp [List.length_take]; omega
        rw [List.flatMap_cons, resolveOneR_mints hop h1,
          ih _ _ _ _ hl' (by simp [List.length_drop]; omega), List.take_append_drop]
      · cases h

theorem admissibleMR_iff {σ : St} {ops : List MetaOpR} {M : List Nat} :
    admissibleMR σ ops M = true ↔ (M.Nodup ∧ ∀ z ∈ M, z ∉ σ.alloc ∧ z ∉ live L0 σ.F ∧ z ∉ litsR ops) ∧
      M.length = (ops.map MetaOpR.nMints).sum := by
  unfold admissibleMR; rw [Bool.and_eq_true, admissible_iff, decide_eq_true_eq]

theorem metaCommitR_ok {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M') :
    ∃ ops', resolveR ops M = .ok ops' ∧ metaCommit L0 σ p ops' = .ok σ' M' ∧ M' = M ∧
      admissibleMR σ ops M = true := by
  unfold metaCommitR at h
  split at h
  · cases h
  rename_i hadm
  split at h
  · cases h
  rename_i ops' hres
  have hadm' : admissibleMR σ ops M = true := by simpa using hadm
  refine ⟨ops', hres, h, ?_, hadm'⟩
  unfold metaCommit at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  injection h with _ hM
  rw [← hM]; exact resolveGoR_mints ops [] 0 M ops' hres (admissibleMR_iff.1 hadm').2

/-! ## Commits, allocators, runs -/

/-- A commit as written (FS-2.8): an invocation or a (repaired) meta-commit. The
allocator's choice is not part of it. -/
inductive Commit where
  | inv (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  | mc (p : Nat) (ops : List MetaOpR)

/-- FS-0 allocator: a choice for each commit, from the current state. -/
structure Allocator where
  mc : St → Nat → List MetaOpR → List Nat
  inv : St → Nat → Nat → List Val → List (Nat × List Val) → (Nat × List Val → Nat)

/-- The meta-commit semantics of a model: Model-C4.3 (`mrunL`, placeholders only in
argument positions) or Model-C4.3′ (`mrunR`, the FS-6 repair). -/
abbrev MRun := St → Nat → List MetaOpR → List Nat → MRes Formula Query

/-- Model-C4.3′ (repaired FS-6). -/
def mrunR : MRun := metaCommitR

/-- Unwrap a batch written without placeholders inside codes. -/
def allBase : List MetaOpR → Option (List (MetaOpP Formula Query))
  | [] => some []
  | .base op :: ops => (allBase ops).map (op :: ·)
  | _ :: _ => none

/-- Model-C4.3 as encoded by F-009: a batch with a placeholder inside a code is not
a commit of this model (it is rejected as `unauthorized(0)`). -/
def mrunL : MRun := fun σ p ops M =>
  match allBase ops with
  | some ops' => metaCommitP L0 σ p ops' M
  | none => .unauthorized 0

/-- FS-0 admissibility of an allocator: every choice it makes is admissible
(invocations: `invoke` never reports `inadmissible`). -/
def AdmAlloc (A : Allocator) : Prop :=
  (∀ σ p ops, admissibleMR σ ops (A.mc σ p ops) = true) ∧
  ∀ σ p o args w, invoke L0 σ p o args w (A.inv σ p o args w) ≠ .inadmissible

/-- Running one commit with the allocator's choice; `some (σ′, outs)` iff admitted. -/
def runC (mr : MRun) (A : Allocator) (σ : St) : Commit → Option (St × Outs)
  | .inv p o args w => match invoke L0 σ p o args w (A.inv σ p o args w) with
    | .ok σ' _ outs => some (σ', outs)
    | _ => none
  | .mc p ops => match mr σ p ops (A.mc σ p ops) with
    | .ok σ' _ => some (σ', [])
    | _ => none

/-- Any admitted invocation, or any admitted resolved meta-commit. Contains the step
relations of both models. -/
def StepX (σ σ' : St) : Prop :=
  (∃ p o args w zf Z outs, invoke L0 σ p o args w zf = .ok σ' Z outs) ∨
  (∃ p ops M, metaCommit L0 σ p ops = .ok σ' M)

theorem allBase_spec : ∀ {ops : List MetaOpR} {ops' : List (MetaOpP Formula Query)},
    allBase ops = some ops' → ops = ops'.map .base
  | [], ops', h => by simp only [allBase, Option.some.injEq] at h; subst h; rfl
  | .base op :: ops, ops', h => by
    simp only [allBase] at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [allBase_spec hl]; rfl
  | .installOpS .. :: _, _, h => by simp [allBase] at h
  | .installGuardS .. :: _, _, h => by simp [allBase] at h

theorem mrunL_ok {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : mrunL σ p ops M = .ok σ' M') :
    ∃ ops', ops = ops'.map .base ∧ metaCommitP L0 σ p ops' M = .ok σ' M' := by
  unfold mrunL at h
  split at h
  · rename_i ops' hb; exact ⟨ops', allBase_spec hb, h⟩
  · cases h

theorem mrun_ok {mr : MRun} (hmr : mr = mrunR ∨ mr = mrunL) {σ σ' : St} {p : Nat} {ops : List MetaOpR}
    {M M' : List Nat} (h : mr σ p ops M = .ok σ' M') :
    ∃ ops', metaCommit L0 σ p ops' = .ok σ' M' ∧ M' = M ∧ admissibleMR σ ops M = true := by
  rcases hmr with rfl | rfl
  · obtain ⟨ops', _, h1, h2, h3⟩ := metaCommitR_ok h; exact ⟨ops', h1, h2, h3⟩
  · obtain ⟨ops', rfl, h1⟩ := mrunL_ok h
    rw [← metaCommitR_base] at h1
    obtain ⟨ops'', _, h1, h2, h3⟩ := metaCommitR_ok h1; exact ⟨ops'', h1, h2, h3⟩

theorem runC_stepX {mr : MRun} (hmr : mr = mrunR ∨ mr = mrunL) {A : Allocator} {σ σ' : St}
    {κ : Commit} {outs : Outs} (h : runC mr A σ κ = some (σ', outs)) : StepX σ σ' := by
  cases κ with
  | inv p o args w =>
    simp only [runC] at h
    split at h
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨p, o, args, w, _, Z, _, hI⟩
    · cases h
  | mc p ops =>
    simp only [runC] at h
    split at h
    · rename_i σ1 M1 hM
      cases h
      obtain ⟨ops', h1, _⟩ := mrun_ok hmr hM
      exact Or.inr ⟨p, ops', M1, h1⟩
    · cases h

/-- In Model-C4.3 (`mrunL`), an admitted commit is a `Step`. -/
theorem runC_step {A : Allocator} {σ σ' : St} {κ : Commit} {outs : Outs}
    (h : runC mrunL A σ κ = some (σ', outs)) : Step L0 σ σ' := by
  cases κ with
  | inv p o args w =>
    simp only [runC] at h
    split at h
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .inv p o args w _ Z _ hI
    · cases h
  | mc p ops =>
    simp only [runC] at h
    split at h
    · rename_i σ1 M1 hM
      cases h
      obtain ⟨ops', rfl, h1⟩ := mrunL_ok hM
      obtain ⟨_, _, _, hM', _⟩ := metaCommitP_ok h1
      subst hM'
      exact .mc p ops' _ h1
    · cases h

/-- The repaired step relation contains Model-C4.3's. -/
theorem stepX_of_step {σ σ' : St} (h : Step L0 σ σ') : StepX σ σ' := by
  cases h with
  | inv p o args w zf Z outs h => exact Or.inl ⟨p, o, args, w, zf, Z, outs, h⟩
  | mc p ops M h =>
    obtain ⟨ops', _, h1, _⟩ := metaCommitP_ok h
    exact Or.inr ⟨p, ops', M, h1⟩

/-! ## Core invariants along `StepX` -/

theorem stepX_good {σ σ' : St} (h : StepX σ σ') (hG : Good L0 σ.F σ.alloc) :
    Good L0 σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L0 σ.F σ'.F σ.alloc := by
  rcases h with ⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩
  · exact invoke_good h hG
  · exact meta_good h hG

/-- Inv-SEAL along `StepX`. -/
theorem stepX_seal {σ σ' : St} (hs : StepX σ σ') {f : FactL} (hu : f.isUser = true)
    (hc : ¬ (f ∈ σ'.F ↔ f ∈ σ.F)) :
    ∃ p o args w zf Z outs, invoke L0 σ p o args w zf = .ok σ' Z outs ∧ Fact.seal f.head o ∈ σ.F := by
  rcases hs with ⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩
  · exact inv_seal (.inv p o args w zf Z outs h) hu hc
  · exact absurd (meta_user h f hu) hc

theorem stepX_rel_mono {σ σ' : St} (hs : StepX σ σ') :
    ∀ r q m s, Fact.rel r q m s ∈ σ.F → Fact.rel r q m s ∈ σ'.F := by
  rcases hs with ⟨p, o, args, w, zf, Z, outs, h⟩ | ⟨p, ops, M, h⟩
  · intro r q m s hm; exact (invoke_nonuser h rfl).2 hm
  · exact meta_rel_mono h

/-- **Inv-FROZEN along `StepX`** (the proof of `inv_frozen`, with `Good` in place of
reachability). -/
theorem inv_frozenX {σ σ' : St} (hG : Good L0 σ.F σ.alloc)
    (hs : StepX σ σ') {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q code, h ∈ scope L0 code →
      (Fact.guard c q SELF code ∈ σ'.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
    (∀ g a b H k b0 b1 rev, h ∈ H →
      Fact.grant g a b H k b0 b1 rev ∈ σ'.F → Fact.grant g a b H k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F → g ≠ SELF →
      ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σ.F ∧ ∀ x ∈ scope L0 code, x ∈ H) := by
  rcases hs with ⟨p, o, args, w, zf, Z, outs, h'⟩ | ⟨p, ops, M, h'⟩
  · have E : ∀ g : FactL, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F) := fun g hg =>
      invoke_nonuser h' hg
    exact ⟨fun o => E _ rfl, fun c q code _ => E _ rfl,
      fun g a b H k b0 b1 rev _ hm => (E _ rfl).1 hm,
      fun c q g code hm hn => absurd ((E _ rfl).1 hm) hn⟩
  · obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h'
    have hP0 : FrozenP L0 h ⟨σ.F, σ.alloc, [], []⟩ :=
      ⟨(hasMode_iff hG.uniq).2 ⟨a, s, hrel⟩, (hG.subjA _ hrel h rfl).1, by simp, hG⟩
    obtain ⟨_, hR⟩ := applyOps_induct (L := L0) (p := p) (P := FrozenP L0 h) (R := FrozenR L0 h p)
      (frozenR_refl L0 h p) (fun _ _ _ => frozenR_trans) (fun ws op ws' hP hop => op_frozen hP hop)
      ops _ 0 ws hP0 hws
    refine ⟨hR.seals, hR.own, hR.grants, fun c q g code hm hn hg => ?_⟩
    obtain ⟨rfl, hq⟩ := hR.newGuards c q g code hm hn
    rcases hq with hq | hq
    · exact absurd hq hg
    · exact hq

end Quintessence.C43.P2
