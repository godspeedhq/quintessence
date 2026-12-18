import Quintessence.C5.MetaUp
import Quintessence.C49.MachineL

/-!
# NO-13 with in-code / in-guard placeholders (spec issue 33 repair)

Status: **Machine-checked** (phase 10). Spec: `foundations/candidates/C-5.4.md` §3.5 NO-13,
C-4.12 FS-6 item 37 (a batch placeholder may occur at any Ident position, "including inside an
MO2 code and an MO5 constraint").

`MetaUp.lean` (phases 4, 8) embeds C-4.4's `C43.MetaOpP` (literal codes and constraints) into
C-5's `MetaOpP`. Since phase 9 C-5's `MetaOpP` has `installOpS`/`installGuardS` (slots bound to
placeholders); their C-4.12 counterparts are `C43.P2.MetaOpR.installOpS`/`installGuardS`, and
C-4.12's meta-commit over a logic is `C49.metaCommitRL L` (C-4.12's machine is
`metaCommitRL L0E`, `C412/AccEAlloc.lean`). This file states NO-13 against that form:

* `Emb.mopRUp` — `base op ↦ mopPUp op`, `installOpS code sub ↦ installOpS (codeUp code) sub`,
  `installGuardS κ sub g ↦ installGuardS (uF κ) sub g`;
* `Emb.SlotOK` — what slot resolution reads beyond `Emb.MetaOK`: the logic's Ident lists are
  L0's (C-4.12's `MetaOpR.litIdents` and `admissibleMR` read `L0`), and the embedding commutes
  with Ident substitution (`renF`, `renQ`);
* **`Emb.metaCommitR_up`** — C-5's `metaCommitP` on an embedded state and embedded *repaired*
  operations is the embedding of `C49.metaCommitRL L`: same label (`install(I)` indices
  included), post-state, mint list, for every `M`;
* `Emb.metaCommitR_up_base` — on `ops.map .base` this is the phase-8 statement
  (`metaCommitP45`), so nothing is weakened;
* `Emb.stepR_up`, `Emb.stepsR_up`, **`Emb.reachableR_up`** — every step of C-4.12's
  repaired machine (`C49.StepL L`) is a C-5 step between embedded states;
* L0E instance (every `H`, `cost₅ = E₅^{64}`, no hypothesis): `slotOK_L0E`,
  **`metaCommitR_up_L0E5`**, **`reachableR_up_L0E5`** (C-4.12's reachable states
  `C49.ReachableL L0E` embed into C-5's).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct PH)

/-! ## The L0 → L₅ embedding commutes with Ident substitution -/

theorem Term.up_ren (f : Nat → Nat) (t : C43.Term) : Term.up (C43.Term.ren f t) = Term.ren f (Term.up t) := by
  induction t <;> simp_all [Term.up, C43.Term.ren, Term.ren]

theorem Terms.up_ren (f : Nat → Nat) (ts : List C43.Term) :
    (ts.map (C43.Term.ren f)).map Term.up = (ts.map Term.up).map (Term.ren f) := by
  simp [List.map_map, Function.comp_def, Term.up_ren]

theorem Formula.up_ren (f : Nat → Nat) (φ : C43.Formula) :
    Formula.up (C43.Formula.ren f φ) = Formula.ren f (Formula.up φ) := by
  induction φ <;> simp_all [Formula.up, C43.Formula.ren, Formula.ren, List.map_map, Function.comp_def, Term.up_ren]

theorem Query.up_ren (f : Nat → Nat) (q : C43.Query) : Query.up (C43.Query.ren f q) = Query.ren f (Query.up q) := by
  simp [Query.up, C43.Query.ren, Query.ren, Formula.up_ren, List.map_map, Function.comp_def, Term.up_ren]

variable {Fm' Qm' : Type} [DecidableEq Fm'] [DecidableEq Qm']

namespace Emb
variable {L : C43.Logic C43.Formula C43.Query} {L' : Logic5 Fm' Qm'} (e : Emb L L')

/-- What slot resolution (C-4.12 FS-6 item 37) reads beyond `MetaOK`. -/
structure SlotOK : Prop where
  idents0 : ∀ φ, L.idents φ = C43.L0.idents φ
  identsQ0 : ∀ q, L.identsQ q = C43.L0.identsQ q
  renF : ∀ f φ, L'.renF f (e.uF φ) = e.uF (C43.Formula.ren f φ)
  renQ : ∀ f q, L'.renQ f (e.uQ q) = e.uQ (C43.Query.ren f q)

/-- Embedding of C-4.12's repaired meta-operations. -/
def mopRUp : C43.P2.MetaOpR → MetaOpP Fm' Qm'
  | .base op => e.mopPUp op
  | .installOpS code sub => .installOpS (e.codeUp code) sub
  | .installGuardS κ sub g => .installGuardS (e.uF κ) sub g

section Slot
variable {e} (hS : e.SlotOK)
include hS

theorem codeIdents0 (c : C43.Code C43.Formula C43.Query) : c.idents L = c.idents C43.L0 := by
  have h1 : L.idents = C43.L0.idents := funext hS.idents0
  have h2 : L.identsQ = C43.L0.identsQ := funext hS.identsQ0
  unfold C43.Code.idents; rw [h1, h2]

theorem live0 (F : List (C43.Fact C43.Formula C43.Query)) : C43.live L F = C43.live C43.L0 F := by
  unfold C43.live
  congr 1; funext f
  cases f <;> simp [C43.Fact.idents, codeIdents0 hS, hS.idents0]

theorem admissible0 (σ : C43.State C43.Formula C43.Query) (ls zs : List Nat) :
    C43.admissible L σ ls zs = C43.admissible C43.L0 σ ls zs := by
  unfold C43.admissible; rw [live0 hS]

theorem litIdents_R (op : C43.P2.MetaOpR) : (e.mopRUp op).litIdents L' = op.litIdents := by
  cases op with
  | base op =>
    have h := e.litsP_up [op]
    simp only [litsP, C43.litsP, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h
    show (e.mopPUp op).litIdents L' = op.litIdents C43.L0
    rw [h]
    cases op <;> simp [C43.MetaOpP.litIdents, codeIdents0 hS, hS.idents0]
  | installOpS code sub =>
    simp [mopRUp, MetaOpP.litIdents, C43.P2.MetaOpR.litIdents, e.codeIdents_up, codeIdents0 hS,
      subKeys5, C43.P2.subKeys, subLits5, C43.P2.subLits]
    apply List.filter_congr; intro x _; congr 1
  | installGuardS κ sub g =>
    simp [mopRUp, MetaOpP.litIdents, C43.P2.MetaOpR.litIdents, e.idents, hS.idents0,
      subKeys5, C43.P2.subKeys, subLits5, C43.P2.subLits]
    apply List.filter_congr; intro x _; congr 1

theorem litsR_up (ops : List C43.P2.MetaOpR) : litsP L' (ops.map e.mopRUp) = C43.P2.litsR ops := by
  unfold litsP C43.P2.litsR
  rw [List.flatMap_map]
  congr 1; funext op; exact litIdents_R hS op

theorem codeSubst_up (f : Nat → Nat) (c : C43.Code C43.Formula C43.Query) :
    Code.subst L' f (e.codeUp c) = e.codeUp (C43.Code.ren f c) := by
  simp [Code.subst, codeUp, C43.Code.ren, List.map_map, Function.comp_def, hS.renF, hS.renQ]

omit hS in
theorem substF_eq : substF5 = C43.P2.substF := rfl

omit hS in
theorem resSub_eq : resSub5 = C43.P2.resSub := rfl

omit hS in
theorem nMintsR_up (op : C43.P2.MetaOpR) : (e.mopRUp op).nMints = op.nMints := by
  cases op with
  | base op => exact e.nMints_up op
  | _ => rfl

theorem resolveOneR_up (prev : List (List Nat)) (mine : List Nat) (op : C43.P2.MetaOpR) :
    resolveOne L' prev mine (e.mopRUp op) = (C43.P2.resolveOneR prev mine op).map e.mopUp := by
  cases op with
  | base op => exact e.resolveOne_up prev mine op
  | installOpS code sub =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, C43.P2.resolveOneR, mopRUp, resSub_eq, substF_eq]
      cases C43.P2.resSub prev sub with
      | none => rfl
      | some rs => simp [codeSubst_up hS, mopUp]
    · rfl
  | installGuardS κ sub g =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, C43.P2.resolveOneR, mopRUp, resSub_eq, substF_eq]
      cases C43.P2.resSub prev sub with
      | none => rfl
      | some rs =>
        simp only [Option.bind_some]
        cases PH.res prev g with
        | none => rfl
        | some g' => simp [hS.renF, mopUp]
    · rfl

theorem resolveGoR_up : ∀ (ops : List C43.P2.MetaOpR) (prev : List (List Nat)) (i : Nat) (M : List Nat),
    resolveGo L' prev i (ops.map e.mopRUp) M = (C43.P2.resolveGoR prev i ops M).map (List.map e.mopUp)
  | [], _, _, _ => rfl
  | op :: ops, prev, i, M => by
    simp only [List.map_cons, resolveGo, C43.P2.resolveGoR, nMintsR_up, resolveOneR_up hS]
    cases C43.P2.resolveOneR prev (M.take op.nMints) op with
    | none => rfl
    | some op' =>
      simp only [Option.map_some]
      rw [resolveGoR_up ops]
      cases C43.P2.resolveGoR (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) <;> rfl

variable (hM : e.MetaOK)
include hM

/-- **NO-13 with placeholders inside codes and constraints (spec issue 33).** C-5's FS-6 on an
embedded C-4.12 state with embedded repaired operations (`C43.P2.MetaOpR`: base operations,
`installOpS`, `installGuardS`) is the embedding of C-4.12's FS-6 over `L` (`C49.metaCommitRL`:
placeholder and slot resolution, then the `install(I)` label of `C45.metaCommit5`): same result
label, post-state, mint list, for every allocator mint list `M`. -/
theorem metaCommitR_up (σ : C43.State C43.Formula C43.Query) (p : Nat) (ops : List C43.P2.MetaOpR)
    (M : List Nat) :
    metaCommitP L' (e.stUp σ) p (ops.map e.mopRUp) M = e.mresUp (C49.metaCommitRL L σ p ops M) := by
  unfold metaCommitP C49.metaCommitRL
  have hadm : admissibleMP L' (e.stUp σ) (ops.map e.mopRUp) M = C43.P2.admissibleMR σ ops M := by
    unfold admissibleMP C43.P2.admissibleMR
    rw [litsR_up hS, e.admissible_up, admissible0 hS, List.map_map]
    simp only [Function.comp_def, nMintsR_up]
  have hres : resolveP L' (ops.map e.mopRUp) M = (C43.P2.resolveR ops M).map (List.map e.mopUp) :=
    resolveGoR_up hS ops [] 0 M
  rw [hadm, hres]
  cases C43.P2.admissibleMR σ ops M
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases C43.P2.resolveR ops M with
    | error i => rfl
    | ok ops' => exact e.metaCommit_up hM σ p ops'

omit hS hM in
theorem mopRUp_base (ops : List (C43.MetaOpP C43.Formula C43.Query)) :
    (ops.map C43.P2.MetaOpR.base).map e.mopRUp = ops.map e.mopPUp := by
  simp [List.map_map, Function.comp_def, mopRUp]

omit hM in
/-- On base batches (no slots) `C49.metaCommitRL L` is phase 8's `metaCommitP45 L`, so
`metaCommitR_up` contains `metaCommitP_up`: the restatement does not weaken NO-13. -/
theorem metaCommitRL_base (σ : C43.State C43.Formula C43.Query) (p : Nat)
    (ops : List (C43.MetaOpP C43.Formula C43.Query)) (M : List Nat) :
    C49.metaCommitRL L σ p (ops.map .base) M = metaCommitP45 L σ p ops M := by
  unfold C49.metaCommitRL metaCommitP45 C43.P2.admissibleMR C43.admissibleMP C43.P2.resolveR
  rw [C43.P2.litsR_base, C43.P2.nMints_base, C43.P2.resolveGoR_base, ← admissible0 hS]
  have hl : C43.litsP C43.L0 ops = C43.litsP L ops := by
    unfold C43.litsP; congr 1; funext op
    cases op <;> simp [C43.MetaOpP.litIdents, codeIdents0 hS, hS.idents0]
  rw [hl]; unfold C43.resolveP; cases C43.resolveGo [] 0 ops M <;> rfl

theorem metaCommitR_up_base (σ : C43.State C43.Formula C43.Query) (p : Nat)
    (ops : List (C43.MetaOpP C43.Formula C43.Query)) (M : List Nat) :
    metaCommitP L' (e.stUp σ) p ((ops.map C43.P2.MetaOpR.base).map e.mopRUp) M =
      e.mresUp (metaCommitP45 L σ p ops M) := by
  rw [metaCommitR_up hS hM, metaCommitRL_base hS]

/-- Every step of C-4.12's repaired machine over `L` is a C-5 step between embedded states. -/
theorem stepR_up {σ σ' : C43.State C43.Formula C43.Query} (h : C49.StepL L σ σ') :
    Step L' (e.stUp σ) (e.stUp σ') := by
  cases h with
  | inv p o args w zf Z outs h => exact e.step_up p o args w zf Z outs h
  | mc p ops M h =>
    exact .mc p (ops.map e.mopRUp) M (by rw [metaCommitR_up hS hM, h]; rfl)

theorem stepsR_up {σ σ' : C43.State C43.Formula C43.Query} (h : C49.StepsL L σ σ') :
    Steps L' (e.stUp σ) (e.stUp σ') := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (stepR_up hS hM s)

/-- **Reachability embeds** for C-4.12's repaired machine (placeholders in codes/constraints). -/
theorem reachableR_up {σ : C43.State C43.Formula C43.Query} (h : C49.ReachableL L σ) :
    Reachable L' (e.stUp σ) :=
  stepsR_up hS hM h

end Slot
end Emb

/-! ## The L0E instance -/

theorem slotOK_L0E (H : Str → Str) (cost5 : Formula → Struct → Params → Nat)
    (hcost : ∀ φ S P, cost5 (Formula.up φ) S (Params.up P) = C412.L0E.cost φ S P) :
    (embL0E H cost5 hcost).SlotOK where
  idents0 _ := rfl
  identsQ0 _ := rfl
  renF f φ := (Formula.up_ren f φ).symm
  renQ f q := (Query.up_ren f q).symm

/-- **NO-13 on L0E for C-4.12's repaired batches** (placeholders inside MO2 codes and MO5
constraints), `cost₅ = E₅^{64}`, every `H`, no hypothesis. -/
theorem metaCommitR_up_L0E5 (H : Str → Str) (σ : C43.State C43.Formula C43.Query) (p : Nat)
    (ops : List C43.P2.MetaOpR) (M : List Nat) :
    metaCommitP (L5 H (cost5 H)) ((embL0E H (cost5 H) (cost5_up H)).stUp σ) p
        (ops.map (embL0E H (cost5 H) (cost5_up H)).mopRUp) M =
      (embL0E H (cost5 H) (cost5_up H)).mresUp (C49.metaCommitRL C412.L0E σ p ops M) :=
  Emb.metaCommitR_up (slotOK_L0E H _ _) (metaOK_L0E H _ _) σ p ops M

/-- **Every C-4.12-reachable state (C-4.12's machine `StepL L0E`, repaired batches) embeds to a
C-5-reachable state** of `L5 H E₅^{64}`. -/
theorem reachableR_up_L0E5 (H : Str → Str) {σ : C43.State C43.Formula C43.Query}
    (h : C49.ReachableL C412.L0E σ) :
    Reachable (L5 H (cost5 H)) ((embL0E H (cost5 H) (cost5_up H)).stUp σ) :=
  Emb.reachableR_up (slotOK_L0E H _ _) (metaOK_L0E H _ _) h

end Quintessence.C5
