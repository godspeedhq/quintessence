import Quintessence.C6.Up6
import Quintessence.C5.Core

/-!
# C-6.2 M6-1: 𝓛0 on L₆ — `letOK6`, static sorts, state constraints, constraint vocabulary

Status: **Definitions + machine-checked conservativity.** Spec: `foundations/candidates/C-6.2.md`
(draft 2) Δ-A1 (FS-4.2: `t div t′`, `t mod t′` are `Int` terms). C-6.2 changes no 𝓛0 rule; these
are C-5.6's tests (`C5/Core.lean`) read through the two new term formers.

* `Term6.sortOf6` — `C5.Term.sortOf` with `div`, `mod` of sort `Int`;
* `Formula6.binders6`, `Formula6.letOK6` — C-5.6 Δ9's let-variable test on L₆;
* `Formula6.stateC6`, `Formula6.cvocab6` — FS-4.5's state-constraint test and MO5's constraint
  vocabulary.

Machine-checked: `sortOf6_up`, `binders6_up`, **`letOK6_up`**, `stateC6_up`, `cvocab6_up` — on an
embedded L₅ formula (or term) each test is C-5.6's.

Not here (M6-3): `progOK6`, `outSorts6`, the `Logic5` instance and Core6.
-/

set_option linter.unusedVariables false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Ref)
open Quintessence.C5 (ASrt isPost)

def Term6.sortOf6 (xs : List (Nat × Srt)) (asig : List ASrt) : Term6 → Option Srt
  | .var x => (xs.reverse.find? (fun e => decide (e.1 = x))).map Prod.snd
  | .const v => v.srt?
  | .arg i => match asig[i]? with | some (.atom s) => some s | _ => none
  | .mint _ _ => some .ident
  | .principal => some .prin
  | .add _ _ | .sub _ _ | .len _ | .mul _ _ | .div _ _ | .mod _ _ => some .int
  | .cat _ _ | .ser _ | .hash _ => some .str

theorem sortOf6_up (xs : List (Nat × Srt)) (asig : List ASrt) (t : C5.Term) :
    (Term6.up t).sortOf6 xs asig = t.sortOf xs asig := by
  cases t <;> rfl

def Formula6.binders6 : Formula6 → List Nat
  | .ex x _ φ | .all x _ φ => x :: φ.binders6
  | .ifp _ xs φ _ | .count _ xs φ | .sum _ xs _ φ => xs.map Prod.fst ++ φ.binders6
  | .tc xs ys φ _ _ => xs.map Prod.fst ++ ys.map Prod.fst ++ φ.binders6
  | .neg φ => φ.binders6
  | .conj φ ψ | .disj φ ψ => φ.binders6 ++ ψ.binders6
  | .letSum y xs _ φ ψ | .letCat y xs _ _ φ ψ => y :: (xs.map Prod.fst ++ φ.binders6 ++ ψ.binders6)
  | _ => []

/-- **`letOK6`**: C-5.6 Δ9's let-variable test (`C5.Formula.letOK`) on L₆. -/
def Formula6.letOK6 : List Nat → Formula6 → Bool
  | sc, .ex x _ φ | sc, .all x _ φ => φ.letOK6 (x :: sc)
  | sc, .ifp _ xs φ _ | sc, .count _ xs φ | sc, .sum _ xs _ φ => φ.letOK6 (xs.map Prod.fst ++ sc)
  | sc, .tc xs ys φ _ _ => φ.letOK6 (xs.map Prod.fst ++ ys.map Prod.fst ++ sc)
  | sc, .neg φ => φ.letOK6 sc
  | sc, .conj φ ψ | sc, .disj φ ψ => φ.letOK6 sc && ψ.letOK6 sc
  | sc, .letSum y xs _ φ ψ | sc, .letCat y xs _ _ φ ψ =>
    !decide (y ∈ sc) && !decide (y ∈ xs.map Prod.fst) && !decide (y ∈ φ.binders6) &&
      !decide (y ∈ ψ.binders6) && φ.letOK6 (xs.map Prod.fst ++ sc) && ψ.letOK6 (y :: sc)
  | _, _ => true

def Formula6.stateC6 (φ : Formula6) : Bool := φ.refs.all isPost && !φ.usesPrin && !φ.usesInvk

/-- MO5's constraint vocabulary on L₆ (`L5.cvocab` read on L₆). -/
def Formula6.cvocab6 (φ : Formula6) : Bool :=
  φ.args.isEmpty && φ.argRels.isEmpty && φ.mints.isEmpty && φ.wits.isEmpty && φ.letOK6 []

theorem binders6_up (φ : C5.Formula) : (Formula6.up φ).binders6 = φ.binders := by
  induction φ <;> simp_all [Formula6.up, Formula6.binders6, C5.Formula.binders]

/-- **`letOK6_up`**: on an embedded L₅ formula, `letOK6` is C-5.6's `letOK`. -/
theorem letOK6_up : ∀ (φ : C5.Formula) (sc : List Nat), (Formula6.up φ).letOK6 sc = φ.letOK sc := by
  intro φ
  induction φ <;> intro sc <;>
    simp_all [Formula6.up, Formula6.letOK6, C5.Formula.letOK, binders6_up]

theorem stateC6_up (φ : C5.Formula) : (Formula6.up φ).stateC6 = φ.stateC := by
  simp [Formula6.stateC6, C5.Formula.stateC]

theorem cvocab6_up (φ : C5.Formula) :
    (Formula6.up φ).cvocab6 = (φ.args.isEmpty && φ.argRels.isEmpty && φ.mints.isEmpty &&
      φ.wits.isEmpty && φ.letOK []) := by
  simp [Formula6.cvocab6, letOK6_up]

end Quintessence.C6
