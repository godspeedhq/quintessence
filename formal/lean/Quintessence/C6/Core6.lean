import Quintessence.C6.Mor
import Quintessence.C6.WF6
import Quintessence.C6.Cost6
import Quintessence.C5.MetaUpR

/-!
# C-6.2 M6-3: Core6 = the C-5 core over L₆ / E₆, and its conservativity

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.2.md` (draft 2) M6-3 ("Core6 = the
C-5 core over L₆/E₆ (no other change)"), freeze condition C6-1.

* `L6 H cost : Logic5 Formula6 Query6` — L₆ as a core logic, field for field the C-5 instance
  `L5` (`C5/Core.lean`) with the L₆ syntax functions: `Formula6.idents`, `Query6.idents`,
  `Formula6.argRelAr6`, `Formula6.letSorts6`, `Query6.outSorts6` (static sorts by `sortOf6`:
  `div`/`mod` are `int`), `Formula6.progOK6` / `Query6.progOK6` (𝓛0 with `letOK6`), constraint
  vocabulary `cvocab6`, `stateC6`, Ident substitution `Formula6.ren` / `Query6.ren`.
* **Core6** is `C5.invoke (L6 H (cost6 H))`, `C5.metaCommitP (L6 H (cost6 H))`,
  `C5.Reachable (L6 H (cost6 H))`: the C-5 core functions are generic in the logic, so no clause
  of the machine is re-stated.
* `mor56 H : Mor (L5 H (cost5 H)) (L6 H (cost6 H))` — the syntactic embedding `Formula6.up`
  preserves everything the core reads (`eval6_up`, `evalQ6_up`, `cost6_up`, `letOK6_up`, …).
* **`invoke_up_C56`**, **`metaCommitP_up_C56`**, **`reachable_up_C56`** — C-5's machine embeds
  into Core6 (every argument list, allocator choice, mint list, every `H`, no hypothesis).
* Composed with [MC-C5]'s C-4.12 → C-5 results (`invoke_up_L0E`, `metaCommitP_up_L0E5`,
  `metaCommitR_up_L0E5`, `reachable_up_L0E5`, `reachableR_up_L0E5`) through `cost5_up`:
  **`invoke_up_L0E6`**, `metaCommitP_up_L0E6`, **`metaCommitR_up_L0E6`**, `reachable_up_L0E6`,
  **`reachableR_up_L0E6`** — C-4.12's machine embeds into Core6, with **no cost hypothesis**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5 (Params AVal ASrt Logic5 sigOK isPost)

/-! ## L₆ syntax functions read by the core -/

def Formula6.idents (φ : Formula6) : List Nat :=
  φ.refs.map Ref.head ++ φ.consts.filterMap Val.ident?

def Query6.idents (q : Query6) : List Nat :=
  q.φ.refs.map Ref.head ++ (q.φ.consts ++ Terms6.consts q.out).filterMap Val.ident?

def Formula6.argRelAr6 : Formula6 → List (Nat × Nat)
  | .argRel i ts => [(i, ts.length)]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.argRelAr6
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.argRelAr6 ++ ψ.argRelAr6
  | _ => []

def Formula6.letSorts6 : Formula6 → List (Nat × Srt)
  | .letSum y _ _ _ ψ => (y, .int) :: ψ.letSorts6
  | .letCat y _ _ _ _ ψ => (y, .str) :: ψ.letSorts6
  | _ => []

/-- FS-5.2(5) output sorts on L₆ (`div`/`mod` terms have static sort `int`). -/
def Query6.outSorts6 (asig : List ASrt) (q : Query6) : Option (List Srt) :=
  if (q.xs.map Prod.fst).Nodup then q.out.mapM (Term6.sortOf6 (q.xs ++ q.φ.letSorts6) asig) else none

def Formula6.progOK6 (asig : List ASrt) (nW : Nat) (mintArs : List Nat) (mintOK : Bool) (φ : Formula6) : Bool :=
  sigOK asig φ.args φ.argRelAr6 && φ.wits.all (· < nW) && !φ.usesInvk &&
    (if mintOK then φ.mintAr.all (fun e => decide (mintArs[e.1]? = some e.2)) else φ.mintAr.isEmpty) &&
    φ.letOK6 []

def Query6.progOK6 (asig : List ASrt) (nW : Nat) (mintArs : List Nat) (mintOK : Bool) (q : Query6) : Bool :=
  q.φ.progOK6 asig nW mintArs mintOK && q.φ.letOK6 (q.xs.map Prod.fst) && sigOK asig (Terms6.args q.out) [] &&
    (if mintOK then (Terms6.mintAr q.out).all (fun e => decide (mintArs[e.1]? = some e.2))
     else (Terms6.mintAr q.out).isEmpty)

section Ren
variable (π : Nat → Nat)

def Term6.ren : Term6 → Term6
  | .var x => .var x
  | .const v => .const (v.ren π)
  | .arg i => .arg i
  | .mint j xs => .mint j xs
  | .principal => .principal
  | .add a b => .add (Term6.ren a) (Term6.ren b)
  | .sub a b => .sub (Term6.ren a) (Term6.ren b)
  | .len a => .len (Term6.ren a)
  | .mul a b => .mul (Term6.ren a) (Term6.ren b)
  | .cat a b => .cat (Term6.ren a) (Term6.ren b)
  | .ser a => .ser (Term6.ren a)
  | .hash a => .hash (Term6.ren a)
  | .div a b => .div (Term6.ren a) (Term6.ren b)
  | .mod a b => .mod (Term6.ren a) (Term6.ren b)

def Formula6.ren : Formula6 → Formula6
  | .rel r ts => .rel (r.ren π) (ts.map (Term6.ren π))
  | .wit j ts => .wit j (ts.map (Term6.ren π))
  | .xrel X ts => .xrel X (ts.map (Term6.ren π))
  | .eq a b => .eq (Term6.ren π a) (Term6.ren π b)
  | .lt a b => .lt (Term6.ren π a) (Term6.ren π b)
  | .invk o => .invk (π o)
  | .invkBot => .invkBot
  | .neg φ => .neg (Formula6.ren φ)
  | .conj φ ψ => .conj (Formula6.ren φ) (Formula6.ren ψ)
  | .disj φ ψ => .disj (Formula6.ren φ) (Formula6.ren ψ)
  | .ex x s φ => .ex x s (Formula6.ren φ)
  | .all x s φ => .all x s (Formula6.ren φ)
  | .ifp X xs φ ts => .ifp X xs (Formula6.ren φ) (ts.map (Term6.ren π))
  | .tc xs ys φ ss ts => .tc xs ys (Formula6.ren φ) (ss.map (Term6.ren π)) (ts.map (Term6.ren π))
  | .count t xs φ => .count (Term6.ren π t) xs (Formula6.ren φ)
  | .sum t xs u φ => .sum (Term6.ren π t) xs (Term6.ren π u) (Formula6.ren φ)
  | .argRel i ts => .argRel i (ts.map (Term6.ren π))
  | .letSum y xs u φ ψ => .letSum y xs (Term6.ren π u) (Formula6.ren φ) (Formula6.ren ψ)
  | .letCat y xs k u φ ψ => .letCat y xs (Term6.ren π k) (Term6.ren π u) (Formula6.ren φ) (Formula6.ren ψ)

def Query6.ren (q : Query6) : Query6 := ⟨q.xs, q.out.map (Term6.ren π), Formula6.ren π q.φ⟩

end Ren

/-- **L₆(H) as a core logic** (C-6.2 M6-3): the C-5 instance `L5` with L₆'s syntax functions. -/
def L6 (H : Str → Str) (cost : Formula6 → Struct → Params → Nat) : Logic5 Formula6 Query6 where
  eval := eval6 H
  cost := cost
  evalQ := evalQ6 H
  refs := Formula6.refs
  refsQ := fun q => q.φ.refs
  idents := Formula6.idents
  identsQ := Query6.idents
  outSorts := Query6.outSorts6
  arity := fun q => q.out.length
  progOK := Formula6.progOK6
  progOKQ := Query6.progOK6
  cvocab := Formula6.cvocab6
  stateC := Formula6.stateC6
  renF := Formula6.ren
  renQ := Query6.ren

/-! ## The embedding L₅ → L₆ preserves what the core reads -/

@[simp] theorem argRelAr6_up (φ : C5.Formula) : (Formula6.up φ).argRelAr6 = φ.argRelAr := by
  induction φ <;> simp_all [Formula6.up, Formula6.argRelAr6, C5.Formula.argRelAr]

@[simp] theorem letSorts6_up (φ : C5.Formula) : (Formula6.up φ).letSorts6 = φ.letSorts := by
  induction φ <;> simp_all [Formula6.up, Formula6.letSorts6, C5.Formula.letSorts]

theorem mapM_sortOf6_up (xs : List (Nat × Srt)) (asig : List ASrt) :
    ∀ ts : List C5.Term, (ts.map Term6.up).mapM (Term6.sortOf6 xs asig) = ts.mapM (C5.Term.sortOf xs asig)
  | [] => rfl
  | t :: ts => by simp [List.mapM_cons, sortOf6_up, mapM_sortOf6_up xs asig ts]

theorem Term6.ren_up (f : Nat → Nat) (t : C5.Term) : Term6.ren f (Term6.up t) = Term6.up (C5.Term.ren f t) := by
  induction t <;> simp_all [Term6.up, Term6.ren, C5.Term.ren]

theorem Formula6.ren_up (f : Nat → Nat) (φ : C5.Formula) :
    Formula6.ren f (Formula6.up φ) = Formula6.up (C5.Formula.ren f φ) := by
  induction φ <;> simp_all [Formula6.up, Formula6.ren, C5.Formula.ren, List.map_map, Function.comp_def,
    Term6.ren_up]

theorem Query6.ren_up (f : Nat → Nat) (q : C5.Query) :
    Query6.ren f (Query6.up q) = Query6.up (C5.Query.ren f q) := by
  simp [Query6.up, Query6.ren, C5.Query.ren, Formula6.ren_up, List.map_map, Function.comp_def, Term6.ren_up]

/-- **The C-5 → C-6 morphism of core logics**, for every `H`, with the real costs (E₅^{64}, E₆^{64}). -/
def mor56 (H : Str → Str) : Mor (C5.L5 H (C5.cost5 H)) (L6 H (cost6 H)) where
  uF := Formula6.up
  uQ := Query6.up
  injF := Formula6.up_inj
  injQ := Query6.up_inj
  eval := eval6_up H
  cost := cost6_up H
  evalQ := evalQ6_up H
  refs := Formula6.refs_up
  refsQ q := Formula6.refs_up q.φ
  idents φ := by
    show Formula6.idents (Formula6.up φ) = C5.Formula.idents φ
    simp [Formula6.idents, C5.Formula.idents]
  identsQ q := by
    show Query6.idents (Query6.up q) = C5.Query.idents q
    simp [Query6.idents, C5.Query.idents, Query6.up]
  arity q := by simp [L6, C5.L5, Query6.up]
  outSorts asig q := by
    show Query6.outSorts6 asig (Query6.up q) = C5.Query.outSorts asig q
    simp only [Query6.outSorts6, C5.Query.outSorts, Query6.up, letSorts6_up, mapM_sortOf6_up]
  progOK asig nW ars b φ := by
    show Formula6.progOK6 asig nW ars b (Formula6.up φ) = C5.Formula.progOK asig nW ars b φ
    simp [Formula6.progOK6, C5.Formula.progOK, letOK6_up]
  progOKQ asig nW ars b q := by
    show Query6.progOK6 asig nW ars b (Query6.up q) = C5.Query.progOK asig nW ars b q
    simp [Query6.progOK6, C5.Query.progOK, Formula6.progOK6, C5.Formula.progOK, Query6.up, letOK6_up]
  cvocab φ := cvocab6_up φ
  stateC φ := stateC6_up φ
  renF f φ := Formula6.ren_up f φ
  renQ f q := Query6.ren_up f q

/-! ## C-5 → Core6 -/

/-- **`invoke_up_C56`**: on an embedded C-5 state, Core6's `invoke` (logic `L6 H E₆^{64}`) is the
embedding of C-5's (`L5 H E₅^{64}`), for every argument list (atoms and `Rel` values), every
allocator choice, every `H`. -/
theorem invoke_up_C56 (H : Str → Str) (σ : C5.State C5.Formula C5.Query) (p o : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    C5.invoke (L6 H (cost6 H)) ((mor56 H).stUp σ) p o args w zf =
      (mor56 H).resUp (C5.invoke (C5.L5 H (C5.cost5 H)) σ p o args w zf) :=
  (mor56 H).invoke_up σ p o args w zf

/-- **`metaCommitP_up_C56`**: FS-6 (placeholders inside codes and constraints included). -/
theorem metaCommitP_up_C56 (H : Str → Str) (σ : C5.State C5.Formula C5.Query) (p : Nat)
    (ops : List (C5.MetaOpP C5.Formula C5.Query)) (M : List Nat) :
    C5.metaCommitP (L6 H (cost6 H)) ((mor56 H).stUp σ) p (ops.map (mor56 H).mopPUp) M =
      (mor56 H).mresUp (C5.metaCommitP (C5.L5 H (C5.cost5 H)) σ p ops M) :=
  (mor56 H).metaCommitP_up σ p ops M

/-- The resolved-operation form (MO1–MO10 on a resolved batch). -/
theorem metaCommit_up_C56 (H : Str → Str) (σ : C5.State C5.Formula C5.Query) (p : Nat)
    (ops : List (C5.MetaOp C5.Formula C5.Query)) :
    C5.metaCommit (L6 H (cost6 H)) ((mor56 H).stUp σ) p (ops.map (mor56 H).mopUp) =
      (mor56 H).mresUp (C5.metaCommit (C5.L5 H (C5.cost5 H)) σ p ops) :=
  (mor56 H).metaCommit_up σ p ops

/-- **`reachable_up_C56`**: every C-5-reachable state embeds to a Core6-reachable state. -/
theorem reachable_up_C56 (H : Str → Str) {σ : C5.State C5.Formula C5.Query}
    (h : C5.Reachable (C5.L5 H (C5.cost5 H)) σ) :
    C5.Reachable (L6 H (cost6 H)) ((mor56 H).stUp σ) :=
  (mor56 H).reachable_up h

/-! ## C-4.12 → Core6 (no cost hypothesis) -/

/-- The composed state map C-4.12 → C-5 → C-6. -/
abbrev stUp6 (H : Str → Str) (σ : C43.State C43.Formula C43.Query) : C5.State Formula6 Query6 :=
  (mor56 H).stUp ((C5.embL0E H (C5.cost5 H) (C5.cost5_up H)).stUp σ)

/-- **`invoke_up_L0E6`**: on an embedded C-4.12 state with atom arguments, Core6's `invoke` is
C-4.12's `invoke` over L0E (through both embeddings), for every `H` and allocator choice, with
**no cost hypothesis** (`cost5_up`; `cost6_up_L0E` is the composed agreement). -/
theorem invoke_up_L0E6 (H : Str → Str) (σ : C43.State C43.Formula C43.Query) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    C5.invoke (L6 H (cost6 H)) (stUp6 H σ) p o (args.map AVal.atom) w zf =
      (mor56 H).resUp ((C5.embL0E H (C5.cost5 H) (C5.cost5_up H)).resUp
        (C43.invoke C412.L0E σ p o args w zf)) := by
  rw [stUp6, invoke_up_C56, C5.invoke_up_L0E]

theorem metaCommitP_up_L0E6 (H : Str → Str) (σ : C43.State C43.Formula C43.Query) (p : Nat)
    (ops : List (C43.MetaOpP C43.Formula C43.Query)) (M : List Nat) :
    C5.metaCommitP (L6 H (cost6 H)) (stUp6 H σ) p
        ((ops.map (C5.embL0E H (C5.cost5 H) (C5.cost5_up H)).mopPUp).map (mor56 H).mopPUp) M =
      (mor56 H).mresUp ((C5.embL0E H (C5.cost5 H) (C5.cost5_up H)).mresUp
        (C5.metaCommitP45 C412.L0E σ p ops M)) := by
  rw [stUp6, metaCommitP_up_C56, C5.metaCommitP_up_L0E5]

/-- **`metaCommitR_up_L0E6`**: C-4.12's repaired meta-commit (placeholders inside MO2 codes and
MO5 constraints) embeds into Core6, every `H`, no cost hypothesis. -/
theorem metaCommitR_up_L0E6 (H : Str → Str) (σ : C43.State C43.Formula C43.Query) (p : Nat)
    (ops : List C43.P2.MetaOpR) (M : List Nat) :
    C5.metaCommitP (L6 H (cost6 H)) (stUp6 H σ) p
        ((ops.map (C5.embL0E H (C5.cost5 H) (C5.cost5_up H)).mopRUp).map (mor56 H).mopPUp) M =
      (mor56 H).mresUp ((C5.embL0E H (C5.cost5 H) (C5.cost5_up H)).mresUp
        (C49.metaCommitRL C412.L0E σ p ops M)) := by
  rw [stUp6, metaCommitP_up_C56, C5.metaCommitR_up_L0E5]

theorem reachable_up_L0E6 (H : Str → Str) {σ : C43.State C43.Formula C43.Query}
    (h : C43.Reachable C412.L0E σ) : C5.Reachable (L6 H (cost6 H)) (stUp6 H σ) :=
  reachable_up_C56 H (C5.reachable_up_L0E5 H h)

/-- **`reachableR_up_L0E6`**: every state reachable in C-4.12's repaired machine embeds to a
Core6-reachable state, every `H`, no cost hypothesis. -/
theorem reachableR_up_L0E6 (H : Str → Str) {σ : C43.State C43.Formula C43.Query}
    (h : C49.ReachableL C412.L0E σ) : C5.Reachable (L6 H (cost6 H)) (stUp6 H σ) :=
  reachable_up_C56 H (C5.reachableR_up_L0E5 H h)

end Quintessence.C6
