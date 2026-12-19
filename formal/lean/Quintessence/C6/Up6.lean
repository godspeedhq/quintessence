import Quintessence.C6.L6
import Quintessence.C5.Conservative

/-!
# C-6.2 M6-1: the embedding L₅ → L₆ and its conservativity

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.2.md` (draft 2) M6-1 (`evalD6_up`),
§3.1(e), §3.3 RC-1 to RC-4.

`Term6.up`, `Formula6.up`, `Query6.up` embed L₅'s syntax (`C5.Term/Formula/Query`) into L₆.
Parameters are shared (`C5.Params`), so no parameter map is needed. Then, **for every `H`**:

* `evalT6_up`, `evalD6_up`, `letEnv6_up` — terms, satisfaction over every `(D, N, S, π̄, env, ρ)`,
  and the let-prefix assignment agree;
* `dom6_up`, `numBound6_up` — R-DOM and the `Num` bound agree (with every syntax function);
* **`eval6_up`** — `eval6 H (up φ) S P = C5.eval H φ S P`;
* **`evalQ6_up`** — `evalQ6 H (up q) S P = C5.evalQ H q S P`, as lists;
* `eval6_up_L0E`, `evalQ6_up_L0E` — composed with [MC-C5] `eval_up_L0E`, `evalQ_up_L0E`: on
  C-4.12's syntax, L₆'s evaluator is L0E's;
* `Formula6.up_inj`, `Term6.up_inj`, `Query6.up_inj` — the embedding is injective (needed by
  `InvokeUp.Emb`).

`up` maps every L₅ constructor to the L₆ constructor of the same name; it never produces `div` or
`mod`.
-/

set_option linter.unusedVariables false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop atomIn noBot sumI
  addV subV lenV ltV dedup headVals domOK env0 ρ0)
open Quintessence.C5 (Params mvals)

/-! ## The embedding -/

def Term6.up : C5.Term → Term6
  | .var x => .var x
  | .const v => .const v
  | .arg i => .arg i
  | .mint j xs => .mint j xs
  | .principal => .principal
  | .add a b => .add (Term6.up a) (Term6.up b)
  | .sub a b => .sub (Term6.up a) (Term6.up b)
  | .len a => .len (Term6.up a)
  | .mul a b => .mul (Term6.up a) (Term6.up b)
  | .cat a b => .cat (Term6.up a) (Term6.up b)
  | .ser a => .ser (Term6.up a)
  | .hash a => .hash (Term6.up a)

def Formula6.up : C5.Formula → Formula6
  | .rel r ts => .rel r (ts.map Term6.up)
  | .wit j ts => .wit j (ts.map Term6.up)
  | .xrel X ts => .xrel X (ts.map Term6.up)
  | .eq a b => .eq (Term6.up a) (Term6.up b)
  | .lt a b => .lt (Term6.up a) (Term6.up b)
  | .invk o => .invk o
  | .invkBot => .invkBot
  | .neg φ => .neg (Formula6.up φ)
  | .conj φ ψ => .conj (Formula6.up φ) (Formula6.up ψ)
  | .disj φ ψ => .disj (Formula6.up φ) (Formula6.up ψ)
  | .ex x s φ => .ex x s (Formula6.up φ)
  | .all x s φ => .all x s (Formula6.up φ)
  | .ifp X xs φ ts => .ifp X xs (Formula6.up φ) (ts.map Term6.up)
  | .tc xs ys φ ss ts => .tc xs ys (Formula6.up φ) (ss.map Term6.up) (ts.map Term6.up)
  | .count t xs φ => .count (Term6.up t) xs (Formula6.up φ)
  | .sum t xs u φ => .sum (Term6.up t) xs (Term6.up u) (Formula6.up φ)
  | .argRel i ts => .argRel i (ts.map Term6.up)
  | .letSum y xs u φ ψ => .letSum y xs (Term6.up u) (Formula6.up φ) (Formula6.up ψ)
  | .letCat y xs k u φ ψ => .letCat y xs (Term6.up k) (Term6.up u) (Formula6.up φ) (Formula6.up ψ)

def Query6.up (q : C5.Query) : Query6 := ⟨q.xs, q.out.map Term6.up, Formula6.up q.φ⟩

/-! ## Injectivity -/

/-- Left inverse on terms (`div`, `mod` go to a dummy). -/
def Term6.dn : Term6 → C5.Term
  | .var x => .var x
  | .const v => .const v
  | .arg i => .arg i
  | .mint j xs => .mint j xs
  | .principal => .principal
  | .add a b => .add (Term6.dn a) (Term6.dn b)
  | .sub a b => .sub (Term6.dn a) (Term6.dn b)
  | .len a => .len (Term6.dn a)
  | .mul a b => .mul (Term6.dn a) (Term6.dn b)
  | .cat a b => .cat (Term6.dn a) (Term6.dn b)
  | .ser a => .ser (Term6.dn a)
  | .hash a => .hash (Term6.dn a)
  | _ => .principal

def Formula6.dn : Formula6 → C5.Formula
  | .rel r ts => .rel r (ts.map Term6.dn)
  | .wit j ts => .wit j (ts.map Term6.dn)
  | .xrel X ts => .xrel X (ts.map Term6.dn)
  | .eq a b => .eq (Term6.dn a) (Term6.dn b)
  | .lt a b => .lt (Term6.dn a) (Term6.dn b)
  | .invk o => .invk o
  | .invkBot => .invkBot
  | .neg φ => .neg (Formula6.dn φ)
  | .conj φ ψ => .conj (Formula6.dn φ) (Formula6.dn ψ)
  | .disj φ ψ => .disj (Formula6.dn φ) (Formula6.dn ψ)
  | .ex x s φ => .ex x s (Formula6.dn φ)
  | .all x s φ => .all x s (Formula6.dn φ)
  | .ifp X xs φ ts => .ifp X xs (Formula6.dn φ) (ts.map Term6.dn)
  | .tc xs ys φ ss ts => .tc xs ys (Formula6.dn φ) (ss.map Term6.dn) (ts.map Term6.dn)
  | .count t xs φ => .count (Term6.dn t) xs (Formula6.dn φ)
  | .sum t xs u φ => .sum (Term6.dn t) xs (Term6.dn u) (Formula6.dn φ)
  | .argRel i ts => .argRel i (ts.map Term6.dn)
  | .letSum y xs u φ ψ => .letSum y xs (Term6.dn u) (Formula6.dn φ) (Formula6.dn ψ)
  | .letCat y xs k u φ ψ => .letCat y xs (Term6.dn k) (Term6.dn u) (Formula6.dn φ) (Formula6.dn ψ)

theorem Term6.dn_up (t : C5.Term) : Term6.dn (Term6.up t) = t := by
  induction t <;> simp_all [Term6.up, Term6.dn]

theorem Terms6.dn_up (ts : List C5.Term) : (ts.map Term6.up).map Term6.dn = ts := by
  simp [List.map_map, Function.comp_def, Term6.dn_up]

theorem Term6.dn_comp_up : Term6.dn ∘ Term6.up = id := funext Term6.dn_up

theorem Formula6.dn_up (φ : C5.Formula) : Formula6.dn (Formula6.up φ) = φ := by
  induction φ <;> simp_all [Formula6.up, Formula6.dn, Term6.dn_up, Terms6.dn_up, Term6.dn_comp_up]

theorem Term6.up_inj (a b : C5.Term) (h : Term6.up a = Term6.up b) : a = b := by
  rw [← Term6.dn_up a, h, Term6.dn_up]

theorem Formula6.up_inj (a b : C5.Formula) (h : Formula6.up a = Formula6.up b) : a = b := by
  rw [← Formula6.dn_up a, h, Formula6.dn_up]

theorem Query6.up_inj (a b : C5.Query) (h : Query6.up a = Query6.up b) : a = b := by
  cases a; cases b
  simp only [Query6.up, Query6.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h2' : _ = _ := congrArg (List.map Term6.dn) h2
  rw [Terms6.dn_up, Terms6.dn_up] at h2'
  rw [h1, h2', Formula6.up_inj _ _ h3]

/-! ## Terms -/

theorem evalT6_up (H : Str → Str) (P : Params) (env : Nat → Val) :
    ∀ t : C5.Term, evalT6 H P env (Term6.up t) = C5.evalT H P env t := by
  intro t
  induction t <;> simp_all [Term6.up, evalT6, C5.evalT]

theorem evalTs6_up (H : Str → Str) (P : Params) (env : Nat → Val) (ts : List C5.Term) :
    (ts.map Term6.up).map (evalT6 H P env) = ts.map (C5.evalT H P env) := by
  simp only [List.map_map, Function.comp_def, evalT6_up]

/-! ## Satisfaction -/

theorem sumOf6_up (H : Str → Str) (P : Params) (cands : List (List Val)) (xs : List Nat)
    (env : Nat → Val) (u : C5.Term) (sat : List Val → Bool) :
    sumOf6 H P cands xs env (Term6.up u) sat = C5.sumOf H P cands xs env u sat := by
  simp only [sumOf6, C5.sumOf, evalT6_up]

theorem catOf6_up (H : Str → Str) (P : Params) (cands : List (List Val)) (xs : List Nat)
    (env : Nat → Val) (k u : C5.Term) (sat : List Val → Bool) :
    catOf6 H P cands xs env (Term6.up k) (Term6.up u) sat = C5.catOf H P cands xs env k u sat := by
  simp only [catOf6, C5.catOf, evalT6_up]

/-- **The satisfaction relations agree** on L₅'s syntax, for every `H`, `D`, `N`, `S`, `π̄`,
binding and relation-variable valuation. -/
theorem evalD6_up (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    ∀ (φ : C5.Formula) env ρ,
      evalD6 H D N S P (Formula6.up φ) env ρ = C5.evalD H D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, evalTs6_up]
  | wit j ts => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, evalTs6_up]
  | xrel X ts => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, evalTs6_up]
  | eq a b => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, evalT6_up]
  | lt a b => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, evalT6_up]
  | invk o => intro env ρ; rfl
  | invkBot => intro env ρ; rfl
  | neg φ ih => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih]
  | conj φ ψ ih1 ih2 => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih1, ih2]
  | disj φ ψ ih1 ih2 => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih1, ih2]
  | ex x s φ ih => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih]
  | all x s φ ih => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih]
  | ifp X xs φ ts ih => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih, evalTs6_up]
  | tc xs ys φ ss ts ih => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih, evalTs6_up]
  | count t xs φ ih => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih, evalT6_up]
  | sum t xs u φ ih => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih, evalT6_up]
  | argRel i ts => intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, evalTs6_up]
  | letSum y xs u φ ψ ih1 ih2 =>
    intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih1, ih2, sumOf6_up]
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro env ρ; simp only [Formula6.up, evalD6, C5.evalD, ih1, ih2, catOf6_up]

theorem letEnv6_up (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    ∀ (φ : C5.Formula) env ρ, letEnv6 H D N S P (Formula6.up φ) env ρ = C5.letEnv H D N S P φ env ρ := by
  intro φ
  induction φ with
  | letSum y xs u φ ψ _ ih2 =>
    intro env ρ; simp only [Formula6.up, letEnv6, C5.letEnv, ih2, evalD6_up, sumOf6_up]
  | letCat y xs k u φ ψ _ ih2 =>
    intro env ρ; simp only [Formula6.up, letEnv6, C5.letEnv, ih2, evalD6_up, catOf6_up]
  | _ => intro env ρ; rfl

/-! ## Syntax functions -/

section SyntaxUp
attribute [local simp] Term6.up Term6.consts Term6.args Term6.mints Term6.mintAr Term6.usesPrin
  Term6.vars C5.Term.consts C5.Term.args C5.Term.mints C5.Term.mintAr C5.Term.usesPrin C5.Term.vars

@[simp] theorem Term6.consts_up (t : C5.Term) : (Term6.up t).consts = t.consts := by induction t <;> simp_all
@[simp] theorem Term6.args_up (t : C5.Term) : (Term6.up t).args = t.args := by induction t <;> simp_all
@[simp] theorem Term6.mints_up (t : C5.Term) : (Term6.up t).mints = t.mints := by induction t <;> simp_all
@[simp] theorem Term6.mintAr_up (t : C5.Term) : (Term6.up t).mintAr = t.mintAr := by induction t <;> simp_all
@[simp] theorem Term6.usesPrin_up (t : C5.Term) : (Term6.up t).usesPrin = t.usesPrin := by
  induction t <;> simp_all
@[simp] theorem Term6.vars_up (t : C5.Term) : (Term6.up t).vars = t.vars := by induction t <;> simp_all

end SyntaxUp

@[simp] theorem Terms6.consts_up (ts : List C5.Term) : Terms6.consts (ts.map Term6.up) = C5.Terms.consts ts := by
  simp [Terms6.consts, C5.Terms.consts, List.flatMap_map]
@[simp] theorem Terms6.args_up (ts : List C5.Term) : Terms6.args (ts.map Term6.up) = C5.Terms.args ts := by
  simp [Terms6.args, C5.Terms.args, List.flatMap_map]
@[simp] theorem Terms6.mints_up (ts : List C5.Term) : Terms6.mints (ts.map Term6.up) = C5.Terms.mints ts := by
  simp [Terms6.mints, C5.Terms.mints, List.flatMap_map]
@[simp] theorem Terms6.mintAr_up (ts : List C5.Term) : Terms6.mintAr (ts.map Term6.up) = C5.Terms.mintAr ts := by
  simp [Terms6.mintAr, C5.Terms.mintAr, List.flatMap_map]
@[simp] theorem Terms6.usesPrin_up (ts : List C5.Term) :
    Terms6.usesPrin (ts.map Term6.up) = C5.Terms.usesPrin ts := by
  simp [Terms6.usesPrin, C5.Terms.usesPrin, List.any_map, Function.comp_def]
@[simp] theorem Terms6.vars_up (ts : List C5.Term) : Terms6.vars (ts.map Term6.up) = C5.Terms.vars ts := by
  simp [Terms6.vars, C5.Terms.vars, List.flatMap_map]

section FormulaUp
attribute [local simp] Formula6.up Formula6.refs Formula6.consts Formula6.args Formula6.argRels
  Formula6.mints Formula6.mintAr Formula6.wits Formula6.usesPrin Formula6.usesInvk Formula6.cntAr
  C5.Formula.refs C5.Formula.consts C5.Formula.args C5.Formula.argRels C5.Formula.mints
  C5.Formula.mintAr C5.Formula.wits C5.Formula.usesPrin C5.Formula.usesInvk C5.Formula.cntAr

@[simp] theorem Formula6.refs_up (φ : C5.Formula) : (Formula6.up φ).refs = φ.refs := by
  induction φ <;> simp_all
@[simp] theorem Formula6.consts_up (φ : C5.Formula) : (Formula6.up φ).consts = φ.consts := by
  induction φ <;> simp_all
@[simp] theorem Formula6.args_up (φ : C5.Formula) : (Formula6.up φ).args = φ.args := by
  induction φ <;> simp_all
@[simp] theorem Formula6.argRels_up (φ : C5.Formula) : (Formula6.up φ).argRels = φ.argRels := by
  induction φ <;> simp_all
@[simp] theorem Formula6.mints_up (φ : C5.Formula) : (Formula6.up φ).mints = φ.mints := by
  induction φ <;> simp_all
@[simp] theorem Formula6.mintAr_up (φ : C5.Formula) : (Formula6.up φ).mintAr = φ.mintAr := by
  induction φ <;> simp_all
@[simp] theorem Formula6.wits_up (φ : C5.Formula) : (Formula6.up φ).wits = φ.wits := by
  induction φ <;> simp_all
@[simp] theorem Formula6.usesPrin_up (φ : C5.Formula) : (Formula6.up φ).usesPrin = φ.usesPrin := by
  induction φ <;> simp_all
@[simp] theorem Formula6.usesInvk_up (φ : C5.Formula) : (Formula6.up φ).usesInvk = φ.usesInvk := by
  induction φ <;> simp_all
@[simp] theorem Formula6.cntAr_up (φ : C5.Formula) : (Formula6.up φ).cntAr = φ.cntAr := by
  induction φ <;> simp_all

end FormulaUp

theorem dom6_up (φ : C5.Formula) (ts : List C5.Term) (S : Struct) (P : Params) :
    dom6 (Formula6.up φ) (ts.map Term6.up) S P = C5.dom φ ts S P := by
  simp only [dom6, C5.dom, Formula6.refs_up, Formula6.consts_up, Terms6.consts_up, Formula6.args_up,
    Terms6.args_up, Formula6.argRels_up, Formula6.mints_up, Terms6.mints_up, Formula6.wits_up,
    Formula6.usesPrin_up, Terms6.usesPrin_up, Formula6.usesInvk_up]

theorem numBound6_up (D : List Val) (φ : C5.Formula) : numBound6 D (Formula6.up φ) = C5.numBound D φ := by
  simp [numBound6, C5.numBound]

/-! ## Conservativity of L₆ over L₅ -/

/-- **M6-1 `eval6_up`: conservativity (sentences).** For every `H`, an L₅ sentence evaluates in L₆
exactly as in L₅. -/
theorem eval6_up (H : Str → Str) (φ : C5.Formula) (S : Struct) (P : Params) :
    eval6 H (Formula6.up φ) S P = C5.eval H φ S P := by
  have hd := dom6_up φ [] S P
  simp only [List.map_nil] at hd
  simp only [eval6, C5.eval, hd, numBound6_up, evalD6_up]

/-- **M6-1 `evalQ6_up`: conservativity (queries)**, as lists (same answers, same order). -/
theorem evalQ6_up (H : Str → Str) (q : C5.Query) (S : Struct) (P : Params) :
    evalQ6 H (Query6.up q) S P = C5.evalQ H q S P := by
  have hd := dom6_up q.φ q.out S P
  simp only [evalQ6, C5.evalQ, Query6.up, hd, numBound6_up, evalD6_up, letEnv6_up, evalTs6_up]

/-- Composed with [MC-C5] `eval_up_L0E`: on C-4.12's syntax, L₆'s evaluator is L0E's. -/
theorem eval6_up_L0E (H : Str → Str) (φ : C43.Formula) (S : Struct) (P : C43.Params) :
    eval6 H (Formula6.up (C5.Formula.up φ)) S (C5.Params.up P) = C412.L0E.eval φ S P := by
  rw [eval6_up, C5.eval_up_L0E]

theorem evalQ6_up_L0E (H : Str → Str) (q : C43.Query) (S : Struct) (P : C43.Params) :
    evalQ6 H (Query6.up (C5.Query.up q)) S (C5.Params.up P) = C412.L0E.evalQ q S P := by
  rw [evalQ6_up, C5.evalQ_up_L0E]

end Quintessence.C6
