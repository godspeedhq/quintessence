import Quintessence.C5.L5
import Quintessence.C412.Cost

/-!
# Conservativity: L₅ evaluation restricted to C-4.12's syntax is L0E's evaluation

Status: **Machine-checked** (phase 1). Spec: C-5.4 Δ12 FS-4.6 ("Clause (ii) holds for every
L₀ formula [IA]") and §3.1(l).

`Term.up`, `Formula.up`, `Query.up` embed C-4.12's syntax (`C43.Term/Formula/Query`, the
syntax of the L0E machine) into L₅; `Params.up` embeds a C-4.12 parameter tuple (every
argument atomic). Then, **for every `H`**:

* `evalD_up` — the satisfaction relations agree on every `(D, N, S, env, ρ)`;
* `eval_up` / `eval_up_L0E` — `eval_H(up φ, S, up π̄) = L0E.eval(φ, S, π̄)` (= `C48.evalC`);
* `evalQ_up` / `evalQ_up_L0E` — `evalQ_H(up q, S, up π̄) = L0E.evalQ(q, S, π̄)`, **as lists**;
* `eval_atomArgs`, `evalQ_atomArgs` — the same for any L₅ parameter tuple whose arguments are
  all atoms (no `Rel` argument), via `Params.down`.

So on inputs with no new sort, operation, let or `ARG_i`, the L₅ evaluator **is** the L0E
evaluator: C-4.12's evaluation is embedded. What is **not** covered here: the cost function
(E₅ is not ported, so L0E's `cost` is not compared) and invocation-level conservativity
(`invoke` of the C-5 machine against `invoke L0E`); both are open in `RECHECK.md`.
-/

set_option linter.unusedVariables false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop atomIn noBot sumI
  addV subV lenV ltV dedup headVals domOK env0 ρ0)

/-! ## The embedding -/

def Term.up : C43.Term → Term
  | .var x => .var x
  | .const v => .const v
  | .arg i => .arg i
  | .mint j xs => .mint j xs
  | .principal => .principal
  | .add a b => .add (Term.up a) (Term.up b)
  | .sub a b => .sub (Term.up a) (Term.up b)
  | .len a => .len (Term.up a)

def Formula.up : C43.Formula → Formula
  | .rel r ts => .rel r (ts.map Term.up)
  | .wit j ts => .wit j (ts.map Term.up)
  | .xrel X ts => .xrel X (ts.map Term.up)
  | .eq a b => .eq (Term.up a) (Term.up b)
  | .lt a b => .lt (Term.up a) (Term.up b)
  | .invk o => .invk o
  | .invkBot => .invkBot
  | .neg φ => .neg (Formula.up φ)
  | .conj φ ψ => .conj (Formula.up φ) (Formula.up ψ)
  | .disj φ ψ => .disj (Formula.up φ) (Formula.up ψ)
  | .ex x s φ => .ex x s (Formula.up φ)
  | .all x s φ => .all x s (Formula.up φ)
  | .ifp X xs φ ts => .ifp X xs (Formula.up φ) (ts.map Term.up)
  | .tc xs ys φ ss ts => .tc xs ys (Formula.up φ) (ss.map Term.up) (ts.map Term.up)
  | .count t xs φ => .count (Term.up t) xs (Formula.up φ)
  | .sum t xs u φ => .sum (Term.up t) xs (Term.up u) (Formula.up φ)

def Query.up (q : C43.Query) : Query := ⟨q.xs, q.out.map Term.up, Formula.up q.φ⟩

/-- A C-4.12 parameter tuple: every argument is an atom. -/
def Params.up (P : C43.Params) : Params := ⟨P.args.map AVal.atom, P.wit, P.minted, P.principal, P.invoked⟩

def AVal.atomOr : AVal → Val
  | .atom v => v
  | .rel _ => .bot

/-- Forget `Rel` arguments (used only when there are none). -/
def Params.down (P : Params) : C43.Params := ⟨P.args.map AVal.atomOr, P.wit, P.minted, P.principal, P.invoked⟩

def AVal.isAtom : AVal → Bool
  | .atom _ => true
  | .rel _ => false

theorem Params.up_down (P : Params) (h : ∀ a ∈ P.args, a.isAtom = true) : Params.up P.down = P := by
  cases P with
  | mk args wit minted pr inv =>
    simp only [Params.up, Params.down, Params.mk.injEq, and_true, List.map_map]
    conv => rhs; rw [← List.map_id args]
    apply List.map_congr_left
    intro a ha
    cases a with
    | atom v => rfl
    | rel R => simp [AVal.isAtom] at h; exact absurd (h _ ha) (by simp)

/-! ## Terms -/

theorem argAtom_up (P : C43.Params) (i : Nat) : argAtom (Params.up P) i = P.args.getD i .bot := by
  simp only [argAtom, Params.up, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases P.args[i]? <;> rfl

theorem argRel_up (P : C43.Params) (i : Nat) : argRel (Params.up P) i = [] := by
  simp only [argRel, Params.up, List.getElem?_map]
  cases P.args[i]? <;> rfl

theorem evalT_up (H : Str → Str) (P : C43.Params) (env : Nat → Val) :
    ∀ t : C43.Term, evalT H (Params.up P) env (Term.up t) = C43.evalT P env t := by
  intro t
  induction t with
  | var x => rfl
  | const v => rfl
  | arg i => exact argAtom_up P i
  | mint j xs => rfl
  | principal => rfl
  | add a b iha ihb => simp only [Term.up, evalT, C43.evalT, iha, ihb]
  | sub a b iha ihb => simp only [Term.up, evalT, C43.evalT, iha, ihb]
  | len a ih => simp only [Term.up, evalT, C43.evalT, ih]

theorem evalTs_up (H : Str → Str) (P : C43.Params) (env : Nat → Val) (ts : List C43.Term) :
    (ts.map Term.up).map (evalT H (Params.up P) env) = ts.map (C43.evalT P env) := by
  simp only [List.map_map, Function.comp_def, evalT_up]

/-! ## Satisfaction -/

/-- **The satisfaction relations agree** on C-4.12's syntax, for every `H`, `D`, `N`, `S`,
binding and relation-variable valuation. -/
theorem evalD_up (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : C43.Params) :
    ∀ (φ : C43.Formula) env ρ,
      evalD H D N S (Params.up P) (Formula.up φ) env ρ = C48.evalDC D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, evalTs_up]
  | wit j ts => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, evalTs_up]; rfl
  | xrel X ts => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, evalTs_up]
  | eq a b => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, evalT_up]
  | lt a b => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, evalT_up]
  | invk o => intro env ρ; rfl
  | invkBot => intro env ρ; rfl
  | neg φ ih => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih]
  | conj φ ψ ih1 ih2 => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih1, ih2]
  | disj φ ψ ih1 ih2 => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih1, ih2]
  | ex x s φ ih => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih]
  | all x s φ ih => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih]
  | ifp X xs φ ts ih => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih, evalTs_up]
  | tc xs ys φ ss ts ih => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih, evalTs_up]
  | count t xs φ ih => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih, evalT_up]
  | sum t xs u φ ih => intro env ρ; simp only [Formula.up, evalD, C48.evalDC, ih, evalT_up]

theorem letEnv_up (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params)
    (φ : C43.Formula) (env : Nat → Val) (ρ : Nat → List (List Val)) :
    letEnv H D N S P (Formula.up φ) env ρ = env := by
  cases φ <;> rfl

/-! ## Syntax functions -/

theorem Term.consts_up (t : C43.Term) : (Term.up t).consts = t.consts := by
  induction t <;> simp_all [Term.up, Term.consts, C43.Term.consts]
theorem Term.args_up (t : C43.Term) : (Term.up t).args = t.args := by
  induction t <;> simp_all [Term.up, Term.args, C43.Term.args]
theorem Term.mints_up (t : C43.Term) : (Term.up t).mints = t.mints := by
  induction t <;> simp_all [Term.up, Term.mints, C43.Term.mints]
theorem Term.usesPrin_up (t : C43.Term) : (Term.up t).usesPrin = t.usesPrin := by
  induction t <;> simp_all [Term.up, Term.usesPrin, C43.Term.usesPrin]

theorem Terms.consts_up (ts : List C43.Term) : Terms.consts (ts.map Term.up) = C43.Terms.consts ts := by
  simp [Terms.consts, C43.Terms.consts, List.flatMap_map, Term.consts_up]
theorem Terms.args_up (ts : List C43.Term) : Terms.args (ts.map Term.up) = C43.Terms.args ts := by
  simp [Terms.args, C43.Terms.args, List.flatMap_map, Term.args_up]
theorem Terms.mints_up (ts : List C43.Term) : Terms.mints (ts.map Term.up) = C43.Terms.mints ts := by
  simp [Terms.mints, C43.Terms.mints, List.flatMap_map, Term.mints_up]
theorem Terms.usesPrin_up (ts : List C43.Term) :
    Terms.usesPrin (ts.map Term.up) = C43.Terms.usesPrin ts := by
  simp [Terms.usesPrin, C43.Terms.usesPrin, List.any_map, Function.comp_def, Term.usesPrin_up]

theorem Formula.refs_up (φ : C43.Formula) : (Formula.up φ).refs = φ.refs := by
  induction φ <;> simp_all [Formula.up, Formula.refs, C43.Formula.refs]
theorem Formula.consts_up (φ : C43.Formula) : (Formula.up φ).consts = φ.consts := by
  induction φ <;> simp_all [Formula.up, Formula.consts, C43.Formula.consts, Terms.consts_up, Term.consts_up]
theorem Formula.args_up (φ : C43.Formula) : (Formula.up φ).args = φ.args := by
  induction φ <;> simp_all [Formula.up, Formula.args, C43.Formula.args, Terms.args_up, Term.args_up]
theorem Formula.argRels_up (φ : C43.Formula) : (Formula.up φ).argRels = [] := by
  induction φ <;> simp_all [Formula.up, Formula.argRels]
theorem Formula.mints_up (φ : C43.Formula) : (Formula.up φ).mints = φ.mints := by
  induction φ <;> simp_all [Formula.up, Formula.mints, C43.Formula.mints, Terms.mints_up, Term.mints_up]
theorem Formula.wits_up (φ : C43.Formula) : (Formula.up φ).wits = φ.wits := by
  induction φ <;> simp_all [Formula.up, Formula.wits, C43.Formula.wits]
theorem Formula.usesPrin_up (φ : C43.Formula) : (Formula.up φ).usesPrin = φ.usesPrin := by
  induction φ <;> simp_all [Formula.up, Formula.usesPrin, C43.Formula.usesPrin, Terms.usesPrin_up,
    Term.usesPrin_up]
theorem Formula.usesInvk_up (φ : C43.Formula) : (Formula.up φ).usesInvk = φ.usesInvk := by
  induction φ <;> simp_all [Formula.up, Formula.usesInvk, C43.Formula.usesInvk]
theorem Formula.cntAr_up (φ : C43.Formula) : (Formula.up φ).cntAr = φ.cntAr := by
  induction φ <;> simp_all [Formula.up, Formula.cntAr, C43.Formula.cntAr]

theorem mvals_up (as ms ws : List Nat) (pr iv : Bool) (P : C43.Params) :
    mvals as [] ms ws pr iv (Params.up P) = C43.mvals as ms ws pr iv P := by
  have ha : as.map (argAtom (Params.up P)) = as.map (fun i => P.args.getD i .bot) :=
    List.map_congr_left (fun i _ => argAtom_up P i)
  simp only [mvals, C43.mvals, ha, List.flatMap_nil, List.append_nil]
  rfl

theorem dom_up (φ : C43.Formula) (ts : List C43.Term) (S : Struct) (P : C43.Params) :
    dom (Formula.up φ) (ts.map Term.up) S (Params.up P) = C43.dom φ ts S P := by
  simp only [dom, C43.dom, Formula.refs_up, Formula.consts_up, Terms.consts_up, Formula.args_up,
    Terms.args_up, Formula.argRels_up, Formula.mints_up, Terms.mints_up, Formula.wits_up,
    Formula.usesPrin_up, Terms.usesPrin_up, Formula.usesInvk_up, mvals_up]

theorem numBound_up (D : List Val) (φ : C43.Formula) : numBound D (Formula.up φ) = C43.numBound D φ := by
  simp [numBound, C43.numBound, Formula.cntAr_up]

/-! ## Conservativity -/

/-- **Conservativity (sentences).** For every `H`, `eval_H(up φ, S, up π̄) = evalC(φ, S, π̄)`. -/
theorem eval_up (H : Str → Str) (φ : C43.Formula) (S : Struct) (P : C43.Params) :
    eval H (Formula.up φ) S (Params.up P) = C48.evalC φ S P := by
  have hd := dom_up φ [] S P
  simp only [List.map_nil] at hd
  simp only [eval, C48.evalC, hd, numBound_up, evalD_up]

/-- **Conservativity (queries)**, as lists. -/
theorem evalQ_up (H : Str → Str) (q : C43.Query) (S : Struct) (P : C43.Params) :
    evalQ H (Query.up q) S (Params.up P) = C48.evalQC q S P := by
  have hd := dom_up q.φ q.out S P
  simp only [evalQ, C48.evalQC, Query.up, hd, numBound_up, evalD_up, letEnv_up, evalTs_up]

/-- **C-4.12 embedded (L0E).** -/
theorem eval_up_L0E (H : Str → Str) (φ : C43.Formula) (S : Struct) (P : C43.Params) :
    eval H (Formula.up φ) S (Params.up P) = C412.L0E.eval φ S P := eval_up H φ S P

theorem evalQ_up_L0E (H : Str → Str) (q : C43.Query) (S : Struct) (P : C43.Params) :
    evalQ H (Query.up q) S (Params.up P) = C412.L0E.evalQ q S P := evalQ_up H q S P

/-- Conservativity stated on an **L₅** parameter tuple with no `Rel` argument. -/
theorem eval_atomArgs (H : Str → Str) (φ : C43.Formula) (S : Struct) (P : Params)
    (h : ∀ a ∈ P.args, a.isAtom = true) :
    eval H (Formula.up φ) S P = C412.L0E.eval φ S P.down := by
  rw [← eval_up_L0E H, Params.up_down P h]

theorem evalQ_atomArgs (H : Str → Str) (q : C43.Query) (S : Struct) (P : Params)
    (h : ∀ a ∈ P.args, a.isAtom = true) :
    evalQ H (Query.up q) S P = C412.L0E.evalQ q S P.down := by
  rw [← evalQ_up_L0E H, Params.up_down P h]

end Quintessence.C5
