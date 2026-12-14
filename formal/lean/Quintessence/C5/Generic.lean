import Quintessence.C5.L5
import Quintessence.C43.LogicInv
import Quintessence.C43.EquivRen
import Quintessence.C411.EvalC

/-!
# 𝓛1 genericity of L₅ evaluation (C-5.2 RC-2, a start on RC-20 / G1b)

Status: **Machine-checked** (phase 1). Spec: C-5.2 Δ1 ("no Β₅ operation other than `=`
reads an Ident"), §3.1(b), FS-4.4 row 𝓛1, RECHECK RC-2.

For every **injective** renaming π of Idents (constants, head references, `invoked = o`,
witness and minted values, the principal **and every Ident inside a `Rel` argument** move
together), and **every `H`**:

* `evalD_ren` — the satisfaction relation is invariant, including `ARG_i` atoms, the new
  terms `·`, `++`, `ser`, `H`, `⊥`-valued let variables, LET-Σ and LET-CAT;
* `eval_generic` — `eval_H(π·φ, S′, π·π̄) = eval_H(φ, S, π̄)` whenever `S′(π·r) = π·S(r)`
  for `r ∈ refs(φ)`;
* `evalQ_generic` — `evalQ_H(π·q, S′, π·π̄) = π·evalQ_H(q, S, π̄)` **as lists** (exact),
  let prefixes included.

The CAT case uses `catAgg_ren`: CAT's value is `⊥` or a `Str`, and when it is not `⊥` every
key and piece is an `Int`/`Str`, which π fixes; so CAT reads no Ident.

This is the C-5.2 analogue of `C43.eval_generic` / `C411.evalC_generic` (MC-T10a′), in the
**exact** form (`D′ = π·D` as lists, `S′(π·r) = π·S(r)`): the set-extensional form
(`S′(π·r)` merely set-equal) needs CAT's order-independence (RC-4) and is not proved here.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop atomIn noBot sumI
  addV subV lenV ltV dedup headVals domOK env0 ρ0 renLL renE SetEq RRel)

/-! ## Renaming -/

section Ren
variable (π : Nat → Nat)

def Term.ren : Term → Term
  | .var x => .var x
  | .const v => .const (v.ren π)
  | .arg i => .arg i
  | .mint j xs => .mint j xs
  | .principal => .principal
  | .add a b => .add (Term.ren a) (Term.ren b)
  | .sub a b => .sub (Term.ren a) (Term.ren b)
  | .len a => .len (Term.ren a)
  | .mul a b => .mul (Term.ren a) (Term.ren b)
  | .cat a b => .cat (Term.ren a) (Term.ren b)
  | .ser a => .ser (Term.ren a)
  | .hash a => .hash (Term.ren a)

def Formula.ren : Formula → Formula
  | .rel r ts => .rel (r.ren π) (ts.map (Term.ren π))
  | .wit j ts => .wit j (ts.map (Term.ren π))
  | .xrel X ts => .xrel X (ts.map (Term.ren π))
  | .eq a b => .eq (Term.ren π a) (Term.ren π b)
  | .lt a b => .lt (Term.ren π a) (Term.ren π b)
  | .invk o => .invk (π o)
  | .invkBot => .invkBot
  | .neg φ => .neg (Formula.ren φ)
  | .conj φ ψ => .conj (Formula.ren φ) (Formula.ren ψ)
  | .disj φ ψ => .disj (Formula.ren φ) (Formula.ren ψ)
  | .ex x s φ => .ex x s (Formula.ren φ)
  | .all x s φ => .all x s (Formula.ren φ)
  | .ifp X xs φ ts => .ifp X xs (Formula.ren φ) (ts.map (Term.ren π))
  | .tc xs ys φ ss ts => .tc xs ys (Formula.ren φ) (ss.map (Term.ren π)) (ts.map (Term.ren π))
  | .count t xs φ => .count (Term.ren π t) xs (Formula.ren φ)
  | .sum t xs u φ => .sum (Term.ren π t) xs (Term.ren π u) (Formula.ren φ)
  | .argRel i ts => .argRel i (ts.map (Term.ren π))
  | .letSum y xs u φ ψ => .letSum y xs (Term.ren π u) (Formula.ren φ) (Formula.ren ψ)
  | .letCat y xs k u φ ψ => .letCat y xs (Term.ren π k) (Term.ren π u) (Formula.ren φ) (Formula.ren ψ)

def Query.ren (q : Query) : Query := ⟨q.xs, q.out.map (Term.ren π), Formula.ren π q.φ⟩

/-- π acts on an argument: on an atom, and on every component of every tuple of a `Rel`. -/
def AVal.ren : AVal → AVal
  | .atom v => .atom (v.ren π)
  | .rel R => .rel (renLL π R)

def Params.ren (P : Params) : Params where
  args := P.args.map (AVal.ren π)
  wit := P.wit.map (fun e => (e.1, e.2.map (Val.ren π)))
  minted := P.minted.map (fun e => (e.1, e.2.1.map (Val.ren π), π e.2.2))
  principal := Val.ren π P.principal
  invoked := P.invoked.map π

end Ren

/-! ## Parameters and terms -/

section Basic
variable {π : Nat → Nat}

theorem argAtom_ren (P : Params) (i : Nat) : argAtom (P.ren π) i = (argAtom P i).ren π := by
  simp only [argAtom, Params.ren, List.getElem?_map]
  cases P.args[i]? with
  | none => rfl
  | some a => cases a <;> rfl

theorem argRel_ren (P : Params) (i : Nat) : argRel (P.ren π) i = renLL π (argRel P i) := by
  simp only [argRel, Params.ren, List.getElem?_map]
  cases P.args[i]? with
  | none => rfl
  | some a => cases a <;> rfl

theorem witRel_ren (P : Params) (j : Nat) : witRel (P.ren π) j = renLL π (witRel P j) := by
  simp [witRel, Params.ren, List.filter_map, renLL, List.map_map, Function.comp_def]

theorem mintLookup_ren (hπ : ∀ a b, π a = π b → a = b) (P : Params) (j : Nat) (t : List Val) :
    mintLookup (P.ren π) j (t.map (Val.ren π)) = Val.ren π (mintLookup P j t) := by
  unfold mintLookup
  simp only [Params.ren, List.find?_map]
  have : ((fun e : Nat × List Val × Nat => decide (e.1 = j) && decide (e.2.1 = t.map (Val.ren π))) ∘
      (fun e : Nat × List Val × Nat => (e.1, e.2.1.map (Val.ren π), π e.2.2))) =
      (fun e => decide (e.1 = j) && decide (e.2.1 = t)) := by
    funext e
    simp only [Function.comp]
    congr 1
    exact decide_eq_decide.2 ⟨C43.renL_inj hπ _ _, fun h => by rw [h]⟩
  rw [this]
  cases List.find? _ P.minted <;> rfl

theorem evalT_ren (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str) (P : Params) (env : Nat → Val) :
    ∀ t : Term, evalT H (P.ren π) (renE π env) (Term.ren π t) = (evalT H P env t).ren π := by
  intro t
  induction t with
  | var x => rfl
  | const v => rfl
  | arg i => exact argAtom_ren P i
  | mint j xs =>
    simp only [evalT, Term.ren]
    rw [← mintLookup_ren hπ]
    congr 1
    simp [renE, List.map_map, Function.comp_def]
  | principal => rfl
  | add a b iha ihb => simp only [evalT, Term.ren, iha, ihb, C43.addV_ren]
  | sub a b iha ihb => simp only [evalT, Term.ren, iha, ihb, C43.subV_ren]
  | len a ih => simp only [evalT, Term.ren, ih, C43.lenV_ren]
  | mul a b iha ihb => simp only [evalT, Term.ren, iha, ihb, mulV_ren]
  | cat a b iha ihb => simp only [evalT, Term.ren, iha, ihb, catV_ren]
  | ser a ih => simp only [evalT, Term.ren, ih, serV_ren]
  | hash a ih => simp only [evalT, Term.ren, ih, hashV_ren]

theorem evalTs_ren (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str) (P : Params) (env : Nat → Val)
    (ts : List Term) :
    (ts.map (Term.ren π)).map (evalT H (P.ren π) (renE π env)) = (ts.map (evalT H P env)).map (Val.ren π) := by
  simp only [List.map_map, Function.comp_def, evalT_ren hπ]

/-! ## CAT reads no Ident -/

theorem goodKey_ren (v : Val) : goodKey (v.ren π) = goodKey v := by cases v <;> rfl
theorem goodPiece_ren (v : Val) : goodPiece (v.ren π) = goodPiece v := by cases v <;> rfl
theorem keySort_ren (v : Val) : keySort (v.ren π) = keySort v := by cases v <;> rfl
theorem ren_fix_of_goodKey {v : Val} (h : goodKey v = true) : v.ren π = v := by
  cases v <;> simp_all [goodKey] <;> rfl
theorem ren_fix_of_goodPiece {v : Val} (h : goodPiece v = true) : v.ren π = v := by
  cases v <;> simp_all [goodPiece] <;> rfl

theorem catOK_ren (ps : List (Val × Val)) :
    catOK (ps.map (fun p => (p.1.ren π, p.2.ren π))) = catOK ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    simp [catOK, List.all_map, Function.comp_def, goodKey_ren, goodPiece_ren, keySort_ren]

/-- **CAT is invariant under every renaming** (Fix 52 reads only `Int`/`Str` keys and
`Str` pieces). -/
theorem catAgg_ren (ps : List (Val × Val)) :
    catAgg (ps.map (fun p => (p.1.ren π, p.2.ren π))) = catAgg ps := by
  by_cases h : catOK ps = true
  · have hid : ps.map (fun p => (p.1.ren π, p.2.ren π)) = ps := by
      conv => rhs; rw [← List.map_id ps]
      apply List.map_congr_left
      intro p hp
      have hp' := List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ h).1 p hp
      simp only [Bool.and_eq_true] at hp'
      simp [ren_fix_of_goodKey hp'.1, ren_fix_of_goodPiece hp'.2]
    rw [hid]
  · have h' : catOK (ps.map (fun p => (p.1.ren π, p.2.ren π))) = false := by
      rw [catOK_ren]; simpa using h
    simp only [catAgg, h', Bool.false_eq_true, ite_false]
    simp only [Bool.not_eq_true] at h
    simp [h]

theorem catAgg_fix (ps : List (Val × Val)) : (catAgg ps).ren π = catAgg ps := by
  unfold catAgg
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem catOf_fix {H : Str → Str} {P : Params} {cands : List (List Val)} {xs : List Nat}
    {env : Nat → Val} {k u : Term} {sat : List Val → Bool} :
    (catOf H P cands xs env k u sat).ren π = catOf H P cands xs env k u sat := catAgg_fix _

theorem sumOf_fix {H : Str → Str} {P : Params} {cands : List (List Val)} {xs : List Nat}
    {env : Nat → Val} {u : Term} {sat : List Val → Bool} :
    (sumOf H P cands xs env u sat).ren π = sumOf H P cands xs env u sat := rfl

theorem setE_fix {env : Nat → Val} {y : Nat} {v : Val} (h : v.ren π = v) :
    setE (renE π env) y v = renE π (setE env y v) := by
  rw [← C43.setE_ren, h]

end Basic

/-! ## Syntax under renaming -/

section Syn
variable {π : Nat → Nat}

@[simp] theorem Term.consts_ren (t : Term) : (Term.ren π t).consts = t.consts.map (Val.ren π) := by
  induction t <;> simp_all [Term.ren, Term.consts]
@[simp] theorem Term.args_ren (t : Term) : (Term.ren π t).args = t.args := by
  induction t <;> simp_all [Term.ren, Term.args]
@[simp] theorem Term.mints_ren (t : Term) : (Term.ren π t).mints = t.mints := by
  induction t <;> simp_all [Term.ren, Term.mints]
@[simp] theorem Term.usesPrin_ren (t : Term) : (Term.ren π t).usesPrin = t.usesPrin := by
  induction t <;> simp_all [Term.ren, Term.usesPrin]

@[simp] theorem Terms.consts_ren (ts : List Term) :
    Terms.consts (ts.map (Term.ren π)) = (Terms.consts ts).map (Val.ren π) := by
  simp [Terms.consts, List.flatMap_map, List.map_flatMap]
@[simp] theorem Terms.args_ren (ts : List Term) : Terms.args (ts.map (Term.ren π)) = Terms.args ts := by
  simp [Terms.args, List.flatMap_map]
@[simp] theorem Terms.mints_ren (ts : List Term) : Terms.mints (ts.map (Term.ren π)) = Terms.mints ts := by
  simp [Terms.mints, List.flatMap_map]
@[simp] theorem Terms.usesPrin_ren (ts : List Term) :
    Terms.usesPrin (ts.map (Term.ren π)) = Terms.usesPrin ts := by
  simp [Terms.usesPrin, List.any_map, Function.comp_def]

@[simp] theorem Formula.refs_ren (φ : Formula) : (Formula.ren π φ).refs = φ.refs.map (Ref.ren π) := by
  induction φ <;> simp_all [Formula.ren, Formula.refs]
@[simp] theorem Formula.consts_ren (φ : Formula) :
    (Formula.ren π φ).consts = φ.consts.map (Val.ren π) := by
  induction φ <;> simp_all [Formula.ren, Formula.consts, Val.ren]
@[simp] theorem Formula.args_ren (φ : Formula) : (Formula.ren π φ).args = φ.args := by
  induction φ <;> simp_all [Formula.ren, Formula.args]
@[simp] theorem Formula.argRels_ren (φ : Formula) : (Formula.ren π φ).argRels = φ.argRels := by
  induction φ <;> simp_all [Formula.ren, Formula.argRels]
@[simp] theorem Formula.mints_ren (φ : Formula) : (Formula.ren π φ).mints = φ.mints := by
  induction φ <;> simp_all [Formula.ren, Formula.mints]
@[simp] theorem Formula.wits_ren (φ : Formula) : (Formula.ren π φ).wits = φ.wits := by
  induction φ <;> simp_all [Formula.ren, Formula.wits]
@[simp] theorem Formula.usesPrin_ren (φ : Formula) : (Formula.ren π φ).usesPrin = φ.usesPrin := by
  induction φ <;> simp_all [Formula.ren, Formula.usesPrin]
@[simp] theorem Formula.usesInvk_ren (φ : Formula) : (Formula.ren π φ).usesInvk = φ.usesInvk := by
  induction φ <;> simp_all [Formula.ren, Formula.usesInvk]
@[simp] theorem Formula.cntAr_ren (φ : Formula) : (Formula.ren π φ).cntAr = φ.cntAr := by
  induction φ <;> simp_all [Formula.ren, Formula.cntAr]

end Syn

/-! ## The main induction -/

section Main
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
  (D : List Val) (N : Nat) {S S' : Struct} (P : Params)
include hπ

theorem renLL_filter (l : List (List Val)) (p' p : List Val → Bool) (hp : ∀ a, p' (a.map (Val.ren π)) = p a) :
    (renLL π l).filter p' = renLL π (l.filter p) := by
  simp only [renLL, List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _; exact hp a

/-- LET-Σ's value is renaming-invariant. -/
theorem sumOf_ren (xs : List Nat) (env : Nat → Val) (u : Term) (sat' sat : List Val → Bool)
    (hs : ∀ a, sat' (a.map (Val.ren π)) = sat a) :
    sumOf H (P.ren π) (renLL π (tuples D N ss)) xs (renE π env) (Term.ren π u) sat' =
      sumOf H P (tuples D N ss) xs env u sat := by
  simp only [sumOf, renLL, List.map_map, Function.comp_def, hs, C43.bindL_ren, evalT_ren hπ,
    C43.ren_toInt]

/-- LET-CAT's value is renaming-invariant. -/
theorem catOf_ren (xs : List Nat) (env : Nat → Val) (k u : Term) (sat' sat : List Val → Bool)
    (hs : ∀ a, sat' (a.map (Val.ren π)) = sat a) (cands : List (List Val)) :
    catOf H (P.ren π) (renLL π cands) xs (renE π env) (Term.ren π k) (Term.ren π u) sat' =
      catOf H P cands xs env k u sat := by
  unfold catOf
  rw [renLL_filter hπ cands sat' sat hs]
  have : (renLL π (cands.filter sat)).map (fun a => (evalT H (P.ren π) (bindL (renE π env) xs a) (Term.ren π k),
      evalT H (P.ren π) (bindL (renE π env) xs a) (Term.ren π u))) =
      ((cands.filter sat).map (fun a => (evalT H P (bindL env xs a) k, evalT H P (bindL env xs a) u))).map
        (fun p => (p.1.ren π, p.2.ren π)) := by
    simp only [renLL, List.map_map, Function.comp_def, C43.bindL_ren, evalT_ren hπ]
  rw [this, catAgg_ren]

include D N P in
/-- **The main induction.** -/
theorem evalD_ren : ∀ φ : Formula, (∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r)) →
    ∀ env ρ ρ', RRel π ρ ρ' →
      evalD H (D.map (Val.ren π)) N S' (P.ren π) (Formula.ren π φ) (renE π env) ρ' =
        evalD H D N S P φ env ρ := by
  have hD : (D.map (Val.ren π)).Perm (D.map (Val.ren π)) := List.Perm.refl _
  intro φ
  induction φ with
  | rel r ts =>
    intro hS env ρ ρ' _
    simp only [evalD, Formula.ren, evalTs_ren hπ]
    rw [hS r (by simp [Formula.refs])]
    exact C43.atomIn_inv hπ (SetEq.refl _) _
  | wit j ts =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalTs_ren hπ, witRel_ren]
    exact C43.atomIn_inv hπ (SetEq.refl _) _
  | xrel X ts =>
    intro _ env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalTs_ren hπ]
    exact C43.atomIn_inv hπ (hρ X) _
  | eq a b =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalT_ren hπ, C43.ren_isBot]
    congr 1
    exact decide_eq_decide.2 ⟨C43.ren_inj hπ _ _, fun e => by rw [e]⟩
  | lt a b =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalT_ren hπ, C43.ltV_ren]
  | invk o =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, Params.ren]
    cases P.invoked with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact decide_eq_decide.2 ⟨fun e => hπ _ _ e, fun e => by rw [e]⟩
  | invkBot =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, Params.ren]
    cases P.invoked <;> rfl
  | neg φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, ih hS env ρ ρ' hρ]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren,
      ih1 (fun r hr => hS r (by simp [Formula.refs, hr])) env ρ ρ' hρ,
      ih2 (fun r hr => hS r (by simp [Formula.refs, hr])) env ρ ρ' hρ]
  | ex x s φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren]
    exact C43.any_perm_map (C43.domS_perm hπ hD N s) (fun v => by rw [C43.setE_ren]; exact ih hS _ ρ ρ' hρ)
  | all x s φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren]
    exact C43.all_perm_map (C43.domS_perm hπ hD N s) (fun v => by rw [C43.setE_ren]; exact ih hS _ ρ ρ' hρ)
  | ifp X xs φ ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalTs_ren hπ]
    apply C43.atomIn_inv hπ
    apply C43.ifpLoop_rel hπ (C43.tuples_perm hπ hD N _)
    intro R' R hR a
    rw [C43.bindL_ren]
    exact ih hS _ _ _ (C43.RRel.setR hπ hρ X hR)
  | tc xs ys φ ss ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalTs_ren hπ]
    apply C43.atomIn_inv hπ
    apply Quintessence.C411.tcReachC_rel hπ (C43.tuples_perm hπ hD N _)
    intro a b
    rw [C43.bindL_ren, C43.bindL_ren]
    exact ih hS _ ρ ρ' hρ
  | count t xs φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalT_ren hπ]
    rw [C43.countP_perm_map (C43.tuples_perm hπ hD N _) (p := fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [C43.bindL_ren]; exact ih hS _ ρ ρ' hρ)]
    simp only [C43.ren_eq_num]
  | sum t xs u φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalT_ren hπ]
    rw [C43.tuples_ren]
    simp only [renLL, List.map_map, Function.comp_def, C43.bindL_ren, ih hS _ ρ ρ' hρ, evalT_ren hπ,
      C43.ren_toInt, C43.ren_eq_int]
  | argRel i ts =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalTs_ren hπ, argRel_ren]
    exact C43.atomIn_inv hπ (SetEq.refl _) _
  | letSum y xs u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, S' (r.ren π) = renLL π (S r) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [evalD, Formula.ren]
    rw [C43.tuples_ren, sumOf_ren hπ H D N P _ env u _ (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [C43.bindL_ren]; exact ih1 hS1 _ ρ ρ' hρ)]
    rw [setE_fix sumOf_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, S' (r.ren π) = renLL π (S r) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [evalD, Formula.ren]
    rw [C43.tuples_ren, catOf_ren hπ H P _ env k u _ (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [C43.bindL_ren]; exact ih1 hS1 _ ρ ρ' hρ)]
    rw [setE_fix catOf_fix]
    exact ih2 hS2 _ ρ ρ' hρ

include D N P in
/-- The let prefix commutes with renaming. -/
theorem letEnv_ren : ∀ φ : Formula, (∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r)) →
    ∀ env ρ ρ', RRel π ρ ρ' →
      letEnv H (D.map (Val.ren π)) N S' (P.ren π) (Formula.ren π φ) (renE π env) ρ' =
        renE π (letEnv H D N S P φ env ρ) := by
  intro φ
  induction φ with
  | letSum y xs u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, S' (r.ren π) = renLL π (S r) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [letEnv, Formula.ren]
    rw [C43.tuples_ren, sumOf_ren hπ H D N P _ env u _ (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [C43.bindL_ren]; exact evalD_ren hπ H D N P φ hS1 _ ρ ρ' hρ)]
    rw [setE_fix sumOf_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, S' (r.ren π) = renLL π (S r) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [letEnv, Formula.ren]
    rw [C43.tuples_ren, catOf_ren hπ H P _ env k u _ (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [C43.bindL_ren]; exact evalD_ren hπ H D N P φ hS1 _ ρ ρ' hρ)]
    rw [setE_fix catOf_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | _ => intros; rfl

end Main

/-! ## Domains and the top-level statements -/

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)

theorem mvals_ren (as ars ms ws : List Nat) (pr iv : Bool) (P : Params) :
    mvals as ars ms ws pr iv (P.ren π) = (mvals as ars ms ws pr iv P).map (Val.ren π) := by
  have ha : as.map (argAtom (P.ren π)) = (as.map (argAtom P)).map (Val.ren π) := by
    rw [List.map_map]; exact List.map_congr_left (fun i _ => argAtom_ren P i)
  have hr : ars.flatMap (fun i => (argRel (P.ren π) i).flatten) =
      (ars.flatMap (fun i => (argRel P i).flatten)).map (Val.ren π) := by
    simp [argRel_ren, renLL, List.map_flatMap, List.map_flatten]
  unfold mvals
  rw [ha, hr]
  cases pr <;> cases iv <;> cases h : P.invoked <;>
    simp [Params.ren, h, List.filter_map, Function.comp_def, List.map_flatMap, List.flatMap_map, List.map_map]

theorem headVals_ren {S S' : Struct} (rs : List Ref) (hS : ∀ r ∈ rs, S' (r.ren π) = renLL π (S r)) :
    headVals (rs.map (Ref.ren π)) S' = (headVals rs S).map (Val.ren π) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ih' := ih (fun r' hr' => hS r' (List.mem_cons_of_mem _ hr'))
    simp only [headVals, List.map_cons, List.flatMap_cons, List.map_append] at ih' ⊢
    rw [hS r List.mem_cons_self, ih']
    simp [renLL, List.map_flatten]

theorem bindL0_ren (xs : List Nat) (a : List Val) :
    bindL env0 xs (a.map (Val.ren π)) = renE π (bindL env0 xs a) := by
  rw [← C43.bindL_ren]; rfl

theorem renLL_map_filter (L : List (List Val)) (g' g : List Val → List Val)
    (hg : ∀ a, g' (a.map (Val.ren π)) = (g a).map (Val.ren π)) :
    ((renLL π L).map g').filter noBot = renLL π ((L.map g).filter noBot) := by
  have : (renLL π L).map g' = renLL π (L.map g) := by
    simp only [renLL, List.map_map, Function.comp_def, hg]
  rw [this]
  simp [renLL, List.filter_map, Function.comp_def, C43.noBot_ren]

include hπ

theorem dom_ren {S S' : Struct} (φ : Formula) (ts : List Term)
    (hS : ∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r)) (P : Params) :
    dom (Formula.ren π φ) (ts.map (Term.ren π)) S' (P.ren π) = (dom φ ts S P).map (Val.ren π) := by
  unfold dom
  rw [Formula.refs_ren, headVals_ren _ hS, mvals_ren]
  simp only [Formula.consts_ren, Terms.consts_ren, Formula.args_ren, Terms.args_ren, Formula.argRels_ren,
    Formula.mints_ren, Terms.mints_ren, Formula.wits_ren, Formula.usesPrin_ren, Terms.usesPrin_ren,
    Formula.usesInvk_ren]
  rw [← List.map_append, ← List.map_append, ← List.map_append, List.filter_map]
  have : (domOK ∘ Val.ren π) = domOK := by funext v; simp
  rw [this, C43.dedup_map (C43.ren_inj hπ)]

/-- **𝓛1 genericity of L₅ sentences (RC-2, sentence half)**, for every `H`. -/
theorem eval_generic (H : Str → Str) (φ : Formula) {S S' : Struct}
    (hS : ∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r)) (P : Params) :
    eval H (Formula.ren π φ) S' (P.ren π) = eval H φ S P := by
  have hd := dom_ren hπ φ [] hS P
  simp only [List.map_nil] at hd
  have hn : numBound ((dom φ [] S P).map (Val.ren π)) (Formula.ren π φ) = numBound (dom φ [] S P) φ := by
    simp [numBound]
  unfold eval
  simp only [hd, hn]
  rw [← C43.env0_ren (π := π)]
  exact evalD_ren hπ H _ _ P φ hS env0 ρ0 ρ0 (C43.RRel.ρ0 hπ)

/-- **𝓛1 genericity of L₅ queries (RC-2, query half), exact list form**, for every `H`,
let prefixes and `ARG_i` included. -/
theorem evalQ_generic (H : Str → Str) (q : Query) {S S' : Struct}
    (hS : ∀ r ∈ q.φ.refs, S' (r.ren π) = renLL π (S r)) (P : Params) :
    evalQ H (Query.ren π q) S' (P.ren π) = renLL π (evalQ H q S P) := by
  have hd := dom_ren hπ q.φ q.out hS P
  have hn : numBound ((dom q.φ q.out S P).map (Val.ren π)) (Formula.ren π q.φ) =
      numBound (dom q.φ q.out S P) q.φ := by
    simp [numBound]
  unfold evalQ
  simp only [Query.ren, hd, hn, C43.tuples_ren]
  generalize hD : dom q.φ q.out S P = D
  generalize hN : numBound D q.φ = N
  rw [renLL_filter hπ _ _ (fun a => evalD H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0) (fun a => by
    rw [bindL0_ren]
    exact evalD_ren hπ H D N P q.φ hS _ ρ0 ρ0 (C43.RRel.ρ0 hπ))]
  apply renLL_map_filter
  intro a
  rw [bindL0_ren, letEnv_ren hπ H D N P q.φ hS _ ρ0 ρ0 (C43.RRel.ρ0 hπ), evalTs_ren hπ]

end Top

end Quintessence.C5
