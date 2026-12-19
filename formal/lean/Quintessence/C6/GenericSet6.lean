import Quintessence.C6.Core6
import Quintessence.C5.GenericSet

/-!
# C-6.2: set-form Ident-genericity, set-extensionality and locality of L₆ evaluation

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.2.md` (draft 2) Δ-A1 (`div`/`mod`
read no Ident: `divV_ren`, `modV_ren`), FS-4.4 rows 𝓛1, 𝓛6, 𝓛6′; RC-2, RC-3, RC-4.

Port of `C5/GenericSet.lean` (and the syntax lemmas of `C5/Generic.lean`, `catOf_setEq`/`sumOf_perm`
of `C5/CatOrder.lean`) to L₆ (`evalD6`, `Formula6.ren` from `Core6.lean`). The only new cases are
`div`/`mod` in `evalT6_rel`. `PRelS`, `witRel_relS`, `headVals_relS`, `mvals_relS`, … are reused.

* `evalD6_rel`, `letEnv6_rel`, `dom6_relS` — the main induction, set form;
* **`eval6_generic_set`**, **`evalQ6_generic_set`** — 𝓛1 for L₆ (every injective π, every `H`);
* `set_extensionality6`, `set_extensionalityQ6`, `eval6_congr`, `evalQ6_congr`, `locality6`,
  `query_locality6` — 𝓛6′ / 𝓛6 for L₆ evaluation.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop atomIn noBot sumI
  addV subV lenV ltV dedup headVals domOK env0 ρ0 renLL renE SetEq RRel)
open Quintessence.C5 (Params PRelS argAtom argRel mintLookup witRel catAgg mvals renLL_filter setE_fix
  catAgg_ren catAgg_setEq mulV_ren catV_ren serV_ren hashV_ren witRel_relS headVals_relS mvals_relS
  bindL0_ren renLL_map_filter)

section Fix
variable {π : Nat → Nat}

theorem catOf6_fix {H : Str → Str} {P : Params} {cands : List (List Val)} {xs : List Nat}
    {env : Nat → Val} {k u : Term6} {sat : List Val → Bool} :
    (catOf6 H P cands xs env k u sat).ren π = catOf6 H P cands xs env k u sat := C5.catAgg_fix _

theorem sumOf6_fix {H : Str → Str} {P : Params} {cands : List (List Val)} {xs : List Nat}
    {env : Nat → Val} {u : Term6} {sat : List Val → Bool} :
    (sumOf6 H P cands xs env u sat).ren π = sumOf6 H P cands xs env u sat := rfl

end Fix

/-- **LET-CAT's value depends only on the set of candidate bindings.** -/
theorem catOf6_setEq (H : Str → Str) (P : Params) {c1 c2 : List (List Val)} (h : SetEq c1 c2)
    (xs : List Nat) (env : Nat → Val) (k u : Term6) (sat : List Val → Bool) :
    catOf6 H P c1 xs env k u sat = catOf6 H P c2 xs env k u sat := by
  unfold catOf6
  exact catAgg_setEq (SetEq.map _ (SetEq.filter sat h))

/-- **LET-Σ's value depends only on the candidate enumeration up to permutation.** -/
theorem sumOf6_perm (H : Str → Str) (P : Params) {c1 c2 : List (List Val)} (h : c1.Perm c2)
    (xs : List Nat) (env : Nat → Val) (u : Term6) (sat : List Val → Bool) :
    sumOf6 H P c1 xs env u sat = sumOf6 H P c2 xs env u sat := by
  unfold sumOf6
  rw [C43.sumI_perm (h.map _)]


section Syn
variable {π : Nat → Nat}

@[simp] theorem Term6.consts_ren (t : Term6) : (Term6.ren π t).consts = t.consts.map (Val.ren π) := by
  induction t <;> simp_all [Term6.ren, Term6.consts]
@[simp] theorem Term6.args_ren (t : Term6) : (Term6.ren π t).args = t.args := by
  induction t <;> simp_all [Term6.ren, Term6.args]
@[simp] theorem Term6.mints_ren (t : Term6) : (Term6.ren π t).mints = t.mints := by
  induction t <;> simp_all [Term6.ren, Term6.mints]
@[simp] theorem Term6.usesPrin_ren (t : Term6) : (Term6.ren π t).usesPrin = t.usesPrin := by
  induction t <;> simp_all [Term6.ren, Term6.usesPrin]

@[simp] theorem Terms6.consts_ren (ts : List Term6) :
    Terms6.consts (ts.map (Term6.ren π)) = (Terms6.consts ts).map (Val.ren π) := by
  simp [Terms6.consts, List.flatMap_map, List.map_flatMap]
@[simp] theorem Terms6.args_ren (ts : List Term6) : Terms6.args (ts.map (Term6.ren π)) = Terms6.args ts := by
  simp [Terms6.args, List.flatMap_map]
@[simp] theorem Terms6.mints_ren (ts : List Term6) : Terms6.mints (ts.map (Term6.ren π)) = Terms6.mints ts := by
  simp [Terms6.mints, List.flatMap_map]
@[simp] theorem Terms6.usesPrin_ren (ts : List Term6) :
    Terms6.usesPrin (ts.map (Term6.ren π)) = Terms6.usesPrin ts := by
  simp [Terms6.usesPrin, List.any_map, Function.comp_def]

@[simp] theorem Formula6.refs_ren (φ : Formula6) : (Formula6.ren π φ).refs = φ.refs.map (Ref.ren π) := by
  induction φ <;> simp_all [Formula6.ren, Formula6.refs]
@[simp] theorem Formula6.consts_ren (φ : Formula6) :
    (Formula6.ren π φ).consts = φ.consts.map (Val.ren π) := by
  induction φ <;> simp_all [Formula6.ren, Formula6.consts, Val.ren]
@[simp] theorem Formula6.args_ren (φ : Formula6) : (Formula6.ren π φ).args = φ.args := by
  induction φ <;> simp_all [Formula6.ren, Formula6.args]
@[simp] theorem Formula6.argRels_ren (φ : Formula6) : (Formula6.ren π φ).argRels = φ.argRels := by
  induction φ <;> simp_all [Formula6.ren, Formula6.argRels]
@[simp] theorem Formula6.mints_ren (φ : Formula6) : (Formula6.ren π φ).mints = φ.mints := by
  induction φ <;> simp_all [Formula6.ren, Formula6.mints]
@[simp] theorem Formula6.wits_ren (φ : Formula6) : (Formula6.ren π φ).wits = φ.wits := by
  induction φ <;> simp_all [Formula6.ren, Formula6.wits]
@[simp] theorem Formula6.usesPrin_ren (φ : Formula6) : (Formula6.ren π φ).usesPrin = φ.usesPrin := by
  induction φ <;> simp_all [Formula6.ren, Formula6.usesPrin]
@[simp] theorem Formula6.usesInvk_ren (φ : Formula6) : (Formula6.ren π φ).usesInvk = φ.usesInvk := by
  induction φ <;> simp_all [Formula6.ren, Formula6.usesInvk]
@[simp] theorem Formula6.cntAr_ren (φ : Formula6) : (Formula6.ren π φ).cntAr = φ.cntAr := by
  induction φ <;> simp_all [Formula6.ren, Formula6.cntAr]

end Syn

section Basic
variable {π : Nat → Nat} {P P' : Params}

theorem evalT6_rel (hP : PRelS π P P') (H : Str → Str) (env : Nat → Val) :
    ∀ t : Term6, evalT6 H P' (renE π env) (Term6.ren π t) = (evalT6 H P env t).ren π := by
  intro t
  induction t with
  | var x => rfl
  | const v => rfl
  | arg i => exact hP.atom i
  | mint j xs =>
    simp only [evalT6, Term6.ren]
    rw [← hP.look]
    congr 1
    simp [renE, List.map_map, Function.comp_def]
  | principal => exact hP.prin
  | add a b iha ihb => simp only [evalT6, Term6.ren, iha, ihb, C43.addV_ren]
  | sub a b iha ihb => simp only [evalT6, Term6.ren, iha, ihb, C43.subV_ren]
  | len a ih => simp only [evalT6, Term6.ren, ih, C43.lenV_ren]
  | mul a b iha ihb => simp only [evalT6, Term6.ren, iha, ihb, mulV_ren]
  | cat a b iha ihb => simp only [evalT6, Term6.ren, iha, ihb, catV_ren]
  | ser a ih => simp only [evalT6, Term6.ren, ih, serV_ren]
  | hash a ih => simp only [evalT6, Term6.ren, ih, hashV_ren]
  | div a b iha ihb => simp only [evalT6, Term6.ren, iha, ihb, divV_ren]
  | mod a b iha ihb => simp only [evalT6, Term6.ren, iha, ihb, modV_ren]

theorem evalTs6_rel (hP : PRelS π P P') (H : Str → Str) (env : Nat → Val) (ts : List Term6) :
    (ts.map (Term6.ren π)).map (evalT6 H P' (renE π env)) = (ts.map (evalT6 H P env)).map (Val.ren π) := by
  simp only [List.map_map, Function.comp_def, evalT6_rel hP]

theorem sumOf6_rel (hP : PRelS π P P') (H : Str → Str) (cands : List (List Val)) (xs : List Nat)
    (env : Nat → Val) (u : Term6) (sat' sat : List Val → Bool) (hs : ∀ a, sat' (a.map (Val.ren π)) = sat a) :
    sumOf6 H P' (renLL π cands) xs (renE π env) (Term6.ren π u) sat' = sumOf6 H P cands xs env u sat := by
  simp only [sumOf6, renLL, List.map_map, Function.comp_def, hs, C43.bindL_ren, evalT6_rel hP, C43.ren_toInt]

theorem catOf6_rel (hπ : ∀ a b, π a = π b → a = b) (hP : PRelS π P P') (H : Str → Str)
    (xs : List Nat) (env : Nat → Val) (k u : Term6) (sat' sat : List Val → Bool)
    (hs : ∀ a, sat' (a.map (Val.ren π)) = sat a) (cands : List (List Val)) :
    catOf6 H P' (renLL π cands) xs (renE π env) (Term6.ren π k) (Term6.ren π u) sat' =
      catOf6 H P cands xs env k u sat := by
  unfold catOf6
  rw [renLL_filter hπ cands sat' sat hs]
  have : (renLL π (cands.filter sat)).map (fun a => (evalT6 H P' (bindL (renE π env) xs a) (Term6.ren π k),
      evalT6 H P' (bindL (renE π env) xs a) (Term6.ren π u))) =
      ((cands.filter sat).map (fun a => (evalT6 H P (bindL env xs a) k, evalT6 H P (bindL env xs a) u))).map
        (fun p => (p.1.ren π, p.2.ren π)) := by
    simp only [renLL, List.map_map, Function.comp_def, C43.bindL_ren, evalT6_rel hP]
  rw [this, catAgg_ren]

end Basic

section Main
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
  {D D' : List Val} (hD : D'.Perm (D.map (Val.ren π))) (N : Nat)
  {S S' : Struct} {P P' : Params} (hP : PRelS π P P')
include hπ hD hP

/-- **The main induction, set form.** `D′ ~ π·D`, `S′(π·r) =_set π·S(r)`, `ρ′ =_set π·ρ`,
`Rel` arguments as sets. -/
theorem evalD6_rel : ∀ φ : Formula6, (∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) →
    ∀ env ρ ρ', RRel π ρ ρ' →
      evalD6 H D' N S' P' (Formula6.ren π φ) (renE π env) ρ' = evalD6 H D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS env ρ ρ' _
    simp only [evalD6, Formula6.ren, evalTs6_rel hP]
    exact C43.atomIn_inv hπ (hS r (by simp [Formula6.refs])) _
  | wit j ts =>
    intro _ env ρ ρ' _
    simp only [evalD6, Formula6.ren, evalTs6_rel hP]
    exact C43.atomIn_inv hπ (witRel_relS hP j) _
  | xrel X ts =>
    intro _ env ρ ρ' hρ
    simp only [evalD6, Formula6.ren, evalTs6_rel hP]
    exact C43.atomIn_inv hπ (hρ X) _
  | eq a b =>
    intro _ env ρ ρ' _
    simp only [evalD6, Formula6.ren, evalT6_rel hP, C43.ren_isBot]
    congr 1
    exact decide_eq_decide.2 ⟨C43.ren_inj hπ _ _, fun e => by rw [e]⟩
  | lt a b =>
    intro _ env ρ ρ' _
    simp only [evalD6, Formula6.ren, evalT6_rel hP, C43.ltV_ren]
  | invk o =>
    intro _ env ρ ρ' _
    simp only [evalD6, Formula6.ren, hP.inv]
    cases P.invoked with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact decide_eq_decide.2 ⟨fun e => hπ _ _ e, fun e => by rw [e]⟩
  | invkBot =>
    intro _ env ρ ρ' _
    simp only [evalD6, Formula6.ren, hP.inv]
    cases P.invoked <;> rfl
  | neg φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD6, Formula6.ren, ih hS env ρ ρ' hρ]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    simp only [evalD6, Formula6.ren,
      ih1 (fun r hr => hS r (by simp [Formula6.refs, hr])) env ρ ρ' hρ,
      ih2 (fun r hr => hS r (by simp [Formula6.refs, hr])) env ρ ρ' hρ]
  | ex x s φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD6, Formula6.ren]
    exact C43.any_perm_map (C43.domS_perm hπ hD N s) (fun v => by rw [C43.setE_ren]; exact ih hS _ ρ ρ' hρ)
  | all x s φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD6, Formula6.ren]
    exact C43.all_perm_map (C43.domS_perm hπ hD N s) (fun v => by rw [C43.setE_ren]; exact ih hS _ ρ ρ' hρ)
  | ifp X xs φ ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD6, Formula6.ren, evalTs6_rel hP]
    apply C43.atomIn_inv hπ
    apply C43.ifpLoop_rel hπ (C43.tuples_perm hπ hD N _)
    intro R' R hR a
    rw [C43.bindL_ren]
    exact ih hS _ _ _ (C43.RRel.setR hπ hρ X hR)
  | tc xs ys φ ss ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD6, Formula6.ren, evalTs6_rel hP]
    apply C43.atomIn_inv hπ
    apply Quintessence.C411.tcReachC_rel hπ (C43.tuples_perm hπ hD N _)
    intro a b
    rw [C43.bindL_ren, C43.bindL_ren]
    exact ih hS _ ρ ρ' hρ
  | count t xs φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD6, Formula6.ren, evalT6_rel hP]
    rw [C43.countP_perm_map (C43.tuples_perm hπ hD N _) (p := fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [C43.bindL_ren]; exact ih hS _ ρ ρ' hρ)]
    simp only [C43.ren_eq_num]
  | sum t xs u φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD6, Formula6.ren, evalT6_rel hP]
    have hp := ((C43.tuples_perm hπ hD N (xs.map Prod.snd)).map (fun a => if evalD6 H D' N S' P' (Formula6.ren π φ)
        (bindL (renE π env) (xs.map Prod.fst) a) ρ' then
          (evalT6 H P' (bindL (renE π env) (xs.map Prod.fst) a) (Term6.ren π u)).toInt else 0))
    rw [C43.sumI_perm hp]
    simp only [renLL, List.map_map, Function.comp_def, C43.bindL_ren, ih hS _ ρ ρ' hρ, evalT6_rel hP,
      C43.ren_toInt, C43.ren_eq_int]
  | argRel i ts =>
    intro _ env ρ ρ' _
    simp only [evalD6, Formula6.ren, evalTs6_rel hP]
    exact C43.atomIn_inv hπ (hP.rel i) _
  | letSum y xs u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    simp only [evalD6, Formula6.ren]
    rw [sumOf6_perm H P' (C43.tuples_perm hπ hD N _),
      sumOf6_rel hP H _ _ env u _ (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
        (fun a => by rw [C43.bindL_ren]; exact ih1 hS1 _ ρ ρ' hρ)]
    rw [setE_fix sumOf6_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    simp only [evalD6, Formula6.ren]
    rw [catOf6_setEq H P' (C43.SetEq.of_perm (C43.tuples_perm hπ hD N _)),
      catOf6_rel hπ hP H _ env k u _ (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
        (fun a => by rw [C43.bindL_ren]; exact ih1 hS1 _ ρ ρ' hρ)]
    rw [setE_fix catOf6_fix]
    exact ih2 hS2 _ ρ ρ' hρ

/-- The let prefix, set form. -/
theorem letEnv6_rel : ∀ φ : Formula6, (∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) →
    ∀ env ρ ρ', RRel π ρ ρ' →
      letEnv6 H D' N S' P' (Formula6.ren π φ) (renE π env) ρ' = renE π (letEnv6 H D N S P φ env ρ) := by
  intro φ
  induction φ with
  | letSum y xs u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    simp only [letEnv6, Formula6.ren]
    rw [sumOf6_perm H P' (C43.tuples_perm hπ hD N _),
      sumOf6_rel hP H _ _ env u _ (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
        (fun a => by rw [C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ)]
    rw [setE_fix sumOf6_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    simp only [letEnv6, Formula6.ren]
    rw [catOf6_setEq H P' (C43.SetEq.of_perm (C43.tuples_perm hπ hD N _)),
      catOf6_rel hπ hP H _ env k u _ (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
        (fun a => by rw [C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ)]
    rw [setE_fix catOf6_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | _ => intros; rfl

end Main

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} {P P' : Params}
  (hP : PRelS π P P')

include hπ hP in
/-- R-DOM under the set-form relation: the local domain of `π·φ` over `(S′, π̄′)` is a
permutation of π·`D(φ, S, π̄)`. -/
theorem dom6_relS (φ : Formula6) (ts : List Term6) (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    (dom6 (Formula6.ren π φ) (ts.map (Term6.ren π)) S' P').Perm ((dom6 φ ts S P).map (Val.ren π)) := by
  unfold dom6
  apply C43.dedup_perm_map (C43.ren_inj hπ)
  have hf : ∀ A : List Val, (A.filter domOK).map (Val.ren π) = (A.map (Val.ren π)).filter domOK := by
    intro A; rw [List.filter_map]
    have : (domOK ∘ Val.ren π) = domOK := by funext v; simp
    rw [this]
  rw [hf]
  apply C43.SetEq.filter
  simp only [Formula6.refs_ren, Formula6.consts_ren, Terms6.consts_ren, Formula6.args_ren, Terms6.args_ren,
    Formula6.argRels_ren, Formula6.mints_ren, Terms6.mints_ren, Formula6.wits_ren, Formula6.usesPrin_ren,
    Terms6.usesPrin_ren, Formula6.usesInvk_ren, List.map_append]
  exact C43.SetEq.append (C43.SetEq.append (headVals_relS hS) (SetEq.refl _)) (mvals_relS hP _ _ _ _ _ _)

include hπ hP in
/-- **𝓛1 genericity of L₅ sentences, set form (RC-2, RC-20 core)**, for every `H`. -/
theorem eval6_generic_set (H : Str → Str) (φ : Formula6)
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    eval6 H (Formula6.ren π φ) S' P' = eval6 H φ S P := by
  have hd := dom6_relS hπ hP φ [] hS
  simp only [List.map_nil] at hd
  have hn : numBound6 (dom6 (Formula6.ren π φ) [] S' P') (Formula6.ren π φ) = numBound6 (dom6 φ [] S P) φ := by
    simp only [numBound6, hd.length_eq, List.length_map, Formula6.cntAr_ren]
  unfold eval6
  simp only [hn]
  rw [← C43.env0_ren (π := π)]
  exact evalD6_rel hπ H hd _ hP φ hS env0 ρ0 ρ0 (C43.RRel.ρ0 hπ)

include hπ hP in
/-- **𝓛1 genericity of L₅ queries, set form (RC-2, RC-20 core)**: the answer of `π·q` over
`(S′, π̄′)` is, as a set, π applied to the answer of `q` over `(S, π̄)`. Let prefixes, `ARG_i`,
LET-Σ and LET-CAT included; every `H`. -/
theorem evalQ6_generic_set (H : Str → Str) (q : Query6)
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    SetEq (evalQ6 H (Query6.ren π q) S' P') (renLL π (evalQ6 H q S P)) := by
  have hd := dom6_relS hπ hP q.φ q.out hS
  have hn : numBound6 (dom6 (Formula6.ren π q.φ) (q.out.map (Term6.ren π)) S' P') (Formula6.ren π q.φ) =
      numBound6 (dom6 q.φ q.out S P) q.φ := by
    simp only [numBound6, hd.length_eq, List.length_map, Formula6.cntAr_ren]
  unfold evalQ6
  simp only [Query6.ren, hn]
  have hp := C43.tuples_perm hπ hd (numBound6 (dom6 q.φ q.out S P) q.φ) (q.xs.map Prod.snd)
  apply C43.SetEq.of_perm
  refine (((hp.filter _).map _).filter _).trans (List.Perm.of_eq ?_)
  rw [renLL_filter hπ _ _ (fun a => evalD6 H (dom6 q.φ q.out S P) (numBound6 (dom6 q.φ q.out S P) q.φ) S P q.φ
      (bindL env0 (q.xs.map Prod.fst) a) ρ0) (fun a => by
    rw [bindL0_ren]
    exact evalD6_rel hπ H hd _ hP q.φ hS _ ρ0 ρ0 (C43.RRel.ρ0 hπ))]
  apply renLL_map_filter
  intro a
  rw [bindL0_ren, letEnv6_rel hπ H hd _ hP q.φ hS _ ρ0 ρ0 (C43.RRel.ρ0 hπ), evalTs6_rel hP]

end Top

/-! ## 𝓛6′: set-extensionality (π the identity) -/

theorem Term6.ren_id6 (t : Term6) : Term6.ren (@_root_.id Nat) t = t := by
  induction t <;> simp_all [Term6.ren]

theorem Term6.ren_id6_fun : Term6.ren (@_root_.id Nat) = @_root_.id Term6 := funext Term6.ren_id6

theorem Formula6.ren_id6 (φ : Formula6) : Formula6.ren (@_root_.id Nat) φ = φ := by
  induction φ <;> simp_all [Formula6.ren, Term6.ren_id6, Term6.ren_id6_fun]

theorem Query6.ren_id6 (q : Query6) : Query6.ren (@_root_.id Nat) q = q := by
  cases q; simp [Query6.ren, Formula6.ren_id6, Term6.ren_id6_fun]

/-- **𝓛6′ set-extensionality of L₅ sentences (RC-4, evaluation half)**: `eval_H` reads each
`S(r)` and each `ARG_i` only as a set. -/
theorem set_extensionality6 (H : Str → Str) (φ : Formula6) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r))
    {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') : eval6 H φ S' P' = eval6 H φ S P := by
  have h := eval6_generic_set (π := @_root_.id Nat) (fun a b e => e) hP H φ
    (fun r _ => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r)
  rwa [Formula6.ren_id6] at h

/-- **𝓛6′ set-extensionality of L₅ queries (RC-4, evaluation half).** -/
theorem set_extensionalityQ6 (H : Str → Str) (q : Query6) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r))
    {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') : SetEq (evalQ6 H q S' P') (evalQ6 H q S P) := by
  have h := evalQ6_generic_set (π := @_root_.id Nat) (fun a b e => e) hP H q
    (fun r _ => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r)
  rwa [Query6.ren_id6, C43.renLL_id] at h

/-- **𝓛6 locality and 𝓛6′ set-extensionality together (RC-3, RC-4, evaluation halves)**:
`eval_H(φ, ·, ·)` depends only on the **sets** `S(r)` for `r ∈ refs(φ)` and on π̄ up to `PRelS id`
(`Rel` arguments as sets). -/
theorem eval6_congr (H : Str → Str) (φ : Formula6) {S S' : Struct}
    (hS : ∀ r ∈ φ.refs, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    eval6 H φ S' P' = eval6 H φ S P := by
  have h := eval6_generic_set (π := @_root_.id Nat) (fun a b e => e) hP H φ
    (fun r hr => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r hr)
  rwa [Formula6.ren_id6] at h

/-- Query6 form of `eval6_congr`. -/
theorem evalQ6_congr (H : Str → Str) (q : Query6) {S S' : Struct}
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    SetEq (evalQ6 H q S' P') (evalQ6 H q S P) := by
  have h := evalQ6_generic_set (π := @_root_.id Nat) (fun a b e => e) hP H q
    (fun r hr => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r hr)
  rwa [Query6.ren_id6, C43.renLL_id] at h

/-- **𝓛6 locality (RC-3, evaluation half)**: only the references of φ are read. -/
theorem locality6 (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) :
    eval6 H φ (fun r => if r ∈ φ.refs then S r else []) P = eval6 H φ S P :=
  eval6_congr H φ (fun r hr => by simp only [hr, if_true]; exact SetEq.refl _)
    (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)

theorem query_locality6 (H : Str → Str) (q : Query6) (S : Struct) (P : Params) :
    SetEq (evalQ6 H q (fun r => if r ∈ q.φ.refs then S r else []) P) (evalQ6 H q S P) :=
  evalQ6_congr H q (fun r hr => by simp only [hr, if_true]; exact SetEq.refl _)
    (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)


end Quintessence.C6
