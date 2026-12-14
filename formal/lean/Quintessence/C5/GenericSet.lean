import Quintessence.C5.Generic
import Quintessence.C5.CatOrder

/-!
# Set-form Ident-genericity and set-extensionality of L₅ evaluation (RC-2, RC-4, RC-20 core)

Status: **Machine-checked** (phase 2). Spec: C-5.3 (draft 4) Δ1, Δ2, Δ9; FS-4.4 rows 𝓛1 and
𝓛6′; RECHECK RC-2, RC-4, RC-20.

Phase 1 (`C5.Generic`) proved genericity only in the **exact** form `D′ = D.map π` as lists
and `S′(π·r) = π·S(r)` as lists, because CAT's order-independence was missing. With
`CatOrder.catAgg_setEq` the evaluator is now related in the form C-4.12 uses
(`C43.evalD_inv`): every relation is read **as a set**.

* `PRelS π P P′` — parameter tuples related under π, with `Rel` arguments, witnesses and
  minted triples related **as sets** (`ARG_i` of `P′` set-equal to π·`ARG_i` of `P`);
* `evalD_rel` — the main induction: `D′` any permutation of `π·D`, `S′(π·r)` set-equal to
  `π·S(r)`, `ρ′` set-equal to `π·ρ`; every C-4.12 clause, `ARG_i`, the new terms, LET-Σ
  (via `sumOf_perm`) and LET-CAT (via `catOf_setEq`);
* `eval_generic_set`, `evalQ_generic_set` — **𝓛1 genericity, set form**: for every injective
  π and every `H`, `eval_H(π·φ, S′, π̄′) = eval_H(φ, S, π̄)` and
  `evalQ_H(π·q, S′, π̄′) =_set π·evalQ_H(q, S, π̄)`;
* `set_extensionality5`, `set_extensionalityQ5` — **𝓛6′ (RC-4, evaluation half)**: with π the
  identity, `eval`/`evalQ` depend only on the **sets** `S(r)` and the **sets** `ARG_i`
  (argument order and repetitions inside a `Rel` argument are invisible).

The cost half (E₅) of RC-2/RC-4 is not covered: E₅ is not ported (see `RECHECK.md`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop atomIn noBot sumI
  addV subV lenV ltV dedup headVals domOK env0 ρ0 renLL renE SetEq RRel)

/-! ## Related parameter tuples, `Rel` arguments as sets -/

/-- `π̄′` is related to `π̄` under π: atom arguments renamed; each `ARG_i` of `π̄′` set-equal to
π·`ARG_i` of `π̄`; witness and minted sets set-equal to the renamed ones; `z_j` lookups commute
with π; principal and `invoked` renamed. -/
structure PRelS (π : Nat → Nat) (P P' : Params) : Prop where
  atom : ∀ i, argAtom P' i = (argAtom P i).ren π
  rel : ∀ i, SetEq (argRel P' i) (renLL π (argRel P i))
  wit : SetEq P'.wit (P.wit.map (fun e => (e.1, e.2.map (Val.ren π))))
  minted : SetEq P'.minted (P.minted.map (fun e => (e.1, e.2.1.map (Val.ren π), π e.2.2)))
  look : ∀ j t, mintLookup P' j (t.map (Val.ren π)) = Val.ren π (mintLookup P j t)
  prin : P'.principal = Val.ren π P.principal
  inv : P'.invoked = P.invoked.map π

theorem PRelS.ofRen {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (P : Params) :
    PRelS π P (P.ren π) :=
  ⟨argAtom_ren P, fun i => by rw [argRel_ren]; exact SetEq.refl _, SetEq.refl _, SetEq.refl _,
    mintLookup_ren hπ P, rfl, rfl⟩

/-- Identity instance: same atoms, `ARG_i` set-equal, same witnesses, minted, principal,
`invoked`. -/
theorem PRelS.ofSetArgs {P P' : Params} (hatom : ∀ i, argAtom P' i = argAtom P i)
    (hrel : ∀ i, SetEq (argRel P' i) (argRel P i)) (hw : P'.wit = P.wit) (hm : P'.minted = P.minted)
    (hp : P'.principal = P.principal) (hi : P'.invoked = P.invoked) : PRelS (@_root_.id Nat) P P' where
  atom i := by rw [hatom, C43.Val.ren_id]
  rel i := by rw [C43.renLL_id]; exact hrel i
  wit := by
    rw [hw]
    have : (fun e : Nat × List Val => (e.1, e.2.map (Val.ren (@_root_.id Nat)))) = fun e => e := by
      funext e; simp
    rw [this, List.map_id']; exact SetEq.refl _
  minted := by
    rw [hm]
    have : (fun e : Nat × List Val × Nat => (e.1, e.2.1.map (Val.ren (@_root_.id Nat)), @_root_.id Nat e.2.2)) =
        fun e => e := by
      funext e; simp
    rw [this, List.map_id']; exact SetEq.refl _
  look j t := by
    have : t.map (Val.ren (@_root_.id Nat)) = t := by simp
    rw [this, C43.Val.ren_id]
    unfold mintLookup; rw [hm]
  prin := by rw [hp, C43.Val.ren_id]
  inv := by rw [hi]; cases P.invoked <;> rfl

section Basic
variable {π : Nat → Nat} {P P' : Params}

theorem evalT_rel (hP : PRelS π P P') (H : Str → Str) (env : Nat → Val) :
    ∀ t : Term, evalT H P' (renE π env) (Term.ren π t) = (evalT H P env t).ren π := by
  intro t
  induction t with
  | var x => rfl
  | const v => rfl
  | arg i => exact hP.atom i
  | mint j xs =>
    simp only [evalT, Term.ren]
    rw [← hP.look]
    congr 1
    simp [renE, List.map_map, Function.comp_def]
  | principal => exact hP.prin
  | add a b iha ihb => simp only [evalT, Term.ren, iha, ihb, C43.addV_ren]
  | sub a b iha ihb => simp only [evalT, Term.ren, iha, ihb, C43.subV_ren]
  | len a ih => simp only [evalT, Term.ren, ih, C43.lenV_ren]
  | mul a b iha ihb => simp only [evalT, Term.ren, iha, ihb, mulV_ren]
  | cat a b iha ihb => simp only [evalT, Term.ren, iha, ihb, catV_ren]
  | ser a ih => simp only [evalT, Term.ren, ih, serV_ren]
  | hash a ih => simp only [evalT, Term.ren, ih, hashV_ren]

theorem evalTs_rel (hP : PRelS π P P') (H : Str → Str) (env : Nat → Val) (ts : List Term) :
    (ts.map (Term.ren π)).map (evalT H P' (renE π env)) = (ts.map (evalT H P env)).map (Val.ren π) := by
  simp only [List.map_map, Function.comp_def, evalT_rel hP]

theorem witRel_relS (hP : PRelS π P P') (j : Nat) : SetEq (witRel P' j) (renLL π (witRel P j)) := by
  intro x
  simp only [witRel, renLL, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ((hP.wit e).1 he)
    exact ⟨e0.2, ⟨e0, ⟨he0, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨e0, ⟨he0, hj⟩, rfl⟩, rfl⟩
    refine ⟨(e0.1, e0.2.map (Val.ren π)), ⟨(hP.wit _).2 (List.mem_map_of_mem he0), hj⟩, rfl⟩

theorem sumOf_rel (hP : PRelS π P P') (H : Str → Str) (cands : List (List Val)) (xs : List Nat)
    (env : Nat → Val) (u : Term) (sat' sat : List Val → Bool) (hs : ∀ a, sat' (a.map (Val.ren π)) = sat a) :
    sumOf H P' (renLL π cands) xs (renE π env) (Term.ren π u) sat' = sumOf H P cands xs env u sat := by
  simp only [sumOf, renLL, List.map_map, Function.comp_def, hs, C43.bindL_ren, evalT_rel hP, C43.ren_toInt]

theorem catOf_rel (hπ : ∀ a b, π a = π b → a = b) (hP : PRelS π P P') (H : Str → Str)
    (xs : List Nat) (env : Nat → Val) (k u : Term) (sat' sat : List Val → Bool)
    (hs : ∀ a, sat' (a.map (Val.ren π)) = sat a) (cands : List (List Val)) :
    catOf H P' (renLL π cands) xs (renE π env) (Term.ren π k) (Term.ren π u) sat' =
      catOf H P cands xs env k u sat := by
  unfold catOf
  rw [renLL_filter hπ cands sat' sat hs]
  have : (renLL π (cands.filter sat)).map (fun a => (evalT H P' (bindL (renE π env) xs a) (Term.ren π k),
      evalT H P' (bindL (renE π env) xs a) (Term.ren π u))) =
      ((cands.filter sat).map (fun a => (evalT H P (bindL env xs a) k, evalT H P (bindL env xs a) u))).map
        (fun p => (p.1.ren π, p.2.ren π)) := by
    simp only [renLL, List.map_map, Function.comp_def, C43.bindL_ren, evalT_rel hP]
  rw [this, catAgg_ren]

end Basic

/-! ## The main induction, set form -/

section Main
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
  {D D' : List Val} (hD : D'.Perm (D.map (Val.ren π))) (N : Nat)
  {S S' : Struct} {P P' : Params} (hP : PRelS π P P')
include hπ hD hP

/-- **The main induction, set form.** `D′ ~ π·D`, `S′(π·r) =_set π·S(r)`, `ρ′ =_set π·ρ`,
`Rel` arguments as sets. -/
theorem evalD_rel : ∀ φ : Formula, (∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) →
    ∀ env ρ ρ', RRel π ρ ρ' →
      evalD H D' N S' P' (Formula.ren π φ) (renE π env) ρ' = evalD H D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS env ρ ρ' _
    simp only [evalD, Formula.ren, evalTs_rel hP]
    exact C43.atomIn_inv hπ (hS r (by simp [Formula.refs])) _
  | wit j ts =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalTs_rel hP]
    exact C43.atomIn_inv hπ (witRel_relS hP j) _
  | xrel X ts =>
    intro _ env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalTs_rel hP]
    exact C43.atomIn_inv hπ (hρ X) _
  | eq a b =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalT_rel hP, C43.ren_isBot]
    congr 1
    exact decide_eq_decide.2 ⟨C43.ren_inj hπ _ _, fun e => by rw [e]⟩
  | lt a b =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalT_rel hP, C43.ltV_ren]
  | invk o =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, hP.inv]
    cases P.invoked with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact decide_eq_decide.2 ⟨fun e => hπ _ _ e, fun e => by rw [e]⟩
  | invkBot =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, hP.inv]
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
    simp only [evalD, Formula.ren, evalTs_rel hP]
    apply C43.atomIn_inv hπ
    apply C43.ifpLoop_rel hπ (C43.tuples_perm hπ hD N _)
    intro R' R hR a
    rw [C43.bindL_ren]
    exact ih hS _ _ _ (C43.RRel.setR hπ hρ X hR)
  | tc xs ys φ ss ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalTs_rel hP]
    apply C43.atomIn_inv hπ
    apply Quintessence.C411.tcReachC_rel hπ (C43.tuples_perm hπ hD N _)
    intro a b
    rw [C43.bindL_ren, C43.bindL_ren]
    exact ih hS _ ρ ρ' hρ
  | count t xs φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalT_rel hP]
    rw [C43.countP_perm_map (C43.tuples_perm hπ hD N _) (p := fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [C43.bindL_ren]; exact ih hS _ ρ ρ' hρ)]
    simp only [C43.ren_eq_num]
  | sum t xs u φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalT_rel hP]
    have hp := ((C43.tuples_perm hπ hD N (xs.map Prod.snd)).map (fun a => if evalD H D' N S' P' (Formula.ren π φ)
        (bindL (renE π env) (xs.map Prod.fst) a) ρ' then
          (evalT H P' (bindL (renE π env) (xs.map Prod.fst) a) (Term.ren π u)).toInt else 0))
    rw [C43.sumI_perm hp]
    simp only [renLL, List.map_map, Function.comp_def, C43.bindL_ren, ih hS _ ρ ρ' hρ, evalT_rel hP,
      C43.ren_toInt, C43.ren_eq_int]
  | argRel i ts =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalTs_rel hP]
    exact C43.atomIn_inv hπ (hP.rel i) _
  | letSum y xs u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [evalD, Formula.ren]
    rw [sumOf_perm H P' (C43.tuples_perm hπ hD N _),
      sumOf_rel hP H _ _ env u _ (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
        (fun a => by rw [C43.bindL_ren]; exact ih1 hS1 _ ρ ρ' hρ)]
    rw [setE_fix sumOf_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [evalD, Formula.ren]
    rw [catOf_setEq H P' (C43.SetEq.of_perm (C43.tuples_perm hπ hD N _)),
      catOf_rel hπ hP H _ env k u _ (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
        (fun a => by rw [C43.bindL_ren]; exact ih1 hS1 _ ρ ρ' hρ)]
    rw [setE_fix catOf_fix]
    exact ih2 hS2 _ ρ ρ' hρ

/-- The let prefix, set form. -/
theorem letEnv_rel : ∀ φ : Formula, (∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) →
    ∀ env ρ ρ', RRel π ρ ρ' →
      letEnv H D' N S' P' (Formula.ren π φ) (renE π env) ρ' = renE π (letEnv H D N S P φ env ρ) := by
  intro φ
  induction φ with
  | letSum y xs u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [letEnv, Formula.ren]
    rw [sumOf_perm H P' (C43.tuples_perm hπ hD N _),
      sumOf_rel hP H _ _ env u _ (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
        (fun a => by rw [C43.bindL_ren]; exact evalD_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ)]
    rw [setE_fix sumOf_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [letEnv, Formula.ren]
    rw [catOf_setEq H P' (C43.SetEq.of_perm (C43.tuples_perm hπ hD N _)),
      catOf_rel hπ hP H _ env k u _ (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
        (fun a => by rw [C43.bindL_ren]; exact evalD_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ)]
    rw [setE_fix catOf_fix]
    exact ih2 hS2 _ ρ ρ' hρ
  | _ => intros; rfl

end Main

/-! ## Domains and the top-level statements -/

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} {P P' : Params}
  (hP : PRelS π P P')

theorem flatten_setEq {R1 R2 : List (List Val)} (h : SetEq R1 R2) : SetEq R1.flatten R2.flatten := by
  intro x
  simp only [List.mem_flatten]
  exact ⟨fun ⟨l, hl, hx⟩ => ⟨l, (h l).1 hl, hx⟩, fun ⟨l, hl, hx⟩ => ⟨l, (h l).2 hl, hx⟩⟩

theorem headVals_relS {rs : List Ref} (hS : ∀ r ∈ rs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    SetEq (headVals (rs.map (Ref.ren π)) S') ((headVals rs S).map (Val.ren π)) := by
  intro x
  simp only [headVals, List.mem_flatMap, List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨r', ⟨r, hr, rfl⟩, t', ht', hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((hS r hr t').1 ht')
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact ⟨v, ⟨r, hr, t, ht, hv⟩, rfl⟩
  · rintro ⟨v, ⟨r, hr, t, ht, hv⟩, rfl⟩
    exact ⟨r.ren π, ⟨r, hr, rfl⟩, t.map (Val.ren π), (hS r hr _).2 (List.mem_map_of_mem ht),
      List.mem_map_of_mem hv⟩

include hP in
theorem mvals_relS (as ars ms ws : List Nat) (pr iv : Bool) :
    SetEq (mvals as ars ms ws pr iv P') ((mvals as ars ms ws pr iv P).map (Val.ren π)) := by
  have hw : ∀ j, SetEq ((P'.wit.filter (fun e => decide (e.1 = j))).flatMap Prod.snd)
      (((P.wit.filter (fun e => decide (e.1 = j))).flatMap Prod.snd).map (Val.ren π)) := by
    intro j x
    simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨e, ⟨he, rfl⟩, hx⟩
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ((hP.wit e).1 he)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact ⟨v, ⟨e0, ⟨he0, rfl⟩, hv⟩, rfl⟩
    · rintro ⟨v, ⟨e0, ⟨he0, hj⟩, hv⟩, rfl⟩
      exact ⟨(e0.1, e0.2.map (Val.ren π)), ⟨(hP.wit _).2 (List.mem_map_of_mem he0), hj⟩,
        List.mem_map_of_mem hv⟩
  have hm : ∀ j, SetEq ((P'.minted.filter (fun e => decide (e.1 = j))).map (fun e => Val.id e.2.2))
      (((P.minted.filter (fun e => decide (e.1 = j))).map (fun e => Val.id e.2.2)).map (Val.ren π)) := by
    intro j x
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨e, ⟨he, rfl⟩, rfl⟩
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ((hP.minted e).1 he)
      exact ⟨Val.id e0.2.2, ⟨e0, ⟨he0, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨e0, ⟨he0, hj⟩, rfl⟩, rfl⟩
      exact ⟨(e0.1, e0.2.1.map (Val.ren π), π e0.2.2), ⟨(hP.minted _).2 (List.mem_map_of_mem he0), hj⟩, rfl⟩
  have ha : as.map (argAtom P') = (as.map (argAtom P)).map (Val.ren π) := by
    rw [List.map_map]; exact List.map_congr_left (fun i _ => hP.atom i)
  have hr : SetEq (ars.flatMap (fun i => (argRel P' i).flatten))
      ((ars.flatMap (fun i => (argRel P i).flatten)).map (Val.ren π)) := by
    rw [List.map_flatMap]
    apply C43.SetEq.flatMap_congr
    intro i
    rw [List.map_flatten]
    exact flatten_setEq (hP.rel i)
  unfold mvals
  simp only [List.map_append]
  refine C43.SetEq.append (C43.SetEq.append (C43.SetEq.append (C43.SetEq.append (C43.SetEq.append ?_ ?_) ?_) ?_) ?_) hr
  · rw [ha]; exact SetEq.refl _
  · rw [List.map_flatMap]; exact C43.SetEq.flatMap_congr hw
  · rw [List.map_flatMap]; exact C43.SetEq.flatMap_congr hm
  · cases pr
    · exact SetEq.refl _
    · show SetEq [P'.principal] [Val.ren π P.principal]
      rw [hP.prin]; exact SetEq.refl _
  · cases iv
    · exact SetEq.refl _
    · show SetEq (P'.invoked.map Val.id).toList ((P.invoked.map Val.id).toList.map (Val.ren π))
      rw [hP.inv]; cases P.invoked <;> exact SetEq.refl _

include hπ hP in
/-- R-DOM under the set-form relation: the local domain of `π·φ` over `(S′, π̄′)` is a
permutation of π·`D(φ, S, π̄)`. -/
theorem dom_relS (φ : Formula) (ts : List Term) (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    (dom (Formula.ren π φ) (ts.map (Term.ren π)) S' P').Perm ((dom φ ts S P).map (Val.ren π)) := by
  unfold dom
  apply C43.dedup_perm_map (C43.ren_inj hπ)
  have hf : ∀ A : List Val, (A.filter domOK).map (Val.ren π) = (A.map (Val.ren π)).filter domOK := by
    intro A; rw [List.filter_map]
    have : (domOK ∘ Val.ren π) = domOK := by funext v; simp
    rw [this]
  rw [hf]
  apply C43.SetEq.filter
  simp only [Formula.refs_ren, Formula.consts_ren, Terms.consts_ren, Formula.args_ren, Terms.args_ren,
    Formula.argRels_ren, Formula.mints_ren, Terms.mints_ren, Formula.wits_ren, Formula.usesPrin_ren,
    Terms.usesPrin_ren, Formula.usesInvk_ren, List.map_append]
  exact C43.SetEq.append (C43.SetEq.append (headVals_relS hS) (SetEq.refl _)) (mvals_relS hP _ _ _ _ _ _)

include hπ hP in
/-- **𝓛1 genericity of L₅ sentences, set form (RC-2, RC-20 core)**, for every `H`. -/
theorem eval_generic_set (H : Str → Str) (φ : Formula)
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    eval H (Formula.ren π φ) S' P' = eval H φ S P := by
  have hd := dom_relS hπ hP φ [] hS
  simp only [List.map_nil] at hd
  have hn : numBound (dom (Formula.ren π φ) [] S' P') (Formula.ren π φ) = numBound (dom φ [] S P) φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold eval
  simp only [hn]
  rw [← C43.env0_ren (π := π)]
  exact evalD_rel hπ H hd _ hP φ hS env0 ρ0 ρ0 (C43.RRel.ρ0 hπ)

include hπ hP in
/-- **𝓛1 genericity of L₅ queries, set form (RC-2, RC-20 core)**: the answer of `π·q` over
`(S′, π̄′)` is, as a set, π applied to the answer of `q` over `(S, π̄)`. Let prefixes, `ARG_i`,
LET-Σ and LET-CAT included; every `H`. -/
theorem evalQ_generic_set (H : Str → Str) (q : Query)
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    SetEq (evalQ H (Query.ren π q) S' P') (renLL π (evalQ H q S P)) := by
  have hd := dom_relS hπ hP q.φ q.out hS
  have hn : numBound (dom (Formula.ren π q.φ) (q.out.map (Term.ren π)) S' P') (Formula.ren π q.φ) =
      numBound (dom q.φ q.out S P) q.φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold evalQ
  simp only [Query.ren, hn]
  have hp := C43.tuples_perm hπ hd (numBound (dom q.φ q.out S P) q.φ) (q.xs.map Prod.snd)
  apply C43.SetEq.of_perm
  refine (((hp.filter _).map _).filter _).trans (List.Perm.of_eq ?_)
  rw [renLL_filter hπ _ _ (fun a => evalD H (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) S P q.φ
      (bindL env0 (q.xs.map Prod.fst) a) ρ0) (fun a => by
    rw [bindL0_ren]
    exact evalD_rel hπ H hd _ hP q.φ hS _ ρ0 ρ0 (C43.RRel.ρ0 hπ))]
  apply renLL_map_filter
  intro a
  rw [bindL0_ren, letEnv_rel hπ H hd _ hP q.φ hS _ ρ0 ρ0 (C43.RRel.ρ0 hπ), evalTs_rel hP]

end Top

/-! ## 𝓛6′: set-extensionality (π the identity) -/

theorem Term.ren_id5 (t : Term) : Term.ren (@_root_.id Nat) t = t := by
  induction t <;> simp_all [Term.ren]

theorem Term.ren_id5_fun : Term.ren (@_root_.id Nat) = @_root_.id Term := funext Term.ren_id5

theorem Formula.ren_id5 (φ : Formula) : Formula.ren (@_root_.id Nat) φ = φ := by
  induction φ <;> simp_all [Formula.ren, Term.ren_id5, Term.ren_id5_fun]

theorem Query.ren_id5 (q : Query) : Query.ren (@_root_.id Nat) q = q := by
  cases q; simp [Query.ren, Formula.ren_id5, Term.ren_id5_fun]

/-- **𝓛6′ set-extensionality of L₅ sentences (RC-4, evaluation half)**: `eval_H` reads each
`S(r)` and each `ARG_i` only as a set. -/
theorem set_extensionality5 (H : Str → Str) (φ : Formula) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r))
    {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') : eval H φ S' P' = eval H φ S P := by
  have h := eval_generic_set (π := @_root_.id Nat) (fun a b e => e) hP H φ
    (fun r _ => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r)
  rwa [Formula.ren_id5] at h

/-- **𝓛6′ set-extensionality of L₅ queries (RC-4, evaluation half).** -/
theorem set_extensionalityQ5 (H : Str → Str) (q : Query) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r))
    {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') : SetEq (evalQ H q S' P') (evalQ H q S P) := by
  have h := evalQ_generic_set (π := @_root_.id Nat) (fun a b e => e) hP H q
    (fun r _ => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r)
  rwa [Query.ren_id5, C43.renLL_id] at h

/-- **𝓛6 locality and 𝓛6′ set-extensionality together (RC-3, RC-4, evaluation halves)**:
`eval_H(φ, ·, ·)` depends only on the **sets** `S(r)` for `r ∈ refs(φ)` and on π̄ up to `PRelS id`
(`Rel` arguments as sets). -/
theorem eval_congr5 (H : Str → Str) (φ : Formula) {S S' : Struct}
    (hS : ∀ r ∈ φ.refs, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    eval H φ S' P' = eval H φ S P := by
  have h := eval_generic_set (π := @_root_.id Nat) (fun a b e => e) hP H φ
    (fun r hr => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r hr)
  rwa [Formula.ren_id5] at h

/-- Query form of `eval_congr5`. -/
theorem evalQ_congr5 (H : Str → Str) (q : Query) {S S' : Struct}
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    SetEq (evalQ H q S' P') (evalQ H q S P) := by
  have h := evalQ_generic_set (π := @_root_.id Nat) (fun a b e => e) hP H q
    (fun r hr => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r hr)
  rwa [Query.ren_id5, C43.renLL_id] at h

/-- **𝓛6 locality (RC-3, evaluation half)**: only the references of φ are read. -/
theorem locality5 (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) :
    eval H φ (fun r => if r ∈ φ.refs then S r else []) P = eval H φ S P :=
  eval_congr5 H φ (fun r hr => by simp only [hr, if_true]; exact SetEq.refl _)
    (PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)

theorem query_locality5 (H : Str → Str) (q : Query) (S : Struct) (P : Params) :
    SetEq (evalQ H q (fun r => if r ∈ q.φ.refs then S r else []) P) (evalQ H q S P) :=
  evalQ_congr5 H q (fun r hr => by simp only [hr, if_true]; exact SetEq.refl _)
    (PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)

end Quintessence.C5
