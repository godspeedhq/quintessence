import Quintessence.C6.GenericSet6
import Quintessence.C6.Cost6
import Quintessence.C5.Cost5Gen

/-!
# C-6.2 M6-2 / MC-T14′: E₆ renaming invariance, set-extensionality and locality

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.2.md` (draft 2) Δ-A1 "Cost",
§3.3 RC-2, RC-3, RC-4, RC-6 (MC-T14′ carried to E₆). Port of `C5/Cost5Gen.lean` to `costE6`
(over `GenericSet6`). The one new row (`div`/`mod`: `1 + tc + tc + cells·cells`) reads only cell
counts of values, which π preserves (`C43.cellsV_ren`), so it joins `·`'s case in `tcost6_rel`.

* `tcost6_rel`, `atomCost6_rel`, `catPa6_perm`, **`costE6_rel`** — the main induction, set form;
* `costU6_rel`, `costQU6_rel`, **`costU6_generic`**, `costQU6_generic`, **`cost6_generic`** — 𝓛1;
* `costU6_congr`, `costQU6_congr`, **`cost_setext6`** (𝓛6′), **`cost_locality6`**,
  `costQ_locality6` (𝓛6).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop ifpStages atomIn noBot
  sumI dedup env0 ρ0 cellsV cellsT SCtx setG setGL Γ0 unboundV enumE sumL stageSum fwdUntil fwdAll
  cmpC unbind renLL renE SetEq RRel)
open Quintessence.C5 (Params PRelS unb5 unb5_ren dropB catCharge catCharge_perm witRel_relS hcU witRel argRel
  renLL_filter setE_fix)

/-! ## Syntax under renaming -/

section Syn
variable {π : Nat → Nat}

@[simp] theorem Term6.vars_ren6 (t : Term6) : (Term6.ren π t).vars = t.vars := by
  induction t <;> simp_all [Term6.ren, Term6.vars]

@[simp] theorem Terms6.vars_ren6 (ts : List Term6) : Terms6.vars (ts.map (Term6.ren π)) = Terms6.vars ts := by
  simp [Terms6.vars, List.flatMap_map, Function.comp_def]

@[simp] theorem Formula6.fv_ren6 (φ : Formula6) : (Formula6.ren π φ).fv = φ.fv := by
  induction φ <;> simp_all [Formula6.ren, Formula6.fv]

@[simp] theorem isBare6_ren (t : Term6) : isBare6 (Term6.ren π t) = isBare6 t := by
  cases t <;> rfl

@[simp] theorem ground6_ren (Bl : List Nat) (env : Nat → Val) (t : Term6) :
    ground6 Bl (renE π env) (Term6.ren π t) = ground6 Bl env t := by
  simp [ground6]

@[simp] theorem unb5_ren (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (xs : List Nat) :
    unb5 Bl Γ (renE π env) xs = unb5 Bl Γ env xs := by
  simp [unb5]

@[simp] theorem Uf6_ren (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (φ : Formula6) :
    Uf6 Bl Γ (renE π env) (Formula6.ren π φ) = Uf6 Bl Γ env φ := by
  simp [Uf6]

end Syn

/-! ## Term6 cost and row (A1) -/

section Basic
variable {π : Nat → Nat} {P P' : Params}

theorem tcost6_rel (hP : PRelS π P P') (H : Str → Str) (u : Nat) (env : Nat → Val) :
    ∀ t : Term6, tcost6 u H P' (renE π env) (Term6.ren π t) = tcost6 u H P env t := by
  intro t
  induction t with
  | mint j xs =>
    simp only [tcost6, Term6.ren]
    have : xs.map (renE π env) = (xs.map env).map (Val.ren π) := by
      simp [renE, List.map_map, Function.comp_def]
    rw [this, C43.cellsT_ren]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | cat a b iha ihb | div a b iha ihb | mod a b iha ihb =>
    simp only [tcost6, Term6.ren, iha, ihb, evalT6_rel hP, C43.cellsV_ren]
  | len a ih => simp only [tcost6, Term6.ren, ih]
  | ser a ih => simp only [tcost6, Term6.ren, ih, evalT6_rel hP, C43.cellsV_ren]
  | hash a ih =>
    simp only [tcost6, Term6.ren, ih, evalT6_rel hP]
    cases evalT6 H P env a <;> rfl
  | var x => rfl
  | const v => rfl
  | arg i => rfl
  | principal => rfl

end Basic

section Main
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
  {D D' : List Val} (hD : D'.Perm (D.map (Val.ren π))) (N : Nat)
  {S S' : Struct} {P P' : Params} (hP : PRelS π P P')
include hπ hD hP

theorem atomCost6_rel (u : Nat) (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (ts : List Term6)
    {R' R : List (List Val)} (hR : SetEq R' (renLL π R)) :
    atomCost6 u H D' N P' Bl Γ (renE π env) (ts.map (Term6.ren π)) R' =
      atomCost6 u H D N P Bl Γ env ts R := by
  unfold atomCost6
  have hv : Terms6.vars ((ts.map (Term6.ren π)).filter (fun t => !isBare6 t)) =
      Terms6.vars (ts.filter (fun t => !isBare6 t)) := by
    rw [List.filter_map]
    have : ((fun t => !isBare6 t) ∘ Term6.ren π) = (fun t => !isBare6 t) := by funext t; simp
    rw [this, Terms6.vars_ren6]
  rw [hv, unb5_ren]
  apply C43.sumL_enumE hπ hD N Γ
  intro e
  dsimp only
  have hz : (ts.map (Term6.ren π)).zipIdx = ts.zipIdx.map (fun ti : Term6 × Nat => (Term6.ren π ti.1, ti.2)) := by
    simp [List.zipIdx_map]
  rw [hz, List.filter_map]
  have hg : ((fun ti : Term6 × Nat => ground6 Bl (renE π e) ti.1) ∘ (fun ti : Term6 × Nat => (Term6.ren π ti.1, ti.2))) =
      (fun ti => ground6 Bl e ti.1) := by funext ti; simp
  rw [hg]
  generalize hgp : ts.zipIdx.filter (fun ti => ground6 Bl e ti.1) = gp
  simp only [C43.sumL_map, List.any_map, List.all_map]
  have h1 : C43.sumL gp ((fun ti : Term6 × Nat => tcost6 u H P' (renE π e) ti.1 + cellsV u (evalT6 H P' (renE π e) ti.1)) ∘
      (fun ti : Term6 × Nat => (Term6.ren π ti.1, ti.2))) =
      C43.sumL gp (fun ti => tcost6 u H P e ti.1 + cellsV u (evalT6 H P e ti.1)) := by
    apply C43.sumL_congr; intro ti _; simp [tcost6_rel hP, evalT6_rel hP]
  rw [h1]
  have h2 : (gp.any ((fun ti : Term6 × Nat => (evalT6 H P' (renE π e) ti.1).isBot) ∘
      (fun ti : Term6 × Nat => (Term6.ren π ti.1, ti.2)))) = gp.any (fun ti => (evalT6 H P e ti.1).isBot) := by
    congr 1; funext ti; simp [evalT6_rel hP]
  rw [h2]
  congr 2
  apply C43.card_filter_seteq_map (C43.renL_inj hπ) hR
  intro r
  congr 1; funext ti
  simp only [Function.comp, evalT6_rel hP, List.getElem?_map]
  apply decide_eq_decide.2
  constructor
  · intro h
    cases hr : r[ti.2]? with
    | none => rw [hr] at h; cases h
    | some v => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; rw [C43.ren_inj hπ _ _ h]
  · intro h; rw [h]; rfl

/-- The set `P_a` of (key, piece) pairs of LET-CAT, under π: a permutation of π·`P_a`. -/
theorem catPa6_perm (ss : List Srt) (xs : List Nat) (e : Nat → Val) (k w : Term6)
    (sat' sat : List Val → Bool) (hs : ∀ a, sat' (a.map (Val.ren π)) = sat a) :
    (dedup (((tuples D' N ss).filter sat').map (fun a =>
        (evalT6 H P' (bindL (renE π e) xs a) (Term6.ren π k), evalT6 H P' (bindL (renE π e) xs a) (Term6.ren π w))))).Perm
      ((dedup (((tuples D N ss).filter sat).map (fun a =>
        (evalT6 H P (bindL e xs a) k, evalT6 H P (bindL e xs a) w)))).map (fun p => (p.1.ren π, p.2.ren π))) := by
  have hinj : ∀ p q : Val × Val, (p.1.ren π, p.2.ren π) = (q.1.ren π, q.2.ren π) → p = q := by
    intro p q h
    exact Prod.ext (C43.ren_inj hπ _ _ (congrArg Prod.fst h)) (C43.ren_inj hπ _ _ (congrArg Prod.snd h))
  apply C43.dedup_perm_map hinj
  apply C43.SetEq.of_perm
  have hp := ((C43.tuples_perm hπ hD N ss).filter sat')
  rw [renLL_filter hπ _ sat' sat hs] at hp
  refine (hp.map _).trans (List.Perm.of_eq ?_)
  simp only [renLL, List.map_map, Function.comp_def, C43.bindL_ren, evalT6_rel hP]

/-- **The cost half of the main induction (E₆, set form).** -/
theorem costE6_rel (u : Nat) : ∀ φ : Formula6, (∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) →
    ∀ Bl Γ env ρ ρ', RRel π ρ ρ' →
      costE6 u H D' N S' P' (Formula6.ren π φ) Bl Γ (renE π env) ρ' = costE6 u H D N S P φ Bl Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS Bl Γ env ρ ρ' _
    simp only [costE6, Formula6.ren]
    exact atomCost6_rel hπ H hD N hP u Bl Γ env ts (hS r (by simp [Formula6.refs]))
  | wit j ts =>
    intro _ Bl Γ env ρ ρ' _
    simp only [costE6, Formula6.ren]
    exact atomCost6_rel hπ H hD N hP u Bl Γ env ts (witRel_relS hP j)
  | xrel X ts =>
    intro _ Bl Γ env ρ ρ' hρ
    simp only [costE6, Formula6.ren]
    exact atomCost6_rel hπ H hD N hP u Bl Γ env ts (hρ X)
  | argRel i ts =>
    intro _ Bl Γ env ρ ρ' _
    simp only [costE6, Formula6.ren]
    exact atomCost6_rel hπ H hD N hP u Bl Γ env ts (hP.rel i)
  | eq a b =>
    intro _ Bl Γ env ρ ρ' _
    simp only [costE6, Formula6.ren, ground6_ren, isBare6_ren, tcost6_rel hP, evalT6_rel hP,
      C43.cmpC_inv, Term6.vars_ren6, unb5_ren]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · apply C43.sumL_enumE hπ hD N Γ
          intro e; simp only [tcost6_rel hP, evalT6_rel hP, C43.cmpC_inv]
  | lt a b =>
    intro _ Bl Γ env ρ ρ' _
    simp only [costE6, Formula6.ren, Term6.vars_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e; simp only [tcost6_rel hP, evalT6_rel hP, C43.cmpC_inv]
  | invk o => intro _ Bl Γ env ρ ρ' _; rfl
  | invkBot => intro _ Bl Γ env ρ ρ' _; rfl
  | neg φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE6, Formula6.ren, Uf6_ren]
    exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by rw [ih hS Bl Γ e ρ ρ' hρ])
  | conj φ ψ ih1 ih2 =>
    intro hS Bl Γ env ρ ρ' hρ
    have h1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have h2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    simp only [costE6, Formula6.ren, Uf6_ren, ih1 h1 Bl Γ env ρ ρ' hρ]
    congr 1
    exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
      rw [evalD6_rel hπ H hD N hP φ h1 e ρ ρ' hρ, ih2 h2 Bl Γ e ρ ρ' hρ])
  | disj φ ψ ih1 ih2 =>
    intro hS Bl Γ env ρ ρ' hρ
    have h1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have h2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    simp only [costE6, Formula6.ren, Uf6_ren, Formula6.fv_ren6, unb5_ren]
    split
    · rw [ih1 h1 Bl Γ env ρ ρ' hρ, ih2 h2 Bl Γ env ρ ρ' hρ]
    · exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
        rw [ih1 h1 Bl Γ e ρ ρ' hρ, ih2 h2 Bl Γ e ρ ρ' hρ])
  | ex x s φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE6, Formula6.ren, C43.unbind_ren, ih hS _ _ _ ρ ρ' hρ]
  | all x s φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE6, Formula6.ren, Formula6.fv_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [C43.unbind_ren, Uf6_ren]
    congr 1
    exact C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [ih hS _ _ e' ρ ρ' hρ])
  | ifp X xs φ ts ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE6, Formula6.ren, Formula6.fv_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hst := C43.ifpStages_rel hπ (C43.tuples_perm hπ hD N (xs.map Prod.snd))
      (step' := fun R a => evalD6 H D' N S' P' (Formula6.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) (setR ρ' X R))
      (step := fun R a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
      (fun R' R hR a => by
        rw [C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS _ _ _ (C43.RRel.setR hπ hρ X hR))
    try dsimp only
    rw [C43.stageSum_rel hπ hst (F := fun R => costE6 u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs)
        (unbind e (xs.map Prod.fst)) (setR ρ X R))
      (fun R' R hR => by rw [C43.unbind_ren]; exact ih hS _ _ _ _ _ (C43.RRel.setR hπ hρ X hR))]
    congr 1
    exact atomCost6_rel hπ H hD N hP u Bl Γ e ts (hst.getLastD (SetEq.refl _))
  | tc xs ys φ ss ts ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE6, Formula6.ren, Formula6.fv_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e1
    simp only [unb5_ren, List.all_map, Function.comp_def, ground6_ren, isBare6_ren, Terms6.vars_ren6]
    apply C43.sumL_enumE hπ hD N Γ
    intro e2
    try simp only [ground6_ren]
    have hc := C43.tuples_perm hπ hD N (xs.map Prod.snd)
    have he : ∀ a b, evalD6 H D' N S' P' (Formula6.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (a.map (Val.ren π))) (ys.map Prod.fst)
          (b.map (Val.ren π))) ρ' =
        evalD6 H D N S P φ (bindL (bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ := by
      intro a b; rw [C43.bindL_ren, C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS _ ρ ρ' hρ
    have hre : ∀ a b, evalD6 H D' N S' P' (Formula6.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (b.map (Val.ren π))) (ys.map Prod.fst)
          (a.map (Val.ren π))) ρ' =
        evalD6 H D N S P φ (bindL (bindL e2 (xs.map Prod.fst) b) (ys.map Prod.fst) a) ρ := fun a b => he b a
    have hfx : ∀ a, 1 + costE6 u H D' N S' P' (Formula6.ren π φ)
        (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (ys.map Prod.fst)) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costE6 u H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
          (bindL (unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ := by
      intro a; rw [C43.unbind_ren, C43.bindL_ren, ih hS _ _ _ ρ ρ' hρ]
    have hbx : ∀ a, 1 + costE6 u H D' N S' P' (Formula6.ren π φ)
        (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (xs.map Prod.fst)) (ys.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costE6 u H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
          (bindL (unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ := by
      intro a; rw [C43.unbind_ren, C43.bindL_ren, ih hS _ _ _ ρ ρ' hρ]
    have hsv : (ss.map (Term6.ren π)).map (evalT6 H P' (renE π e2)) = (ss.map (evalT6 H P e2)).map (Val.ren π) :=
      evalTs6_rel hP H e2 ss
    have htv : (ts.map (Term6.ren π)).map (evalT6 H P' (renE π e2)) = (ts.map (evalT6 H P e2)).map (Val.ren π) :=
      evalTs6_rel hP H e2 ts
    simp only [hsv, htv]
    rw [C43.fwdUntil_inv hπ hc he hfx, C43.fwdUntil_inv hπ hc hre hbx, C43.fwdAll_inv hπ hc he hfx,
      C43.fwdAll_inv hπ hc hre hbx]
    congr 1
    repeat' split
    all_goals first
      | rfl
      | exact C43.sumL_perm_map hc _ _ (fun a _ => by rw [C43.fwdAll_inv hπ hc he hfx])
  | count t xs φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE6, Formula6.ren, Formula6.fv_ren6, unb5_ren, isBare6_ren, Term6.vars_ren6]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [tcost6_rel hP, C43.unbind_ren, ih hS _ _ _ ρ ρ' hρ, Uf6_ren]
    congr 1
    exact C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [evalD6_rel hπ H hD N hP φ hS e' ρ ρ' hρ])
  | sum t xs w φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE6, Formula6.ren, Formula6.fv_ren6, unb5_ren, isBare6_ren, Term6.vars_ren6]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [tcost6_rel hP, C43.unbind_ren, ih hS _ _ _ ρ ρ' hρ, Uf6_ren]
    rw [C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [evalD6_rel hπ H hD N hP φ hS e' ρ ρ' hρ]),
      C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by
        rw [evalD6_rel hπ H hD N hP φ hS e' ρ ρ' hρ, tcost6_rel hP, evalT6_rel hP, C43.cellsV_ren])]
  | letSum y xs w φ ψ ih1 ih2 =>
    intro hS Bl Γ env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    simp only [costE6, Formula6.ren, Formula6.fv_ren6, Term6.vars_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hv : sumOf6 H P' (tuples D' N (xs.map Prod.snd)) (xs.map Prod.fst) (renE π e) (Term6.ren π w)
        (fun a => evalD6 H D' N S' P' (Formula6.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) ρ') =
        sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e w
          (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) := by
      rw [sumOf6_perm H P' (C43.tuples_perm hπ hD N _),
        sumOf6_rel hP H _ _ e w _ (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ)
          (fun a => by rw [C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ)]
    rw [hv, setE_fix sumOf6_fix, ih2 hS2 _ _ _ ρ ρ' hρ, C43.unbind_ren, ih1 hS1 _ _ _ ρ ρ' hρ, Uf6_ren,
      C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by
        rw [evalD6_rel hπ H hD N hP φ hS1 e' ρ ρ' hρ, tcost6_rel hP, evalT6_rel hP, C43.cellsV_ren])]
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro hS Bl Γ env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    simp only [costE6, Formula6.ren, Formula6.fv_ren6, Term6.vars_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hsat : ∀ a, evalD6 H D' N S' P' (Formula6.ren π φ) (bindL (renE π e) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ := fun a => by
      rw [C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ
    have hv : catOf6 H P' (tuples D' N (xs.map Prod.snd)) (xs.map Prod.fst) (renE π e) (Term6.ren π k) (Term6.ren π w)
        (fun a => evalD6 H D' N S' P' (Formula6.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) ρ') =
        catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w
          (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) := by
      rw [catOf6_setEq H P' (C43.SetEq.of_perm (C43.tuples_perm hπ hD N _)),
        catOf6_rel hπ hP H _ e k w _ (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) hsat]
    rw [hv, setE_fix catOf6_fix, ih2 hS2 _ _ _ ρ ρ' hρ, C43.unbind_ren, ih1 hS1 _ _ _ ρ ρ' hρ, Uf6_ren,
      C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by
        rw [evalD6_rel hπ H hD N hP φ hS1 e' ρ ρ' hρ, tcost6_rel hP, tcost6_rel hP, evalT6_rel hP, evalT6_rel hP,
          C43.cellsV_ren, C43.cellsV_ren]),
      catCharge_perm u (catPa6_perm hπ H hD N hP _ _ e k w _ _ hsat)]

end Main

/-! ## Sentences and queries -/

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} {P P' : Params}
  (hP : PRelS π P P')
include hπ hP

/-- **𝓛1 for E₆ (RC-2/RC-6, cost half), set form**: for every injective π, every `u` and `H`,
`E₆^u(π·φ, S′, π̄′) = E₆^u(φ, S, π̄)` when `S′(π·r) =_set π·S(r)` on `refs(φ)` and `PRelS π π̄ π̄′`. -/
theorem costU6_rel (u : Nat) (H : Str → Str) (φ : Formula6)
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    costU6 u H (Formula6.ren π φ) S' P' = costU6 u H φ S P := by
  have hd := dom6_relS hπ hP φ [] hS
  simp only [List.map_nil] at hd
  have hn : numBound6 (dom6 (Formula6.ren π φ) [] S' P') (Formula6.ren π φ) = numBound6 (dom6 φ [] S P) φ := by
    simp only [numBound6, hd.length_eq, List.length_map, Formula6.cntAr_ren]
  unfold costU6
  simp only [hn]
  rw [← C43.env0_ren (π := π)]
  exact costE6_rel hπ H hd _ hP u φ hS [] Γ0 env0 ρ0 ρ0 (C43.RRel.ρ0 hπ)

/-- **𝓛1 for E₆, queries (RC-2/RC-6, cost half), set form.** -/
theorem costQU6_rel (u : Nat) (H : Str → Str) (q : Query6)
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    costQU6 u H (Query6.ren π q) S' P' = costQU6 u H q S P := by
  have hd := dom6_relS hπ hP q.φ q.out hS
  have hn : numBound6 (dom6 (Formula6.ren π q.φ) (q.out.map (Term6.ren π)) S' P') (Formula6.ren π q.φ) =
      numBound6 (dom6 q.φ q.out S P) q.φ := by
    simp only [numBound6, hd.length_eq, List.length_map, Formula6.cntAr_ren]
  unfold costQU6
  simp only [Query6.ren, hn]
  rw [← C43.env0_ren (π := π), costE6_rel hπ H hd _ hP u q.φ hS [] _ env0 ρ0 ρ0 (C43.RRel.ρ0 hπ), Uf6_ren]
  congr 1
  apply C43.sumL_enumE hπ hd _ _
  intro b
  rw [evalD6_rel hπ H hd _ hP q.φ hS b ρ0 ρ0 (C43.RRel.ρ0 hπ)]
  simp only [Formula6.fv_ren6, unb5_ren]
  split
  · apply C43.sumL_enumE hπ hd _ _
    intro a
    congr 1
    rw [letEnv6_rel hπ H hd _ hP q.φ hS _ ρ0 ρ0 (C43.RRel.ρ0 hπ)]
    rw [C43.sumL_map]; apply C43.sumL_congr; intro t _; exact tcost6_rel hP H u _ t
  · rfl

end Top

/-- E₆ renaming invariance with `π̄′ = π·π̄` and `S′(π·r) =_set π·S(r)`. -/
theorem costU6_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (u : Nat) (H : Str → Str)
    (φ : Formula6) {S S' : Struct} (P : Params)
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    costU6 u H (Formula6.ren π φ) S' (P.ren π) = costU6 u H φ S P :=
  costU6_rel hπ (C5.PRelS.ofRen hπ P) u H φ hS

theorem costQU6_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (u : Nat) (H : Str → Str)
    (q : Query6) {S S' : Struct} (P : Params)
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    costQU6 u H (Query6.ren π q) S' (P.ren π) = costQU6 u H q S P :=
  costQU6_rel hπ (C5.PRelS.ofRen hπ P) u H q hS

/-- The fuel cost `E₆^{64}` (the `cost` of `L5 H (cost6 H)`) is renaming-invariant. -/
theorem cost6_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
    (φ : Formula6) {S S' : Struct} {P P' : Params} (hP : PRelS π P P')
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    cost6 H (Formula6.ren π φ) S' P' = cost6 H φ S P :=
  costU6_rel hπ hP 64 H φ hS

/-! ## 𝓛6 / 𝓛6′ for E₆ (π the identity) -/

/-- **𝓛6 locality and 𝓛6′ set-extensionality of E₆ (RC-3, RC-4, RC-6 cost halves)**:
`E₆^u(φ, ·, ·)` depends only on the **sets** `S(r)` for `r ∈ refs(φ)` and on π̄ up to `PRelS id`
(`Rel` arguments, witnesses and minted triples as sets). -/
theorem costU6_congr (u : Nat) (H : Str → Str) (φ : Formula6) {S S' : Struct}
    (hS : ∀ r ∈ φ.refs, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    costU6 u H φ S' P' = costU6 u H φ S P := by
  have h := costU6_rel (π := @_root_.id Nat) (fun a b e => e) hP u H φ
    (fun r hr => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r hr)
  rwa [Formula6.ren_id6] at h

theorem costQU6_congr (u : Nat) (H : Str → Str) (q : Query6) {S S' : Struct}
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    costQU6 u H q S' P' = costQU6 u H q S P := by
  have h := costQU6_rel (π := @_root_.id Nat) (fun a b e => e) hP u H q
    (fun r hr => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r hr)
  rwa [Query6.ren_id6] at h

/-- **𝓛6′ for E₆**: every relation, and every `Rel` argument, is read as a set. -/
theorem cost_setext6 (u : Nat) (H : Str → Str) (φ : Formula6) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r))
    {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') : costU6 u H φ S' P' = costU6 u H φ S P :=
  costU6_congr u H φ (fun r _ => hS r) hP

/-- **𝓛6 locality of E₆**: only the references of φ are read. -/
theorem cost_locality6 (u : Nat) (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) :
    costU6 u H φ (fun r => if r ∈ φ.refs then S r else []) P = costU6 u H φ S P :=
  costU6_congr u H φ (fun r hr => by simp only [hr, ite_true]; exact SetEq.refl _)
    (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)

theorem costQ_locality6 (u : Nat) (H : Str → Str) (q : Query6) (S : Struct) (P : Params) :
    costQU6 u H q (fun r => if r ∈ q.φ.refs then S r else []) P = costQU6 u H q S P :=
  costQU6_congr u H q (fun r hr => by simp only [hr, ite_true]; exact SetEq.refl _)
    (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)

end Quintessence.C6
