import Quintessence.C5.Cost5
import Quintessence.C5.GenericSet

/-!
# E₅'s cost half: renaming invariance, locality and set-extensionality (RC-2, RC-3, RC-4, RC-6)

Status: **Machine-checked** (phase 3). Spec: `foundations/candidates/C-5.4.md` Δ10 ("Properties
(MC-T14′), new status": E₅ is a function of `(φ, S|refs(φ), π̄)`, set-extensional, invariant
under Ident renamings), FS-4.4 rows 𝓛1, 𝓛6, 𝓛6′; RECHECK RC-2, RC-3, RC-4, RC-6.

This is `C412.costEC_inv` (C-4.12's E₀, `C412/CostInv.lean`) re-run for `Cost5.costE5`, in the
**set form** of `GenericSet.evalD_rel`: `D′` any permutation of π·`D`, `S′(π·r)` set-equal to
π·`S(r)`, `ρ′` set-equal to π·`ρ`, parameters related by `PRelS` (`Rel` arguments, witnesses and
minted triples as sets). The new parts:

* `tcost5_rel` — the new term rows (`·`, `++`, `ser`, `H`) are invariant: they read only
  `cells_u` of values (`cellsV_ren`) and, for `H`, the string under a `Str` value, which π fixes;
* `atomCost5_rel` — row (A1), let-bound variables included (`ground5_ren`, `unb5_ren`), over any
  relation read as a set (so `ARG_i` is covered by `PRelS.rel`);
* (LET-Σ), (LET-CAT): the let value is invariant (`sumOf_perm`/`sumOf_rel`, `catOf_setEq`/
  `catOf_rel`), and Fix 55's ordering charge reads the **set** `P_a` only through its size and
  the cells of its keys (`catPa_perm`, `catCharge_perm`).

Headline results:

* `costE5_rel` — the main induction, every `u`, `H`, let-bound list `Bl`, context and binding;
* `costU5_rel`, `costQU5_rel` — **𝓛1 for E₅ (RC-2/RC-6 cost half)**, sentences and queries;
  `costU5_generic`, `costQU5_generic` for `π̄′ = π·π̄`;
* `costU5_congr`, `costQU5_congr` — **𝓛6′ set-extensionality and 𝓛6 locality together (RC-3,
  RC-4 cost half)**: E₅ depends only on the sets `S(r)`, `r ∈ refs(φ)`, and on π̄ up to `PRelS id`;
  `cost_locality5`, `costQ_locality5`, `cost_setext5`;
* `cost5_generic` — the fuel cost `E₅^{64}` (`L5 H (cost5 H)`'s `cost`) is renaming-invariant.

NO-14 link: `dropB_self` (the rebinding clause `dropB` is the identity when no binder is a
let-bound variable, which `WF.letOK_noShadow` guarantees at every binder of a well-formed
formula). Antitonicity of E₅ in `u` (rest of RC-6) is **not** proved here.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop ifpStages atomIn noBot
  sumI dedup env0 ρ0 cellsV cellsT SCtx setG setGL Γ0 unboundV enumE sumL stageSum fwdUntil fwdAll
  cmpC unbind renLL renE SetEq RRel)

/-! ## Syntax under renaming -/

section Syn
variable {π : Nat → Nat}

@[simp] theorem Term.vars_ren5 (t : Term) : (Term.ren π t).vars = t.vars := by
  induction t <;> simp_all [Term.ren, Term.vars]

@[simp] theorem Terms.vars_ren5 (ts : List Term) : Terms.vars (ts.map (Term.ren π)) = Terms.vars ts := by
  simp [Terms.vars, List.flatMap_map, Function.comp_def]

@[simp] theorem Formula.fv_ren5 (φ : Formula) : (Formula.ren π φ).fv = φ.fv := by
  induction φ <;> simp_all [Formula.ren, Formula.fv]

@[simp] theorem isBare5_ren (t : Term) : isBare5 (Term.ren π t) = isBare5 t := by
  cases t <;> rfl

@[simp] theorem ground5_ren (Bl : List Nat) (env : Nat → Val) (t : Term) :
    ground5 Bl (renE π env) (Term.ren π t) = ground5 Bl env t := by
  simp [ground5]

@[simp] theorem unb5_ren (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (xs : List Nat) :
    unb5 Bl Γ (renE π env) xs = unb5 Bl Γ env xs := by
  simp [unb5]

@[simp] theorem Uf5_ren (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (φ : Formula) :
    Uf5 Bl Γ (renE π env) (Formula.ren π φ) = Uf5 Bl Γ env φ := by
  simp [Uf5]

end Syn

/-- **NO-14 link.** E₅'s rebinding clause is the identity when no bound variable is let-bound
(which `WF.letOK_noShadow` gives at every binder of a well-formed formula). -/
theorem dropB_self {Bl xs : List Nat} (h : ∀ x ∈ xs, x ∉ Bl) : dropB Bl xs = Bl := by
  unfold dropB
  apply List.filter_eq_self.2
  intro y hy
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun hx => h y hx hy

/-! ## Term cost and row (A1) -/

section Basic
variable {π : Nat → Nat} {P P' : Params}

theorem tcost5_rel (hP : PRelS π P P') (H : Str → Str) (u : Nat) (env : Nat → Val) :
    ∀ t : Term, tcost5 u H P' (renE π env) (Term.ren π t) = tcost5 u H P env t := by
  intro t
  induction t with
  | mint j xs =>
    simp only [tcost5, Term.ren]
    have : xs.map (renE π env) = (xs.map env).map (Val.ren π) := by
      simp [renE, List.map_map, Function.comp_def]
    rw [this, C43.cellsT_ren]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | cat a b iha ihb =>
    simp only [tcost5, Term.ren, iha, ihb, evalT_rel hP, C43.cellsV_ren]
  | len a ih => simp only [tcost5, Term.ren, ih]
  | ser a ih => simp only [tcost5, Term.ren, ih, evalT_rel hP, C43.cellsV_ren]
  | hash a ih =>
    simp only [tcost5, Term.ren, ih, evalT_rel hP]
    cases evalT H P env a <;> rfl
  | var x => rfl
  | const v => rfl
  | arg i => rfl
  | principal => rfl

/-- Fix 55's charge depends on the set of pairs only through its size and the cells of its keys. -/
theorem catCharge_perm (u : Nat) {Pa' Pa : List (Val × Val)}
    (h : Pa'.Perm (Pa.map (fun p => (p.1.ren π, p.2.ren π)))) (v : Val) :
    catCharge u Pa' v = catCharge u Pa v := by
  unfold catCharge
  rw [h.length_eq, List.length_map, C43.sumL_perm h, C43.sumL_map]
  congr 3
  apply C43.sumL_congr
  intro p _
  simp [C43.cellsV_ren]

end Basic

section Main
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
  {D D' : List Val} (hD : D'.Perm (D.map (Val.ren π))) (N : Nat)
  {S S' : Struct} {P P' : Params} (hP : PRelS π P P')
include hπ hD hP

theorem atomCost5_rel (u : Nat) (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (ts : List Term)
    {R' R : List (List Val)} (hR : SetEq R' (renLL π R)) :
    atomCost5 u H D' N P' Bl Γ (renE π env) (ts.map (Term.ren π)) R' =
      atomCost5 u H D N P Bl Γ env ts R := by
  unfold atomCost5
  have hv : Terms.vars ((ts.map (Term.ren π)).filter (fun t => !isBare5 t)) =
      Terms.vars (ts.filter (fun t => !isBare5 t)) := by
    rw [List.filter_map]
    have : ((fun t => !isBare5 t) ∘ Term.ren π) = (fun t => !isBare5 t) := by funext t; simp
    rw [this, Terms.vars_ren5]
  rw [hv, unb5_ren]
  apply C43.sumL_enumE hπ hD N Γ
  intro e
  dsimp only
  have hz : (ts.map (Term.ren π)).zipIdx = ts.zipIdx.map (fun ti : Term × Nat => (Term.ren π ti.1, ti.2)) := by
    simp [List.zipIdx_map]
  rw [hz, List.filter_map]
  have hg : ((fun ti : Term × Nat => ground5 Bl (renE π e) ti.1) ∘ (fun ti : Term × Nat => (Term.ren π ti.1, ti.2))) =
      (fun ti => ground5 Bl e ti.1) := by funext ti; simp
  rw [hg]
  generalize hgp : ts.zipIdx.filter (fun ti => ground5 Bl e ti.1) = gp
  simp only [C43.sumL_map, List.any_map, List.all_map]
  have h1 : C43.sumL gp ((fun ti : Term × Nat => tcost5 u H P' (renE π e) ti.1 + cellsV u (evalT H P' (renE π e) ti.1)) ∘
      (fun ti : Term × Nat => (Term.ren π ti.1, ti.2))) =
      C43.sumL gp (fun ti => tcost5 u H P e ti.1 + cellsV u (evalT H P e ti.1)) := by
    apply C43.sumL_congr; intro ti _; simp [tcost5_rel hP, evalT_rel hP]
  rw [h1]
  have h2 : (gp.any ((fun ti : Term × Nat => (evalT H P' (renE π e) ti.1).isBot) ∘
      (fun ti : Term × Nat => (Term.ren π ti.1, ti.2)))) = gp.any (fun ti => (evalT H P e ti.1).isBot) := by
    congr 1; funext ti; simp [evalT_rel hP]
  rw [h2]
  congr 2
  apply C43.card_filter_seteq_map (C43.renL_inj hπ) hR
  intro r
  congr 1; funext ti
  simp only [Function.comp, evalT_rel hP, List.getElem?_map]
  apply decide_eq_decide.2
  constructor
  · intro h
    cases hr : r[ti.2]? with
    | none => rw [hr] at h; cases h
    | some v => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; rw [C43.ren_inj hπ _ _ h]
  · intro h; rw [h]; rfl

/-- The set `P_a` of (key, piece) pairs of LET-CAT, under π: a permutation of π·`P_a`. -/
theorem catPa_perm (ss : List Srt) (xs : List Nat) (e : Nat → Val) (k w : Term)
    (sat' sat : List Val → Bool) (hs : ∀ a, sat' (a.map (Val.ren π)) = sat a) :
    (dedup (((tuples D' N ss).filter sat').map (fun a =>
        (evalT H P' (bindL (renE π e) xs a) (Term.ren π k), evalT H P' (bindL (renE π e) xs a) (Term.ren π w))))).Perm
      ((dedup (((tuples D N ss).filter sat).map (fun a =>
        (evalT H P (bindL e xs a) k, evalT H P (bindL e xs a) w)))).map (fun p => (p.1.ren π, p.2.ren π))) := by
  have hinj : ∀ p q : Val × Val, (p.1.ren π, p.2.ren π) = (q.1.ren π, q.2.ren π) → p = q := by
    intro p q h
    exact Prod.ext (C43.ren_inj hπ _ _ (congrArg Prod.fst h)) (C43.ren_inj hπ _ _ (congrArg Prod.snd h))
  apply C43.dedup_perm_map hinj
  apply C43.SetEq.of_perm
  have hp := ((C43.tuples_perm hπ hD N ss).filter sat')
  rw [renLL_filter hπ _ sat' sat hs] at hp
  refine (hp.map _).trans (List.Perm.of_eq ?_)
  simp only [renLL, List.map_map, Function.comp_def, C43.bindL_ren, evalT_rel hP]

/-- **The cost half of the main induction (E₅, set form).** -/
theorem costE5_rel (u : Nat) : ∀ φ : Formula, (∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) →
    ∀ Bl Γ env ρ ρ', RRel π ρ ρ' →
      costE5 u H D' N S' P' (Formula.ren π φ) Bl Γ (renE π env) ρ' = costE5 u H D N S P φ Bl Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS Bl Γ env ρ ρ' _
    simp only [costE5, Formula.ren]
    exact atomCost5_rel hπ H hD N hP u Bl Γ env ts (hS r (by simp [Formula.refs]))
  | wit j ts =>
    intro _ Bl Γ env ρ ρ' _
    simp only [costE5, Formula.ren]
    exact atomCost5_rel hπ H hD N hP u Bl Γ env ts (witRel_relS hP j)
  | xrel X ts =>
    intro _ Bl Γ env ρ ρ' hρ
    simp only [costE5, Formula.ren]
    exact atomCost5_rel hπ H hD N hP u Bl Γ env ts (hρ X)
  | argRel i ts =>
    intro _ Bl Γ env ρ ρ' _
    simp only [costE5, Formula.ren]
    exact atomCost5_rel hπ H hD N hP u Bl Γ env ts (hP.rel i)
  | eq a b =>
    intro _ Bl Γ env ρ ρ' _
    simp only [costE5, Formula.ren, ground5_ren, isBare5_ren, tcost5_rel hP, evalT_rel hP,
      C43.cmpC_inv, Term.vars_ren5, unb5_ren]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · apply C43.sumL_enumE hπ hD N Γ
          intro e; simp only [tcost5_rel hP, evalT_rel hP, C43.cmpC_inv]
  | lt a b =>
    intro _ Bl Γ env ρ ρ' _
    simp only [costE5, Formula.ren, Term.vars_ren5, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e; simp only [tcost5_rel hP, evalT_rel hP, C43.cmpC_inv]
  | invk o => intro _ Bl Γ env ρ ρ' _; rfl
  | invkBot => intro _ Bl Γ env ρ ρ' _; rfl
  | neg φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE5, Formula.ren, Uf5_ren]
    exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by rw [ih hS Bl Γ e ρ ρ' hρ])
  | conj φ ψ ih1 ih2 =>
    intro hS Bl Γ env ρ ρ' hρ
    have h1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    have h2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [costE5, Formula.ren, Uf5_ren, ih1 h1 Bl Γ env ρ ρ' hρ]
    congr 1
    exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
      rw [evalD_rel hπ H hD N hP φ h1 e ρ ρ' hρ, ih2 h2 Bl Γ e ρ ρ' hρ])
  | disj φ ψ ih1 ih2 =>
    intro hS Bl Γ env ρ ρ' hρ
    have h1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    have h2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [costE5, Formula.ren, Uf5_ren, Formula.fv_ren5, unb5_ren]
    split
    · rw [ih1 h1 Bl Γ env ρ ρ' hρ, ih2 h2 Bl Γ env ρ ρ' hρ]
    · exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
        rw [ih1 h1 Bl Γ e ρ ρ' hρ, ih2 h2 Bl Γ e ρ ρ' hρ])
  | ex x s φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE5, Formula.ren, C43.unbind_ren, ih hS _ _ _ ρ ρ' hρ]
  | all x s φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE5, Formula.ren, Formula.fv_ren5, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [C43.unbind_ren, Uf5_ren]
    congr 1
    exact C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [ih hS _ _ e' ρ ρ' hρ])
  | ifp X xs φ ts ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE5, Formula.ren, Formula.fv_ren5, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hst := C43.ifpStages_rel hπ (C43.tuples_perm hπ hD N (xs.map Prod.snd))
      (step' := fun R a => evalD H D' N S' P' (Formula.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) (setR ρ' X R))
      (step := fun R a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
      (fun R' R hR a => by
        rw [C43.bindL_ren]; exact evalD_rel hπ H hD N hP φ hS _ _ _ (C43.RRel.setR hπ hρ X hR))
    try dsimp only
    rw [C43.stageSum_rel hπ hst (F := fun R => costE5 u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs)
        (unbind e (xs.map Prod.fst)) (setR ρ X R))
      (fun R' R hR => by rw [C43.unbind_ren]; exact ih hS _ _ _ _ _ (C43.RRel.setR hπ hρ X hR))]
    congr 1
    exact atomCost5_rel hπ H hD N hP u Bl Γ e ts (hst.getLastD (SetEq.refl _))
  | tc xs ys φ ss ts ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE5, Formula.ren, Formula.fv_ren5, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e1
    simp only [unb5_ren, List.all_map, Function.comp_def, ground5_ren, isBare5_ren, Terms.vars_ren5]
    apply C43.sumL_enumE hπ hD N Γ
    intro e2
    try simp only [ground5_ren]
    have hc := C43.tuples_perm hπ hD N (xs.map Prod.snd)
    have he : ∀ a b, evalD H D' N S' P' (Formula.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (a.map (Val.ren π))) (ys.map Prod.fst)
          (b.map (Val.ren π))) ρ' =
        evalD H D N S P φ (bindL (bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ := by
      intro a b; rw [C43.bindL_ren, C43.bindL_ren]; exact evalD_rel hπ H hD N hP φ hS _ ρ ρ' hρ
    have hre : ∀ a b, evalD H D' N S' P' (Formula.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (b.map (Val.ren π))) (ys.map Prod.fst)
          (a.map (Val.ren π))) ρ' =
        evalD H D N S P φ (bindL (bindL e2 (xs.map Prod.fst) b) (ys.map Prod.fst) a) ρ := fun a b => he b a
    have hfx : ∀ a, 1 + costE5 u H D' N S' P' (Formula.ren π φ)
        (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (ys.map Prod.fst)) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costE5 u H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
          (bindL (unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ := by
      intro a; rw [C43.unbind_ren, C43.bindL_ren, ih hS _ _ _ ρ ρ' hρ]
    have hbx : ∀ a, 1 + costE5 u H D' N S' P' (Formula.ren π φ)
        (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (xs.map Prod.fst)) (ys.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costE5 u H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
          (bindL (unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ := by
      intro a; rw [C43.unbind_ren, C43.bindL_ren, ih hS _ _ _ ρ ρ' hρ]
    have hsv : (ss.map (Term.ren π)).map (evalT H P' (renE π e2)) = (ss.map (evalT H P e2)).map (Val.ren π) :=
      evalTs_rel hP H e2 ss
    have htv : (ts.map (Term.ren π)).map (evalT H P' (renE π e2)) = (ts.map (evalT H P e2)).map (Val.ren π) :=
      evalTs_rel hP H e2 ts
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
    simp only [costE5, Formula.ren, Formula.fv_ren5, unb5_ren, isBare5_ren, Term.vars_ren5]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [tcost5_rel hP, C43.unbind_ren, ih hS _ _ _ ρ ρ' hρ, Uf5_ren]
    congr 1
    exact C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [evalD_rel hπ H hD N hP φ hS e' ρ ρ' hρ])
  | sum t xs w φ ih =>
    intro hS Bl Γ env ρ ρ' hρ
    simp only [costE5, Formula.ren, Formula.fv_ren5, unb5_ren, isBare5_ren, Term.vars_ren5]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [tcost5_rel hP, C43.unbind_ren, ih hS _ _ _ ρ ρ' hρ, Uf5_ren]
    rw [C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [evalD_rel hπ H hD N hP φ hS e' ρ ρ' hρ]),
      C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by
        rw [evalD_rel hπ H hD N hP φ hS e' ρ ρ' hρ, tcost5_rel hP, evalT_rel hP, C43.cellsV_ren])]
  | letSum y xs w φ ψ ih1 ih2 =>
    intro hS Bl Γ env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [costE5, Formula.ren, Formula.fv_ren5, Term.vars_ren5, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hv : sumOf H P' (tuples D' N (xs.map Prod.snd)) (xs.map Prod.fst) (renE π e) (Term.ren π w)
        (fun a => evalD H D' N S' P' (Formula.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) ρ') =
        sumOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e w
          (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) := by
      rw [sumOf_perm H P' (C43.tuples_perm hπ hD N _),
        sumOf_rel hP H _ _ e w _ (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ)
          (fun a => by rw [C43.bindL_ren]; exact evalD_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ)]
    rw [hv, setE_fix sumOf_fix, ih2 hS2 _ _ _ ρ ρ' hρ, C43.unbind_ren, ih1 hS1 _ _ _ ρ ρ' hρ, Uf5_ren,
      C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by
        rw [evalD_rel hπ H hD N hP φ hS1 e' ρ ρ' hρ, tcost5_rel hP, evalT_rel hP, C43.cellsV_ren])]
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro hS Bl Γ env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [costE5, Formula.ren, Formula.fv_ren5, Term.vars_ren5, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hsat : ∀ a, evalD H D' N S' P' (Formula.ren π φ) (bindL (renE π e) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ := fun a => by
      rw [C43.bindL_ren]; exact evalD_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ
    have hv : catOf H P' (tuples D' N (xs.map Prod.snd)) (xs.map Prod.fst) (renE π e) (Term.ren π k) (Term.ren π w)
        (fun a => evalD H D' N S' P' (Formula.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) ρ') =
        catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w
          (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) := by
      rw [catOf_setEq H P' (C43.SetEq.of_perm (C43.tuples_perm hπ hD N _)),
        catOf_rel hπ hP H _ e k w _ (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) hsat]
    rw [hv, setE_fix catOf_fix, ih2 hS2 _ _ _ ρ ρ' hρ, C43.unbind_ren, ih1 hS1 _ _ _ ρ ρ' hρ, Uf5_ren,
      C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by
        rw [evalD_rel hπ H hD N hP φ hS1 e' ρ ρ' hρ, tcost5_rel hP, tcost5_rel hP, evalT_rel hP, evalT_rel hP,
          C43.cellsV_ren, C43.cellsV_ren]),
      catCharge_perm u (catPa_perm hπ H hD N hP _ _ e k w _ _ hsat)]

end Main

/-! ## Sentences and queries -/

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} {P P' : Params}
  (hP : PRelS π P P')
include hπ hP

/-- **𝓛1 for E₅ (RC-2/RC-6, cost half), set form**: for every injective π, every `u` and `H`,
`E₅^u(π·φ, S′, π̄′) = E₅^u(φ, S, π̄)` when `S′(π·r) =_set π·S(r)` on `refs(φ)` and `PRelS π π̄ π̄′`. -/
theorem costU5_rel (u : Nat) (H : Str → Str) (φ : Formula)
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    costU5 u H (Formula.ren π φ) S' P' = costU5 u H φ S P := by
  have hd := dom_relS hπ hP φ [] hS
  simp only [List.map_nil] at hd
  have hn : numBound (dom (Formula.ren π φ) [] S' P') (Formula.ren π φ) = numBound (dom φ [] S P) φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold costU5
  simp only [hn]
  rw [← C43.env0_ren (π := π)]
  exact costE5_rel hπ H hd _ hP u φ hS [] Γ0 env0 ρ0 ρ0 (C43.RRel.ρ0 hπ)

/-- **𝓛1 for E₅, queries (RC-2/RC-6, cost half), set form.** -/
theorem costQU5_rel (u : Nat) (H : Str → Str) (q : Query)
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    costQU5 u H (Query.ren π q) S' P' = costQU5 u H q S P := by
  have hd := dom_relS hπ hP q.φ q.out hS
  have hn : numBound (dom (Formula.ren π q.φ) (q.out.map (Term.ren π)) S' P') (Formula.ren π q.φ) =
      numBound (dom q.φ q.out S P) q.φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold costQU5
  simp only [Query.ren, hn]
  rw [← C43.env0_ren (π := π), costE5_rel hπ H hd _ hP u q.φ hS [] _ env0 ρ0 ρ0 (C43.RRel.ρ0 hπ), Uf5_ren]
  congr 1
  apply C43.sumL_enumE hπ hd _ _
  intro b
  rw [evalD_rel hπ H hd _ hP q.φ hS b ρ0 ρ0 (C43.RRel.ρ0 hπ)]
  simp only [Formula.fv_ren5, unb5_ren]
  split
  · apply C43.sumL_enumE hπ hd _ _
    intro a
    congr 1
    rw [letEnv_rel hπ H hd _ hP q.φ hS _ ρ0 ρ0 (C43.RRel.ρ0 hπ)]
    rw [C43.sumL_map]; apply C43.sumL_congr; intro t _; exact tcost5_rel hP H u _ t
  · rfl

end Top

/-- E₅ renaming invariance with `π̄′ = π·π̄` and `S′(π·r) =_set π·S(r)`. -/
theorem costU5_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (u : Nat) (H : Str → Str)
    (φ : Formula) {S S' : Struct} (P : Params)
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    costU5 u H (Formula.ren π φ) S' (P.ren π) = costU5 u H φ S P :=
  costU5_rel hπ (PRelS.ofRen hπ P) u H φ hS

theorem costQU5_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (u : Nat) (H : Str → Str)
    (q : Query) {S S' : Struct} (P : Params)
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    costQU5 u H (Query.ren π q) S' (P.ren π) = costQU5 u H q S P :=
  costQU5_rel hπ (PRelS.ofRen hπ P) u H q hS

/-- The fuel cost `E₅^{64}` (the `cost` of `L5 H (cost5 H)`) is renaming-invariant. -/
theorem cost5_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
    (φ : Formula) {S S' : Struct} {P P' : Params} (hP : PRelS π P P')
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    cost5 H (Formula.ren π φ) S' P' = cost5 H φ S P :=
  costU5_rel hπ hP 64 H φ hS

/-! ## 𝓛6 / 𝓛6′ for E₅ (π the identity) -/

/-- **𝓛6 locality and 𝓛6′ set-extensionality of E₅ (RC-3, RC-4, RC-6 cost halves)**:
`E₅^u(φ, ·, ·)` depends only on the **sets** `S(r)` for `r ∈ refs(φ)` and on π̄ up to `PRelS id`
(`Rel` arguments, witnesses and minted triples as sets). -/
theorem costU5_congr (u : Nat) (H : Str → Str) (φ : Formula) {S S' : Struct}
    (hS : ∀ r ∈ φ.refs, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    costU5 u H φ S' P' = costU5 u H φ S P := by
  have h := costU5_rel (π := @_root_.id Nat) (fun a b e => e) hP u H φ
    (fun r hr => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r hr)
  rwa [Formula.ren_id5] at h

theorem costQU5_congr (u : Nat) (H : Str → Str) (q : Query) {S S' : Struct}
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    costQU5 u H q S' P' = costQU5 u H q S P := by
  have h := costQU5_rel (π := @_root_.id Nat) (fun a b e => e) hP u H q
    (fun r hr => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r hr)
  rwa [Query.ren_id5] at h

/-- **𝓛6′ for E₅**: every relation, and every `Rel` argument, is read as a set. -/
theorem cost_setext5 (u : Nat) (H : Str → Str) (φ : Formula) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r))
    {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') : costU5 u H φ S' P' = costU5 u H φ S P :=
  costU5_congr u H φ (fun r _ => hS r) hP

/-- **𝓛6 locality of E₅**: only the references of φ are read. -/
theorem cost_locality5 (u : Nat) (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) :
    costU5 u H φ (fun r => if r ∈ φ.refs then S r else []) P = costU5 u H φ S P :=
  costU5_congr u H φ (fun r hr => by simp only [hr, ite_true]; exact SetEq.refl _)
    (PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)

theorem costQ_locality5 (u : Nat) (H : Str → Str) (q : Query) (S : Struct) (P : Params) :
    costQU5 u H q (fun r => if r ∈ q.φ.refs then S r else []) P = costQU5 u H q S P :=
  costQU5_congr u H q (fun r hr => by simp only [hr, ite_true]; exact SetEq.refl _)
    (PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)

end Quintessence.C5
