import Quintessence.C412.Cost

/-!
# Renaming invariance and congruence of the corrected cost (MC-T4/MC-T5(a) for `costEC`)

Status: **Machine-checked.** C43's `costE_inv` re-run for `costEC` (the satisfaction calls use
`C411.evalDC_inv`), giving `costUC_inv`, `costQUC_inv`, the congruences `costUC_congr`,
`costQUC_congr`, and `frameE` (MC-T5(a)/FS-9.1 for `L0E`: `evalC` and `costUC`), the L0E half of
row B-T5a.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C412

open Quintessence.C43
open Quintessence.C48

section Main
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
  {D D' : List Val} (hD : D'.Perm (D.map (Val.ren π))) (N : Nat)
  {S S' : Struct} {P P' : Params} (hP : PRel π P P')
include hπ hD hP

/-- **The cost half of the main induction**: the FS-12.7 table is invariant. -/
theorem costEC_inv (u : Nat) : ∀ φ : Formula, SRel π φ.refs S S' →
    ∀ Γ env ρ ρ', RRel π ρ ρ' →
      costEC u D' N S' P' (Formula.ren π φ) Γ (renE π env) ρ' = costEC u D N S P φ Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS Γ env ρ ρ' _
    simp only [costEC, Formula.ren]
    exact atomCost_inv hπ hD N hP u Γ env ts (hS r (by simp [Formula.refs]))
  | wit j ts =>
    intro _ Γ env ρ ρ' _
    simp only [costEC, Formula.ren]
    exact atomCost_inv hπ hD N hP u Γ env ts (witRel_rel hπ hP j)
  | xrel X ts =>
    intro _ Γ env ρ ρ' hρ
    simp only [costEC, Formula.ren]
    exact atomCost_inv hπ hD N hP u Γ env ts (hρ X)
  | eq a b =>
    intro _ Γ env ρ ρ' _
    simp only [costEC, Formula.ren, groundT_ren, isBare_ren, tcost_inv hπ hP, evalT_inv hπ hP,
      cmpC_inv, Term.vars_ren, unboundV_ren]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · apply sumL_enumE hπ hD N Γ
          intro e; simp only [tcost_inv hπ hP, evalT_inv hπ hP, cmpC_inv]
  | lt a b =>
    intro _ Γ env ρ ρ' _
    simp only [costEC, Formula.ren, Term.vars_ren, unboundV_ren]
    apply sumL_enumE hπ hD N Γ
    intro e; simp only [tcost_inv hπ hP, evalT_inv hπ hP, cmpC_inv]
  | invk o => intro _ Γ env ρ ρ' _; rfl
  | invkBot => intro _ Γ env ρ ρ' _; rfl
  | neg φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costEC, Formula.ren, Uf_ren]
    exact sumL_enumE hπ hD N Γ _ env _ _ (fun e => by rw [ih hS Γ e ρ ρ' hρ])
  | conj φ ψ ih1 ih2 =>
    intro hS Γ env ρ ρ' hρ
    have h1 : SRel π φ.refs S S' := fun r hr => hS r (by simp [Formula.refs, hr])
    have h2 : SRel π ψ.refs S S' := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [costEC, Formula.ren, Uf_ren, ih1 h1 Γ env ρ ρ' hρ]
    congr 1
    exact sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
      rw [Quintessence.C411.evalDC_inv hπ hD N hP φ h1 e ρ ρ' hρ, ih2 h2 Γ e ρ ρ' hρ])
  | disj φ ψ ih1 ih2 =>
    intro hS Γ env ρ ρ' hρ
    have h1 : SRel π φ.refs S S' := fun r hr => hS r (by simp [Formula.refs, hr])
    have h2 : SRel π ψ.refs S S' := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [costEC, Formula.ren, Uf_ren, Formula.fv_ren, unboundV_ren]
    split
    · rw [ih1 h1 Γ env ρ ρ' hρ, ih2 h2 Γ env ρ ρ' hρ]
    · exact sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
        rw [ih1 h1 Γ e ρ ρ' hρ, ih2 h2 Γ e ρ ρ' hρ])
  | ex x s φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costEC, Formula.ren, unbind_ren, ih hS _ _ ρ ρ' hρ]
  | all x s φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costEC, Formula.ren, Formula.fv_ren, unboundV_ren]
    apply sumL_enumE hπ hD N Γ
    intro e
    rw [unbind_ren, Uf_ren]
    congr 1
    exact sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [ih hS _ e' ρ ρ' hρ])
  | ifp X xs φ ts ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costEC, Formula.ren, Formula.fv_ren, unboundV_ren]
    apply sumL_enumE hπ hD N Γ
    intro e
    have hst := ifpStages_rel hπ (tuples_perm hπ hD N (xs.map Prod.snd))
      (step' := fun R a => evalDC D' N S' P' (Formula.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) (setR ρ' X R))
      (step := fun R a => evalDC D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
      (fun R' R hR a => by rw [bindL_ren]; exact Quintessence.C411.evalDC_inv hπ hD N hP φ hS _ _ _ (RRel.setR hπ hρ X hR))
    try dsimp only
    rw [stageSum_rel hπ hst (F := fun R => costEC u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) (setR ρ X R))
      (fun R' R hR => by rw [unbind_ren]; exact ih hS _ _ _ _ (RRel.setR hπ hρ X hR))]
    congr 1
    exact atomCost_inv hπ hD N hP u Γ e ts (hst.getLastD (SetEq.refl _))
  | tc xs ys φ ss ts ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costEC, Formula.ren, Formula.fv_ren, unboundV_ren]
    apply sumL_enumE hπ hD N Γ
    intro e1
    simp only [unboundV_ren, List.all_map, Function.comp_def, groundT_ren, isBare_ren, Terms.vars_ren]
    apply sumL_enumE hπ hD N Γ
    intro e2
    try simp only [groundT_ren]
    have hc := tuples_perm hπ hD N (xs.map Prod.snd)
    have he : ∀ a b, evalDC D' N S' P' (Formula.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (a.map (Val.ren π))) (ys.map Prod.fst)
          (b.map (Val.ren π))) ρ' =
        evalDC D N S P φ (bindL (bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ := by
      intro a b; rw [bindL_ren, bindL_ren]; exact Quintessence.C411.evalDC_inv hπ hD N hP φ hS _ ρ ρ' hρ
    have hre : ∀ a b, evalDC D' N S' P' (Formula.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (b.map (Val.ren π))) (ys.map Prod.fst)
          (a.map (Val.ren π))) ρ' =
        evalDC D N S P φ (bindL (bindL e2 (xs.map Prod.fst) b) (ys.map Prod.fst) a) ρ := fun a b => he b a
    have hfx : ∀ a, 1 + costEC u D' N S' P' (Formula.ren π φ) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (ys.map Prod.fst)) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costEC u D N S P φ (setGL (setGL Γ xs) ys) (bindL (unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ := by
      intro a; rw [unbind_ren, bindL_ren, ih hS _ _ ρ ρ' hρ]
    have hbx : ∀ a, 1 + costEC u D' N S' P' (Formula.ren π φ) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (xs.map Prod.fst)) (ys.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costEC u D N S P φ (setGL (setGL Γ xs) ys) (bindL (unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ := by
      intro a; rw [unbind_ren, bindL_ren, ih hS _ _ ρ ρ' hρ]
    have hsv : (ss.map (Term.ren π)).map (evalT P' (renE π e2)) = (ss.map (evalT P e2)).map (Val.ren π) :=
      evalTs_inv hπ hP e2 ss
    have htv : (ts.map (Term.ren π)).map (evalT P' (renE π e2)) = (ts.map (evalT P e2)).map (Val.ren π) :=
      evalTs_inv hπ hP e2 ts
    simp only [hsv, htv]
    rw [fwdUntil_inv hπ hc he hfx, fwdUntil_inv hπ hc hre hbx, fwdAll_inv hπ hc he hfx,
      fwdAll_inv hπ hc hre hbx]
    congr 1
    repeat' split
    all_goals first
      | rfl
      | exact sumL_perm_map hc _ _ (fun a _ => by rw [fwdAll_inv hπ hc he hfx])
  | count t xs φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costEC, Formula.ren, Formula.fv_ren, unboundV_ren, isBare_ren, Term.vars_ren]
    apply sumL_enumE hπ hD N Γ
    intro e
    rw [tcost_inv hπ hP, unbind_ren, ih hS _ _ ρ ρ' hρ, Uf_ren]
    congr 1
    exact sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [Quintessence.C411.evalDC_inv hπ hD N hP φ hS e' ρ ρ' hρ])
  | sum t xs w φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costEC, Formula.ren, Formula.fv_ren, unboundV_ren, isBare_ren, Term.vars_ren]
    apply sumL_enumE hπ hD N Γ
    intro e
    rw [tcost_inv hπ hP, unbind_ren, ih hS _ _ ρ ρ' hρ, Uf_ren]
    rw [sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [Quintessence.C411.evalDC_inv hπ hD N hP φ hS e' ρ ρ' hρ]),
      sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by
        rw [Quintessence.C411.evalDC_inv hπ hD N hP φ hS e' ρ ρ' hρ, tcost_inv hπ hP, evalT_inv hπ hP, cellsV_ren])]

end Main

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} {P P' : Params}
  (hP : PRel π P P')
include hπ hP

theorem costUC_inv {φ : Formula} (hS : SRel π φ.refs S S') (u : Nat) :
    costUC u (Formula.ren π φ) S' P' = costUC u φ S P := by
  have hd := dom_inv hπ hP hS []
  simp only [List.map_nil] at hd
  have hn : numBound (dom (Formula.ren π φ) [] S' P') (Formula.ren π φ) =
      numBound (dom φ [] S P) φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold costUC
  simp only [hn]
  rw [← env0_ren (π := π)]
  exact costEC_inv hπ hd _ hP u φ hS Γ0 env0 ρ0 ρ0 (RRel.ρ0 hπ)

theorem costQUC_inv {q : Query} (hS : SRel π q.φ.refs S S') (u : Nat) :
    costQUC u (Query.ren π q) S' P' = costQUC u q S P := by
  have hd := dom_inv hπ hP hS q.out
  have hn : numBound (dom (Formula.ren π q.φ) (q.out.map (Term.ren π)) S' P') (Formula.ren π q.φ) =
      numBound (dom q.φ q.out S P) q.φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold costQUC
  simp only [Query.ren, hn]
  rw [← env0_ren (π := π), costEC_inv hπ hd _ hP u q.φ hS _ env0 ρ0 ρ0 (RRel.ρ0 hπ), Uf_ren]
  congr 1
  apply sumL_enumE hπ hd _ _
  intro b
  rw [Quintessence.C411.evalDC_inv hπ hd _ hP q.φ hS b ρ0 ρ0 (RRel.ρ0 hπ)]
  simp only [Formula.fv_ren, unboundV_ren]
  split
  · apply sumL_enumE hπ hd _ _
    intro a
    congr 1
    rw [sumL_map]; apply sumL_congr; intro t _; exact tcost_inv hπ hP u a t
  · rfl

end Top

/-- **MC-T4 congruence for the corrected cost.** -/
theorem costUC_congr {φ : Formula} {S S' : Struct} {P P' : Params}
    (hS : ∀ r ∈ φ.refs, SetEq (S' r) (S r)) (hP : PRel (@_root_.id Nat) P P') (u : Nat) :
    costUC u φ S' P' = costUC u φ S P := by
  have := costUC_inv id_inj hP (S := S) (S' := S') (φ := φ) (fun r hr => by simpa using hS r hr) u
  simpa using this

theorem costQUC_congr {q : Query} {S S' : Struct} {P P' : Params}
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' r) (S r)) (hP : PRel (@_root_.id Nat) P P') (u : Nat) :
    costQUC u q S' P' = costQUC u q S P := by
  have := costQUC_inv id_inj hP (S := S) (S' := S') (q := q) (fun r hr => by simpa using hS r hr) u
  simpa using this

/-- **MC-T5(a) / FS-9.1 (Frame) on `L0E`**: `evalC` and the corrected cost `costUC` (every `u`;
`L0E.cost = costUC 64`). -/
theorem frameE {F F' : List FactL} (φ : Formula)
    (hu : ∀ x ∈ φ.refs.map Ref.head, ∀ vs, Fact.user x vs ∈ F ↔ Fact.user x vs ∈ F')
    (P : Params) (u : Nat) :
    evalC φ (stS F') P = evalC φ (stS F) P ∧ costUC u φ (stS F') P = costUC u φ (stS F) P :=
  ⟨(Quintessence.C411.evalC_congr (fun r hr => rows_seteq (hu r.head (List.mem_map_of_mem hr))) (PRel.refl P) u).1,
    costUC_congr (fun r hr => rows_seteq (hu r.head (List.mem_map_of_mem hr))) (PRel.refl P) u⟩

theorem L0E_cost_inv {φ : Formula} {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct}
    {P P' : Params} (hP : PRel π P P') (hS : SRel π φ.refs S S') :
    L0E.cost (Formula.ren π φ) S' P' = L0E.cost φ S P := costUC_inv hπ hP hS 64

end Quintessence.C412
