import Quintessence.C48.TC

/-!
# F-024, part 1: the logic lemmas of L₀ re-proved for the corrected evaluator `evalC`

Status: **Machine-checked.**

`C43.LogicInv`'s single induction (`evalD_inv`) relates a formula over `(D, S, π̄, env, ρ)` to its
renaming over `(D′, S′, π̄′, π·env, ρ′)`. Here it is re-run for `evalDC`, the evaluator with the
corrected TC clause (`tcReachC`). The only new case is TC, discharged by `tcReachC_rel` (the
start tuple is a candidate iff its renaming is, by injectivity of π). The cost function is
unchanged by M8-1 (`L0C.cost = L0.cost`), so the cost halves are C43's.

* `evalDC_inv`, `evalC_inv`, `evalQC_inv` — renaming invariance (MC-T10a′ for `L0C`);
* `evalC_congr`, `evalQC_congr` — **𝓛6/𝓛6′ (MC-T4(a–d)) for `evalC`/`evalQC`**: the analogues of
  `C43.eval_congr`/`evalQ_congr`, with the same statement shape (eval and `costU u` together);
* `evalC_generic`, `evalQC_generic`; `L0C_local` (`Local L0C`);
* `evalDC_params`, `evalC_params` — parameter independence for formulas with no `principal`
  term and no `invoked` atom (the analogue of `C43.eval_params`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C411

open Quintessence.C43
open Quintessence.C48

section Main
variable {π : Nat → Nat}

/-- The corrected closure is renaming-invariant (`tcReach_rel` plus the candidate test). -/
theorem tcReachC_rel (hπ : ∀ a b, π a = π b → a = b) {cands' cands : List (List Val)} (hc : cands'.Perm (renLL π cands))
    {edge' edge : List Val → List Val → Bool}
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) (s : List Val) :
    SetEq (tcReachC cands' edge' (s.map (Val.ren π))) (renLL π (tcReachC cands edge s)) := by
  unfold tcReachC
  have hmem : s.map (Val.ren π) ∈ cands' ↔ s ∈ cands :=
    (hc.mem_iff).trans (renLL_mem hπ)
  by_cases hs : s ∈ cands
  · have hs' := hmem.2 hs
    simp only [hs, hs', ite_true]
    exact tcReach_rel hπ hc he s
  · have hs' : s.map (Val.ren π) ∉ cands' := fun h => hs (hmem.1 h)
    simp only [hs, hs', ite_false]
    exact SetEq.refl _

variable (hπ : ∀ a b, π a = π b → a = b) {D D' : List Val} (hD : D'.Perm (D.map (Val.ren π))) (N : Nat)
  {S S' : Struct} {P P' : Params} (hP : PRel π P P')
include hπ hD hP

/-- **The main induction, corrected evaluator.** -/
theorem evalDC_inv : ∀ φ : Formula, SRel π φ.refs S S' →
    ∀ env ρ ρ', RRel π ρ ρ' →
      evalDC D' N S' P' (Formula.ren π φ) (renE π env) ρ' = evalDC D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS env ρ ρ' _
    simp only [evalDC, Formula.ren, evalTs_inv hπ hP env ts]
    exact atomIn_inv hπ (hS r (by simp [Formula.refs])) _
  | wit j ts =>
    intro _ env ρ ρ' _
    simp only [evalDC, Formula.ren, evalTs_inv hπ hP env ts]
    exact atomIn_inv hπ (witRel_rel hπ hP j) _
  | xrel X ts =>
    intro _ env ρ ρ' hρ
    simp only [evalDC, Formula.ren, evalTs_inv hπ hP env ts]
    exact atomIn_inv hπ (hρ X) _
  | eq a b =>
    intro _ env ρ ρ' _
    simp only [evalDC, Formula.ren, evalT_inv hπ hP env a, evalT_inv hπ hP env b, ren_isBot]
    congr 1
    exact decide_eq_decide.2 ⟨ren_inj hπ _ _, fun e => by rw [e]⟩
  | lt a b =>
    intro _ env ρ ρ' _
    simp only [evalDC, Formula.ren, evalT_inv hπ hP env a, evalT_inv hπ hP env b, ltV_ren]
  | invk o =>
    intro _ env ρ ρ' _
    simp only [evalDC, Formula.ren, hP.inv]
    cases P.invoked with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact decide_eq_decide.2 ⟨fun e => hπ _ _ e, fun e => by rw [e]⟩
  | invkBot =>
    intro _ env ρ ρ' _
    simp only [evalDC, Formula.ren, hP.inv]
    cases P.invoked <;> rfl
  | neg φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalDC, Formula.ren, ih hS env ρ ρ' hρ]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    simp only [evalDC, Formula.ren,
      ih1 (fun r hr => hS r (by simp [Formula.refs, hr])) env ρ ρ' hρ,
      ih2 (fun r hr => hS r (by simp [Formula.refs, hr])) env ρ ρ' hρ]
  | ex x s φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalDC, Formula.ren]
    exact any_perm_map (domS_perm hπ hD N s) (fun v => by rw [setE_ren]; exact ih hS _ ρ ρ' hρ)
  | all x s φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalDC, Formula.ren]
    exact all_perm_map (domS_perm hπ hD N s) (fun v => by rw [setE_ren]; exact ih hS _ ρ ρ' hρ)
  | ifp X xs φ ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalDC, Formula.ren, evalTs_inv hπ hP env ts]
    apply atomIn_inv hπ
    apply ifpLoop_rel hπ (tuples_perm hπ hD N _)
    intro R' R hR a
    rw [bindL_ren]
    exact ih hS _ _ _ (RRel.setR hπ hρ X hR)
  | tc xs ys φ ss ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalDC, Formula.ren, evalTs_inv hπ hP env ts, evalTs_inv hπ hP env ss]
    apply atomIn_inv hπ
    apply tcReachC_rel hπ (tuples_perm hπ hD N _)
    intro a b
    rw [bindL_ren, bindL_ren]
    exact ih hS _ ρ ρ' hρ
  | count t xs φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalDC, Formula.ren, evalT_inv hπ hP env t]
    rw [countP_perm_map (tuples_perm hπ hD N _) (p := fun a => evalDC D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [bindL_ren]; exact ih hS _ ρ ρ' hρ)]
    simp only [ren_eq_num]
  | sum t xs u φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalDC, Formula.ren, evalT_inv hπ hP env t]
    have hp := ((tuples_perm hπ hD N (xs.map Prod.snd)).map (fun a => if evalDC D' N S' P' (Formula.ren π φ)
        (bindL (renE π env) (xs.map Prod.fst) a) ρ' then
          (evalT P' (bindL (renE π env) (xs.map Prod.fst) a) (Term.ren π u)).toInt else 0))
    rw [sumI_perm hp]
    simp only [renLL, List.map_map, Function.comp_def, bindL_ren, ih hS _ ρ ρ' hρ, evalT_inv hπ hP,
      ren_toInt, ren_eq_int]

end Main

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
  {S S' : Struct} {P P' : Params} (hP : PRel π P P')
include hπ hP

/-- **Sentences, corrected evaluator.** -/
theorem evalC_inv {φ : Formula} (hS : SRel π φ.refs S S') :
    evalC (Formula.ren π φ) S' P' = evalC φ S P := by
  have hd := dom_inv hπ hP hS []
  simp only [List.map_nil] at hd
  have hn : numBound (dom (Formula.ren π φ) [] S' P') (Formula.ren π φ) =
      numBound (dom φ [] S P) φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold evalC
  simp only [hn]
  rw [← env0_ren (π := π)]
  exact evalDC_inv hπ hd _ hP φ hS env0 ρ0 ρ0 (RRel.ρ0 hπ)

/-- **Queries, corrected evaluator** (as a set). -/
theorem evalQC_inv {q : Query} (hS : SRel π q.φ.refs S S') :
    SetEq (evalQC (Query.ren π q) S' P') (renLL π (evalQC q S P)) := by
  have hd := dom_inv hπ hP hS q.out
  have hn : numBound (dom (Formula.ren π q.φ) (q.out.map (Term.ren π)) S' P') (Formula.ren π q.φ) =
      numBound (dom q.φ q.out S P) q.φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold evalQC
  simp only [Query.ren, hn]
  have hp := tuples_perm hπ hd (numBound (dom q.φ q.out S P) q.φ) (q.xs.map Prod.snd)
  apply SetEq.of_perm
  refine (((hp.filter _).map _).filter _).trans (List.Perm.of_eq ?_)
  apply evalQ_shape hπ hP
  · intro a
    have := evalDC_inv hπ hd (numBound (dom q.φ q.out S P) q.φ) hP q.φ hS (bindL env0 (q.xs.map Prod.fst) a) ρ0 ρ0 (RRel.ρ0 hπ)
    rw [← bindL_ren, env0_ren] at this; exact this
  · intro a
    have := evalTs_inv hπ hP (bindL env0 (q.xs.map Prod.fst) a) q.out
    rw [← bindL_ren, env0_ren] at this; exact this

end Top

/-- **𝓛6, 𝓛6′ (MC-T4(a–d)) for `evalC`**, with parameter congruence; the same statement as
`C43.eval_congr` with `evalC` for `eval` (`costU` is `L0C`'s cost, unchanged). -/
theorem evalC_congr {φ : Formula} {S S' : Struct} {P P' : Params}
    (hS : ∀ r ∈ φ.refs, SetEq (S' r) (S r)) (hP : PRel (@_root_.id Nat) P P') (u : Nat) :
    evalC φ S' P' = evalC φ S P ∧ costU u φ S' P' = costU u φ S P := by
  refine ⟨?_, (eval_congr hS hP u).2⟩
  have := evalC_inv id_inj hP (S := S) (S' := S') (φ := φ) (fun r hr => by simpa using hS r hr)
  simpa using this

/-- **𝓛6, 𝓛6′ (MC-T4(a–d)) for `evalQC`**. -/
theorem evalQC_congr {q : Query} {S S' : Struct} {P P' : Params}
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' r) (S r)) (hP : PRel (@_root_.id Nat) P P') (u : Nat) :
    SetEq (evalQC q S' P') (evalQC q S P) ∧ costQU u q S' P' = costQU u q S P := by
  refine ⟨?_, (evalQ_congr hS hP u).2⟩
  have := evalQC_inv id_inj hP (S := S) (S' := S') (q := q) (fun r hr => by simpa using hS r hr)
  simpa using this

/-- **MC-T10a′ for `L0C`** (sentences). -/
theorem evalC_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (φ : Formula) {S S' : Struct}
    (hS : ∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r)) (P : Params) :
    evalC (Formula.ren π φ) S' (renP π P) = evalC φ S P :=
  evalC_inv hπ (PRel.renP hπ P) (fun r hr => by rw [hS r hr]; exact SetEq.refl _)

/-- **MC-T10a′ for `L0C`** (queries). -/
theorem evalQC_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (q : Query) {S S' : Struct}
    (hS : ∀ r ∈ q.φ.refs, S' (r.ren π) = renLL π (S r)) (P : Params) :
    SetEq (evalQC (Query.ren π q) S' (renP π P)) (renLL π (evalQC q S P)) :=
  evalQC_inv hπ (PRel.renP hπ P) (fun r hr => by rw [hS r hr]; exact SetEq.refl _)

/-- **MC-T4(d) set-extensionality** for `evalC`. -/
theorem set_extensionalityC (φ : Formula) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r)) (P : Params) :
    evalC φ S' P = evalC φ S P :=
  (evalC_congr (fun r _ => hS r) (PRel.refl P) 64).1

/-- `L0C` is local in the core's sense. -/
theorem L0C_local : Local L0C := by
  intro κ S S' P h
  have := evalC_congr (φ := κ) (S := S) (S' := S') (P := P) (P' := P)
    (fun r hr => (h r hr).symm) (PRel.refl P) 64
  exact ⟨this.1.symm, this.2.symm⟩

/-! ## Parameter independence -/

theorem evalDC_params {D : List Val} {N : Nat} {S : Struct} {P P' : Params}
    (ha : P'.args = P.args) (hw : P'.wit = P.wit) (hm : P'.minted = P.minted) :
    ∀ φ : Formula, φ.usesPrin = false → φ.usesInvk = false →
      ∀ env ρ, evalDC D N S P' φ env ρ = evalDC D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hp _ env ρ; simp only [Formula.usesPrin] at hp
    simp only [evalDC, evalTs_params ha hm env ts hp]
  | wit j ts =>
    intro hp _ env ρ; simp only [Formula.usesPrin] at hp
    simp only [evalDC, evalTs_params ha hm env ts hp, witRel, hw]
  | xrel X ts =>
    intro hp _ env ρ; simp only [Formula.usesPrin] at hp
    simp only [evalDC, evalTs_params ha hm env ts hp]
  | eq a b =>
    intro hp _ env ρ; simp only [Formula.usesPrin, Bool.or_eq_false_iff] at hp
    simp only [evalDC, evalT_params ha hm env a hp.1, evalT_params ha hm env b hp.2]
  | lt a b =>
    intro hp _ env ρ; simp only [Formula.usesPrin, Bool.or_eq_false_iff] at hp
    simp only [evalDC, evalT_params ha hm env a hp.1, evalT_params ha hm env b hp.2]
  | invk o => intro _ hi; simp [Formula.usesInvk] at hi
  | invkBot => intro _ hi; simp [Formula.usesInvk] at hi
  | neg φ ih =>
    intro hp hi env ρ; simp only [Formula.usesPrin, Formula.usesInvk] at hp hi
    simp only [evalDC, ih hp hi]
  | conj φ ψ ih1 ih2 =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalDC, ih1 hp.1 hi.1, ih2 hp.2 hi.2]
  | disj φ ψ ih1 ih2 =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalDC, ih1 hp.1 hi.1, ih2 hp.2 hi.2]
  | ex x s φ ih =>
    intro hp hi env ρ; simp only [Formula.usesPrin, Formula.usesInvk] at hp hi
    simp only [evalDC, ih hp hi]
  | all x s φ ih =>
    intro hp hi env ρ; simp only [Formula.usesPrin, Formula.usesInvk] at hp hi
    simp only [evalDC, ih hp hi]
  | ifp X xs φ ts ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalDC, ih hp.1 hi, evalTs_params ha hm env ts hp.2]
  | tc xs ys φ ss ts ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalDC, ih hp.1.1 hi, evalTs_params ha hm env ss hp.1.2, evalTs_params ha hm env ts hp.2]
  | count t xs φ ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalDC, ih hp.2 hi, evalT_params ha hm env t hp.1]
  | sum t xs u φ ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalDC, ih hp.2 hi, evalT_params ha hm env t hp.1.1, evalT_params ha hm _ u hp.1.2]

/-- A formula with no `principal` term and no `invoked` atom depends on `π̄` only through
`args`, `w` and `Z`, under the corrected evaluator. -/
theorem evalC_params {φ : Formula} (hp : φ.usesPrin = false) (hi : φ.usesInvk = false) (S : Struct)
    {P P' : Params} (ha : P'.args = P.args) (hw : P'.wit = P.wit) (hm : P'.minted = P.minted) :
    evalC φ S P' = evalC φ S P := by
  have hd : dom φ [] S P' = dom φ [] S P := by
    simp only [dom, mvals, hp, hi, ha, hw, hm, Terms.usesPrin, List.any_nil, Bool.or_false]
    rfl
  simp only [evalC, hd]
  exact evalDC_params ha hw hm φ hp hi _ _

end Quintessence.C411
