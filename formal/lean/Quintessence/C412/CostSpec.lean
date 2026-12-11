import Quintessence.C412.Cost
import Quintessence.C43.Costs
import Quintessence.C43.Checks
import Quintessence.C49.MachineL

/-!
# M10-1: the FS-12.7 row lemmas for the corrected cost `costEC` (rows C-12.7-C, -IFPR, -CNT, -SUM,
# -TCR, -Q; C-12.6-WORK, C-12.6-OBS through `L0E.cost`), and where the correction is invisible

Status: **Machine-checked.**

* Every `C43.Costs` row lemma restated for `costEC` (`costEC_C`, `costEC_IFP`, `costEC_CNT`,
  `costEC_SUM`, `costEC_TC`, `costEC_TC_i` … `_iv`, `costUC_spec`, `costQUC_spec`, …): the same
  equations with `evalDC` (FS-4.3's satisfaction, TC start-tuple condition) for each gen / stage /
  edge / count, by `rfl`.
* `costEC_eq_of_tcFree`, `costC_eq_of_tcFree`, `costQUC_eq_of_tcFree`: on TC-free formulas and
  queries the corrected and uncorrected costs coincide (so every TC-free guard and query costs the
  same on the two machines).
* `Cex.costC_differs`: a sentence whose corrected cost differs from `C43.cost` (the left conjunct
  is F-018's start-outside-`D` TC atom, true under `evalD`, false under `evalDC`), so M10-1 is a
  real change; `Cex.p8_costC`: R5 P8's instance has the same cost 260 under `costC`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C412

open Quintessence.C43 hiding tcFree
open Quintessence.C48

section Rows
variable {u : Nat} {D : List Val} {N : Nat} {S : Struct} {P : Params} {Γ : SCtx} {env : Nat → Val}
  {ρ : Nat → List (List Val)}

theorem costEC_A1 (r : Ref) (ts : List Term) :
    costEC u D N S P (.rel r ts) Γ env ρ = atomCost u D N P Γ env ts (S r) := rfl
theorem costEC_A1_wit (j : Nat) (ts : List Term) :
    costEC u D N S P (.wit j ts) Γ env ρ = atomCost u D N P Γ env ts (witRel P j) := rfl
theorem costEC_A1_xrel (X : Nat) (ts : List Term) :
    costEC u D N S P (.xrel X ts) Γ env ρ = atomCost u D N P Γ env ts (ρ X) := rfl

theorem costEC_A2_ground {a b : Term} (h : (groundT env a && groundT env b) = true) :
    costEC u D N S P (.eq a b) Γ env ρ =
      1 + tcost u P env a + tcost u P env b + cmpC u (evalT P env a) (evalT P env b) := by
  simp only [costEC, h, ite_true]

theorem costEC_A2_bare {a b : Term} (h0 : (groundT env a && groundT env b) = false) :
    ((isBare a && !groundT env a && groundT env b) = true →
      costEC u D N S P (.eq a b) Γ env ρ = 1 + tcost u P env b) ∧
    ((isBare a && !groundT env a && groundT env b) = false →
      (isBare b && !groundT env b && groundT env a) = true →
      costEC u D N S P (.eq a b) Γ env ρ = 1 + tcost u P env a) := by
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩
  · simp only [costEC, h0, h1, Bool.false_eq_true, ite_false, ite_true]
  · simp only [costEC, h0, h1, h2, Bool.false_eq_true, ite_false, ite_true]

theorem costEC_A2_else {a b : Term} (h0 : (groundT env a && groundT env b) = false)
    (h1 : (isBare a && !groundT env a && groundT env b) = false)
    (h2 : (isBare b && !groundT env b && groundT env a) = false) :
    costEC u D N S P (.eq a b) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (a.vars ++ b.vars)) env) (fun e =>
        1 + tcost u P e a + tcost u P e b + cmpC u (evalT P e a) (evalT P e b)) := by
  simp only [costEC, h0, h1, h2, Bool.false_eq_true, ite_false]

theorem costEC_A3 (a b : Term) :
    costEC u D N S P (.lt a b) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (a.vars ++ b.vars)) env) (fun e =>
        1 + tcost u P e a + tcost u P e b + cmpC u (evalT P e a) (evalT P e b)) := rfl

theorem costEC_A4 (o : Nat) :
    costEC u D N S P (.invk o) Γ env ρ = 1 ∧ costEC u D N S P .invkBot Γ env ρ = 1 := ⟨rfl, rfl⟩

theorem costEC_N (φ : Formula) :
    costEC u D N S P (.neg φ) Γ env ρ =
      sumL (enumE D N Γ (Uf Γ env φ) env) (fun e => 1 + costEC u D N S P φ Γ e ρ) := rfl

theorem costEC_C (φ ψ : Formula) :
    costEC u D N S P (.conj φ ψ) Γ env ρ =
      costEC u D N S P φ Γ env ρ + sumL (enumE D N Γ (Uf Γ env φ) env)
        (fun e => if evalDC D N S P φ e ρ then costEC u D N S P ψ Γ e ρ else 0) := rfl

theorem costEC_D_eq {φ ψ : Formula}
    (h : ((Uf Γ env φ).all (· ∈ Uf Γ env ψ) && (Uf Γ env ψ).all (· ∈ Uf Γ env φ)) = true) :
    costEC u D N S P (.disj φ ψ) Γ env ρ = 1 + costEC u D N S P φ Γ env ρ + costEC u D N S P ψ Γ env ρ := by
  simp only [costEC, h, ite_true]

theorem costEC_D_ne {φ ψ : Formula}
    (h : ((Uf Γ env φ).all (· ∈ Uf Γ env ψ) && (Uf Γ env ψ).all (· ∈ Uf Γ env φ)) = false) :
    costEC u D N S P (.disj φ ψ) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv ++ ψ.fv)) env)
        (fun e => 1 + costEC u D N S P φ Γ e ρ + costEC u D N S P ψ Γ e ρ) := by
  simp only [costEC, h, Bool.false_eq_true, ite_false]

theorem costEC_E (x : Nat) (s : Srt) (φ : Formula) :
    costEC u D N S P (.ex x s φ) Γ env ρ = 1 + costEC u D N S P φ (setG Γ x s) (unbind env [x]) ρ := rfl

/-- **Row (F)**: "`∀x:s.φ`: `E(¬∃x:s.¬φ, b)`" — the expansion in `costEC` equals the
cost of the rewritten formula. -/
theorem costEC_F (x : Nat) (s : Srt) (φ : Formula) :
    costEC u D N S P (.all x s φ) Γ env ρ = costEC u D N S P (.neg (.ex x s (.neg φ))) Γ env ρ := by
  simp only [costEC, Uf, Formula.fv]
  apply sumL_congr
  intro e _
  omega

/-! ## Rows (IFP), (CNT), (SUM) -/

theorem costEC_IFP (X : Nat) (xs : List (Nat × Srt)) (φ : Formula) (ts : List Term) :
    costEC u D N S P (.ifp X xs φ ts) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)))) env)
        (fun e =>
          1 + stageSum (fun R => costEC u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) (setR ρ X R))
                (2 ^ xs.length) (ifpStages (tuples D N (xs.map Prod.snd))
                  (fun R a => evalDC D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))) +
            atomCost u D N P Γ e ts ((ifpStages (tuples D N (xs.map Prod.snd))
                  (fun R a => evalDC D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))).getLastD [])) := rfl

theorem costEC_CNT (t : Term) (xs : List (Nat × Srt)) (φ : Formula) :
    costEC u D N S P (.count t xs φ) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
          (if isBare t then [] else t.vars))) env)
        (fun e =>
          2 + tcost u P e t + costEC u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ +
            sumL (enumE D N (setGL Γ xs) (Uf (setGL Γ xs) (unbind e (xs.map Prod.fst)) φ)
              (unbind e (xs.map Prod.fst))) (fun e' => if evalDC D N S P φ e' ρ then 1 else 0)) := rfl

theorem costEC_SUM (t : Term) (xs : List (Nat × Srt)) (w : Term) (φ : Formula) :
    costEC u D N S P (.sum t xs w φ) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
          (if isBare t then [] else t.vars))) env)
        (fun e =>
          2 + tcost u P e t + costEC u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ +
            sumL (enumE D N (setGL Γ xs) (Uf (setGL Γ xs) (unbind e (xs.map Prod.fst)) φ)
              (unbind e (xs.map Prod.fst))) (fun e' => if evalDC D N S P φ e' ρ then 1 else 0) +
            sumL (enumE D N (setGL Γ xs) (Uf (setGL Γ xs) (unbind e (xs.map Prod.fst)) φ)
              (unbind e (xs.map Prod.fst))) (fun e' =>
                if evalDC D N S P φ e' ρ then 1 + tcost u P e' w + cellsV u (evalT P e' w) else 0)) := rfl

end Rows

/-! ## Row (TC) for `costEC` -/

section TC
variable (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) (xs ys : List (Nat × Srt))
  (φ : Formula) (ss ts : List Term) (Γ : SCtx) (ρ : Nat → List (List Val)) (e2 : Nat → Val)

def tcEdgeC : List Val → List Val → Bool :=
  fun a b => evalDC D N S P φ (bindL (bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ
def tcFxC : List Val → Nat := fun a =>
  1 + costEC u D N S P φ (setGL (setGL Γ xs) ys) (bindL (unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ
def tcBxC : List Val → Nat := fun a =>
  1 + costEC u D N S P φ (setGL (setGL Γ xs) ys) (bindL (unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ

/-- Step 3, given the binding `b₂` (`e2`). -/
def tcStep3C : Nat :=
  if ss.all (groundT e2) && ts.all (groundT e2) then
    1 + 2 * min (fwdUntil (tcCands D N xs) (tcEdgeC D N S P xs ys φ ρ e2) (tcFxC u D N S P xs ys φ Γ ρ e2)
        (ss.map (evalT P e2)) (ts.map (evalT P e2)))
      (fwdUntil (tcCands D N xs) (fun a b => tcEdgeC D N S P xs ys φ ρ e2 b a) (tcBxC u D N S P xs ys φ Γ ρ e2)
        (ts.map (evalT P e2)) (ss.map (evalT P e2)))
  else if ss.all (groundT e2) then
    1 + fwdAll (tcCands D N xs) (tcEdgeC D N S P xs ys φ ρ e2) (tcFxC u D N S P xs ys φ Γ ρ e2) (ss.map (evalT P e2))
  else if ts.all (groundT e2) then
    1 + fwdAll (tcCands D N xs) (fun a b => tcEdgeC D N S P xs ys φ ρ e2 b a) (tcBxC u D N S P xs ys φ Γ ρ e2)
      (ts.map (evalT P e2))
  else sumL (tcCands D N xs) (fun a => 1 + fwdAll (tcCands D N xs) (tcEdgeC D N S P xs ys φ ρ e2)
      (tcFxC u D N S P xs ys φ Γ ρ e2) a)

/-- **Row (TC), steps 1–2.** Step 1 enumerates `U₁ := fv(φ) \ (x̄ ∪ ȳ) \ B`; step 2
enumerates the unbound variables of `s̄` (resp. `t̄`) unless it is ground or free;
step 3 is `tcStep3C`. -/
theorem costEC_TC (env : Nat → Val) :
    costEC u D N S P (.tc xs ys φ ss ts) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter
          (fun y => !decide (y ∈ xs.map Prod.fst ∨ y ∈ ys.map Prod.fst)))) env)
        (fun e1 => sumL (enumE D N Γ (unboundV Γ e1 (C43.tcU e1 ss ts)) e1)
          (fun e2 => tcStep3C u D N S P xs ys φ ss ts Γ ρ e2)) := rfl

/-- (i) both sides ground: bidirectional search to the first meeting level. -/
theorem costEC_TC_i (h : (ss.all (groundT e2) && ts.all (groundT e2)) = true) :
    tcStep3C u D N S P xs ys φ ss ts Γ ρ e2 =
      1 + 2 * min (fwdUntil (tcCands D N xs) (tcEdgeC D N S P xs ys φ ρ e2) (tcFxC u D N S P xs ys φ Γ ρ e2)
          (ss.map (evalT P e2)) (ts.map (evalT P e2)))
        (fwdUntil (tcCands D N xs) (fun a b => tcEdgeC D N S P xs ys φ ρ e2 b a) (tcBxC u D N S P xs ys φ Γ ρ e2)
          (ts.map (evalT P e2)) (ss.map (evalT P e2))) := by
  simp only [tcStep3C, h, ite_true]

/-- (ii) only `s̄` ground: forward closure from `s̄`. -/
theorem costEC_TC_ii (h0 : (ss.all (groundT e2) && ts.all (groundT e2)) = false)
    (h : ss.all (groundT e2) = true) :
    tcStep3C u D N S P xs ys φ ss ts Γ ρ e2 =
      1 + fwdAll (tcCands D N xs) (tcEdgeC D N S P xs ys φ ρ e2) (tcFxC u D N S P xs ys φ Γ ρ e2)
        (ss.map (evalT P e2)) := by
  have ht : ts.all (groundT e2) = false := by simpa [h] using h0
  simp only [tcStep3C, h, ht, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]

/-- (iii) only `t̄` ground: backward closure from `t̄`. -/
theorem costEC_TC_iii (h0 : (ss.all (groundT e2) && ts.all (groundT e2)) = false)
    (h1 : ss.all (groundT e2) = false) (h : ts.all (groundT e2) = true) :
    tcStep3C u D N S P xs ys φ ss ts Γ ρ e2 =
      1 + fwdAll (tcCands D N xs) (fun a b => tcEdgeC D N S P xs ys φ ρ e2 b a) (tcBxC u D N S P xs ys φ Γ ρ e2)
        (ts.map (evalT P e2)) := by
  simp only [tcStep3C, h1, h, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

/-- (iv) neither side ground: a forward closure from every candidate. -/
theorem costEC_TC_iv (h1 : ss.all (groundT e2) = false) (h2 : ts.all (groundT e2) = false) :
    tcStep3C u D N S P xs ys φ ss ts Γ ρ e2 =
      sumL (tcCands D N xs) (fun a => 1 + fwdAll (tcCands D N xs) (tcEdgeC D N S P xs ys φ ρ e2)
        (tcFxC u D N S P xs ys φ Γ ρ e2) a) := by
  simp only [tcStep3C, h1, h2, Bool.false_and, Bool.false_eq_true, ite_false]

end TC

/-! ## Sentence and query costs -/

theorem costUC_spec (u : Nat) (φ : Formula) (S : Struct) (P : Params) :
    costUC u φ S P = costEC u (dom φ [] S P) (numBound (dom φ [] S P) φ) S P φ Γ0 env0 ρ0 := rfl

theorem costQUC_spec (u : Nat) (q : Query) (S : Struct) (P : Params) :
    costQUC u q S P =
      1 + costEC u (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) S P q.φ (setGL Γ0 q.xs) env0 ρ0 +
        sumL (enumE (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) (setGL Γ0 q.xs)
            (Uf (setGL Γ0 q.xs) env0 q.φ) env0) (fun b =>
          if evalDC (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) S P q.φ b ρ0 then
            sumL (enumE (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) (setGL Γ0 q.xs)
                (unboundV (setGL Γ0 q.xs) b ((q.xs.map Prod.fst).filter (fun x => !decide (x ∈ q.φ.fv)))) b)
              (fun a => 1 + sumL q.out (fun t => tcost u P a t))
          else 0) := rfl


/-- MC-T14′(e) totality for `costEC`. -/
theorem costEC_total (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) (φ : Formula)
    (Γ : SCtx) (env : Nat → Val) (ρ : Nat → List (List Val)) : ∃ n, costEC u D N S P φ Γ env ρ = n :=
  ⟨_, rfl⟩

theorem L0E_cost_spec (φ : Formula) (S : Struct) (P : Params) :
    L0E.cost φ S P = costEC 64 (dom φ [] S P) (numBound (dom φ [] S P) φ) S P φ Γ0 env0 ρ0 := rfl

/-! ## TC-free formulas: no change -/

section Agree
variable {u : Nat} {D : List Val} {N : Nat} {S : Struct} {P : Params}

theorem evalDC_fun_of_tcFree {φ : Formula} (h : C48.tcFree φ = true) :
    evalDC D N S P φ = evalD D N S P φ :=
  funext fun env => funext fun ρ => evalDC_eq_of_tcFree φ h env ρ

theorem costEC_eq_of_tcFree : ∀ (φ : Formula), C48.tcFree φ = true → ∀ Γ env ρ,
    costEC u D N S P φ Γ env ρ = costE u D N S P φ Γ env ρ := by
  intro φ
  induction φ with
  | rel | wit | xrel | eq | lt | invk | invkBot => intro _ _ _ _; rfl
  | neg φ ih => intro h Γ env ρ; simp only [costEC, costE, ih h]
  | conj φ ψ ih1 ih2 =>
    intro h Γ env ρ; simp only [C48.tcFree, Bool.and_eq_true] at h
    simp only [costEC, costE, ih1 h.1, ih2 h.2, evalDC_eq_of_tcFree _ h.1]
  | disj φ ψ ih1 ih2 =>
    intro h Γ env ρ; simp only [C48.tcFree, Bool.and_eq_true] at h
    simp only [costEC, costE, ih1 h.1, ih2 h.2]
  | ex x s φ ih => intro h Γ env ρ; simp only [costEC, costE, ih h]
  | all x s φ ih => intro h Γ env ρ; simp only [costEC, costE, ih h]
  | ifp X xs φ ts ih => intro h Γ env ρ; have h' : C48.tcFree φ = true := h; simp only [costEC, costE, ih h', evalDC_eq_of_tcFree _ h']
  | tc => intro h; cases h
  | count t xs φ ih => intro h Γ env ρ; have h' : C48.tcFree φ = true := h; simp only [costEC, costE, ih h', evalDC_eq_of_tcFree _ h']
  | sum t xs w φ ih => intro h Γ env ρ; have h' : C48.tcFree φ = true := h; simp only [costEC, costE, ih h', evalDC_eq_of_tcFree _ h']

end Agree

theorem costUC_eq_of_tcFree {φ : Formula} (h : C48.tcFree φ = true) (u : Nat) (S : Struct) (P : Params) :
    costUC u φ S P = costU u φ S P := by
  unfold costUC costU; exact costEC_eq_of_tcFree φ h _ _ _

theorem costC_eq_of_tcFree {φ : Formula} (h : C48.tcFree φ = true) (S : Struct) (P : Params) :
    costC φ S P = cost φ S P := costUC_eq_of_tcFree h 64 S P

theorem costQUC_eq_of_tcFree {q : Query} (h : C48.tcFree q.φ = true) (u : Nat) (S : Struct) (P : Params) :
    costQUC u q S P = costQU u q S P := by
  unfold costQUC costQU
  simp only [costEC_eq_of_tcFree q.φ h, evalDC_eq_of_tcFree _ h]

/-- On TC-free formulas `L0E` charges what `L0C` (= `L0`) charges. -/
theorem L0E_cost_eq_of_tcFree {φ : Formula} (h : C48.tcFree φ = true) (S : Struct) (P : Params) :
    L0E.cost φ S P = L0C.cost φ S P := costC_eq_of_tcFree h S P

namespace Cex

/-- `tcOut ∧ x = x`-style sentence: the left conjunct is F-018's start-outside-`D` TC atom. -/
def φd : Formula := .conj Quintessence.C49.Cex.tcOut (.eq (.const (.int 1)) (.const (.int 1)))

/-- **M10-1 changes the cost**: `C43.cost` charges the right conjunct (its gen reads
`evalD tcOut = true`), `costC` does not (`evalDC tcOut = false`). -/
theorem costC_differs : costC φd (stS ([] : List FactL)) (conParams 1 0) ≠ cost φd (stS ([] : List FactL)) (conParams 1 0) := by decide

end Cex

end Quintessence.C412
