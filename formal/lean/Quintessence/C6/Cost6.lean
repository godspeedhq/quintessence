import Quintessence.C6.Up6
import Quintessence.C5.Cost5

/-!
# C-6.2 M6-2: E₆, the single FS-12.7 cost function of L₆, and its conservativity over E₅

Status: **Definitions + machine-checked conservativity.** Spec: `foundations/candidates/C-6.2.md`
(draft 2) Δ-A1 "Cost" (Fix 65), §3.3 RC-6, RC-7, freeze condition C6-1.

`costE6` is `C5.costE5` row by row, over L₆'s evaluator `evalD6`, with **one** new term row:
`t div t′` and `t mod t′` each cost `1 + tc(t) + tc(t′) + cells_u(val t)·cells_u(val t′)`
(`cells_u(⊥) = 1`, as `cellsV` gives). There is no fuel/grade split in C-6.2: `cost6 := E₆^{64}`
is read by fuel, and `costU6 u`/`costQU6 u` by grades.

Machine-checked:
* `tcost6_div`, `tcost6_mod` — the new row (RC-7);
* **`costE6_up`** — E₆ on an embedded L₅ formula equals `costE5`, for **every** `u`, `H`, `D`, `N`,
  `S`, `π̄`, let-bound set `Bl`, context `Γ`, binding and `ρ` (RC-6);
* `tcost6_up`, `atomCost6_up` — the term and atom rows agree on L₅ syntax;
* `costU6_up`, `cost6_up`, `costQU6_up` — sentence, fuel and query costs agree;
* `cost6_up_L0E` — composed with [MC-C5] `cost5_up`: on C-4.12's syntax, E₆^{64} is L0E's cost.
  This is exactly the shape of `invoke_up_L0E`'s hypothesis `hcost` for the composed embedding
  C-4.12 → L₆ (`hcost6_L0E`), so the C-6 instance of `invoke_up_L0E` needs no cost hypothesis
  once Core6 (M6-3) exists.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop ifpStages atomIn noBot
  sumI dedup env0 ρ0 cellsV cellsT SCtx setG setGL Γ0 unboundV enumE sumL stageSum fwdUntil fwdAll
  cmpC unbind)
open Quintessence.C5 (Params unb5 dropB catCharge hcU witRel argRel)

def Formula6.fv : Formula6 → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts | .argRel _ ts => Terms6.vars ts
  | .eq a b | .lt a b => a.vars ++ b.vars
  | .invk _ | .invkBot => []
  | .neg φ => φ.fv
  | .conj φ ψ | .disj φ ψ => φ.fv ++ ψ.fv
  | .ex x _ φ | .all x _ φ => φ.fv.filter (fun y => !decide (y = x))
  | .ifp _ xs φ ts => φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++ Terms6.vars ts
  | .tc xs ys φ ss ts =>
    φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst ∨ y ∈ ys.map Prod.fst)) ++
      Terms6.vars ss ++ Terms6.vars ts
  | .count t xs φ => t.vars ++ φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst))
  | .sum t xs u φ => t.vars ++ (φ.fv ++ u.vars).filter (fun y => !decide (y ∈ xs.map Prod.fst))
  | .letSum y xs u φ ψ =>
    (φ.fv ++ u.vars).filter (fun z => !decide (z ∈ xs.map Prod.fst)) ++ ψ.fv.filter (fun z => !decide (z = y))
  | .letCat y xs k u φ ψ =>
    (φ.fv ++ k.vars ++ u.vars).filter (fun z => !decide (z ∈ xs.map Prod.fst)) ++
      ψ.fv.filter (fun z => !decide (z = y))

def isBare6 : Term6 → Bool
  | .var _ => true
  | _ => false

/-- Ground under `b`: every variable is let-bound or has a value. -/
def ground6 (Bl : List Nat) (env : Nat → Val) (t : Term6) : Bool :=
  t.vars.all (fun x => decide (x ∈ Bl) || !(env x).isBot)

def Uf6 (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (φ : Formula6) : List Nat := unb5 Bl Γ env φ.fv

def tcost6 (u : Nat) (H : Str → Str) (P : Params) (env : Nat → Val) : Term6 → Nat
  | .mint _ xs => 1 + cellsT u (xs.map env)
  | .add a b | .sub a b => 1 + tcost6 u H P env a + tcost6 u H P env b +
      cellsV u (evalT6 H P env a) + cellsV u (evalT6 H P env b)
  | .len a => 1 + tcost6 u H P env a
  | .mul a b => 1 + tcost6 u H P env a + tcost6 u H P env b +
      cellsV u (evalT6 H P env a) * cellsV u (evalT6 H P env b)
  | .cat a b => 1 + tcost6 u H P env a + tcost6 u H P env b +
      cellsV u (evalT6 H P env a) + cellsV u (evalT6 H P env b)
  | .ser a => 1 + tcost6 u H P env a + 2 * cellsV u (evalT6 H P env a) + 1
  -- C-6.2 Δ-A1, Fix 65: the one new row of E₆
  | .div a b | .mod a b => 1 + tcost6 u H P env a + tcost6 u H P env b +
      cellsV u (evalT6 H P env a) * cellsV u (evalT6 H P env b)
  | .hash a => 1 + tcost6 u H P env a +
      (match evalT6 H P env a with | .str s => hcU u s | _ => 0)
  | _ => 0

/-- Row (A1), over a relation `R`. -/
def atomCost6 (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (P : Params) (Bl : List Nat)
    (Γ : SCtx) (env : Nat → Val) (ts : List Term6) (R : List (List Val)) : Nat :=
  sumL (enumE D N Γ (unb5 Bl Γ env (Terms6.vars (ts.filter (fun t => !isBare6 t)))) env)
    (fun e =>
      let gp := ts.zipIdx.filter (fun ti => ground6 Bl e ti.1)
      1 + sumL gp (fun ti => tcost6 u H P e ti.1 + cellsV u (evalT6 H P e ti.1)) +
        (if gp.any (fun ti => (evalT6 H P e ti.1).isBot) then 0
         else ((dedup R).filter (fun r =>
           gp.all (fun ti => decide (r[ti.2]? = some (evalT6 H P e ti.1))))).length))

/-- **FS-12.7 `E(φ, b)` for L₆** (E₆) (`C412.costEC` plus Δ10's rows). `Bl` is the let part of `B`. -/
def costE6 (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula6 → List Nat → SCtx → (Nat → Val) → (Nat → List (List Val)) → Nat
  | .rel r ts, Bl, Γ, env, _ => atomCost6 u H D N P Bl Γ env ts (S r)
  | .wit j ts, Bl, Γ, env, _ => atomCost6 u H D N P Bl Γ env ts (witRel P j)
  | .xrel X ts, Bl, Γ, env, ρ => atomCost6 u H D N P Bl Γ env ts (ρ X)
  | .argRel i ts, Bl, Γ, env, _ => atomCost6 u H D N P Bl Γ env ts (argRel P i)
  | .eq a b, Bl, Γ, env, _ =>
    if ground6 Bl env a && ground6 Bl env b then
      1 + tcost6 u H P env a + tcost6 u H P env b + cmpC u (evalT6 H P env a) (evalT6 H P env b)
    else if isBare6 a && !ground6 Bl env a && ground6 Bl env b then 1 + tcost6 u H P env b
    else if isBare6 b && !ground6 Bl env b && ground6 Bl env a then 1 + tcost6 u H P env a
    else sumL (enumE D N Γ (unb5 Bl Γ env (a.vars ++ b.vars)) env) (fun e =>
      1 + tcost6 u H P e a + tcost6 u H P e b + cmpC u (evalT6 H P e a) (evalT6 H P e b))
  | .lt a b, Bl, Γ, env, _ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (a.vars ++ b.vars)) env) (fun e =>
      1 + tcost6 u H P e a + tcost6 u H P e b + cmpC u (evalT6 H P e a) (evalT6 H P e b))
  | .invk _, _, _, _, _ => 1
  | .invkBot, _, _, _, _ => 1
  | .neg φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (Uf6 Bl Γ env φ) env) (fun e => 1 + costE6 u H D N S P φ Bl Γ e ρ)
  | .conj φ ψ, Bl, Γ, env, ρ =>
    costE6 u H D N S P φ Bl Γ env ρ +
      sumL (enumE D N Γ (Uf6 Bl Γ env φ) env)
        (fun e => if evalD6 H D N S P φ e ρ then costE6 u H D N S P ψ Bl Γ e ρ else 0)
  | .disj φ ψ, Bl, Γ, env, ρ =>
    if (Uf6 Bl Γ env φ).all (· ∈ Uf6 Bl Γ env ψ) && (Uf6 Bl Γ env ψ).all (· ∈ Uf6 Bl Γ env φ) then
      1 + costE6 u H D N S P φ Bl Γ env ρ + costE6 u H D N S P ψ Bl Γ env ρ
    else sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv ++ ψ.fv)) env)
      (fun e => 1 + costE6 u H D N S P φ Bl Γ e ρ + costE6 u H D N S P ψ Bl Γ e ρ)
  | .ex x s φ, Bl, Γ, env, ρ => 1 + costE6 u H D N S P φ (dropB Bl [x]) (setG Γ x s) (unbind env [x]) ρ
  | .all x s φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y = x)))) env)
      (fun e => 2 + sumL (enumE D N (setG Γ x s) (Uf6 (dropB Bl [x]) (setG Γ x s) (unbind e [x]) φ)
        (unbind e [x])) (fun e' => 1 + costE6 u H D N S P φ (dropB Bl [x]) (setG Γ x s) e' ρ))
  | .ifp X xs φ ts, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let st := ifpStages (tuples D N (xs.map Prod.snd))
          (fun R a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
        1 + stageSum (fun R => costE6 u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs)
              (unbind e (xs.map Prod.fst)) (setR ρ X R))
              (2 ^ xs.length) st +
          atomCost6 u H D N P Bl Γ e ts (st.getLastD []))
  | .tc xs ys φ ss ts, Bl, Γ, env, ρ =>
    let Γ' := setGL (setGL Γ xs) ys
    let xv := xs.map Prod.fst
    let yv := ys.map Prod.fst
    let Bl' := dropB Bl (xv ++ yv)
    let cands := tuples D N (xs.map Prod.snd)
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xv ∨ y ∈ yv)))) env)
      (fun e1 =>
        let sBare := ss.all (fun t => isBare6 t && !ground6 Bl e1 t) &&
          decide (Terms6.vars ss).Nodup && (Terms6.vars ss).all (fun y => !decide (y ∈ Terms6.vars ts))
        let tBare := ts.all (fun t => isBare6 t && !ground6 Bl e1 t) &&
          decide (Terms6.vars ts).Nodup && (Terms6.vars ts).all (fun y => !decide (y ∈ Terms6.vars ss))
        let Us := if ss.all (ground6 Bl e1) || sBare then [] else Terms6.vars ss
        let Ut := if ts.all (ground6 Bl e1) || tBare then [] else Terms6.vars ts
        sumL (enumE D N Γ (unb5 Bl Γ e1 (Us ++ Ut)) e1) (fun e2 =>
          let edge := fun a b => evalD6 H D N S P φ (bindL (bindL e2 xv a) yv b) ρ
          let redge := fun a b => edge b a
          let fx := fun a => 1 + costE6 u H D N S P φ Bl' Γ' (bindL (unbind e2 yv) xv a) ρ
          let bx := fun a => 1 + costE6 u H D N S P φ Bl' Γ' (bindL (unbind e2 xv) yv a) ρ
          let sv := ss.map (evalT6 H P e2)
          let tv := ts.map (evalT6 H P e2)
          if ss.all (ground6 Bl e2) && ts.all (ground6 Bl e2) then
            1 + 2 * min (fwdUntil cands edge fx sv tv) (fwdUntil cands redge bx tv sv)
          else if ss.all (ground6 Bl e2) then 1 + fwdAll cands edge fx sv
          else if ts.all (ground6 Bl e2) then 1 + fwdAll cands redge bx tv
          else sumL cands (fun a => 1 + fwdAll cands edge fx a)))
  | .count t xs φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare6 t then [] else t.vars))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let Bx := dropB Bl (xs.map Prod.fst)
        let e0 := unbind e (xs.map Prod.fst)
        2 + tcost6 u H P e t + costE6 u H D N S P φ Bx Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf6 Bx Γ' e0 φ) e0) (fun e' => if evalD6 H D N S P φ e' ρ then 1 else 0))
  | .sum t xs w φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare6 t then [] else t.vars))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let Bx := dropB Bl (xs.map Prod.fst)
        let e0 := unbind e (xs.map Prod.fst)
        2 + tcost6 u H P e t + costE6 u H D N S P φ Bx Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf6 Bx Γ' e0 φ) e0) (fun e' => if evalD6 H D N S P φ e' ρ then 1 else 0) +
          sumL (enumE D N Γ' (Uf6 Bx Γ' e0 φ) e0) (fun e' =>
            if evalD6 H D N S P φ e' ρ then 1 + tcost6 u H P e' w + cellsV u (evalT6 H P e' w) else 0))
  -- (LET-Σ) Δ10
  | .letSum y xs w φ ψ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env ((φ.fv ++ w.vars).filter (fun z => !decide (z ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let Bx := dropB Bl (xs.map Prod.fst)
        let e0 := unbind e (xs.map Prod.fst)
        let v := sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e w
          (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ)
        2 + costE6 u H D N S P φ Bx Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf6 Bx Γ' e0 φ) e0) (fun e' =>
            if evalD6 H D N S P φ e' ρ then 1 + tcost6 u H P e' w + cellsV u (evalT6 H P e' w) else 0) +
          costE6 u H D N S P ψ (y :: Bl) Γ (setE e y v) ρ)
  -- (LET-CAT) Δ10, Fix 55
  | .letCat y xs k w φ ψ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env ((φ.fv ++ k.vars ++ w.vars).filter
        (fun z => !decide (z ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let Bx := dropB Bl (xs.map Prod.fst)
        let e0 := unbind e (xs.map Prod.fst)
        let sat := fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ
        let v := catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w sat
        let Pa := dedup (((tuples D N (xs.map Prod.snd)).filter sat).map (fun a =>
          (evalT6 H P (bindL e (xs.map Prod.fst) a) k, evalT6 H P (bindL e (xs.map Prod.fst) a) w)))
        2 + costE6 u H D N S P φ Bx Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf6 Bx Γ' e0 φ) e0) (fun e' =>
            if evalD6 H D N S P φ e' ρ then
              1 + tcost6 u H P e' w + tcost6 u H P e' k + cellsV u (evalT6 H P e' w) + cellsV u (evalT6 H P e' k)
            else 0) +
          catCharge u Pa v +
          costE6 u H D N S P ψ (y :: Bl) Γ (setE e y v) ρ)

/-- **Sentence cost** `E₅^u(φ, S, π̄)`. -/
def costU6 (u : Nat) (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) : Nat :=
  let D := dom6 φ [] S P
  costE6 u H D (numBound6 D φ) S P φ [] Γ0 env0 ρ0

/-- Fuel cost `E₅^{64}`. -/
def cost6 (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) : Nat := costU6 64 H φ S P

/-- **Query cost**; a let prefix is charged by its rows on the body (Δ10 "Query cost"). [C-5.6:
V17-1, M-16] Each output term is charged under the assignment **extended by the let-prefix
values** (`letEnv`, Δ10's `(b ∪ a)⁺`), the assignment under which `evalQ` reads the outputs. -/
def costQU6 (u : Nat) (H : Str → Str) (q : Query6) (S : Struct) (P : Params) : Nat :=
  let D := dom6 q.φ q.out S P
  let N := numBound6 D q.φ
  let Γ := setGL Γ0 q.xs
  1 + costE6 u H D N S P q.φ [] Γ env0 ρ0 +
    sumL (enumE D N Γ (Uf6 [] Γ env0 q.φ) env0) (fun b =>
      if evalD6 H D N S P q.φ b ρ0 then
        sumL (enumE D N Γ (unb5 [] Γ b ((q.xs.map Prod.fst).filter (fun x => !decide (x ∈ q.φ.fv)))) b)
          (fun a => 1 + sumL q.out (fun t => tcost6 u H P (letEnv6 H D N S P q.φ a ρ0) t))
      else 0)


/-! ## The new row -/

theorem tcost6_div (u : Nat) (H : Str → Str) (P : Params) (env : Nat → Val) (a b : Term6) :
    tcost6 u H P env (.div a b) = 1 + tcost6 u H P env a + tcost6 u H P env b +
      cellsV u (evalT6 H P env a) * cellsV u (evalT6 H P env b) := rfl

theorem tcost6_mod (u : Nat) (H : Str → Str) (P : Params) (env : Nat → Val) (a b : Term6) :
    tcost6 u H P env (.mod a b) = 1 + tcost6 u H P env a + tcost6 u H P env b +
      cellsV u (evalT6 H P env a) * cellsV u (evalT6 H P env b) := rfl

/-! ## Conservativity over E₅ -/

@[simp] theorem Formula6.fv_up (φ : C5.Formula) : (Formula6.up φ).fv = φ.fv := by
  induction φ <;> simp_all [Formula6.up, Formula6.fv, C5.Formula.fv]

@[simp] theorem isBare6_up (t : C5.Term) : isBare6 (Term6.up t) = C5.isBare5 t := by
  cases t <;> rfl

@[simp] theorem ground6_up (Bl : List Nat) (env : Nat → Val) (t : C5.Term) :
    ground6 Bl env (Term6.up t) = C5.ground5 Bl env t := by
  simp [ground6, C5.ground5]

@[simp] theorem Uf6_up (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (φ : C5.Formula) :
    Uf6 Bl Γ env (Formula6.up φ) = C5.Uf5 Bl Γ env φ := by
  simp [Uf6, C5.Uf5]

@[simp] theorem tcost6_up (u : Nat) (H : Str → Str) (P : Params) (env : Nat → Val) (t : C5.Term) :
    tcost6 u H P env (Term6.up t) = C5.tcost5 u H P env t := by
  induction t with
  | hash a ih =>
    simp only [Term6.up, tcost6, C5.tcost5, evalT6_up, ih]
    cases C5.evalT H P env a <;> rfl
  | _ => simp_all [Term6.up, tcost6, C5.tcost5, evalT6_up]

theorem atomCost6_up (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (P : Params) (Bl : List Nat)
    (Γ : SCtx) (env : Nat → Val) (ts : List C5.Term) (R : List (List Val)) :
    atomCost6 u H D N P Bl Γ env (ts.map Term6.up) R = C5.atomCost5 u H D N P Bl Γ env ts R := by
  unfold atomCost6 C5.atomCost5
  have hf : (ts.map Term6.up).filter (fun t => !isBare6 t) =
      (ts.filter (fun t => !C5.isBare5 t)).map Term6.up := by
    rw [List.filter_map]; congr 2; funext t; simp
  rw [hf, Terms6.vars_up]
  apply congrArg
  funext e
  simp only [List.zipIdx_map, List.filter_map, Function.comp_def, Prod.map, id, ground6_up, C43.sumL_map,
    List.any_map, List.all_map, tcost6_up, evalT6_up]

/-- **`costE6_up` (C6-1, RC-6): E₆ is E₅ on every L₅ formula**, for every `u`, `H`, `D`, `N`, `S`,
`π̄`, let-bound set, context, binding and relation assignment. -/
theorem costE6_up (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    ∀ (φ : C5.Formula) Bl Γ env ρ,
      costE6 u H D N S P (Formula6.up φ) Bl Γ env ρ = C5.costE5 u H D N S P φ Bl Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro Bl Γ env ρ; exact atomCost6_up u H D N P Bl Γ env ts _
  | wit j ts => intro Bl Γ env ρ; exact atomCost6_up u H D N P Bl Γ env ts _
  | xrel X ts => intro Bl Γ env ρ; exact atomCost6_up u H D N P Bl Γ env ts _
  | argRel i ts => intro Bl Γ env ρ; exact atomCost6_up u H D N P Bl Γ env ts _
  | eq a b => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, evalT6_up]
  | lt a b => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, evalT6_up]
  | invk o => intro Bl Γ env ρ; rfl
  | invkBot => intro Bl Γ env ρ; rfl
  | neg φ ih => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, ih]
  | conj φ ψ ih1 ih2 => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, ih1, ih2, evalD6_up]
  | disj φ ψ ih1 ih2 => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, ih1, ih2]
  | ex x s φ ih => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, ih]
  | all x s φ ih => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, ih]
  | ifp X xs φ ts ih =>
    intro Bl Γ env ρ
    simp only [Formula6.up, costE6, C5.costE5, ih, evalD6_up, Formula6.fv_up]
    apply congrArg; funext e
    rw [atomCost6_up]
  | tc xs ys φ ss ts ih =>
    intro Bl Γ env ρ
    simp [Formula6.up, costE6, C5.costE5, ih, evalD6_up, List.all_map, Function.comp_def, evalTs6_up,
      evalT6_up]
  | count t xs φ ih => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, ih, evalD6_up]
  | sum t xs w φ ih => intro Bl Γ env ρ; simp [Formula6.up, costE6, C5.costE5, ih, evalD6_up, evalT6_up]
  | letSum y xs w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp [Formula6.up, costE6, C5.costE5, ih1, ih2, evalD6_up, evalT6_up, sumOf6_up]
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp [Formula6.up, costE6, C5.costE5, ih1, ih2, evalD6_up, evalT6_up, catOf6_up]

theorem costU6_up (u : Nat) (H : Str → Str) (φ : C5.Formula) (S : Struct) (P : Params) :
    costU6 u H (Formula6.up φ) S P = C5.costU5 u H φ S P := by
  have hd := dom6_up φ [] S P
  simp only [List.map_nil] at hd
  simp only [costU6, C5.costU5, hd, numBound6_up, costE6_up]

/-- **Fuel cost**: `E₆^{64}` on an embedded formula is `E₅^{64}`. -/
theorem cost6_up (H : Str → Str) (φ : C5.Formula) (S : Struct) (P : Params) :
    cost6 H (Formula6.up φ) S P = C5.cost5 H φ S P := costU6_up 64 H φ S P

theorem costQU6_up (u : Nat) (H : Str → Str) (q : C5.Query) (S : Struct) (P : Params) :
    costQU6 u H (Query6.up q) S P = C5.costQU5 u H q S P := by
  have hd := dom6_up q.φ q.out S P
  simp [costQU6, C5.costQU5, Query6.up, hd, numBound6_up, costE6_up, evalD6_up, letEnv6_up,
    C43.sumL_map, Function.comp_def]

/-- **The composed `hcost`**: on C-4.12's syntax (embedded twice), E₆^{64} is L0E's cost. -/
theorem cost6_up_L0E (H : Str → Str) (φ : C43.Formula) (S : Struct) (P : C43.Params) :
    cost6 H (Formula6.up (C5.Formula.up φ)) S (C5.Params.up P) = C412.L0E.cost φ S P := by
  rw [cost6_up, C5.cost5_up]

/-- `invoke_up_L0E`'s hypothesis, in the form it takes for `cost₆ ∘ up` on L₅'s side. -/
theorem hcost6_L0E (H : Str → Str) :
    ∀ φ S P, (fun φ S P => cost6 H (Formula6.up φ) S P) (C5.Formula.up φ) S (C5.Params.up P) =
      C412.L0E.cost φ S P :=
  fun φ S P => cost6_up_L0E H φ S P

end Quintessence.C6
