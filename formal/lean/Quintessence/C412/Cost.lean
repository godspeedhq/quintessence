import Quintessence.C411.EvalC

/-!
# M10-1: the corrected cost function `costEC` and the corrected-cost logic `L0E` (= C-4.10's L0C′)

Status: **Definitions** (lemmas in `CostSpec.lean`).

`C43.costE` computes gen(φ, b) in rows (C), (CNT), (SUM), the IFP stages, the TC edge relation and
the query generation with the uncorrected satisfaction `C43.evalD` (E10-1). `costEC` is `costE`
verbatim with `C48.evalDC` at each of those calls (and `costEC` for the recursive calls); nothing
else changes. `costUC`, `costC`, `costQUC` are `costU`, `cost`, `costQU` over it, and
**`L0E := { L0C with cost := costC }`** is the L0C machine's logic with the corrected cost
(C-4.10 calls it L0C′).
-/

set_option linter.unusedVariables false

namespace Quintessence.C412

open Quintessence.C43
open Quintessence.C48

/-- **M10-1**: FS-12.7 `E(φ, b)` with FS-4.3's (corrected) satisfaction `evalDC` in every
generation, stage, edge and count. Every row is `C43.costE`'s. -/
def costEC (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → SCtx → (Nat → Val) → (Nat → List (List Val)) → Nat
  -- (A1) `R(t̄)`, R a head reference
  | .rel r ts, Γ, env, _ => atomCost u D N P Γ env ts (S r)
  -- (A1) `WIT_j(t̄)`
  | .wit j ts, Γ, env, _ => atomCost u D N P Γ env ts (witRel P j)
  -- (A1) `X(t̄)`, X a relation variable
  | .xrel X ts, Γ, env, ρ => atomCost u D N P Γ env ts (ρ X)
  -- (A2) "Both sides ground: `1 + tc(t) + tc(t′) + cmp`. Exactly one side is a
  -- bare unbound variable and the other is ground: `1 + tc(ground side)`.
  -- Otherwise: `Σ_{a ∈ Enum(U)} (1 + tc(t) + tc(t′) + cmp)`"
  | .eq a b, Γ, env, _ =>
    if groundT env a && groundT env b then
      1 + tcost u P env a + tcost u P env b + cmpC u (evalT P env a) (evalT P env b)
    else if isBare a && !groundT env a && groundT env b then 1 + tcost u P env b
    else if isBare b && !groundT env b && groundT env a then 1 + tcost u P env a
    else sumL (enumE D N Γ (unboundV Γ env (a.vars ++ b.vars)) env) (fun e =>
      1 + tcost u P e a + tcost u P e b + cmpC u (evalT P e a) (evalT P e b))
  -- (A3) "`Σ_{a ∈ Enum(U)} (1 + tc(t) + tc(t′) + cmp)`"
  | .lt a b, Γ, env, _ =>
    sumL (enumE D N Γ (unboundV Γ env (a.vars ++ b.vars)) env) (fun e =>
      1 + tcost u P e a + tcost u P e b + cmpC u (evalT P e a) (evalT P e b))
  -- (A4) "`1`"
  | .invk _, _, _, _ => 1
  | .invkBot, _, _, _ => 1
  -- (N) "`Σ_{a ∈ Enum(U_φ(b))} (1 + E(φ, b ∪ a))`"
  | .neg φ, Γ, env, ρ =>
    sumL (enumE D N Γ (Uf Γ env φ) env) (fun e => 1 + costEC u D N S P φ Γ e ρ)
  -- (C) "`E(φ, b) + Σ_{b′ ∈ gen(φ, b)} E(ψ, b′)`"
  | .conj φ ψ, Γ, env, ρ =>
    costEC u D N S P φ Γ env ρ +
      sumL (enumE D N Γ (Uf Γ env φ) env)
        (fun e => if evalDC D N S P φ e ρ then costEC u D N S P ψ Γ e ρ else 0)
  -- (D) "If `U_φ(b) = U_ψ(b)`: `1 + E(φ, b) + E(ψ, b)`. Otherwise:
  -- `Σ_{a ∈ Enum(U_{φ∨ψ}(b))} (1 + E(φ, b ∪ a) + E(ψ, b ∪ a))`"
  | .disj φ ψ, Γ, env, ρ =>
    if (Uf Γ env φ).all (· ∈ Uf Γ env ψ) && (Uf Γ env ψ).all (· ∈ Uf Γ env φ) then
      1 + costEC u D N S P φ Γ env ρ + costEC u D N S P ψ Γ env ρ
    else sumL (enumE D N Γ (unboundV Γ env (φ.fv ++ ψ.fv)) env)
      (fun e => 1 + costEC u D N S P φ Γ e ρ + costEC u D N S P ψ Γ e ρ)
  -- (E) "`∃x:s.φ` (x renamed apart from B): `1 + E(φ, b)`"
  | .ex x s φ, Γ, env, ρ => 1 + costEC u D N S P φ (setG Γ x s) (unbind env [x]) ρ
  -- (F) "`∀x:s.φ`: `E(¬∃x:s.¬φ, b)`", expanded through rows (N), (E), (N)
  | .all x s φ, Γ, env, ρ =>
    sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y = x)))) env)
      (fun e => 2 + sumL (enumE D N (setG Γ x s) (Uf (setG Γ x s) (unbind e [x]) φ)
        (unbind e [x])) (fun e' => 1 + costEC u D N S P φ (setG Γ x s) e' ρ))
  -- (IFP) "Enumerate the unbound free variables of φ other than `x̄`: `Σ_a(…)`.
  -- With them bound, and with stages `X_i`: `1 + Σ_{i=0}^{m} (E(φ, b; X := X_i)
  -- + 2^{|x̄|}·|X_{i+1} \ X_i|)`, with `x̄` unbound in each stage, plus the cost of
  -- atom (A1) `X_∞(t̄)`"
  | .ifp X xs φ ts, Γ, env, ρ =>
    sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let st := ifpStages (tuples D N (xs.map Prod.snd))
          (fun R a => evalDC D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
        1 + stageSum (fun R => costEC u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) (setR ρ X R))
              (2 ^ xs.length) st +
          atomCost u D N P Γ e ts (st.getLastD []))
  -- (TC) steps 1–3 (see the module doc and F-008 for the reading of "bare")
  | .tc xs ys φ ss ts, Γ, env, ρ =>
    let Γ' := setGL (setGL Γ xs) ys
    let xv := xs.map Prod.fst
    let yv := ys.map Prod.fst
    let cands := tuples D N (xs.map Prod.snd)
    -- Step 1: "enumerate `U₁ := fv(φ) \ (x̄ ∪ ȳ) \ B`"
    sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xv ∨ y ∈ yv)))) env)
      (fun e1 =>
        -- Step 2: enumerate the unbound variables of `s̄` unless it is ground or a
        -- tuple of distinct unbound bare variables not occurring in `t̄`; same for `t̄`
        let sBare := ss.all (fun t => isBare t && !groundT e1 t) &&
          decide (Terms.vars ss).Nodup && (Terms.vars ss).all (fun y => !decide (y ∈ Terms.vars ts))
        let tBare := ts.all (fun t => isBare t && !groundT e1 t) &&
          decide (Terms.vars ts).Nodup && (Terms.vars ts).all (fun y => !decide (y ∈ Terms.vars ss))
        let Us := if ss.all (groundT e1) || sBare then [] else Terms.vars ss
        let Ut := if ts.all (groundT e1) || tBare then [] else Terms.vars ts
        sumL (enumE D N Γ (unboundV Γ e1 (Us ++ Ut)) e1) (fun e2 =>
          -- Step 3
          let edge := fun a b => evalDC D N S P φ (bindL (bindL e2 xv a) yv b) ρ
          let redge := fun a b => edge b a
          let fx := fun a => 1 + costEC u D N S P φ Γ' (bindL (unbind e2 yv) xv a) ρ
          let bx := fun a => 1 + costEC u D N S P φ Γ' (bindL (unbind e2 xv) yv a) ρ
          let sv := ss.map (evalT P e2)
          let tv := ts.map (evalT P e2)
          if ss.all (groundT e2) && ts.all (groundT e2) then
            1 + 2 * min (fwdUntil cands edge fx sv tv) (fwdUntil cands redge bx tv sv)
          else if ss.all (groundT e2) then 1 + fwdAll cands edge fx sv
          else if ts.all (groundT e2) then 1 + fwdAll cands redge bx tv
          else sumL cands (fun a => 1 + fwdAll cands edge fx a)))
  -- (CNT) "Enumerate `U := fv(φ) \ x̄ \ B`, together with the unbound variables of
  -- `t` unless `t` is bare: `Σ_a (2 + tc(t) + E(φ, b ∪ a) + |gen(φ, b ∪ a)|)`,
  -- with `x̄` unbound"
  | .count t xs φ, Γ, env, ρ =>
    sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare t then [] else t.vars))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let e0 := unbind e (xs.map Prod.fst)
        2 + tcost u P e t + costEC u D N S P φ Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf Γ' e0 φ) e0) (fun e' => if evalDC D N S P φ e' ρ then 1 else 0))
  -- (SUM) "As (CNT), plus `Σ_{b′ ∈ gen} (1 + tc(u, b′) + cells_u(val u))`"
  | .sum t xs w φ, Γ, env, ρ =>
    sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare t then [] else t.vars))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let e0 := unbind e (xs.map Prod.fst)
        2 + tcost u P e t + costEC u D N S P φ Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf Γ' e0 φ) e0) (fun e' => if evalDC D N S P φ e' ρ then 1 else 0) +
          sumL (enumE D N Γ' (Uf Γ' e0 φ) e0) (fun e' =>
            if evalDC D N S P φ e' ρ then 1 + tcost u P e' w + cellsV u (evalT P e' w) else 0))

/-- **Sentence cost** with the corrected satisfaction. -/
def costUC (u : Nat) (φ : Formula) (S : Struct) (P : Params) : Nat :=
  let D := dom φ [] S P
  costEC u D (numBound D φ) S P φ Γ0 env0 ρ0

/-- Fuel cost (`E^{64}`) with the corrected satisfaction. -/
def costC (φ : Formula) (S : Struct) (P : Params) : Nat := costUC 64 φ S P

/-- **Query cost** with the corrected satisfaction (`gen(φ, ∅)` read with `evalDC`). -/
def costQUC (u : Nat) (q : Query) (S : Struct) (P : Params) : Nat :=
  let D := dom q.φ q.out S P
  let N := numBound D q.φ
  let Γ := setGL Γ0 q.xs
  1 + costEC u D N S P q.φ Γ env0 ρ0 +
    sumL (enumE D N Γ (Uf Γ env0 q.φ) env0) (fun b =>
      if evalDC D N S P q.φ b ρ0 then
        sumL (enumE D N Γ (unboundV Γ b ((q.xs.map Prod.fst).filter (fun x => !decide (x ∈ q.φ.fv)))) b)
          (fun a => 1 + sumL q.out (fun t => tcost u P a t))
      else 0)

/-- **L0C′ (M10-1)**: the corrected machine's logic with the corrected cost. -/
def L0E : Logic Formula Query := { L0C with cost := costC }

theorem L0E_eval : L0E.eval = evalC := rfl
theorem L0E_evalQ : L0E.evalQ = evalQC := rfl
theorem L0E_cost : L0E.cost = costC := rfl

end Quintessence.C412
