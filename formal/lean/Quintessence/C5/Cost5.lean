import Quintessence.C5.InvokeUp

/-!
# E₅: the FS-12.7 cost function for L₅ (C-5.4 Δ10), and its conservativity over E₀ (L0E)

Status: **Definitions + machine-checked conservativity** (phase 2). Spec: C-5.4 Δ10 (term-cost
items, rows (LET-Σ), (LET-CAT), Fix 53–56), Δ8 (`hc_u`, Fix 54), Δ7 (FS-12.6 `obs_H`, FS-12.9
input allowance), RECHECK RC-6, RC-7, RC-32 (definitions only here).

`costE5` is `C412.costEC` (C-4.12's E₀ with the corrected satisfaction, the cost of L0E) row
by row, over L₅'s evaluator `evalD H`, with these additions and **no other change**:

* **bound set for let variables (Fix 56, Δ10 "Bindings").** C-4.12 encodes "unbound" as "value
  `⊥`" (`C43.unboundV`, `groundT`). Δ9 forbids reusing that for let variables. `costE5` carries
  a list `Bl` of let variables in `B`: a variable in `Bl` is ground and never enumerated, whatever
  its value (`ground5`, `unb5`). A quantifier or aggregate binder removes its variables from `Bl`
  (shadowing, spec issue 2). On C-4.12 formulas `Bl = []` throughout, and every definition reduces
  to C-4.12's;
* **term costs (Fix 53, 54):** `t · t′` costs `1 + tc + tc′ + cells·cells′`; `t ++ t′`
  `1 + tc + tc′ + cells + cells′`; `ser(t)` `1 + tc + 2·cells + 1`; `H(t)` `1 + tc + hc_u(val t)`
  if `val t : Str`, else `1 + tc`, with **`hc_u(v) = 1 + ⌈(|v| + 9)/64⌉·⌈32/u⌉`** (per 64-byte
  block). Let variables, like variables, cost 0;
* **`ARG_i(t̄)`**: row (A1) over the relation `ARG_i` (Δ10 "Row (A1): unchanged");
* **(LET-Σ)**: `Σ_{a ∈ Enum(U)} (2 + E(φ, b∪a) + Σ_{b′ ∈ gen} (1 + tc(u, b′) + cells(val u[b′]))
  + E(ψ, b∪a∪{y ↦ v_a}))`, `U` the unbound free variables of `φ`, `u` other than `x̄`;
* **(LET-CAT)**: as LET-Σ with `1 + tc(u) + tc(k) + cells(u) + cells(k)` per generated binding
  (reading: the `1 +` of LET-Σ is kept, see `RECHECK.md`), `U` including `k`'s variables, plus
  **`(|P_a| + Σ_{(κ,·) ∈ P_a} cells(κ))·⌈log₂(|P_a| + 1)⌉ + cells(v_a)`** (Fix 55; per key cell),
  `cells(⊥) = 1`.

Run-level (FS-12.6, FS-12.9): `inAllow u args := cells_u(args)` (the measure `‖ā‖_u` of the
input allowance `c·‖ā_t‖_{w_H}`) and `obsH` (`‖in(ā)‖ + costQ + dec charge`, the decoder charge
a parameter). **`w_ρ`/`T_R` are not modelled**; W-4's single `T_R^{(w)} = max_P Σ_t` is recorded in
`RECHECK.md` only.

Machine-checked:
* `costE5_up` — **E₅ is conservative over E₀** (`C412.costEC`) on every C-4.12 formula, every
  `u`, `H`, `D`, `N`, `S`, π̄, `Γ`, binding and `ρ`;
* `cost5_up`, `costQ5_up` — the sentence and query costs agree (`costC`, `costQUC`);
* `cost5_hcost`, `invoke_up_L0E5` — the hypothesis `hcost` of `InvokeUp.invoke_up_L0E` is
  discharged by `cost₅ := E₅^{64}`: **C-5's machine over `L5 H E₅` embeds C-4.12's L0E machine at
  the invocation level, with no hypothesis**;
* `hc_mono`/`hc_antitone` — `hc_u` is non-increasing in `u`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop ifpStages atomIn noBot
  sumI dedup env0 ρ0 cellsV cellsT SCtx setG setGL Γ0 unboundV enumE sumL stageSum fwdUntil fwdAll
  cmpC unbind)

/-! ## Syntax for the cost function -/

def Formula.fv : Formula → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts | .argRel _ ts => Terms.vars ts
  | .eq a b | .lt a b => a.vars ++ b.vars
  | .invk _ | .invkBot => []
  | .neg φ => φ.fv
  | .conj φ ψ | .disj φ ψ => φ.fv ++ ψ.fv
  | .ex x _ φ | .all x _ φ => φ.fv.filter (fun y => !decide (y = x))
  | .ifp _ xs φ ts => φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++ Terms.vars ts
  | .tc xs ys φ ss ts =>
    φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst ∨ y ∈ ys.map Prod.fst)) ++
      Terms.vars ss ++ Terms.vars ts
  | .count t xs φ => t.vars ++ φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst))
  | .sum t xs u φ => t.vars ++ (φ.fv ++ u.vars).filter (fun y => !decide (y ∈ xs.map Prod.fst))
  | .letSum y xs u φ ψ =>
    (φ.fv ++ u.vars).filter (fun z => !decide (z ∈ xs.map Prod.fst)) ++ ψ.fv.filter (fun z => !decide (z = y))
  | .letCat y xs k u φ ψ =>
    (φ.fv ++ k.vars ++ u.vars).filter (fun z => !decide (z ∈ xs.map Prod.fst)) ++
      ψ.fv.filter (fun z => !decide (z = y))

def isBare5 : Term → Bool
  | .var _ => true
  | _ => false

/-! ## Bound set (Fix 56) -/

/-- Ground under `b`: every variable is let-bound or has a value. -/
def ground5 (Bl : List Nat) (env : Nat → Val) (t : Term) : Bool :=
  t.vars.all (fun x => decide (x ∈ Bl) || !(env x).isBot)

/-- `U(b)` without the let-bound variables. -/
def unb5 (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (xs : List Nat) : List Nat :=
  unboundV Γ env (xs.filter (fun x => !decide (x ∈ Bl)))

def Uf5 (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (φ : Formula) : List Nat := unb5 Bl Γ env φ.fv

/-- A binder of `xs` shadows let variables of the same name. -/
def dropB (Bl xs : List Nat) : List Nat := Bl.filter (fun y => !decide (y ∈ xs))

/-! ## Term cost -/

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- **Fix 54** `hc_u(v) := 1 + ⌈(|v| + 9)/64⌉·⌈32/u⌉`. -/
def hcU (u : Nat) (s : Str) : Nat := 1 + ceilDiv (s.length + 9) 64 * ceilDiv 32 u

def tcost5 (u : Nat) (H : Str → Str) (P : Params) (env : Nat → Val) : Term → Nat
  | .mint _ xs => 1 + cellsT u (xs.map env)
  | .add a b | .sub a b => 1 + tcost5 u H P env a + tcost5 u H P env b +
      cellsV u (evalT H P env a) + cellsV u (evalT H P env b)
  | .len a => 1 + tcost5 u H P env a
  | .mul a b => 1 + tcost5 u H P env a + tcost5 u H P env b +
      cellsV u (evalT H P env a) * cellsV u (evalT H P env b)
  | .cat a b => 1 + tcost5 u H P env a + tcost5 u H P env b +
      cellsV u (evalT H P env a) + cellsV u (evalT H P env b)
  | .ser a => 1 + tcost5 u H P env a + 2 * cellsV u (evalT H P env a) + 1
  | .hash a => 1 + tcost5 u H P env a +
      (match evalT H P env a with | .str s => hcU u s | _ => 0)
  | _ => 0

/-- Row (A1), over a relation `R`. -/
def atomCost5 (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (P : Params) (Bl : List Nat)
    (Γ : SCtx) (env : Nat → Val) (ts : List Term) (R : List (List Val)) : Nat :=
  sumL (enumE D N Γ (unb5 Bl Γ env (Terms.vars (ts.filter (fun t => !isBare5 t)))) env)
    (fun e =>
      let gp := ts.zipIdx.filter (fun ti => ground5 Bl e ti.1)
      1 + sumL gp (fun ti => tcost5 u H P e ti.1 + cellsV u (evalT H P e ti.1)) +
        (if gp.any (fun ti => (evalT H P e ti.1).isBot) then 0
         else ((dedup R).filter (fun r =>
           gp.all (fun ti => decide (r[ti.2]? = some (evalT H P e ti.1))))).length))

/-- `⌈log₂ m⌉` for `m ≥ 1`. -/
def clog2 (m : Nat) : Nat := if 2 ^ Nat.log2 m = m then Nat.log2 m else Nat.log2 m + 1

/-- Fix 55's ordering and output charge for LET-CAT, on the set `P_a` of pairs and the value. -/
def catCharge (u : Nat) (Pa : List (Val × Val)) (v : Val) : Nat :=
  (Pa.length + sumL Pa (fun p => cellsV u p.1)) * clog2 (Pa.length + 1) + cellsV u v

/-! ## E₅ -/

/-- **FS-12.7 `E(φ, b)` for L₅** (`C412.costEC` plus Δ10's rows). `Bl` is the let part of `B`. -/
def costE5 (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → List Nat → SCtx → (Nat → Val) → (Nat → List (List Val)) → Nat
  | .rel r ts, Bl, Γ, env, _ => atomCost5 u H D N P Bl Γ env ts (S r)
  | .wit j ts, Bl, Γ, env, _ => atomCost5 u H D N P Bl Γ env ts (witRel P j)
  | .xrel X ts, Bl, Γ, env, ρ => atomCost5 u H D N P Bl Γ env ts (ρ X)
  | .argRel i ts, Bl, Γ, env, _ => atomCost5 u H D N P Bl Γ env ts (argRel P i)
  | .eq a b, Bl, Γ, env, _ =>
    if ground5 Bl env a && ground5 Bl env b then
      1 + tcost5 u H P env a + tcost5 u H P env b + cmpC u (evalT H P env a) (evalT H P env b)
    else if isBare5 a && !ground5 Bl env a && ground5 Bl env b then 1 + tcost5 u H P env b
    else if isBare5 b && !ground5 Bl env b && ground5 Bl env a then 1 + tcost5 u H P env a
    else sumL (enumE D N Γ (unb5 Bl Γ env (a.vars ++ b.vars)) env) (fun e =>
      1 + tcost5 u H P e a + tcost5 u H P e b + cmpC u (evalT H P e a) (evalT H P e b))
  | .lt a b, Bl, Γ, env, _ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (a.vars ++ b.vars)) env) (fun e =>
      1 + tcost5 u H P e a + tcost5 u H P e b + cmpC u (evalT H P e a) (evalT H P e b))
  | .invk _, _, _, _, _ => 1
  | .invkBot, _, _, _, _ => 1
  | .neg φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (Uf5 Bl Γ env φ) env) (fun e => 1 + costE5 u H D N S P φ Bl Γ e ρ)
  | .conj φ ψ, Bl, Γ, env, ρ =>
    costE5 u H D N S P φ Bl Γ env ρ +
      sumL (enumE D N Γ (Uf5 Bl Γ env φ) env)
        (fun e => if evalD H D N S P φ e ρ then costE5 u H D N S P ψ Bl Γ e ρ else 0)
  | .disj φ ψ, Bl, Γ, env, ρ =>
    if (Uf5 Bl Γ env φ).all (· ∈ Uf5 Bl Γ env ψ) && (Uf5 Bl Γ env ψ).all (· ∈ Uf5 Bl Γ env φ) then
      1 + costE5 u H D N S P φ Bl Γ env ρ + costE5 u H D N S P ψ Bl Γ env ρ
    else sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv ++ ψ.fv)) env)
      (fun e => 1 + costE5 u H D N S P φ Bl Γ e ρ + costE5 u H D N S P ψ Bl Γ e ρ)
  | .ex x s φ, Bl, Γ, env, ρ => 1 + costE5 u H D N S P φ (dropB Bl [x]) (setG Γ x s) (unbind env [x]) ρ
  | .all x s φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y = x)))) env)
      (fun e => 2 + sumL (enumE D N (setG Γ x s) (Uf5 (dropB Bl [x]) (setG Γ x s) (unbind e [x]) φ)
        (unbind e [x])) (fun e' => 1 + costE5 u H D N S P φ (dropB Bl [x]) (setG Γ x s) e' ρ))
  | .ifp X xs φ ts, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let st := ifpStages (tuples D N (xs.map Prod.snd))
          (fun R a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
        1 + stageSum (fun R => costE5 u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs)
              (unbind e (xs.map Prod.fst)) (setR ρ X R))
              (2 ^ xs.length) st +
          atomCost5 u H D N P Bl Γ e ts (st.getLastD []))
  | .tc xs ys φ ss ts, Bl, Γ, env, ρ =>
    let Γ' := setGL (setGL Γ xs) ys
    let xv := xs.map Prod.fst
    let yv := ys.map Prod.fst
    let Bl' := dropB Bl (xv ++ yv)
    let cands := tuples D N (xs.map Prod.snd)
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xv ∨ y ∈ yv)))) env)
      (fun e1 =>
        let sBare := ss.all (fun t => isBare5 t && !ground5 Bl e1 t) &&
          decide (Terms.vars ss).Nodup && (Terms.vars ss).all (fun y => !decide (y ∈ Terms.vars ts))
        let tBare := ts.all (fun t => isBare5 t && !ground5 Bl e1 t) &&
          decide (Terms.vars ts).Nodup && (Terms.vars ts).all (fun y => !decide (y ∈ Terms.vars ss))
        let Us := if ss.all (ground5 Bl e1) || sBare then [] else Terms.vars ss
        let Ut := if ts.all (ground5 Bl e1) || tBare then [] else Terms.vars ts
        sumL (enumE D N Γ (unb5 Bl Γ e1 (Us ++ Ut)) e1) (fun e2 =>
          let edge := fun a b => evalD H D N S P φ (bindL (bindL e2 xv a) yv b) ρ
          let redge := fun a b => edge b a
          let fx := fun a => 1 + costE5 u H D N S P φ Bl' Γ' (bindL (unbind e2 yv) xv a) ρ
          let bx := fun a => 1 + costE5 u H D N S P φ Bl' Γ' (bindL (unbind e2 xv) yv a) ρ
          let sv := ss.map (evalT H P e2)
          let tv := ts.map (evalT H P e2)
          if ss.all (ground5 Bl e2) && ts.all (ground5 Bl e2) then
            1 + 2 * min (fwdUntil cands edge fx sv tv) (fwdUntil cands redge bx tv sv)
          else if ss.all (ground5 Bl e2) then 1 + fwdAll cands edge fx sv
          else if ts.all (ground5 Bl e2) then 1 + fwdAll cands redge bx tv
          else sumL cands (fun a => 1 + fwdAll cands edge fx a)))
  | .count t xs φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare5 t then [] else t.vars))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let Bx := dropB Bl (xs.map Prod.fst)
        let e0 := unbind e (xs.map Prod.fst)
        2 + tcost5 u H P e t + costE5 u H D N S P φ Bx Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf5 Bx Γ' e0 φ) e0) (fun e' => if evalD H D N S P φ e' ρ then 1 else 0))
  | .sum t xs w φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare5 t then [] else t.vars))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let Bx := dropB Bl (xs.map Prod.fst)
        let e0 := unbind e (xs.map Prod.fst)
        2 + tcost5 u H P e t + costE5 u H D N S P φ Bx Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf5 Bx Γ' e0 φ) e0) (fun e' => if evalD H D N S P φ e' ρ then 1 else 0) +
          sumL (enumE D N Γ' (Uf5 Bx Γ' e0 φ) e0) (fun e' =>
            if evalD H D N S P φ e' ρ then 1 + tcost5 u H P e' w + cellsV u (evalT H P e' w) else 0))
  -- (LET-Σ) Δ10
  | .letSum y xs w φ ψ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env ((φ.fv ++ w.vars).filter (fun z => !decide (z ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let Bx := dropB Bl (xs.map Prod.fst)
        let e0 := unbind e (xs.map Prod.fst)
        let v := sumOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e w
          (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ)
        2 + costE5 u H D N S P φ Bx Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf5 Bx Γ' e0 φ) e0) (fun e' =>
            if evalD H D N S P φ e' ρ then 1 + tcost5 u H P e' w + cellsV u (evalT H P e' w) else 0) +
          costE5 u H D N S P ψ (y :: Bl) Γ (setE e y v) ρ)
  -- (LET-CAT) Δ10, Fix 55
  | .letCat y xs k w φ ψ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env ((φ.fv ++ k.vars ++ w.vars).filter
        (fun z => !decide (z ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let Bx := dropB Bl (xs.map Prod.fst)
        let e0 := unbind e (xs.map Prod.fst)
        let sat := fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ
        let v := catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w sat
        let Pa := dedup (((tuples D N (xs.map Prod.snd)).filter sat).map (fun a =>
          (evalT H P (bindL e (xs.map Prod.fst) a) k, evalT H P (bindL e (xs.map Prod.fst) a) w)))
        2 + costE5 u H D N S P φ Bx Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf5 Bx Γ' e0 φ) e0) (fun e' =>
            if evalD H D N S P φ e' ρ then
              1 + tcost5 u H P e' w + tcost5 u H P e' k + cellsV u (evalT H P e' w) + cellsV u (evalT H P e' k)
            else 0) +
          catCharge u Pa v +
          costE5 u H D N S P ψ (y :: Bl) Γ (setE e y v) ρ)

/-- **Sentence cost** `E₅^u(φ, S, π̄)`. -/
def costU5 (u : Nat) (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) : Nat :=
  let D := dom φ [] S P
  costE5 u H D (numBound D φ) S P φ [] Γ0 env0 ρ0

/-- Fuel cost `E₅^{64}`. -/
def cost5 (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) : Nat := costU5 64 H φ S P

/-- **Query cost**; a let prefix is charged by its rows on the body (Δ10 "Query cost"). [C-5.6:
V17-1, M-16] Each output term is charged under the assignment **extended by the let-prefix
values** (`letEnv`, Δ10's `(b ∪ a)⁺`), the assignment under which `evalQ` reads the outputs. -/
def costQU5 (u : Nat) (H : Str → Str) (q : Query) (S : Struct) (P : Params) : Nat :=
  let D := dom q.φ q.out S P
  let N := numBound D q.φ
  let Γ := setGL Γ0 q.xs
  1 + costE5 u H D N S P q.φ [] Γ env0 ρ0 +
    sumL (enumE D N Γ (Uf5 [] Γ env0 q.φ) env0) (fun b =>
      if evalD H D N S P q.φ b ρ0 then
        sumL (enumE D N Γ (unb5 [] Γ b ((q.xs.map Prod.fst).filter (fun x => !decide (x ∈ q.φ.fv)))) b)
          (fun a => 1 + sumL q.out (fun t => tcost5 u H P (letEnv H D N S P q.φ a ρ0) t))
      else 0)

/-! ## Run-level charges (Δ7) -/

/-- `‖ā‖_u := cells_u(in(ā))` (FS-12.6 "one size measure"): the measure of FS-12.9's additive
input allowance `c·‖ā_t‖_{w_H}`. -/
def inAllow (u : Nat) (args : List AVal) : Nat := 1 + (args.map (cellsA u)).sum

/-- FS-12.6 `obs_H(q, t) := ‖in(ā)‖ + costQ^{w_H}(Q_q) + dec charge` (the decoder charge is a
parameter). -/
def obsH (u : Nat) (H : Str → Str) (q : Query) (S : Struct) (args : List AVal) (dec : Nat) : Nat :=
  inAllow u args + costQU5 u H q S ⟨args, [], [], .prin 0, none⟩ + dec

theorem inAllow_atoms (args : List Val) : inAllow 64 (args.map AVal.atom) = argCells (args.map AVal.atom) := rfl

/-! ## `hc_u` is non-increasing in `u` -/

theorem ceilDiv_anti (a : Nat) {u v : Nat} (hu : 1 ≤ u) (h : u ≤ v) : ceilDiv a v ≤ ceilDiv a u := by
  unfold ceilDiv
  have hv : 0 < v := by omega
  have hu' : 0 < u := by omega
  generalize hc : (a + u - 1) / u = c
  apply Nat.lt_succ_iff.1
  rw [Nat.div_lt_iff_lt_mul hv]
  have h1 : a + u - 1 < (c + 1) * u := by
    rw [← Nat.div_lt_iff_lt_mul hu', hc]; exact Nat.lt_succ_self c
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h3 : c * u ≤ c * v := Nat.mul_le_mul_left c h
  rw [Nat.succ_mul]
  omega

theorem hc_antitone (s : Str) {u v : Nat} (hu : 1 ≤ u) (h : u ≤ v) : hcU v s ≤ hcU u s := by
  unfold hcU
  have := ceilDiv_anti 32 hu h
  have := Nat.mul_le_mul_left (ceilDiv (s.length + 9) 64) this
  omega

/-! ## Conservativity over E₀ -/

@[simp] theorem Term.vars_up (t : C43.Term) : (Term.up t).vars = t.vars := by
  induction t <;> simp_all [Term.up, Term.vars, C43.Term.vars]

@[simp] theorem Terms.vars_up (ts : List C43.Term) : Terms.vars (ts.map Term.up) = C43.Terms.vars ts := by
  simp [Terms.vars, C43.Terms.vars, List.flatMap_map]

@[simp] theorem Formula.fv_up (φ : C43.Formula) : (Formula.up φ).fv = φ.fv := by
  induction φ <;> simp_all [Formula.up, Formula.fv, C43.Formula.fv]

@[simp] theorem isBare5_up (t : C43.Term) : isBare5 (Term.up t) = C43.isBare t := by
  cases t <;> rfl

@[simp] theorem ground5_nil (env : Nat → Val) (t : C43.Term) : ground5 [] env (Term.up t) = C43.groundT env t := by
  simp [ground5, C43.groundT]

@[simp] theorem unb5_nil (Γ : SCtx) (env : Nat → Val) (xs : List Nat) : unb5 [] Γ env xs = unboundV Γ env xs := by
  simp only [unb5]
  congr 1
  induction xs <;> simp_all [List.filter_cons]

@[simp] theorem Uf5_nil_up (Γ : SCtx) (env : Nat → Val) (φ : C43.Formula) :
    Uf5 [] Γ env (Formula.up φ) = C43.Uf Γ env φ := by
  simp [Uf5, C43.Uf]

@[simp] theorem dropB_nil (xs : List Nat) : dropB [] xs = [] := rfl

@[simp] theorem tcost5_up (u : Nat) (H : Str → Str) (P : C43.Params) (env : Nat → Val) (t : C43.Term) :
    tcost5 u H (Params.up P) env (Term.up t) = C43.tcost u P env t := by
  induction t <;> simp_all [Term.up, tcost5, C43.tcost, evalT_up]

theorem witRel_up (P : C43.Params) (j : Nat) : witRel (Params.up P) j = C43.witRel P j := rfl

theorem atomCost5_up (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (P : C43.Params) (Γ : SCtx)
    (env : Nat → Val) (ts : List C43.Term) (R : List (List Val)) :
    atomCost5 u H D N (Params.up P) [] Γ env (ts.map Term.up) R = C43.atomCost u D N P Γ env ts R := by
  unfold atomCost5 C43.atomCost
  have hf : (ts.map Term.up).filter (fun t => !isBare5 t) = (ts.filter (fun t => !C43.isBare t)).map Term.up := by
    rw [List.filter_map]; congr 2; funext t; simp
  rw [hf, Terms.vars_up, unb5_nil]
  apply congrArg
  funext e
  simp only [List.zipIdx_map, List.filter_map, Function.comp_def, Prod.map, id, ground5_nil, C43.sumL_map,
    List.any_map, List.all_map, tcost5_up, evalT_up]

theorem costE5_up (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : C43.Params) :
    ∀ (φ : C43.Formula) Γ env ρ,
      costE5 u H D N S (Params.up P) (Formula.up φ) [] Γ env ρ = C412.costEC u D N S P φ Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro Γ env ρ; exact atomCost5_up u H D N P Γ env ts _
  | wit j ts => intro Γ env ρ; exact atomCost5_up u H D N P Γ env ts _
  | xrel X ts => intro Γ env ρ; exact atomCost5_up u H D N P Γ env ts _
  | eq a b => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, evalT_up]
  | lt a b => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, evalT_up]
  | invk o => intro Γ env ρ; rfl
  | invkBot => intro Γ env ρ; rfl
  | neg φ ih => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, ih]
  | conj φ ψ ih1 ih2 => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, ih1, ih2, evalD_up]
  | disj φ ψ ih1 ih2 => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, ih1, ih2]
  | ex x s φ ih => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, ih]
  | all x s φ ih => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, ih]
  | ifp X xs φ ts ih =>
    intro Γ env ρ
    simp only [Formula.up, costE5, C412.costEC, ih, evalD_up, Formula.fv_up, unb5_nil, dropB_nil]
    apply congrArg; funext e
    rw [atomCost5_up]
  | tc xs ys φ ss ts ih =>
    intro Γ env ρ
    simp [Formula.up, costE5, C412.costEC, ih, evalD_up, List.all_map, Function.comp_def, evalTs_up, evalT_up]
  | count t xs φ ih => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, ih, evalD_up]
  | sum t xs w φ ih => intro Γ env ρ; simp [Formula.up, costE5, C412.costEC, ih, evalD_up, evalT_up]

/-- **E₅ is conservative over E₀ (sentences)**: for every `u` and `H`,
`E₅^u(up φ, S, up π̄) = E₀^u(φ, S, π̄)` (L0E's corrected cost). -/
theorem costU5_up (u : Nat) (H : Str → Str) (φ : C43.Formula) (S : Struct) (P : C43.Params) :
    costU5 u H (Formula.up φ) S (Params.up P) = C412.costUC u φ S P := by
  have hd := dom_up φ [] S P
  simp only [List.map_nil] at hd
  simp only [costU5, C412.costUC, hd, numBound_up, costE5_up]

theorem cost5_up (H : Str → Str) (φ : C43.Formula) (S : Struct) (P : C43.Params) :
    cost5 H (Formula.up φ) S (Params.up P) = C412.L0E.cost φ S P := costU5_up 64 H φ S P

/-- **E₅ is conservative over E₀ (queries).** -/
theorem costQU5_up (u : Nat) (H : Str → Str) (q : C43.Query) (S : Struct) (P : C43.Params) :
    costQU5 u H (Query.up q) S (Params.up P) = C412.costQUC u q S P := by
  have hd := dom_up q.φ q.out S P
  simp [costQU5, C412.costQUC, Query.up, hd, numBound_up, costE5_up, evalD_up, letEnv_up, C43.sumL_map,
    Function.comp_def]

/-- **Invoke-level conservativity with E₅, no hypothesis**: C-5's machine over `L5 H E₅^{64}`
embeds C-4.12's L0E machine at the invocation level, for every `H`. -/
theorem invoke_up_L0E5 (H : Str → Str) (σ : C43.State C43.Formula C43.Query) (p o : Nat)
    (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    invoke (L5 H (cost5 H)) ((embL0E H (cost5 H) (cost5_up H)).stUp σ) p o (args.map AVal.atom) w zf =
      (embL0E H (cost5 H) (cost5_up H)).resUp (C43.invoke C412.L0E σ p o args w zf) :=
  invoke_up_L0E H (cost5 H) (cost5_up H) σ p o args w zf

end Quintessence.C5
