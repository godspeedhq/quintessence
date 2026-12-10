import Quintessence.C43.Spec

/-!
# FS-12.7 `E₀^u` row lemmas (part A rows C-12.7-*; MC-T14′(e))

Status: **Machine-checked.** One lemma per FS-12.7 row, stating that row's
equation for `costE`; the TC row is split into steps 1–2 (`costE_TC`) and the four
cases of step 3 (`costE_TC_i` … `costE_TC_iv`), in the order FS-12.7 lists them.
Totality: `costE` is a total (structurally recursive) Lean definition.

Concrete checks: `Cex.tc_cost_check` (57/84, `Checks.lean`) and `Cex.p8_instance`
(R5 P8's 26-vertex two-label instance under the free-side reading).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C43

section Rows
variable {u : Nat} {D : List Val} {N : Nat} {S : Struct} {P : Params} {Γ : SCtx} {env : Nat → Val}
  {ρ : Nat → List (List Val)}

/-! ## Bindings, term cost, comparison (C-12.7-BIND, -TC, -CMP, -IDX) -/

theorem mem_unboundV {xs : List Nat} {x : Nat} :
    x ∈ unboundV Γ env xs ↔ x ∈ xs ∧ (env x).isBot = true ∧ (Γ x).isSome = true := by
  simp [unboundV, mem_dedup, List.mem_filter]

theorem groundT_iff {t : Term} : groundT env t = true ↔ ∀ x ∈ t.vars, (env x).isBot = false := by
  simp [groundT, List.all_eq_true]

theorem isBare_iff {t : Term} : isBare t = true ↔ ∃ x, t = .var x := by
  cases t <;> simp [isBare]

theorem tcost_var (x : Nat) : tcost u P env (.var x) = 0 := rfl
theorem tcost_const (v : Val) : tcost u P env (.const v) = 0 := rfl
theorem tcost_prin : tcost u P env .principal = 0 := rfl
theorem tcost_arg (i : Nat) : tcost u P env (.arg i) = 0 := rfl
theorem tcost_mint (j : Nat) (xs : List Nat) : tcost u P env (.mint j xs) = 1 + cellsT u (xs.map env) := rfl
theorem tcost_addsub (a b : Term) :
    tcost u P env (.add a b) = 1 + tcost u P env a + tcost u P env b +
      cellsV u (evalT P env a) + cellsV u (evalT P env b) ∧
    tcost u P env (.sub a b) = 1 + tcost u P env a + tcost u P env b +
      cellsV u (evalT P env a) + cellsV u (evalT P env b) := ⟨rfl, rfl⟩
theorem tcost_len (a : Term) : tcost u P env (.len a) = 1 + tcost u P env a := rfl

theorem cmpC_spec (v v' : Val) :
    cmpC u v v' = if v.isBot || v'.isBot then 0 else min (cellsV u v) (cellsV u v') := rfl

theorem stageSum_spec (F : List (List Val) → Nat) (c : Nat) (X Y : List (List Val)) (Xs : List (List (List Val))) :
    stageSum F c [] = 0 ∧ stageSum F c [X] = F X ∧
    stageSum F c (X :: Y :: Xs) = F X + c * cardDiff Y X + stageSum F c (Y :: Xs) := ⟨rfl, rfl, rfl⟩

/-! ## Rows (A1)–(A4), (C), (D), (N), (E), (F) -/

theorem costE_A1 (r : Ref) (ts : List Term) :
    costE u D N S P (.rel r ts) Γ env ρ = atomCost u D N P Γ env ts (S r) := rfl
theorem costE_A1_wit (j : Nat) (ts : List Term) :
    costE u D N S P (.wit j ts) Γ env ρ = atomCost u D N P Γ env ts (witRel P j) := rfl
theorem costE_A1_xrel (X : Nat) (ts : List Term) :
    costE u D N S P (.xrel X ts) Γ env ρ = atomCost u D N P Γ env ts (ρ X) := rfl

theorem costE_A2_ground {a b : Term} (h : (groundT env a && groundT env b) = true) :
    costE u D N S P (.eq a b) Γ env ρ =
      1 + tcost u P env a + tcost u P env b + cmpC u (evalT P env a) (evalT P env b) := by
  simp only [costE, h, ite_true]

theorem costE_A2_bare {a b : Term} (h0 : (groundT env a && groundT env b) = false) :
    ((isBare a && !groundT env a && groundT env b) = true →
      costE u D N S P (.eq a b) Γ env ρ = 1 + tcost u P env b) ∧
    ((isBare a && !groundT env a && groundT env b) = false →
      (isBare b && !groundT env b && groundT env a) = true →
      costE u D N S P (.eq a b) Γ env ρ = 1 + tcost u P env a) := by
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_⟩
  · simp only [costE, h0, h1, Bool.false_eq_true, ite_false, ite_true]
  · simp only [costE, h0, h1, h2, Bool.false_eq_true, ite_false, ite_true]

theorem costE_A2_else {a b : Term} (h0 : (groundT env a && groundT env b) = false)
    (h1 : (isBare a && !groundT env a && groundT env b) = false)
    (h2 : (isBare b && !groundT env b && groundT env a) = false) :
    costE u D N S P (.eq a b) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (a.vars ++ b.vars)) env) (fun e =>
        1 + tcost u P e a + tcost u P e b + cmpC u (evalT P e a) (evalT P e b)) := by
  simp only [costE, h0, h1, h2, Bool.false_eq_true, ite_false]

theorem costE_A3 (a b : Term) :
    costE u D N S P (.lt a b) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (a.vars ++ b.vars)) env) (fun e =>
        1 + tcost u P e a + tcost u P e b + cmpC u (evalT P e a) (evalT P e b)) := rfl

theorem costE_A4 (o : Nat) :
    costE u D N S P (.invk o) Γ env ρ = 1 ∧ costE u D N S P .invkBot Γ env ρ = 1 := ⟨rfl, rfl⟩

theorem costE_N (φ : Formula) :
    costE u D N S P (.neg φ) Γ env ρ =
      sumL (enumE D N Γ (Uf Γ env φ) env) (fun e => 1 + costE u D N S P φ Γ e ρ) := rfl

theorem costE_C (φ ψ : Formula) :
    costE u D N S P (.conj φ ψ) Γ env ρ =
      costE u D N S P φ Γ env ρ + sumL (enumE D N Γ (Uf Γ env φ) env)
        (fun e => if evalD D N S P φ e ρ then costE u D N S P ψ Γ e ρ else 0) := rfl

theorem costE_D_eq {φ ψ : Formula}
    (h : ((Uf Γ env φ).all (· ∈ Uf Γ env ψ) && (Uf Γ env ψ).all (· ∈ Uf Γ env φ)) = true) :
    costE u D N S P (.disj φ ψ) Γ env ρ = 1 + costE u D N S P φ Γ env ρ + costE u D N S P ψ Γ env ρ := by
  simp only [costE, h, ite_true]

theorem costE_D_ne {φ ψ : Formula}
    (h : ((Uf Γ env φ).all (· ∈ Uf Γ env ψ) && (Uf Γ env ψ).all (· ∈ Uf Γ env φ)) = false) :
    costE u D N S P (.disj φ ψ) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv ++ ψ.fv)) env)
        (fun e => 1 + costE u D N S P φ Γ e ρ + costE u D N S P ψ Γ e ρ) := by
  simp only [costE, h, Bool.false_eq_true, ite_false]

theorem costE_E (x : Nat) (s : Srt) (φ : Formula) :
    costE u D N S P (.ex x s φ) Γ env ρ = 1 + costE u D N S P φ (setG Γ x s) (unbind env [x]) ρ := rfl

/-- **Row (F)**: "`∀x:s.φ`: `E(¬∃x:s.¬φ, b)`" — the expansion in `costE` equals the
cost of the rewritten formula. -/
theorem costE_F (x : Nat) (s : Srt) (φ : Formula) :
    costE u D N S P (.all x s φ) Γ env ρ = costE u D N S P (.neg (.ex x s (.neg φ))) Γ env ρ := by
  simp only [costE, Uf, Formula.fv]
  apply sumL_congr
  intro e _
  omega

/-! ## Rows (IFP), (CNT), (SUM) -/

theorem costE_IFP (X : Nat) (xs : List (Nat × Srt)) (φ : Formula) (ts : List Term) :
    costE u D N S P (.ifp X xs φ ts) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)))) env)
        (fun e =>
          1 + stageSum (fun R => costE u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) (setR ρ X R))
                (2 ^ xs.length) (ifpStages (tuples D N (xs.map Prod.snd))
                  (fun R a => evalD D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))) +
            atomCost u D N P Γ e ts ((ifpStages (tuples D N (xs.map Prod.snd))
                  (fun R a => evalD D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))).getLastD [])) := rfl

theorem costE_CNT (t : Term) (xs : List (Nat × Srt)) (φ : Formula) :
    costE u D N S P (.count t xs φ) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
          (if isBare t then [] else t.vars))) env)
        (fun e =>
          2 + tcost u P e t + costE u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ +
            sumL (enumE D N (setGL Γ xs) (Uf (setGL Γ xs) (unbind e (xs.map Prod.fst)) φ)
              (unbind e (xs.map Prod.fst))) (fun e' => if evalD D N S P φ e' ρ then 1 else 0)) := rfl

theorem costE_SUM (t : Term) (xs : List (Nat × Srt)) (w : Term) (φ : Formula) :
    costE u D N S P (.sum t xs w φ) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
          (if isBare t then [] else t.vars))) env)
        (fun e =>
          2 + tcost u P e t + costE u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ +
            sumL (enumE D N (setGL Γ xs) (Uf (setGL Γ xs) (unbind e (xs.map Prod.fst)) φ)
              (unbind e (xs.map Prod.fst))) (fun e' => if evalD D N S P φ e' ρ then 1 else 0) +
            sumL (enumE D N (setGL Γ xs) (Uf (setGL Γ xs) (unbind e (xs.map Prod.fst)) φ)
              (unbind e (xs.map Prod.fst))) (fun e' =>
                if evalD D N S P φ e' ρ then 1 + tcost u P e' w + cellsV u (evalT P e' w) else 0)) := rfl

end Rows

/-! ## Row (TC): steps 1–2 and the four cases of step 3 -/

/-- Step 2's "free side" test [Fix, C-12.7-FREE]: all components of `s̄` are
variables, pairwise distinct, unbound under `b₁`, and not in `vars t̄`. -/
def tcFree (e1 : Nat → Val) (ss ts : List Term) : Bool :=
  ss.all (fun t => isBare t && !groundT e1 t) && decide (Terms.vars ss).Nodup &&
    (Terms.vars ss).all (fun y => !decide (y ∈ Terms.vars ts))

/-- Step 2's enumerated variables. -/
def tcU (e1 : Nat → Val) (ss ts : List Term) : List Nat :=
  (if ss.all (groundT e1) || tcFree e1 ss ts then [] else Terms.vars ss) ++
  (if ts.all (groundT e1) || tcFree e1 ts ss then [] else Terms.vars ts)

section TC
variable (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) (xs ys : List (Nat × Srt))
  (φ : Formula) (ss ts : List Term) (Γ : SCtx) (ρ : Nat → List (List Val)) (e2 : Nat → Val)

def tcCands : List (List Val) := tuples D N (xs.map Prod.snd)
def tcEdge : List Val → List Val → Bool :=
  fun a b => evalD D N S P φ (bindL (bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ
def tcFx : List Val → Nat := fun a =>
  1 + costE u D N S P φ (setGL (setGL Γ xs) ys) (bindL (unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ
def tcBx : List Val → Nat := fun a =>
  1 + costE u D N S P φ (setGL (setGL Γ xs) ys) (bindL (unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ

/-- Step 3, given the binding `b₂` (`e2`). -/
def tcStep3 : Nat :=
  if ss.all (groundT e2) && ts.all (groundT e2) then
    1 + 2 * min (fwdUntil (tcCands D N xs) (tcEdge D N S P xs ys φ ρ e2) (tcFx u D N S P xs ys φ Γ ρ e2)
        (ss.map (evalT P e2)) (ts.map (evalT P e2)))
      (fwdUntil (tcCands D N xs) (fun a b => tcEdge D N S P xs ys φ ρ e2 b a) (tcBx u D N S P xs ys φ Γ ρ e2)
        (ts.map (evalT P e2)) (ss.map (evalT P e2)))
  else if ss.all (groundT e2) then
    1 + fwdAll (tcCands D N xs) (tcEdge D N S P xs ys φ ρ e2) (tcFx u D N S P xs ys φ Γ ρ e2) (ss.map (evalT P e2))
  else if ts.all (groundT e2) then
    1 + fwdAll (tcCands D N xs) (fun a b => tcEdge D N S P xs ys φ ρ e2 b a) (tcBx u D N S P xs ys φ Γ ρ e2)
      (ts.map (evalT P e2))
  else sumL (tcCands D N xs) (fun a => 1 + fwdAll (tcCands D N xs) (tcEdge D N S P xs ys φ ρ e2)
      (tcFx u D N S P xs ys φ Γ ρ e2) a)

/-- **Row (TC), steps 1–2.** Step 1 enumerates `U₁ := fv(φ) \ (x̄ ∪ ȳ) \ B`; step 2
enumerates the unbound variables of `s̄` (resp. `t̄`) unless it is ground or free;
step 3 is `tcStep3`. -/
theorem costE_TC (env : Nat → Val) :
    costE u D N S P (.tc xs ys φ ss ts) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter
          (fun y => !decide (y ∈ xs.map Prod.fst ∨ y ∈ ys.map Prod.fst)))) env)
        (fun e1 => sumL (enumE D N Γ (unboundV Γ e1 (tcU e1 ss ts)) e1)
          (fun e2 => tcStep3 u D N S P xs ys φ ss ts Γ ρ e2)) := rfl

/-- (i) both sides ground: bidirectional search to the first meeting level. -/
theorem costE_TC_i (h : (ss.all (groundT e2) && ts.all (groundT e2)) = true) :
    tcStep3 u D N S P xs ys φ ss ts Γ ρ e2 =
      1 + 2 * min (fwdUntil (tcCands D N xs) (tcEdge D N S P xs ys φ ρ e2) (tcFx u D N S P xs ys φ Γ ρ e2)
          (ss.map (evalT P e2)) (ts.map (evalT P e2)))
        (fwdUntil (tcCands D N xs) (fun a b => tcEdge D N S P xs ys φ ρ e2 b a) (tcBx u D N S P xs ys φ Γ ρ e2)
          (ts.map (evalT P e2)) (ss.map (evalT P e2))) := by
  simp only [tcStep3, h, ite_true]

/-- (ii) only `s̄` ground: forward closure from `s̄`. -/
theorem costE_TC_ii (h0 : (ss.all (groundT e2) && ts.all (groundT e2)) = false)
    (h : ss.all (groundT e2) = true) :
    tcStep3 u D N S P xs ys φ ss ts Γ ρ e2 =
      1 + fwdAll (tcCands D N xs) (tcEdge D N S P xs ys φ ρ e2) (tcFx u D N S P xs ys φ Γ ρ e2)
        (ss.map (evalT P e2)) := by
  have ht : ts.all (groundT e2) = false := by simpa [h] using h0
  simp only [tcStep3, h, ht, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]

/-- (iii) only `t̄` ground: backward closure from `t̄`. -/
theorem costE_TC_iii (h0 : (ss.all (groundT e2) && ts.all (groundT e2)) = false)
    (h1 : ss.all (groundT e2) = false) (h : ts.all (groundT e2) = true) :
    tcStep3 u D N S P xs ys φ ss ts Γ ρ e2 =
      1 + fwdAll (tcCands D N xs) (fun a b => tcEdge D N S P xs ys φ ρ e2 b a) (tcBx u D N S P xs ys φ Γ ρ e2)
        (ts.map (evalT P e2)) := by
  simp only [tcStep3, h1, h, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]

/-- (iv) neither side ground: a forward closure from every candidate. -/
theorem costE_TC_iv (h1 : ss.all (groundT e2) = false) (h2 : ts.all (groundT e2) = false) :
    tcStep3 u D N S P xs ys φ ss ts Γ ρ e2 =
      sumL (tcCands D N xs) (fun a => 1 + fwdAll (tcCands D N xs) (tcEdge D N S P xs ys φ ρ e2)
        (tcFx u D N S P xs ys φ Γ ρ e2) a) := by
  simp only [tcStep3, h1, h2, Bool.false_and, Bool.false_eq_true, ite_false]

end TC

/-- C-12.7-FREE: the free-side predicate used by `costE` is `tcFree`. -/
theorem costE_tc_free (e1 : Nat → Val) (ss ts : List Term) :
    tcFree e1 ss ts = (ss.all (fun t => isBare t && !groundT e1 t) && decide (Terms.vars ss).Nodup &&
      (Terms.vars ss).all (fun y => !decide (y ∈ Terms.vars ts))) := rfl

/-! ## Sentence and query costs (C-12.7-SENT, C-12.7-Q) -/

theorem costU_spec (u : Nat) (φ : Formula) (S : Struct) (P : Params) :
    costU u φ S P = costE u (dom φ [] S P) (numBound (dom φ [] S P) φ) S P φ Γ0 env0 ρ0 := rfl

theorem costQU_spec (u : Nat) (q : Query) (S : Struct) (P : Params) :
    costQU u q S P =
      1 + costE u (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) S P q.φ (setGL Γ0 q.xs) env0 ρ0 +
        sumL (enumE (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) (setGL Γ0 q.xs)
            (Uf (setGL Γ0 q.xs) env0 q.φ) env0) (fun b =>
          if evalD (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) S P q.φ b ρ0 then
            sumL (enumE (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) (setGL Γ0 q.xs)
                (unboundV (setGL Γ0 q.xs) b ((q.xs.map Prod.fst).filter (fun x => !decide (x ∈ q.φ.fv)))) b)
              (fun a => 1 + sumL q.out (fun t => tcost u P a t))
          else 0) := rfl

/-- MC-T14′(e) totality: `E₀^u` is a total function (every formula, structure,
parameters and `u` have a value). -/
theorem costE_total (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) (φ : Formula)
    (Γ : SCtx) (env : Nat → Val) (ρ : Nat → List (List Val)) : ∃ n, costE u D N S P φ Γ env ρ = n :=
  ⟨_, rfl⟩

namespace Cex

/-- R5 P8: `κ := ¬∃s∃t.(Vtx^post(s,"a") ∧ Vtx^post(t,"b") ∧ [TC_{x,y} ∃l. Edge^post(x,l,y)](s,t))`
(`Vtx = 7`, `Edge = 8`). -/
def p8κ : Formula :=
  .neg (.ex 0 .ident (.ex 1 .ident (.conj (.rel (.post 7) [.var 0, .const (.str [97])])
    (.conj (.rel (.post 7) [.var 1, .const (.str [98])])
      (.tc [(2, .ident)] [(3, .ident)] (.ex 4 .int (.rel (.post 8) [.var 2, .var 4, .var 3])) [.var 0] [.var 1])))))

/-- An `n`-vertex path `100 → 101 → …` with alternating labels 1, 2; `Vtx(100, "a")`
and `Vtx(100 + n − 1, "b")`. -/
def p8F (n : Nat) : List (Fact Formula Query) :=
  [.user 7 [.id 100, .str [97]], .user 7 [.id (100 + n - 1), .str [98]]] ++
  (List.range (n - 1)).map (fun i => .user 8 [.id (100 + i), .int (Int.ofNat (i % 2 + 1)), .id (100 + i + 1)])

/-- **`Cex.p8_instance`.** R5 P8's 26-vertex instance: under the free-side reading
the conjunction binds `s` and `t` before the TC atom, which is then evaluated in
case (i) (both sides ground). `E₀^{64} = 260` for the whole sentence; the
sentence is false (a path from `a` to `b` exists). -/
theorem p8_cost : cost p8κ (stS (p8F 26)) (conParams 1 0) = 260 := by decide

set_option maxHeartbeats 0 in
theorem p8_instance :
    cost p8κ (stS (p8F 26)) (conParams 1 0) = 260 ∧ eval p8κ (stS (p8F 26)) (conParams 1 0) = false :=
  ⟨p8_cost, by decide⟩

end Cex

end Quintessence.C43
