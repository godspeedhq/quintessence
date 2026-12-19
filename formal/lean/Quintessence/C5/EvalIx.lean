import Quintessence.C5.L5

/-!
# E1 (F-029 §6.3 item 1, G9): an indexed evaluator for L₅, provably equal to `C5.evalD`

Status: **Machine-checked** (no `sorry`, no added axiom, no `native_decide`).

`C5.evalD` (`C5/L5.lean`) enumerates `domS D N s` at every quantifier and `tuples D N s̄` at
every `COUNT`, `SUM`, let and query, and it evaluates the TC body `edge a b` afresh inside
every IFP stage of `tcReach`. `evalIx` computes the **same function** with three changes:

1. **Guarded quantifiers and tuple enumeration.** Before enumerating the values of a bound
   variable `x`, `gd` reads off a finite list `C` that contains every value `x` can take in a
   satisfying assignment (or, for `∀`, in a falsifying one): the `x`-column of the rows of a
   relation atom (`R(…, x, …)`, `WIT_j`, `X`, `ARG_i`) that occurs positively under `∧`/`∃`
   (or `¬`/`∨`/`∀` with the polarity flipped), restricted to the rows whose other columns
   agree with the argument terms that are already ground (no variable bound below the
   quantifier). This is a selection by bound prefix: an index join done by a linear filter.
   The quantifier then ranges over `domS D N s` filtered by membership in `C` (order kept).
   When no guard exists `gd` returns `none` and the full domain is used (semantic fallback).
   Multi-variable enumeration (`COUNT`, `SUM`, lets, TC successors, queries) does this
   variable by variable (`tuplesG`), each variable guarded with the earlier ones bound.
2. **Memoised TC edges.** The TC clause computes, once, the successor list of every candidate
   tuple (itself enumerated by `tuplesG`, so guarded) and runs the unchanged `tcReachC` with
   `edge a b := b ∈ succ(a)`, a list lookup, instead of re-evaluating the body.
3. Every other clause (IFP included) is `evalD`'s, with `evalIx` in place of `evalD`.

Main results (no hypotheses; every `H`, `D`, `N`, `S`, `P`):
* `evalIx_eq_evalD : evalIx H D N S P φ env ρ = evalD H D N S P φ env ρ`;
* `letEnvIx_eq_letEnv`;
* `evalIxS_eq_eval : evalIxS H φ S P = eval H φ S P` (sentences);
* `evalQIx_eq_evalQ : evalQIx H q S P = evalQ H q S P` (queries, as lists: same order).

So any `decide +kernel` fact about `evalIx`/`evalQIx` transfers to `eval`/`evalQ` by rewriting.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5.Ix

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop ifpIter
  ifpStages tcReach atomIn noBot sumI env0 ρ0 ltV)
open Quintessence.C48 (tcReachC)
open Quintessence.C5

/-! ## Guards -/

/-- Position of the term `var x` in an argument list. -/
def varPos (x : Nat) : List Term → Option Nat
  | [] => none
  | .var y :: ts => if y = x then some 0 else (varPos x ts).map Nat.succ
  | _ :: ts => (varPos x ts).map Nat.succ

/-- The value of an argument term, if it mentions no variable of `avoid` (so it is fixed
by the current assignment while the variables of `avoid` range). -/
def keyOf (H : Str → Str) (P : Params) (avoid : List Nat) (env : Nat → Val) (t : Term) :
    Option Val :=
  if t.vars.any (fun y => decide (y ∈ avoid)) then none else some (evalT H P env t)

/-- A row agrees with the known argument values. -/
def rowOK : List (Option Val) → List Val → Bool
  | [], _ => true
  | none :: ks, _ :: r => rowOK ks r
  | some k :: ks, v :: r => decide (v = k) && rowOK ks r
  | _ :: _, [] => false

/-- Guard from one relation atom `R(t̄)` for the variable `x`: the `x`-column of the rows of
`R` that agree with the ground arguments. -/
def atomG (H : Str → Str) (P : Params) (avoid : List Nat) (env : Nat → Val) (x : Nat)
    (ts : List Term) (R : List (List Val)) : Option (List Val) :=
  (varPos x ts).map (fun i => (R.filter (rowOK (ts.map (keyOf H P avoid env)))).filterMap (·[i]?))

def orElse : Option (List Val) → Option (List Val) → Option (List Val)
  | some c, _ => some c
  | none, d => d

def both : Option (List Val) → Option (List Val) → Option (List Val)
  | some c, some d => some (c ++ d)
  | _, _ => none

/-- **Guard** for `x` in `φ` at polarity `pol`: `some C` means every assignment that agrees
with `env` outside `x :: bs` and gives `φ` the truth value `pol` maps `x` into `C`
(`gd_sound`). `bs` are the variables bound between the quantifier of `x` and here. -/
def gd (H : Str → Str) (S : Struct) (P : Params) (ρ : Nat → List (List Val)) :
    Bool → List Nat → (Nat → Val) → Nat → Formula → Option (List Val)
  | true, bs, env, x, .rel r ts => atomG H P (x :: bs) env x ts (S r)
  | true, bs, env, x, .wit j ts => atomG H P (x :: bs) env x ts (witRel P j)
  | true, bs, env, x, .xrel X ts => atomG H P (x :: bs) env x ts (ρ X)
  | true, bs, env, x, .argRel i ts => atomG H P (x :: bs) env x ts (argRel P i)
  | pol, bs, env, x, .neg φ => gd H S P ρ (!pol) bs env x φ
  | true, bs, env, x, .conj φ ψ => orElse (gd H S P ρ true bs env x φ) (gd H S P ρ true bs env x ψ)
  | false, bs, env, x, .conj φ ψ => both (gd H S P ρ false bs env x φ) (gd H S P ρ false bs env x ψ)
  | true, bs, env, x, .disj φ ψ => both (gd H S P ρ true bs env x φ) (gd H S P ρ true bs env x ψ)
  | false, bs, env, x, .disj φ ψ => orElse (gd H S P ρ false bs env x φ) (gd H S P ρ false bs env x ψ)
  | true, bs, env, x, .ex y _ φ => if y = x then none else gd H S P ρ true (y :: bs) env x φ
  | false, bs, env, x, .all y _ φ => if y = x then none else gd H S P ρ false (y :: bs) env x φ
  | pol, bs, env, x, .letSum y _ _ _ ψ => if y = x then none else gd H S P ρ pol (y :: bs) env x ψ
  | pol, bs, env, x, .letCat y _ _ _ _ ψ => if y = x then none else gd H S P ρ pol (y :: bs) env x ψ
  | _, _, _, _, _ => none

/-- `D_s` restricted to a guard (order kept). -/
def domG (D : List Val) (N : Nat) (s : Srt) : Option (List Val) → List Val
  | some C => (domS D N s).filter (fun v => decide (v ∈ C))
  | none => domS D N s

/-- Guarded `tuples`: variable `x` (names `ns`, sorts `ss`) ranges over its guard with the
earlier variables already bound. Without names it is `tuples`. -/
def tuplesG (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params)
    (ρ : Nat → List (List Val)) (φ : Formula) : List Nat → List Srt → (Nat → Val) → List (List Val)
  | [], ss, _ => tuples D N ss
  | _ :: _, [], _ => [[]]
  | x :: ns, s :: ss, env =>
    (domG D N s (if x ∈ ns then none else gd H S P ρ true ns env x φ)).flatMap
      (fun v => (tuplesG H D N S P ρ φ ns ss (setE env x v)).map (v :: ·))

/-- Successor lookup in the memo table. -/
def adjOf (tbl : List (List Val × List (List Val))) (a : List Val) : List (List Val) :=
  ((tbl.find? (fun p => decide (p.1 = a))).map Prod.snd).getD []

/-! ## The indexed evaluator -/

def evalIx (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => atomIn (ts.map (evalT H P env)) (S r)
  | .wit j ts, env, _ => atomIn (ts.map (evalT H P env)) (witRel P j)
  | .xrel X ts, env, ρ => atomIn (ts.map (evalT H P env)) (ρ X)
  | .eq a b, env, _ =>
    !(evalT H P env a).isBot && !(evalT H P env b).isBot && decide (evalT H P env a = evalT H P env b)
  | .lt a b, env, _ => ltV (evalT H P env a) (evalT H P env b)
  | .invk o, _, _ => decide (P.invoked = some o)
  | .invkBot, _, _ => decide (P.invoked = none)
  | .neg φ, env, ρ => !evalIx H D N S P φ env ρ
  | .conj φ ψ, env, ρ => evalIx H D N S P φ env ρ && evalIx H D N S P ψ env ρ
  | .disj φ ψ, env, ρ => evalIx H D N S P φ env ρ || evalIx H D N S P ψ env ρ
  | .ex x s φ, env, ρ =>
    (domG D N s (gd H S P ρ true [] env x φ)).any (fun v => evalIx H D N S P φ (setE env x v) ρ)
  | .all x s φ, env, ρ =>
    (domG D N s (gd H S P ρ false [] env x φ)).all (fun v => evalIx H D N S P φ (setE env x v) ρ)
  | .ifp X xs φ ts, env, ρ =>
    atomIn (ts.map (evalT H P env))
      (ifpLoop (tuples D N (xs.map Prod.snd))
        (fun R a => evalIx H D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)))
  | .tc xs ys φ ss ts, env, ρ =>
    let cands := tuples D N (xs.map Prod.snd)
    let tbl := cands.map (fun a' =>
      (a', (tuplesG H D N S P ρ φ (ys.map Prod.fst) (xs.map Prod.snd) (bindL env (xs.map Prod.fst) a')).filter
        (fun b' => evalIx H D N S P φ (bindL (bindL env (xs.map Prod.fst) a') (ys.map Prod.fst) b') ρ)))
    atomIn (ts.map (evalT H P env))
      (tcReachC cands (fun a b => decide (b ∈ adjOf tbl a)) (ss.map (evalT H P env)))
  | .count t xs φ, env, ρ =>
    decide (evalT H P env t = .num ((tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env).countP
      (fun a => evalIx H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
  | .sum t xs u φ, env, ρ =>
    decide (evalT H P env t = .int (sumI ((tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env).map
      (fun a => if evalIx H D N S P φ (bindL env (xs.map Prod.fst) a) ρ
        then (evalT H P (bindL env (xs.map Prod.fst) a) u).toInt else 0))))
  | .argRel i ts, env, _ => atomIn (ts.map (evalT H P env)) (argRel P i)
  | .letSum y xs u φ ψ, env, ρ =>
    evalIx H D N S P ψ (setE env y (sumOf H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env)
      (xs.map Prod.fst) env u (fun a => evalIx H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    evalIx H D N S P ψ (setE env y (catOf H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env)
      (xs.map Prod.fst) env k u (fun a => evalIx H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ

/-- `letEnv` with the indexed evaluator. -/
def letEnvIx (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → (Nat → Val)
  | .letSum y xs u φ ψ, env, ρ =>
    letEnvIx H D N S P ψ (setE env y (sumOf H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env)
      (xs.map Prod.fst) env u (fun a => evalIx H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    letEnvIx H D N S P ψ (setE env y (catOf H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env)
      (xs.map Prod.fst) env k u (fun a => evalIx H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | _, env, _ => env

/-- Sentence satisfaction, indexed. -/
def evalIxS (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) : Bool :=
  let D := dom φ [] S P
  evalIx H D (numBound D φ) S P φ env0 ρ0

/-- Query answer, indexed. -/
def evalQIx (H : Str → Str) (q : Query) (S : Struct) (P : Params) : List (List Val) :=
  let D := dom q.φ q.out S P
  let N := numBound D q.φ
  (((tuplesG H D N S P ρ0 q.φ (q.xs.map Prod.fst) (q.xs.map Prod.snd) env0).filter
      (fun a => evalIx H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).map
    (fun a => q.out.map (evalT H P (letEnvIx H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)))).filter noBot

/-! ## Assignment lemmas -/

theorem setE_ne {env : Nat → Val} {x y : Nat} {v : Val} (h : y ≠ x) : setE env x v y = env y := by
  simp [setE, h]

theorem setE_same {env : Nat → Val} {x : Nat} {v : Val} : setE env x v x = v := by
  simp [setE]

theorem bindL_off : ∀ (e : Nat → Val) (ns : List Nat) (a : List Val) (y : Nat), y ∉ ns →
    bindL e ns a y = e y
  | e, [], a, y, _ => by cases a <;> rfl
  | e, x :: ns, [], y, _ => rfl
  | e, x :: ns, v :: a, y, h => by
    simp only [List.mem_cons, not_or] at h
    show bindL (setE e x v) ns a y = e y
    rw [bindL_off _ ns a y h.2, setE_ne h.1]

theorem evalT_congr (H : Str → Str) (P : Params) :
    ∀ (t : Term) (e e' : Nat → Val), (∀ y ∈ t.vars, e' y = e y) → evalT H P e' t = evalT H P e t := by
  intro t
  induction t with
  | var x => intro e e' h; exact h x (by simp [Term.vars])
  | const v => intro e e' h; rfl
  | arg i => intro e e' h; rfl
  | mint j xs =>
    intro e e' h
    simp only [evalT]
    congr 1
    exact List.map_congr_left (fun y hy => h y (by simpa [Term.vars] using hy))
  | principal => intro e e' h; rfl
  | add a b iha ihb =>
    intro e e' h; simp only [evalT]
    rw [iha e e' (fun y hy => h y (by simp [Term.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term.vars, hy]))]
  | sub a b iha ihb =>
    intro e e' h; simp only [evalT]
    rw [iha e e' (fun y hy => h y (by simp [Term.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term.vars, hy]))]
  | mul a b iha ihb =>
    intro e e' h; simp only [evalT]
    rw [iha e e' (fun y hy => h y (by simp [Term.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term.vars, hy]))]
  | cat a b iha ihb =>
    intro e e' h; simp only [evalT]
    rw [iha e e' (fun y hy => h y (by simp [Term.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term.vars, hy]))]
  | len a iha =>
    intro e e' h; simp only [evalT]; rw [iha e e' (fun y hy => h y (by simp [Term.vars, hy]))]
  | ser a iha =>
    intro e e' h; simp only [evalT]; rw [iha e e' (fun y hy => h y (by simp [Term.vars, hy]))]
  | hash a iha =>
    intro e e' h; simp only [evalT]; rw [iha e e' (fun y hy => h y (by simp [Term.vars, hy]))]

/-! ## Guard soundness -/

theorem varPos_get : ∀ (x : Nat) (ts : List Term) (i : Nat), varPos x ts = some i → ts[i]? = some (.var x)
  | x, [], i, h => by simp [varPos] at h
  | x, .var y :: ts, i, h => by
    simp only [varPos] at h
    split at h
    · cases h; simp_all
    · cases i with
      | zero => simp at h
      | succ i =>
        simp only [Option.map_eq_some_iff, Nat.succ.injEq] at h
        obtain ⟨j, hj, rfl⟩ := h
        simpa using varPos_get x ts j hj
  | x, .const _ :: ts, i, h | x, .arg _ :: ts, i, h | x, .mint _ _ :: ts, i, h
  | x, .principal :: ts, i, h | x, .add _ _ :: ts, i, h | x, .sub _ _ :: ts, i, h
  | x, .len _ :: ts, i, h | x, .mul _ _ :: ts, i, h | x, .cat _ _ :: ts, i, h
  | x, .ser _ :: ts, i, h | x, .hash _ :: ts, i, h => by
    simp only [varPos] at h
    cases i with
    | zero => simp at h
    | succ i =>
      simp only [Option.map_eq_some_iff, Nat.succ.injEq] at h
      obtain ⟨j, hj, rfl⟩ := h
      simpa using varPos_get x ts j hj

theorem rowOK_sound (H : Str → Str) (P : Params) (avoid : List Nat) (env env' : Nat → Val)
    (hag : ∀ y, y ∉ avoid → env' y = env y) :
    ∀ ts : List Term, rowOK (ts.map (keyOf H P avoid env)) (ts.map (evalT H P env')) = true
  | [] => rfl
  | t :: ts => by
    have ih := rowOK_sound H P avoid env env' hag ts
    simp only [List.map_cons, keyOf]
    split
    · exact ih
    · rename_i hn
      simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ih⟩
      apply evalT_congr
      intro y hy
      apply hag
      intro hya
      apply hn
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨y, hy, hya⟩

theorem atomG_sound (H : Str → Str) (P : Params) (avoid : List Nat) (env env' : Nat → Val) (x : Nat)
    (ts : List Term) (R : List (List Val)) (C : List Val)
    (hag : ∀ y, y ∉ avoid → env' y = env y)
    (hg : atomG H P avoid env x ts R = some C) (ha : atomIn (ts.map (evalT H P env')) R = true) :
    env' x ∈ C := by
  simp only [atomG, Option.map_eq_some_iff] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  simp only [atomIn, Bool.and_eq_true, decide_eq_true_eq] at ha
  rw [List.mem_filterMap]
  refine ⟨ts.map (evalT H P env'), ?_, ?_⟩
  · rw [List.mem_filter]; exact ⟨ha.2, rowOK_sound H P avoid env env' hag ts⟩
  · rw [List.getElem?_map, varPos_get x ts i hi]; rfl

section Sound
variable (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params)

theorem gd_sound (ρ : Nat → List (List Val)) (x : Nat) :
    ∀ (φ : Formula) (pol : Bool) (bs : List Nat) (env env' : Nat → Val) (C : List Val),
      gd H S P ρ pol bs env x φ = some C → (∀ y, y ∉ x :: bs → env' y = env y) →
      evalD H D N S P φ env' ρ = pol → env' x ∈ C := by
  intro φ
  induction φ with
  | rel r ts =>
    intro pol bs env env' C hg hag he
    cases pol with
    | false => simp [gd] at hg
    | true => exact atomG_sound H P _ env env' x ts _ C hag hg he
  | wit j ts =>
    intro pol bs env env' C hg hag he
    cases pol with
    | false => simp [gd] at hg
    | true => exact atomG_sound H P _ env env' x ts _ C hag hg he
  | xrel X ts =>
    intro pol bs env env' C hg hag he
    cases pol with
    | false => simp [gd] at hg
    | true => exact atomG_sound H P _ env env' x ts _ C hag hg he
  | argRel i ts =>
    intro pol bs env env' C hg hag he
    cases pol with
    | false => simp [gd] at hg
    | true => exact atomG_sound H P _ env env' x ts _ C hag hg he
  | eq a b => intro pol bs env env' C hg; cases pol <;> simp [gd] at hg
  | lt a b => intro pol bs env env' C hg; cases pol <;> simp [gd] at hg
  | invk o => intro pol bs env env' C hg; cases pol <;> simp [gd] at hg
  | invkBot => intro pol bs env env' C hg; cases pol <;> simp [gd] at hg
  | ifp X xs φ ts _ => intro pol bs env env' C hg; cases pol <;> simp [gd] at hg
  | tc xs ys φ ss ts _ => intro pol bs env env' C hg; cases pol <;> simp [gd] at hg
  | count t xs φ _ => intro pol bs env env' C hg; cases pol <;> simp [gd] at hg
  | sum t xs u φ _ => intro pol bs env env' C hg; cases pol <;> simp [gd] at hg
  | neg φ ih =>
    intro pol bs env env' C hg hag he
    have hg' : gd H S P ρ (!pol) bs env x φ = some C := by cases pol <;> simpa [gd] using hg
    apply ih (!pol) bs env env' C hg' hag
    simp only [evalD] at he
    cases h : evalD H D N S P φ env' ρ <;> simp_all
  | conj φ ψ ihφ ihψ =>
    intro pol bs env env' C hg hag he
    simp only [evalD] at he
    cases pol with
    | true =>
      simp only [gd] at hg
      simp only [Bool.and_eq_true] at he
      cases h1 : gd H S P ρ true bs env x φ with
      | some c =>
        rw [h1] at hg; simp only [orElse, Option.some.injEq] at hg; subst hg
        exact ihφ true bs env env' c h1 hag he.1
      | none =>
        rw [h1] at hg; simp only [orElse] at hg
        exact ihψ true bs env env' C hg hag he.2
    | false =>
      simp only [gd] at hg
      cases h1 : gd H S P ρ false bs env x φ <;> cases h2 : gd H S P ρ false bs env x ψ <;>
        rw [h1, h2] at hg <;> simp only [both, reduceCtorEq, Option.some.injEq] at hg
      subst hg
      rename_i c d
      rw [List.mem_append]
      cases h3 : evalD H D N S P φ env' ρ
      · exact Or.inl (ihφ false bs env env' c h1 hag h3)
      · rw [h3, Bool.true_and] at he
        exact Or.inr (ihψ false bs env env' d h2 hag he)
  | disj φ ψ ihφ ihψ =>
    intro pol bs env env' C hg hag he
    simp only [evalD] at he
    cases pol with
    | false =>
      simp only [gd] at hg
      simp only [Bool.or_eq_false_iff] at he
      cases h1 : gd H S P ρ false bs env x φ with
      | some c =>
        rw [h1] at hg; simp only [orElse, Option.some.injEq] at hg; subst hg
        exact ihφ false bs env env' c h1 hag he.1
      | none =>
        rw [h1] at hg; simp only [orElse] at hg
        exact ihψ false bs env env' C hg hag he.2
    | true =>
      simp only [gd] at hg
      cases h1 : gd H S P ρ true bs env x φ <;> cases h2 : gd H S P ρ true bs env x ψ <;>
        rw [h1, h2] at hg <;> simp only [both, reduceCtorEq, Option.some.injEq] at hg
      subst hg
      rename_i c d
      rw [List.mem_append]
      cases h3 : evalD H D N S P φ env' ρ
      · rw [h3, Bool.false_or] at he
        exact Or.inr (ihψ true bs env env' d h2 hag he)
      · exact Or.inl (ihφ true bs env env' c h1 hag h3)
  | ex y s φ ih =>
    intro pol bs env env' C hg hag he
    cases pol with
    | false => simp [gd] at hg
    | true =>
      simp only [gd] at hg
      split at hg
      · simp at hg
      · rename_i hyx
        simp only [evalD, List.any_eq_true] at he
        obtain ⟨w, _, hw⟩ := he
        have := ih true (y :: bs) env (setE env' y w) C hg (by
          intro z hz
          simp only [List.mem_cons, not_or] at hz
          rw [setE_ne hz.2.1]; exact hag z (by simp [hz.1, hz.2.2])) hw
        rwa [setE_ne (Ne.symm hyx)] at this
  | all y s φ ih =>
    intro pol bs env env' C hg hag he
    cases pol with
    | true => simp [gd] at hg
    | false =>
      simp only [gd] at hg
      split at hg
      · simp at hg
      · rename_i hyx
        simp only [evalD, List.all_eq_false, Bool.not_eq_true] at he
        obtain ⟨w, _, hw⟩ := he
        have := ih false (y :: bs) env (setE env' y w) C hg (by
          intro z hz
          simp only [List.mem_cons, not_or] at hz
          rw [setE_ne hz.2.1]; exact hag z (by simp [hz.1, hz.2.2])) hw
        rwa [setE_ne (Ne.symm hyx)] at this
  | letSum y xs u φ ψ _ ihψ =>
    intro pol bs env env' C hg hag he
    have hg' : (if y = x then none else gd H S P ρ pol (y :: bs) env x ψ) = some C := by
      cases pol <;> simpa [gd] using hg
    split at hg'
    · simp at hg'
    · rename_i hyx
      simp only [evalD] at he
      have := ihψ pol (y :: bs) env _ C hg' (by
          intro z hz
          simp only [List.mem_cons, not_or] at hz
          rw [setE_ne hz.2.1]; exact hag z (by simp [hz.1, hz.2.2])) he
      rwa [setE_ne (Ne.symm hyx)] at this
  | letCat y xs k u φ ψ _ ihψ =>
    intro pol bs env env' C hg hag he
    have hg' : (if y = x then none else gd H S P ρ pol (y :: bs) env x ψ) = some C := by
      cases pol <;> simpa [gd] using hg
    split at hg'
    · simp at hg'
    · rename_i hyx
      simp only [evalD] at he
      have := ihψ pol (y :: bs) env _ C hg' (by
          intro z hz
          simp only [List.mem_cons, not_or] at hz
          rw [setE_ne hz.2.1]; exact hag z (by simp [hz.1, hz.2.2])) he
      rwa [setE_ne (Ne.symm hyx)] at this

/-! ## Guarded enumeration is exact on satisfying assignments -/

theorem any_domG (s : Srt) (g : Option (List Val)) (f : Val → Bool)
    (hg : ∀ C, g = some C → ∀ v, f v = true → v ∈ C) :
    (domG D N s g).any f = (domS D N s).any f := by
  cases g with
  | none => rfl
  | some C =>
    simp only [domG, List.any_filter]
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, _, hf⟩; exact ⟨v, hv, hf⟩
    · rintro ⟨v, hv, hf⟩; exact ⟨v, hv, hg C rfl v hf, hf⟩

theorem all_domG (s : Srt) (g : Option (List Val)) (f : Val → Bool)
    (hg : ∀ C, g = some C → ∀ v, f v = false → v ∈ C) :
    (domG D N s g).all f = (domS D N s).all f := by
  cases g with
  | none => rfl
  | some C =>
    simp only [domG, List.all_filter]
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro h v hv
      rcases h v hv with h1 | h1
      · cases hf : f v
        · exact absurd (hg C rfl v hf) h1
        · rfl
      · exact h1
    · intro h v hv; exact Or.inr (h v hv)

theorem flatMap_filter_nil {α β : Type} (l : List α) (q : α → Bool) (G : α → List β)
    (h : ∀ v ∈ l, q v = false → G v = []) : (l.filter q).flatMap G = l.flatMap G := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    simp only [List.filter_cons]
    cases hq : q a
    · simp only [Bool.false_eq_true, ite_false, List.flatMap_cons]
      rw [h a (List.mem_cons_self) hq, List.nil_append, ih']
    · simp only [ite_true, List.flatMap_cons, ih']

theorem tuplesG_filter (ρ : Nat → List (List Val)) (φ : Formula) :
    ∀ (ns : List Nat) (ss : List Srt) (env : Nat → Val),
      (tuplesG H D N S P ρ φ ns ss env).filter (fun a => evalD H D N S P φ (bindL env ns a) ρ) =
        (tuples D N ss).filter (fun a => evalD H D N S P φ (bindL env ns a) ρ)
  | [], ss, env => rfl
  | x :: ns, [], env => rfl
  | x :: ns, s :: ss, env => by
    simp only [tuplesG, tuples, List.filter_flatMap, List.filter_map]
    have hstep : ∀ v, (List.filter ((fun a => evalD H D N S P φ (bindL env (x :: ns) a) ρ) ∘ (v :: ·))
        (tuplesG H D N S P ρ φ ns ss (setE env x v))) =
        List.filter ((fun a => evalD H D N S P φ (bindL env (x :: ns) a) ρ) ∘ (v :: ·)) (tuples D N ss) :=
      fun v => tuplesG_filter ρ φ ns ss (setE env x v)
    simp only [hstep]
    generalize hg : (if x ∈ ns then none else gd H S P ρ true ns env x φ) = g
    cases g with
    | none => rfl
    | some C =>
      simp only [domG]
      apply flatMap_filter_nil
      intro v _ hq
      simp only [decide_eq_false_iff_not] at hq
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro a _ hsat
      apply hq
      split at hg
      · simp at hg
      · rename_i hxn
        have hs := gd_sound H D N S P ρ x φ true ns env (bindL (setE env x v) ns a) C hg (by
          intro z hz
          simp only [List.mem_cons, not_or] at hz
          rw [bindL_off _ ns a z hz.2, setE_ne hz.1]) hsat
        rwa [bindL_off _ ns a x hxn, setE_same] at hs

/-! ## The memoised TC is the same closure -/

theorem ifpIter_congr (cands : List (List Val)) (step step' : List (List Val) → List Val → Bool)
    (h : ∀ X b, X ⊆ cands → b ∈ cands → step X b = step' X b) :
    ∀ n X, X ⊆ cands → ifpIter cands step n X = ifpIter cands step' n X
  | 0, X, _ => rfl
  | n + 1, X, hX => by
    have hf : cands.filter (fun a => !decide (a ∈ X) && step X a) =
        cands.filter (fun a => !decide (a ∈ X) && step' X a) :=
      List.filter_congr (fun b hb => by rw [h X b hX hb])
    simp only [ifpIter, hf]
    split
    · rfl
    · congr 1
      apply ifpIter_congr cands step step' h n
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hX hb
      · exact (List.mem_filter.1 hb).1

theorem ifpLoop_congr (cands : List (List Val)) (step step' : List (List Val) → List Val → Bool)
    (h : ∀ X b, X ⊆ cands → b ∈ cands → step X b = step' X b) :
    ifpLoop cands step = ifpLoop cands step' := by
  simp only [ifpLoop, ifpStages]
  rw [ifpIter_congr cands step step' h _ [] (by simp)]

theorem tcReachC_congr (cands : List (List Val)) (edge edge' : List Val → List Val → Bool)
    (s : List Val) (h : ∀ a b, a ∈ cands → b ∈ cands → edge a b = edge' a b) :
    tcReachC cands edge s = tcReachC cands edge' s := by
  simp only [tcReachC]
  split
  · rename_i hs
    simp only [tcReach]
    apply ifpLoop_congr
    intro X b hX hb
    rw [h s b hs hb]
    congr 1
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨a, ha, h'⟩; exact ⟨a, ha, by rw [← h a b (hX ha) hb]; exact h'⟩
    · rintro ⟨a, ha, h'⟩; exact ⟨a, ha, by rw [h a b (hX ha) hb]; exact h'⟩
  · rfl

theorem adjOf_table (cands : List (List Val)) (F : List Val → List (List Val)) (a : List Val)
    (ha : a ∈ cands) : adjOf (cands.map (fun a' => (a', F a'))) a = F a := by
  simp only [adjOf]
  cases hf : (cands.map (fun a' => (a', F a'))).find? (fun p => decide (p.1 = a)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf (a, F a) (List.mem_map.2 ⟨a, ha, rfl⟩))
  | some p =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    obtain ⟨a', _, rfl⟩ := List.mem_map.1 h2
    simp only at h1; subst h1
    rfl

/-! ## Main theorems -/

theorem sumI_ite (l : List (List Val)) (p : List Val → Bool) (g : List Val → Int) :
    sumI (l.map (fun a => if p a then g a else 0)) = sumI ((l.filter p).map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p a <;> simp [sumI, ih]

theorem sumOf_tuplesG (ρ : Nat → List (List Val)) (φ : Formula) (xs : List (Nat × Srt))
    (env : Nat → Val) (u : Term) :
    sumOf H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env) (xs.map Prod.fst) env u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ) =
    sumOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ) := by
  simp only [sumOf, sumI_ite, tuplesG_filter]

theorem catOf_tuplesG (ρ : Nat → List (List Val)) (φ : Formula) (xs : List (Nat × Srt))
    (env : Nat → Val) (k u : Term) :
    catOf H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env) (xs.map Prod.fst) env k u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ) =
    catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ) := by
  simp only [catOf, tuplesG_filter]

/-- **E1 main theorem.** The indexed evaluator equals `C5.evalD`, for every formula,
assignment, relation assignment, domain, bound, structure, parameters and `H`. -/
theorem evalIx_eq_evalD : ∀ (φ : Formula) (env : Nat → Val) (ρ : Nat → List (List Val)),
    evalIx H D N S P φ env ρ = evalD H D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel => intro env ρ; rfl
  | wit => intro env ρ; rfl
  | xrel => intro env ρ; rfl
  | eq => intro env ρ; rfl
  | lt => intro env ρ; rfl
  | invk => intro env ρ; rfl
  | invkBot => intro env ρ; rfl
  | argRel => intro env ρ; rfl
  | neg φ ih => intro env ρ; simp only [evalIx, evalD, ih]
  | conj φ ψ ih1 ih2 => intro env ρ; simp only [evalIx, evalD, ih1, ih2]
  | disj φ ψ ih1 ih2 => intro env ρ; simp only [evalIx, evalD, ih1, ih2]
  | ex x s φ ih =>
    intro env ρ
    simp only [evalIx, evalD, ih]
    apply any_domG
    intro C hC v hv
    exact gd_sound H D N S P ρ x φ true [] env (setE env x v) C hC
      (fun y hy => setE_ne (by simpa using hy)) hv |> fun h => by rwa [setE_same] at h
  | all x s φ ih =>
    intro env ρ
    simp only [evalIx, evalD, ih]
    apply all_domG
    intro C hC v hv
    exact gd_sound H D N S P ρ x φ false [] env (setE env x v) C hC
      (fun y hy => setE_ne (by simpa using hy)) hv |> fun h => by rwa [setE_same] at h
  | ifp X xs φ ts ih => intro env ρ; simp only [evalIx, evalD, ih]
  | tc xs ys φ ss ts ih =>
    intro env ρ
    simp only [evalIx, evalD, ih]
    congr 1
    apply tcReachC_congr
    intro a b ha hb
    rw [adjOf_table _ _ a ha, tuplesG_filter]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, List.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
  | count t xs φ ih =>
    intro env ρ
    simp only [evalIx, evalD, ih]
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, tuplesG_filter]
  | sum t xs u φ ih =>
    intro env ρ
    simp only [evalIx, evalD, ih]
    rw [sumI_ite, sumI_ite, tuplesG_filter]
  | letSum y xs u φ ψ ih1 ih2 =>
    intro env ρ
    simp only [evalIx, evalD, ih1, ih2, sumOf_tuplesG]
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro env ρ
    simp only [evalIx, evalD, ih1, ih2, catOf_tuplesG]

theorem letEnvIx_eq_letEnv : ∀ (φ : Formula) (env : Nat → Val) (ρ : Nat → List (List Val)),
    letEnvIx H D N S P φ env ρ = letEnv H D N S P φ env ρ := by
  intro φ
  induction φ with
  | letSum y xs u φ ψ _ ih2 =>
    intro env ρ
    simp only [letEnvIx, letEnv, evalIx_eq_evalD, sumOf_tuplesG, ih2]
  | letCat y xs k u φ ψ _ ih2 =>
    intro env ρ
    simp only [letEnvIx, letEnv, evalIx_eq_evalD, catOf_tuplesG, ih2]
  | _ => intro env ρ; rfl

end Sound

/-- **Sentences.** -/
theorem evalIxS_eq_eval (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) :
    evalIxS H φ S P = eval H φ S P := by
  simp only [evalIxS, eval, evalIx_eq_evalD]

/-- **Queries** (equal as lists, so in the same order). -/
theorem evalQIx_eq_evalQ (H : Str → Str) (q : Query) (S : Struct) (P : Params) :
    evalQIx H q S P = evalQ H q S P := by
  simp only [evalQIx, evalQ, evalIx_eq_evalD, letEnvIx_eq_letEnv]
  rw [tuplesG_filter]

end Quintessence.C5.Ix
