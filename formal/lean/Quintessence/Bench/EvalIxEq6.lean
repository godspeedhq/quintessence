import Quintessence.C6.L6

/-!
# Bench: E1 with equality guards (`evalQE6`), provably equal to `evalQ6`

Status: **Machine-checked** (no `sorry`, no added axiom, no `native_decide`). A copy of
`C6/EvalIx6.lean` (E1 on L₆, `evalQIx6`) with one change: the guard function `gd` also reads
**equality atoms** at positive polarity (`eqG`):
* `x = t` or `t = x` with `t` fixed by the current assignment (no variable of `x :: bs`)
  guards `x` to the single value of `t`;
* an equality with both sides fixed that is **false** guards every variable to `[]` (so a
  conjunct such as a case tag `tag = 5`, once `tag` is bound, prunes the other disjuncts).
Soundness is `eqG_sound`; every other proof is E1's, unchanged. The original file is not
touched. Renamed: `evalIx6 → evalE6`, `evalQIx6 → evalQE6`, `evalIxS6 → evalSE6`,
`letEnvIx6 → letEnvE6`.

Main results (no hypotheses):
* `evalE6_eq_evalD6 : evalE6 H D N S P φ env ρ = evalD6 H D N S P φ env ρ`;
* **`evalQE6_eq_evalQ6 : evalQE6 H q S P = evalQ6 H q S P`** (as lists: same order).

Why: E1's guards come from relation atoms only, so in a query whose output variables are
bound by equalities (V4-I6's `readQ`: the tag and the unused components are constants), E1
enumerates every output variable over all of `D`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.Bench.IxEq

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop ifpIter
  ifpStages tcReach atomIn noBot sumI env0 ρ0 ltV)
open Quintessence.C48 (tcReachC)
open Quintessence.C5 (Params witRel argRel)
open Quintessence.C6

/-! ## Guards -/

/-- Position of the term `var x` in an argument list. -/
def varPos (x : Nat) : List Term6 → Option Nat
  | [] => none
  | .var y :: ts => if y = x then some 0 else (varPos x ts).map Nat.succ
  | _ :: ts => (varPos x ts).map Nat.succ

/-- The value of an argument term, if it mentions no variable of `avoid` (so it is fixed
by the current assignment while the variables of `avoid` range). -/
def keyOf (H : Str → Str) (P : Params) (avoid : List Nat) (env : Nat → Val) (t : Term6) :
    Option Val :=
  if t.vars.any (fun y => decide (y ∈ avoid)) then none else some (evalT6 H P env t)

/-- A row agrees with the known argument values. -/
def rowOK : List (Option Val) → List Val → Bool
  | [], _ => true
  | none :: ks, _ :: r => rowOK ks r
  | some k :: ks, v :: r => decide (v = k) && rowOK ks r
  | _ :: _, [] => false

/-- Guard from one relation atom `R(t̄)` for the variable `x`: the `x`-column of the rows of
`R` that agree with the ground arguments. -/
def atomG (H : Str → Str) (P : Params) (avoid : List Nat) (env : Nat → Val) (x : Nat)
    (ts : List Term6) (R : List (List Val)) : Option (List Val) :=
  (varPos x ts).map (fun i => (R.filter (rowOK (ts.map (keyOf H P avoid env)))).filterMap (·[i]?))

/-- Guard from an equality atom (positive polarity). -/
def eqG (H : Str → Str) (P : Params) (avoid : List Nat) (env : Nat → Val) (x : Nat)
    (a b : Term6) : Option (List Val) :=
  match keyOf H P avoid env a, keyOf H P avoid env b with
  | some va, some vb => if (!va.isBot && !vb.isBot && decide (va = vb)) = true then none else some []
  | none, some vb => if a = .var x then some [vb] else none
  | some va, none => if b = .var x then some [va] else none
  | none, none => none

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
    Bool → List Nat → (Nat → Val) → Nat → Formula6 → Option (List Val)
  | true, bs, env, x, .rel r ts => atomG H P (x :: bs) env x ts (S r)
  | true, bs, env, x, .wit j ts => atomG H P (x :: bs) env x ts (witRel P j)
  | true, bs, env, x, .xrel X ts => atomG H P (x :: bs) env x ts (ρ X)
  | true, bs, env, x, .argRel i ts => atomG H P (x :: bs) env x ts (argRel P i)
  | true, bs, env, x, .eq a b => eqG H P (x :: bs) env x a b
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
    (ρ : Nat → List (List Val)) (φ : Formula6) : List Nat → List Srt → (Nat → Val) → List (List Val)
  | [], ss, _ => tuples D N ss
  | _ :: _, [], _ => [[]]
  | x :: ns, s :: ss, env =>
    (domG D N s (if x ∈ ns then none else gd H S P ρ true ns env x φ)).flatMap
      (fun v => (tuplesG H D N S P ρ φ ns ss (setE env x v)).map (v :: ·))

/-- Successor lookup in the memo table. -/
def adjOf (tbl : List (List Val × List (List Val))) (a : List Val) : List (List Val) :=
  ((tbl.find? (fun p => decide (p.1 = a))).map Prod.snd).getD []

/-! ## The indexed evaluator -/

def evalE6 (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula6 → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => atomIn (ts.map (evalT6 H P env)) (S r)
  | .wit j ts, env, _ => atomIn (ts.map (evalT6 H P env)) (witRel P j)
  | .xrel X ts, env, ρ => atomIn (ts.map (evalT6 H P env)) (ρ X)
  | .eq a b, env, _ =>
    !(evalT6 H P env a).isBot && !(evalT6 H P env b).isBot && decide (evalT6 H P env a = evalT6 H P env b)
  | .lt a b, env, _ => ltV (evalT6 H P env a) (evalT6 H P env b)
  | .invk o, _, _ => decide (P.invoked = some o)
  | .invkBot, _, _ => decide (P.invoked = none)
  | .neg φ, env, ρ => !evalE6 H D N S P φ env ρ
  | .conj φ ψ, env, ρ => evalE6 H D N S P φ env ρ && evalE6 H D N S P ψ env ρ
  | .disj φ ψ, env, ρ => evalE6 H D N S P φ env ρ || evalE6 H D N S P ψ env ρ
  | .ex x s φ, env, ρ =>
    (domG D N s (gd H S P ρ true [] env x φ)).any (fun v => evalE6 H D N S P φ (setE env x v) ρ)
  | .all x s φ, env, ρ =>
    (domG D N s (gd H S P ρ false [] env x φ)).all (fun v => evalE6 H D N S P φ (setE env x v) ρ)
  | .ifp X xs φ ts, env, ρ =>
    atomIn (ts.map (evalT6 H P env))
      (ifpLoop (tuples D N (xs.map Prod.snd))
        (fun R a => evalE6 H D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)))
  | .tc xs ys φ ss ts, env, ρ =>
    let cands := tuples D N (xs.map Prod.snd)
    let tbl := cands.map (fun a' =>
      (a', (tuplesG H D N S P ρ φ (ys.map Prod.fst) (xs.map Prod.snd) (bindL env (xs.map Prod.fst) a')).filter
        (fun b' => evalE6 H D N S P φ (bindL (bindL env (xs.map Prod.fst) a') (ys.map Prod.fst) b') ρ)))
    atomIn (ts.map (evalT6 H P env))
      (tcReachC cands (fun a b => decide (b ∈ adjOf tbl a)) (ss.map (evalT6 H P env)))
  | .count t xs φ, env, ρ =>
    decide (evalT6 H P env t = .num ((tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env).countP
      (fun a => evalE6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
  | .sum t xs u φ, env, ρ =>
    decide (evalT6 H P env t = .int (sumI ((tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env).map
      (fun a => if evalE6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ
        then (evalT6 H P (bindL env (xs.map Prod.fst) a) u).toInt else 0))))
  | .argRel i ts, env, _ => atomIn (ts.map (evalT6 H P env)) (argRel P i)
  | .letSum y xs u φ ψ, env, ρ =>
    evalE6 H D N S P ψ (setE env y (sumOf6 H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env)
      (xs.map Prod.fst) env u (fun a => evalE6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    evalE6 H D N S P ψ (setE env y (catOf6 H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env)
      (xs.map Prod.fst) env k u (fun a => evalE6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ

/-- `letEnv6` with the indexed evaluator. -/
def letEnvE6 (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula6 → (Nat → Val) → (Nat → List (List Val)) → (Nat → Val)
  | .letSum y xs u φ ψ, env, ρ =>
    letEnvE6 H D N S P ψ (setE env y (sumOf6 H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env)
      (xs.map Prod.fst) env u (fun a => evalE6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    letEnvE6 H D N S P ψ (setE env y (catOf6 H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env)
      (xs.map Prod.fst) env k u (fun a => evalE6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | _, env, _ => env

/-- Sentence satisfaction, indexed. -/
def evalSE6 (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) : Bool :=
  let D := dom6 φ [] S P
  evalE6 H D (numBound6 D φ) S P φ env0 ρ0

/-- Query6 answer, indexed. -/
def evalQE6 (H : Str → Str) (q : Query6) (S : Struct) (P : Params) : List (List Val) :=
  let D := dom6 q.φ q.out S P
  let N := numBound6 D q.φ
  (((tuplesG H D N S P ρ0 q.φ (q.xs.map Prod.fst) (q.xs.map Prod.snd) env0).filter
      (fun a => evalE6 H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).map
    (fun a => q.out.map (evalT6 H P (letEnvE6 H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)))).filter noBot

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
    ∀ (t : Term6) (e e' : Nat → Val), (∀ y ∈ t.vars, e' y = e y) → evalT6 H P e' t = evalT6 H P e t := by
  intro t
  induction t with
  | var x => intro e e' h; exact h x (by simp [Term6.vars])
  | const v => intro e e' h; rfl
  | arg i => intro e e' h; rfl
  | mint j xs =>
    intro e e' h
    simp only [evalT6]
    congr 1
    exact List.map_congr_left (fun y hy => h y (by simpa [Term6.vars] using hy))
  | principal => intro e e' h; rfl
  | add a b iha ihb =>
    intro e e' h; simp only [evalT6]
    rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term6.vars, hy]))]
  | sub a b iha ihb =>
    intro e e' h; simp only [evalT6]
    rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term6.vars, hy]))]
  | mul a b iha ihb =>
    intro e e' h; simp only [evalT6]
    rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term6.vars, hy]))]
  | cat a b iha ihb =>
    intro e e' h; simp only [evalT6]
    rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term6.vars, hy]))]
  | len a iha =>
    intro e e' h; simp only [evalT6]; rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy]))]
  | ser a iha =>
    intro e e' h; simp only [evalT6]; rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy]))]
  | hash a iha =>
    intro e e' h; simp only [evalT6]; rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy]))]
  | div a b iha ihb =>
    intro e e' h; simp only [evalT6]
    rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term6.vars, hy]))]
  | mod a b iha ihb =>
    intro e e' h; simp only [evalT6]
    rw [iha e e' (fun y hy => h y (by simp [Term6.vars, hy])), ihb e e' (fun y hy => h y (by simp [Term6.vars, hy]))]

/-! ## Guard soundness -/

theorem varPos_get : ∀ (x : Nat) (ts : List Term6) (i : Nat), varPos x ts = some i → ts[i]? = some (.var x)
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
  | x, .ser _ :: ts, i, h | x, .hash _ :: ts, i, h | x, .div _ _ :: ts, i, h | x, .mod _ _ :: ts, i, h => by
    simp only [varPos] at h
    cases i with
    | zero => simp at h
    | succ i =>
      simp only [Option.map_eq_some_iff, Nat.succ.injEq] at h
      obtain ⟨j, hj, rfl⟩ := h
      simpa using varPos_get x ts j hj

theorem rowOK_sound (H : Str → Str) (P : Params) (avoid : List Nat) (env env' : Nat → Val)
    (hag : ∀ y, y ∉ avoid → env' y = env y) :
    ∀ ts : List Term6, rowOK (ts.map (keyOf H P avoid env)) (ts.map (evalT6 H P env')) = true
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
    (ts : List Term6) (R : List (List Val)) (C : List Val)
    (hag : ∀ y, y ∉ avoid → env' y = env y)
    (hg : atomG H P avoid env x ts R = some C) (ha : atomIn (ts.map (evalT6 H P env')) R = true) :
    env' x ∈ C := by
  simp only [atomG, Option.map_eq_some_iff] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  simp only [atomIn, Bool.and_eq_true, decide_eq_true_eq] at ha
  rw [List.mem_filterMap]
  refine ⟨ts.map (evalT6 H P env'), ?_, ?_⟩
  · rw [List.mem_filter]; exact ⟨ha.2, rowOK_sound H P avoid env env' hag ts⟩
  · rw [List.getElem?_map, varPos_get x ts i hi]; rfl

section Sound
variable (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params)

theorem keyOf_spec (avoid : List Nat) (env env' : Nat → Val)
    (hag : ∀ y, y ∉ avoid → env' y = env y) (t : Term6) (v : Val)
    (h : keyOf H P avoid env t = some v) : evalT6 H P env' t = v := by
  unfold keyOf at h
  split at h
  · cases h
  · rename_i hn
    cases h
    apply evalT_congr
    intro y hy
    apply hag
    intro hya
    apply hn
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨y, hy, hya⟩

theorem eqG_sound (ρ : Nat → List (List Val)) (avoid : List Nat) (env env' : Nat → Val) (x : Nat)
    (a b : Term6) (C : List Val) (hag : ∀ y, y ∉ avoid → env' y = env y)
    (hg : eqG H P avoid env x a b = some C) (he : evalD6 H D N S P (.eq a b) env' ρ = true) :
    env' x ∈ C := by
  simp only [evalD6] at he
  have heq : evalT6 H P env' a = evalT6 H P env' b := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he; exact he.2
  unfold eqG at hg
  cases ha : keyOf H P avoid env a with
  | none =>
    cases hb : keyOf H P avoid env b with
    | none => simp only [ha, hb] at hg; simp at hg
    | some vb =>
      simp only [ha, hb] at hg
      by_cases hax : a = .var x
      · rw [if_pos hax] at hg
        cases hg
        have h2 := keyOf_spec H P avoid env env' hag b vb hb
        rw [hax] at heq
        have h3 : env' x = vb := (show evalT6 H P env' (.var x) = vb by rw [heq, h2])
        simp [h3]
      · rw [if_neg hax] at hg; simp at hg
  | some va =>
    cases hb : keyOf H P avoid env b with
    | none =>
      simp only [ha, hb] at hg
      by_cases hbx : b = .var x
      · rw [if_pos hbx] at hg
        cases hg
        have h1 := keyOf_spec H P avoid env env' hag a va ha
        rw [hbx] at heq
        have h3 : env' x = va := (show evalT6 H P env' (.var x) = va by rw [← heq, h1])
        simp [h3]
      · rw [if_neg hbx] at hg; simp at hg
    | some vb =>
      simp only [ha, hb] at hg
      have h1 := keyOf_spec H P avoid env env' hag a va ha
      have h2 := keyOf_spec H P avoid env env' hag b vb hb
      rw [h1, h2] at he
      rw [he] at hg
      simp at hg

theorem gd_sound (ρ : Nat → List (List Val)) (x : Nat) :
    ∀ (φ : Formula6) (pol : Bool) (bs : List Nat) (env env' : Nat → Val) (C : List Val),
      gd H S P ρ pol bs env x φ = some C → (∀ y, y ∉ x :: bs → env' y = env y) →
      evalD6 H D N S P φ env' ρ = pol → env' x ∈ C := by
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
  | eq a b =>
    intro pol bs env env' C hg hag he
    cases pol with
    | false => simp [gd] at hg
    | true => exact eqG_sound H D N S P ρ _ env env' x a b C hag hg he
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
    simp only [evalD6] at he
    cases h : evalD6 H D N S P φ env' ρ <;> simp_all
  | conj φ ψ ihφ ihψ =>
    intro pol bs env env' C hg hag he
    simp only [evalD6] at he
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
      cases h3 : evalD6 H D N S P φ env' ρ
      · exact Or.inl (ihφ false bs env env' c h1 hag h3)
      · rw [h3, Bool.true_and] at he
        exact Or.inr (ihψ false bs env env' d h2 hag he)
  | disj φ ψ ihφ ihψ =>
    intro pol bs env env' C hg hag he
    simp only [evalD6] at he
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
      cases h3 : evalD6 H D N S P φ env' ρ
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
        simp only [evalD6, List.any_eq_true] at he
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
        simp only [evalD6, List.all_eq_false, Bool.not_eq_true] at he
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
      simp only [evalD6] at he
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
      simp only [evalD6] at he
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

theorem tuplesG_filter (ρ : Nat → List (List Val)) (φ : Formula6) :
    ∀ (ns : List Nat) (ss : List Srt) (env : Nat → Val),
      (tuplesG H D N S P ρ φ ns ss env).filter (fun a => evalD6 H D N S P φ (bindL env ns a) ρ) =
        (tuples D N ss).filter (fun a => evalD6 H D N S P φ (bindL env ns a) ρ)
  | [], ss, env => rfl
  | x :: ns, [], env => rfl
  | x :: ns, s :: ss, env => by
    simp only [tuplesG, tuples, List.filter_flatMap, List.filter_map]
    have hstep : ∀ v, (List.filter ((fun a => evalD6 H D N S P φ (bindL env (x :: ns) a) ρ) ∘ (v :: ·))
        (tuplesG H D N S P ρ φ ns ss (setE env x v))) =
        List.filter ((fun a => evalD6 H D N S P φ (bindL env (x :: ns) a) ρ) ∘ (v :: ·)) (tuples D N ss) :=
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

theorem sumOf_tuplesG (ρ : Nat → List (List Val)) (φ : Formula6) (xs : List (Nat × Srt))
    (env : Nat → Val) (u : Term6) :
    sumOf6 H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env) (xs.map Prod.fst) env u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ) =
    sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ) := by
  simp only [sumOf6, sumI_ite, tuplesG_filter]

theorem catOf_tuplesG (ρ : Nat → List (List Val)) (φ : Formula6) (xs : List (Nat × Srt))
    (env : Nat → Val) (k u : Term6) :
    catOf6 H P (tuplesG H D N S P ρ φ (xs.map Prod.fst) (xs.map Prod.snd) env) (xs.map Prod.fst) env k u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ) =
    catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ) := by
  simp only [catOf6, tuplesG_filter]

/-- **E1 main theorem.** The indexed evaluator equals `C5.evalD6`, for every formula,
assignment, relation assignment, domain, bound, structure, parameters and `H`. -/
theorem evalE6_eq_evalD6 : ∀ (φ : Formula6) (env : Nat → Val) (ρ : Nat → List (List Val)),
    evalE6 H D N S P φ env ρ = evalD6 H D N S P φ env ρ := by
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
  | neg φ ih => intro env ρ; simp only [evalE6, evalD6, ih]
  | conj φ ψ ih1 ih2 => intro env ρ; simp only [evalE6, evalD6, ih1, ih2]
  | disj φ ψ ih1 ih2 => intro env ρ; simp only [evalE6, evalD6, ih1, ih2]
  | ex x s φ ih =>
    intro env ρ
    simp only [evalE6, evalD6, ih]
    apply any_domG
    intro C hC v hv
    exact gd_sound H D N S P ρ x φ true [] env (setE env x v) C hC
      (fun y hy => setE_ne (by simpa using hy)) hv |> fun h => by rwa [setE_same] at h
  | all x s φ ih =>
    intro env ρ
    simp only [evalE6, evalD6, ih]
    apply all_domG
    intro C hC v hv
    exact gd_sound H D N S P ρ x φ false [] env (setE env x v) C hC
      (fun y hy => setE_ne (by simpa using hy)) hv |> fun h => by rwa [setE_same] at h
  | ifp X xs φ ts ih => intro env ρ; simp only [evalE6, evalD6, ih]
  | tc xs ys φ ss ts ih =>
    intro env ρ
    simp only [evalE6, evalD6, ih]
    congr 1
    apply tcReachC_congr
    intro a b ha hb
    rw [adjOf_table _ _ a ha, tuplesG_filter]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, List.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
  | count t xs φ ih =>
    intro env ρ
    simp only [evalE6, evalD6, ih]
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter, tuplesG_filter]
  | sum t xs u φ ih =>
    intro env ρ
    simp only [evalE6, evalD6, ih]
    rw [sumI_ite, sumI_ite, tuplesG_filter]
  | letSum y xs u φ ψ ih1 ih2 =>
    intro env ρ
    simp only [evalE6, evalD6, ih1, ih2, sumOf_tuplesG]
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro env ρ
    simp only [evalE6, evalD6, ih1, ih2, catOf_tuplesG]

theorem letEnvE6_eq_letEnv6 : ∀ (φ : Formula6) (env : Nat → Val) (ρ : Nat → List (List Val)),
    letEnvE6 H D N S P φ env ρ = letEnv6 H D N S P φ env ρ := by
  intro φ
  induction φ with
  | letSum y xs u φ ψ _ ih2 =>
    intro env ρ
    simp only [letEnvE6, letEnv6, evalE6_eq_evalD6, sumOf_tuplesG, ih2]
  | letCat y xs k u φ ψ _ ih2 =>
    intro env ρ
    simp only [letEnvE6, letEnv6, evalE6_eq_evalD6, catOf_tuplesG, ih2]
  | _ => intro env ρ; rfl

end Sound

/-- **Sentences.** -/
theorem evalSE6_eq_eval6 (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) :
    evalSE6 H φ S P = eval6 H φ S P := by
  simp only [evalSE6, eval6, evalE6_eq_evalD6]

/-- **Queries** (equal as lists, so in the same order). -/
theorem evalQE6_eq_evalQ6 (H : Str → Str) (q : Query6) (S : Struct) (P : Params) :
    evalQE6 H q S P = evalQ6 H q S P := by
  simp only [evalQE6, evalQ6, evalE6_eq_evalD6, letEnvE6_eq_letEnv6]
  rw [tuplesG_filter]

end Quintessence.Bench.IxEq
