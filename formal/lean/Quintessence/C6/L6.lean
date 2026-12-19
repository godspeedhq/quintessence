import Quintessence.C5.L5
import Quintessence.C6.Values6

/-!
# C-6.2 M6-1: the logic L₆ = L₅ + `div`, `mod` — syntax, R-DOM and satisfaction

Status: **Definitions.** Spec: `foundations/candidates/C-6.2.md` (draft 2) Δ-A1 (FS-4.2 terms
`t div t′`, `t mod t′`, both `Int`). Everything else is frozen C-5.6's L₅ as modelled by
`C5/L5.lean`, copied clause by clause:

* `Term6` = `C5.Term` + `div`, `mod`, evaluated by `divV`, `modV` (`C6/Values6.lean`);
* `Formula6` has exactly `C5.Formula`'s constructors (over `Term6`); `Query6` likewise;
* every syntactic predicate recurses into the new terms; R-DOM is unchanged (the new terms'
  constants enter `consts`, computed values never enter `D`).

Parameters (`C5.Params`), argument values and `mvals` are C-5's, unchanged. Draft 1's `iser` and
`MIN`/`MAX` lets are not in C-6.2 (kept, unimported, under `C6/NotInScope/`).
-/

set_option linter.unusedVariables false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop atomIn noBot sumI
  addV subV lenV ltV dedup headVals domOK env0 ρ0)
open Quintessence.C48 (tcReachC)
open Quintessence.C5 (Params AVal argAtom argRel mintLookup witRel mulV catV serV hashV catAgg mvals)

/-! ## Syntax -/

/-- FS-4.2 terms of L₆: L₅'s plus `t div t′`, `t mod t′` (Δ-A1). -/
inductive Term6 where
  | var (x : Nat)
  | const (v : Val)
  | arg (i : Nat)
  | mint (j : Nat) (xs : List Nat)
  | principal
  | add (a b : Term6)
  | sub (a b : Term6)
  | len (a : Term6)
  | mul (a b : Term6)
  | cat (a b : Term6)
  | ser (a : Term6)
  | hash (a : Term6)
  /-- `t div t′` (Δ-A1) -/
  | div (a b : Term6)
  /-- `t mod t′` (Δ-A1) -/
  | mod (a b : Term6)
  deriving DecidableEq, Repr

/-- FS-4.2 formulas of L₆: L₅'s, unchanged (only the terms grow). -/
inductive Formula6 where
  | rel (r : Ref) (ts : List Term6)
  | wit (j : Nat) (ts : List Term6)
  | xrel (X : Nat) (ts : List Term6)
  | eq (a b : Term6)
  | lt (a b : Term6)
  | invk (o : Nat)
  | invkBot
  | neg (φ : Formula6)
  | conj (φ ψ : Formula6)
  | disj (φ ψ : Formula6)
  | ex (x : Nat) (s : Srt) (φ : Formula6)
  | all (x : Nat) (s : Srt) (φ : Formula6)
  | ifp (X : Nat) (xs : List (Nat × Srt)) (φ : Formula6) (ts : List Term6)
  | tc (xs ys : List (Nat × Srt)) (φ : Formula6) (ss ts : List Term6)
  | count (t : Term6) (xs : List (Nat × Srt)) (φ : Formula6)
  | sum (t : Term6) (xs : List (Nat × Srt)) (u : Term6) (φ : Formula6)
  | argRel (i : Nat) (ts : List Term6)
  | letSum (y : Nat) (xs : List (Nat × Srt)) (u : Term6) (φ ψ : Formula6)
  | letCat (y : Nat) (xs : List (Nat × Srt)) (k u : Term6) (φ ψ : Formula6)
  deriving DecidableEq, Repr

structure Query6 where
  xs : List (Nat × Srt)
  out : List Term6
  φ : Formula6
  deriving DecidableEq, Repr

/-! ## Syntax functions -/

namespace Term6

def consts : Term6 → List Val
  | .const v => [v]
  | .add a b | .sub a b | .mul a b | .cat a b | .div a b | .mod a b => a.consts ++ b.consts
  | .len a | .ser a | .hash a => a.consts
  | _ => []

def args : Term6 → List Nat
  | .arg i => [i]
  | .add a b | .sub a b | .mul a b | .cat a b | .div a b | .mod a b => a.args ++ b.args
  | .len a | .ser a | .hash a => a.args
  | _ => []

def mints : Term6 → List Nat
  | .mint j _ => [j]
  | .add a b | .sub a b | .mul a b | .cat a b | .div a b | .mod a b => a.mints ++ b.mints
  | .len a | .ser a | .hash a => a.mints
  | _ => []

def mintAr : Term6 → List (Nat × Nat)
  | .mint j xs => [(j, xs.length)]
  | .add a b | .sub a b | .mul a b | .cat a b | .div a b | .mod a b => a.mintAr ++ b.mintAr
  | .len a | .ser a | .hash a => a.mintAr
  | _ => []

def usesPrin : Term6 → Bool
  | .principal => true
  | .add a b | .sub a b | .mul a b | .cat a b | .div a b | .mod a b => a.usesPrin || b.usesPrin
  | .len a | .ser a | .hash a => a.usesPrin
  | _ => false

def vars : Term6 → List Nat
  | .var x => [x]
  | .mint _ xs => xs
  | .add a b | .sub a b | .mul a b | .cat a b | .div a b | .mod a b => a.vars ++ b.vars
  | .len a | .ser a | .hash a => a.vars
  | _ => []

/-- Does a C-6 term former occur. -/
def usesNew6 : Term6 → Bool
  | .div .. | .mod .. => true
  | .add a b | .sub a b | .mul a b | .cat a b => a.usesNew6 || b.usesNew6
  | .len a | .ser a | .hash a => a.usesNew6
  | _ => false

end Term6

def Terms6.consts (ts : List Term6) : List Val := ts.flatMap Term6.consts
def Terms6.args (ts : List Term6) : List Nat := ts.flatMap Term6.args
def Terms6.mints (ts : List Term6) : List Nat := ts.flatMap Term6.mints
def Terms6.mintAr (ts : List Term6) : List (Nat × Nat) := ts.flatMap Term6.mintAr
def Terms6.usesPrin (ts : List Term6) : Bool := ts.any Term6.usesPrin
def Terms6.vars (ts : List Term6) : List Nat := ts.flatMap Term6.vars

namespace Formula6

def refs : Formula6 → List Ref
  | .rel r _ => [r]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.refs
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.refs ++ ψ.refs
  | _ => []

def consts : Formula6 → List Val
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms6.consts ts
  | .eq a b | .lt a b => a.consts ++ b.consts
  | .invk o => [.id o]
  | .invkBot => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.consts
  | .conj φ ψ | .disj φ ψ => φ.consts ++ ψ.consts
  | .ifp _ _ φ ts => φ.consts ++ Terms6.consts ts
  | .tc _ _ φ ss ts => φ.consts ++ Terms6.consts ss ++ Terms6.consts ts
  | .count t _ φ => t.consts ++ φ.consts
  | .sum t _ u φ => t.consts ++ u.consts ++ φ.consts
  | .argRel _ ts => Terms6.consts ts
  | .letSum _ _ u φ ψ => u.consts ++ φ.consts ++ ψ.consts
  | .letCat _ _ k u φ ψ => k.consts ++ u.consts ++ φ.consts ++ ψ.consts

def args : Formula6 → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms6.args ts
  | .eq a b | .lt a b => a.args ++ b.args
  | .invk _ | .invkBot => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.args
  | .conj φ ψ | .disj φ ψ => φ.args ++ ψ.args
  | .ifp _ _ φ ts => φ.args ++ Terms6.args ts
  | .tc _ _ φ ss ts => φ.args ++ Terms6.args ss ++ Terms6.args ts
  | .count t _ φ => t.args ++ φ.args
  | .sum t _ u φ => t.args ++ u.args ++ φ.args
  | .argRel _ ts => Terms6.args ts
  | .letSum _ _ u φ ψ => u.args ++ φ.args ++ ψ.args
  | .letCat _ _ k u φ ψ => k.args ++ u.args ++ φ.args ++ ψ.args

def argRels : Formula6 → List Nat
  | .argRel i _ => [i]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.argRels
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.argRels ++ ψ.argRels
  | _ => []

def mints : Formula6 → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms6.mints ts
  | .eq a b | .lt a b => a.mints ++ b.mints
  | .invk _ | .invkBot => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.mints
  | .conj φ ψ | .disj φ ψ => φ.mints ++ ψ.mints
  | .ifp _ _ φ ts => φ.mints ++ Terms6.mints ts
  | .tc _ _ φ ss ts => φ.mints ++ Terms6.mints ss ++ Terms6.mints ts
  | .count t _ φ => t.mints ++ φ.mints
  | .sum t _ u φ => t.mints ++ u.mints ++ φ.mints
  | .argRel _ ts => Terms6.mints ts
  | .letSum _ _ u φ ψ => u.mints ++ φ.mints ++ ψ.mints
  | .letCat _ _ k u φ ψ => k.mints ++ u.mints ++ φ.mints ++ ψ.mints

def mintAr : Formula6 → List (Nat × Nat)
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms6.mintAr ts
  | .eq a b | .lt a b => a.mintAr ++ b.mintAr
  | .invk _ | .invkBot => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.mintAr
  | .conj φ ψ | .disj φ ψ => φ.mintAr ++ ψ.mintAr
  | .ifp _ _ φ ts => φ.mintAr ++ Terms6.mintAr ts
  | .tc _ _ φ ss ts => φ.mintAr ++ Terms6.mintAr ss ++ Terms6.mintAr ts
  | .count t _ φ => t.mintAr ++ φ.mintAr
  | .sum t _ u φ => t.mintAr ++ u.mintAr ++ φ.mintAr
  | .argRel _ ts => Terms6.mintAr ts
  | .letSum _ _ u φ ψ => u.mintAr ++ φ.mintAr ++ ψ.mintAr
  | .letCat _ _ k u φ ψ => k.mintAr ++ u.mintAr ++ φ.mintAr ++ ψ.mintAr

def wits : Formula6 → List Nat
  | .wit j _ => [j]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.wits
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.wits ++ ψ.wits
  | _ => []

def usesPrin : Formula6 → Bool
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms6.usesPrin ts
  | .eq a b | .lt a b => a.usesPrin || b.usesPrin
  | .invk _ | .invkBot => false
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.usesPrin
  | .conj φ ψ | .disj φ ψ => φ.usesPrin || ψ.usesPrin
  | .ifp _ _ φ ts => φ.usesPrin || Terms6.usesPrin ts
  | .tc _ _ φ ss ts => φ.usesPrin || Terms6.usesPrin ss || Terms6.usesPrin ts
  | .count t _ φ => t.usesPrin || φ.usesPrin
  | .sum t _ u φ => t.usesPrin || u.usesPrin || φ.usesPrin
  | .argRel _ ts => Terms6.usesPrin ts
  | .letSum _ _ u φ ψ => u.usesPrin || φ.usesPrin || ψ.usesPrin
  | .letCat _ _ k u φ ψ => k.usesPrin || u.usesPrin || φ.usesPrin || ψ.usesPrin

def usesInvk : Formula6 → Bool
  | .invk _ | .invkBot => true
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.usesInvk
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.usesInvk || ψ.usesInvk
  | _ => false

def cntAr : Formula6 → Nat
  | .count _ xs φ => max xs.length φ.cntAr
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .sum _ _ _ φ => φ.cntAr
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => max φ.cntAr ψ.cntAr
  | _ => 0

end Formula6

/-! ## Semantics -/

def evalT6 (H : Str → Str) (P : Params) (env : Nat → Val) : Term6 → Val
  | .var x => env x
  | .const v => v
  | .arg i => argAtom P i
  | .mint j xs => mintLookup P j (xs.map env)
  | .principal => P.principal
  | .add a b => addV (evalT6 H P env a) (evalT6 H P env b)
  | .sub a b => subV (evalT6 H P env a) (evalT6 H P env b)
  | .len a => lenV (evalT6 H P env a)
  | .mul a b => mulV (evalT6 H P env a) (evalT6 H P env b)
  | .cat a b => catV (evalT6 H P env a) (evalT6 H P env b)
  | .ser a => serV (evalT6 H P env a)
  | .hash a => hashV H (evalT6 H P env a)
  | .div a b => divV (evalT6 H P env a) (evalT6 H P env b)
  | .mod a b => modV (evalT6 H P env a) (evalT6 H P env b)

/-- LET-Σ's value (Fix 51), over L₆ terms. -/
def sumOf6 (H : Str → Str) (P : Params) (cands : List (List Val)) (xs : List Nat) (env : Nat → Val)
    (u : Term6) (sat : List Val → Bool) : Val :=
  .int (sumI (cands.map (fun a => if sat a then (evalT6 H P (bindL env xs a) u).toInt else 0)))

/-- LET-CAT's value (Fix 52), over L₆ terms. -/
def catOf6 (H : Str → Str) (P : Params) (cands : List (List Val)) (xs : List Nat) (env : Nat → Val)
    (k u : Term6) (sat : List Val → Bool) : Val :=
  catAgg ((cands.filter sat).map (fun a => (evalT6 H P (bindL env xs a) k, evalT6 H P (bindL env xs a) u)))

/-- **Satisfaction over `D`** (FS-4.3; unchanged apart from the new terms). Every L₅ clause is `C5.evalD`'s. -/
def evalD6 (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula6 → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => atomIn (ts.map (evalT6 H P env)) (S r)
  | .wit j ts, env, _ => atomIn (ts.map (evalT6 H P env)) (witRel P j)
  | .xrel X ts, env, ρ => atomIn (ts.map (evalT6 H P env)) (ρ X)
  | .eq a b, env, _ =>
    !(evalT6 H P env a).isBot && !(evalT6 H P env b).isBot && decide (evalT6 H P env a = evalT6 H P env b)
  | .lt a b, env, _ => ltV (evalT6 H P env a) (evalT6 H P env b)
  | .invk o, _, _ => decide (P.invoked = some o)
  | .invkBot, _, _ => decide (P.invoked = none)
  | .neg φ, env, ρ => !evalD6 H D N S P φ env ρ
  | .conj φ ψ, env, ρ => evalD6 H D N S P φ env ρ && evalD6 H D N S P ψ env ρ
  | .disj φ ψ, env, ρ => evalD6 H D N S P φ env ρ || evalD6 H D N S P ψ env ρ
  | .ex x s φ, env, ρ => (domS D N s).any (fun v => evalD6 H D N S P φ (setE env x v) ρ)
  | .all x s φ, env, ρ => (domS D N s).all (fun v => evalD6 H D N S P φ (setE env x v) ρ)
  | .ifp X xs φ ts, env, ρ =>
    atomIn (ts.map (evalT6 H P env))
      (ifpLoop (tuples D N (xs.map Prod.snd))
        (fun R a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)))
  | .tc xs ys φ ss ts, env, ρ =>
    atomIn (ts.map (evalT6 H P env))
      (tcReachC (tuples D N (xs.map Prod.snd))
        (fun a b => evalD6 H D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (ss.map (evalT6 H P env)))
  | .count t xs φ, env, ρ =>
    decide (evalT6 H P env t = .num ((tuples D N (xs.map Prod.snd)).countP
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
  | .sum t xs u φ, env, ρ =>
    decide (evalT6 H P env t = .int (sumI ((tuples D N (xs.map Prod.snd)).map
      (fun a => if evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ
        then (evalT6 H P (bindL env (xs.map Prod.fst) a) u).toInt else 0))))
  | .argRel i ts, env, _ => atomIn (ts.map (evalT6 H P env)) (argRel P i)
  | .letSum y xs u φ ψ, env, ρ =>
    evalD6 H D N S P ψ (setE env y (sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    evalD6 H D N S P ψ (setE env y (catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ

/-- The assignment extended by a formula's **let prefix** (aggregate lets, as C-5.6). -/
def letEnv6 (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula6 → (Nat → Val) → (Nat → List (List Val)) → (Nat → Val)
  | .letSum y xs u φ ψ, env, ρ =>
    letEnv6 H D N S P ψ (setE env y (sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    letEnv6 H D N S P ψ (setE env y (catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | _, env, _ => env

/-! ## Domains, sentences, queries -/

/-- **R-DOM** (unchanged): `vals(S, refs(φ)) ∪ consts(φ, ū) ∪ mvals(φ, ū, π̄)`. -/
def dom6 (φ : Formula6) (ts : List Term6) (S : Struct) (P : Params) : List Val :=
  dedup ((headVals φ.refs S ++ (φ.consts ++ Terms6.consts ts) ++
    mvals (φ.args ++ Terms6.args ts) φ.argRels (φ.mints ++ Terms6.mints ts) φ.wits
      (φ.usesPrin || Terms6.usesPrin ts) φ.usesInvk P).filter domOK)

def numBound6 (D : List Val) (φ : Formula6) : Nat := D.length ^ (max 1 φ.cntAr)

/-- Sentence satisfaction `eval_H(φ, S, π̄)` on L₆. -/
def eval6 (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) : Bool :=
  let D := dom6 φ [] S P
  evalD6 H D (numBound6 D φ) S P φ env0 ρ0

/-- Query answer on L₆ (as `C5.evalQ`). -/
def evalQ6 (H : Str → Str) (q : Query6) (S : Struct) (P : Params) : List (List Val) :=
  let D := dom6 q.φ q.out S P
  let N := numBound6 D q.φ
  (((tuples D N (q.xs.map Prod.snd)).filter
      (fun a => evalD6 H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).map
    (fun a => q.out.map (evalT6 H P (letEnv6 H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)))).filter noBot

end Quintessence.C6
