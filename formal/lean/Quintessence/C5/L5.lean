import Quintessence.C5.Values
import Quintessence.C48.TC

/-!
# C-5.4 Δ2, Δ9: the logic L₅ — syntax, R-DOM and satisfaction (phase 1)

Status: **Definitions.** Spec: `foundations/candidates/C-5.4.md` (C-5.4's Δ numbering is C-5.2's and C-5.3's; M-2) Δ1, Δ2 (FS-4.1–FS-4.3:
`ARG_i`, parameter tuple, `mvals`), Δ8 (new terms), Δ9 (aggregate let, Fix 51, Fix 52,
Fix 56, E-8), and the query let prefix.

The base is C-4.12's evaluator as modelled by L0E, i.e. `C48.evalDC` (the corrected TC
clause `tcReachC`, F-021) over `C43`'s values, domains and iteration (`ifpLoop`, fuel
`|candidates| + 1`). Every C-4.12 clause is copied verbatim; the additions are:

* terms `mul`, `cat`, `ser`, `hash` (Β₅(H), `C5.Values`), evaluated with the parameter `H`;
* the atom `argRel i t̄` = `ARG_i(t̄)`: holds iff no component of `val(t̄)` is `⊥` and
  `val(t̄) ∈ ARG_i`; `ARG_i` is `args[i]` if that is a `Rel` value and `∅` otherwise (Fix 46);
  `$i` is `args[i]` if that is a storable value and `⊥` otherwise;
* `letSum y x̄ u φ ψ` = `[y := Σ_{x̄}[u : φ]] ψ` (Fix 51: C-4.12's lenient Σ; never `⊥`) and
  `letCat y x̄ k u φ ψ` = `[y := CAT_{x̄; k}[u : φ]] ψ` (Fix 52: strict; `catAgg`);
* a let variable is bound with its value, which may be `⊥` (Fix 56). For **satisfaction**
  this is all Fix 56 needs: a `⊥`-valued term makes every atom false (E-8), except
  `invoked = ⊥`, which has no term component. (The C-4.12 encoding "`⊥` = unbound" is used
  only by the cost function E₀, which this phase does **not** port; see `RECHECK.md`.)
* query let prefix: a query's formula may start with lets; the output terms are read under
  the assignment extended by the prefix values (`letEnv`);
* R-DOM: `mvals` gains every value in a tuple of `args[i]` for each `ARG_i` that occurs.
  Computed values never enter `D`.

Indices are 0-based (`$0` is the spec's `$1`), as in every earlier model.
-/

set_option linter.unusedVariables false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop atomIn noBot sumI
  addV subV lenV ltV dedup headVals domOK env0 ρ0)
open Quintessence.C48 (tcReachC)

/-! ## Δ1: argument sorts and argument values -/

/-- FS-1.2 argument sorts: a storable sort, or `Rel(s̄)`. -/
inductive ASrt where
  | atom (s : Srt)
  | rel (ss : List Srt)
  deriving DecidableEq, Repr

/-- An argument value: a storable value, or a `Rel` value (a finite set of tuples, as a
list; FS-1.2 "finite sets of `k`-tuples"). -/
inductive AVal where
  | atom (v : Val)
  | rel (R : List (List Val))
  deriving DecidableEq, Repr

/-! ## Δ2, Δ8, Δ9: syntax -/

/-- FS-4.2 terms, C-5.4 (since C-5.2): C-4.12's plus `t · t′`, `t ++ t′`, `ser(t)`, `H(t)`. -/
inductive Term where
  | var (x : Nat)
  | const (v : Val)
  | arg (i : Nat)
  | mint (j : Nat) (xs : List Nat)
  | principal
  | add (a b : Term)
  | sub (a b : Term)
  | len (a : Term)
  | mul (a b : Term)
  | cat (a b : Term)
  | ser (a : Term)
  | hash (a : Term)
  deriving DecidableEq, Repr

/-- FS-4.2 formulas, C-5.4 (since C-5.2): C-4.12's plus `ARG_i(t̄)` and the aggregate lets. -/
inductive Formula where
  | rel (r : Ref) (ts : List Term)
  | wit (j : Nat) (ts : List Term)
  | xrel (X : Nat) (ts : List Term)
  | eq (a b : Term)
  | lt (a b : Term)
  | invk (o : Nat)
  | invkBot
  | neg (φ : Formula)
  | conj (φ ψ : Formula)
  | disj (φ ψ : Formula)
  | ex (x : Nat) (s : Srt) (φ : Formula)
  | all (x : Nat) (s : Srt) (φ : Formula)
  | ifp (X : Nat) (xs : List (Nat × Srt)) (φ : Formula) (ts : List Term)
  | tc (xs ys : List (Nat × Srt)) (φ : Formula) (ss ts : List Term)
  | count (t : Term) (xs : List (Nat × Srt)) (φ : Formula)
  | sum (t : Term) (xs : List (Nat × Srt)) (u : Term) (φ : Formula)
  /-- `ARG_i(t̄)` (Δ2) -/
  | argRel (i : Nat) (ts : List Term)
  /-- `[y := Σ_{x̄}[u : φ]] ψ` (Δ9) -/
  | letSum (y : Nat) (xs : List (Nat × Srt)) (u : Term) (φ ψ : Formula)
  /-- `[y := CAT_{x̄; k}[u : φ]] ψ` (Δ9) -/
  | letCat (y : Nat) (xs : List (Nat × Srt)) (k u : Term) (φ ψ : Formula)
  deriving DecidableEq, Repr

/-- FS-4.2 queries `{ū : φ}`; `φ` may begin with a let prefix (Δ9 "Queries"). -/
structure Query where
  xs : List (Nat × Srt)
  out : List Term
  φ : Formula
  deriving DecidableEq, Repr

/-- FS-4.3 parameter tuple `π̄ = (args, w, Z, p, inv)` with `Rel` arguments (Δ2). -/
structure Params where
  args : List AVal
  wit : List (Nat × List Val)
  minted : List (Nat × List Val × Nat)
  principal : Val
  invoked : Option Nat
  deriving DecidableEq, Repr

/-! ## Syntax functions (Δ9: every predicate recurses into `φ`, `u`, `k`, `ψ` of a let) -/

def Term.consts : Term → List Val
  | .const v => [v]
  | .add a b | .sub a b | .mul a b | .cat a b => a.consts ++ b.consts
  | .len a | .ser a | .hash a => a.consts
  | _ => []

def Term.args : Term → List Nat
  | .arg i => [i]
  | .add a b | .sub a b | .mul a b | .cat a b => a.args ++ b.args
  | .len a | .ser a | .hash a => a.args
  | _ => []

def Term.mints : Term → List Nat
  | .mint j _ => [j]
  | .add a b | .sub a b | .mul a b | .cat a b => a.mints ++ b.mints
  | .len a | .ser a | .hash a => a.mints
  | _ => []

def Term.mintAr : Term → List (Nat × Nat)
  | .mint j xs => [(j, xs.length)]
  | .add a b | .sub a b | .mul a b | .cat a b => a.mintAr ++ b.mintAr
  | .len a | .ser a | .hash a => a.mintAr
  | _ => []

def Term.usesPrin : Term → Bool
  | .principal => true
  | .add a b | .sub a b | .mul a b | .cat a b => a.usesPrin || b.usesPrin
  | .len a | .ser a | .hash a => a.usesPrin
  | _ => false

def Term.vars : Term → List Nat
  | .var x => [x]
  | .mint _ xs => xs
  | .add a b | .sub a b | .mul a b | .cat a b => a.vars ++ b.vars
  | .len a | .ser a | .hash a => a.vars
  | _ => []

/-- Does `H` occur (used to state that conservativity needs no assumption on `H`). -/
def Term.usesNew : Term → Bool
  | .mul .. | .cat .. | .ser _ | .hash _ => true
  | .add a b | .sub a b => a.usesNew || b.usesNew
  | .len a => a.usesNew
  | _ => false

def Terms.consts (ts : List Term) : List Val := ts.flatMap Term.consts
def Terms.args (ts : List Term) : List Nat := ts.flatMap Term.args
def Terms.mints (ts : List Term) : List Nat := ts.flatMap Term.mints
def Terms.mintAr (ts : List Term) : List (Nat × Nat) := ts.flatMap Term.mintAr
def Terms.usesPrin (ts : List Term) : Bool := ts.any Term.usesPrin
def Terms.vars (ts : List Term) : List Nat := ts.flatMap Term.vars

namespace Formula

def refs : Formula → List Ref
  | .rel r _ => [r]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.refs
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.refs ++ ψ.refs
  | _ => []

def consts : Formula → List Val
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.consts ts
  | .eq a b | .lt a b => a.consts ++ b.consts
  | .invk o => [.id o]
  | .invkBot => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.consts
  | .conj φ ψ | .disj φ ψ => φ.consts ++ ψ.consts
  | .ifp _ _ φ ts => φ.consts ++ Terms.consts ts
  | .tc _ _ φ ss ts => φ.consts ++ Terms.consts ss ++ Terms.consts ts
  | .count t _ φ => t.consts ++ φ.consts
  | .sum t _ u φ => t.consts ++ u.consts ++ φ.consts
  | .argRel _ ts => Terms.consts ts
  | .letSum _ _ u φ ψ => u.consts ++ φ.consts ++ ψ.consts
  | .letCat _ _ k u φ ψ => k.consts ++ u.consts ++ φ.consts ++ ψ.consts

def args : Formula → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.args ts
  | .eq a b | .lt a b => a.args ++ b.args
  | .invk _ | .invkBot => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.args
  | .conj φ ψ | .disj φ ψ => φ.args ++ ψ.args
  | .ifp _ _ φ ts => φ.args ++ Terms.args ts
  | .tc _ _ φ ss ts => φ.args ++ Terms.args ss ++ Terms.args ts
  | .count t _ φ => t.args ++ φ.args
  | .sum t _ u φ => t.args ++ u.args ++ φ.args
  | .argRel _ ts => Terms.args ts
  | .letSum _ _ u φ ψ => u.args ++ φ.args ++ ψ.args
  | .letCat _ _ k u φ ψ => k.args ++ u.args ++ φ.args ++ ψ.args

/-- The `i` of every `ARG_i` that occurs (Δ2 `mvals`). -/
def argRels : Formula → List Nat
  | .argRel i _ => [i]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.argRels
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.argRels ++ ψ.argRels
  | _ => []

def mints : Formula → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.mints ts
  | .eq a b | .lt a b => a.mints ++ b.mints
  | .invk _ | .invkBot => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.mints
  | .conj φ ψ | .disj φ ψ => φ.mints ++ ψ.mints
  | .ifp _ _ φ ts => φ.mints ++ Terms.mints ts
  | .tc _ _ φ ss ts => φ.mints ++ Terms.mints ss ++ Terms.mints ts
  | .count t _ φ => t.mints ++ φ.mints
  | .sum t _ u φ => t.mints ++ u.mints ++ φ.mints
  | .argRel _ ts => Terms.mints ts
  | .letSum _ _ u φ ψ => u.mints ++ φ.mints ++ ψ.mints
  | .letCat _ _ k u φ ψ => k.mints ++ u.mints ++ φ.mints ++ ψ.mints

def mintAr : Formula → List (Nat × Nat)
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.mintAr ts
  | .eq a b | .lt a b => a.mintAr ++ b.mintAr
  | .invk _ | .invkBot => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.mintAr
  | .conj φ ψ | .disj φ ψ => φ.mintAr ++ ψ.mintAr
  | .ifp _ _ φ ts => φ.mintAr ++ Terms.mintAr ts
  | .tc _ _ φ ss ts => φ.mintAr ++ Terms.mintAr ss ++ Terms.mintAr ts
  | .count t _ φ => t.mintAr ++ φ.mintAr
  | .sum t _ u φ => t.mintAr ++ u.mintAr ++ φ.mintAr
  | .argRel _ ts => Terms.mintAr ts
  | .letSum _ _ u φ ψ => u.mintAr ++ φ.mintAr ++ ψ.mintAr
  | .letCat _ _ k u φ ψ => k.mintAr ++ u.mintAr ++ φ.mintAr ++ ψ.mintAr

def wits : Formula → List Nat
  | .wit j _ => [j]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.wits
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.wits ++ ψ.wits
  | _ => []

def usesPrin : Formula → Bool
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.usesPrin ts
  | .eq a b | .lt a b => a.usesPrin || b.usesPrin
  | .invk _ | .invkBot => false
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.usesPrin
  | .conj φ ψ | .disj φ ψ => φ.usesPrin || ψ.usesPrin
  | .ifp _ _ φ ts => φ.usesPrin || Terms.usesPrin ts
  | .tc _ _ φ ss ts => φ.usesPrin || Terms.usesPrin ss || Terms.usesPrin ts
  | .count t _ φ => t.usesPrin || φ.usesPrin
  | .sum t _ u φ => t.usesPrin || u.usesPrin || φ.usesPrin
  | .argRel _ ts => Terms.usesPrin ts
  | .letSum _ _ u φ ψ => u.usesPrin || φ.usesPrin || ψ.usesPrin
  | .letCat _ _ k u φ ψ => k.usesPrin || u.usesPrin || φ.usesPrin || ψ.usesPrin

def usesInvk : Formula → Bool
  | .invk _ | .invkBot => true
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.usesInvk
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.usesInvk || ψ.usesInvk
  | _ => false

def cntAr : Formula → Nat
  | .count _ xs φ => max xs.length φ.cntAr
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .sum _ _ _ φ => φ.cntAr
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => max φ.cntAr ψ.cntAr
  | _ => 0

end Formula

/-! ## Semantics (FS-4.3 as amended by Δ2, Δ9) -/

/-- `$i`: `args[i]` if it is a storable value, `⊥` otherwise (out of range included). -/
def argAtom (P : Params) (i : Nat) : Val :=
  match P.args[i]? with
  | some (.atom v) => v
  | _ => .bot

/-- `ARG_i`: `args[i]` if it is a `Rel` value, `∅` otherwise [Fix 46]. -/
def argRel (P : Params) (i : Nat) : List (List Val) :=
  match P.args[i]? with
  | some (.rel R) => R
  | _ => []

def mintLookup (P : Params) (j : Nat) (t : List Val) : Val :=
  match P.minted.find? (fun e => decide (e.1 = j) && decide (e.2.1 = t)) with
  | some e => .id e.2.2
  | none => .bot

def witRel (P : Params) (j : Nat) : List (List Val) :=
  (P.wit.filter (fun e => decide (e.1 = j))).map Prod.snd

def evalT (H : Str → Str) (P : Params) (env : Nat → Val) : Term → Val
  | .var x => env x
  | .const v => v
  | .arg i => argAtom P i
  | .mint j xs => mintLookup P j (xs.map env)
  | .principal => P.principal
  | .add a b => addV (evalT H P env a) (evalT H P env b)
  | .sub a b => subV (evalT H P env a) (evalT H P env b)
  | .len a => lenV (evalT H P env a)
  | .mul a b => mulV (evalT H P env a) (evalT H P env b)
  | .cat a b => catV (evalT H P env a) (evalT H P env b)
  | .ser a => serV (evalT H P env a)
  | .hash a => hashV H (evalT H P env a)

/-! ### Fix 52: CAT -/

/-- A key is an `Int` or a `Str`. -/
def goodKey : Val → Bool
  | .int _ | .str _ => true
  | _ => false

def keySort : Val → Nat
  | .int _ => 0
  | _ => 1

def goodPiece : Val → Bool
  | .str _ => true
  | _ => false

def pieceStr : Val → Str
  | .str s => s
  | _ => []

/-- Insert by key under FS-1.3's `<` (`ltV`). -/
def insertByKey (p : Val × Val) : List (Val × Val) → List (Val × Val)
  | [] => [p]
  | q :: qs => if ltV p.1 q.1 then p :: q :: qs else q :: insertByKey p qs

def sortByKey (l : List (Val × Val)) : List (Val × Val) := l.foldr insertByKey []

/-- All pairs well-sorted (`Int`/`Str` key, `Str` piece; this excludes `⊥`) and all keys of
one sort. -/
def catOK (ps : List (Val × Val)) : Bool :=
  ps.all (fun p => goodKey p.1 && goodPiece p.2) &&
    match ps with
    | [] => true
    | p :: _ => ps.all (fun q => decide (keySort q.1 = keySort p.1))

/-- **Fix 52** on the list of generated (key, piece) pairs: `⊥` if some key or piece is `⊥`,
some piece is not a `Str`, some key is not an `Int`/`Str` or the keys are of two sorts, or
two distinct pairs of the **set** `P` have equal keys; otherwise the concatenation of the
pieces of `P` in increasing key order, `""` if `P = ∅`. -/
def catAgg (ps : List (Val × Val)) : Val :=
  if catOK ps then
    let P := dedup ps
    if P.all (fun p => P.all (fun q => decide (p = q) || !decide (p.1 = q.1))) then
      .str ((sortByKey P).flatMap (fun p => pieceStr p.2))
    else .bot
  else .bot

/-- LET-Σ's value (Fix 51: `⊥` and non-`Int` summands count 0). -/
def sumOf (H : Str → Str) (P : Params) (cands : List (List Val)) (xs : List Nat) (env : Nat → Val)
    (u : Term) (sat : List Val → Bool) : Val :=
  .int (sumI (cands.map (fun a => if sat a then (evalT H P (bindL env xs a) u).toInt else 0)))

/-- LET-CAT's value: `catAgg` over the generated bindings. -/
def catOf (H : Str → Str) (P : Params) (cands : List (List Val)) (xs : List Nat) (env : Nat → Val)
    (k u : Term) (sat : List Val → Bool) : Val :=
  catAgg ((cands.filter sat).map (fun a => (evalT H P (bindL env xs a) k, evalT H P (bindL env xs a) u)))

/-- **Satisfaction over `D`** (FS-4.3 with Δ2, Δ9). Every C-4.12 clause is `C48.evalDC`'s. -/
def evalD (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => atomIn (ts.map (evalT H P env)) (S r)
  | .wit j ts, env, _ => atomIn (ts.map (evalT H P env)) (witRel P j)
  | .xrel X ts, env, ρ => atomIn (ts.map (evalT H P env)) (ρ X)
  | .eq a b, env, _ =>
    !(evalT H P env a).isBot && !(evalT H P env b).isBot && decide (evalT H P env a = evalT H P env b)
  | .lt a b, env, _ => ltV (evalT H P env a) (evalT H P env b)
  | .invk o, _, _ => decide (P.invoked = some o)
  | .invkBot, _, _ => decide (P.invoked = none)
  | .neg φ, env, ρ => !evalD H D N S P φ env ρ
  | .conj φ ψ, env, ρ => evalD H D N S P φ env ρ && evalD H D N S P ψ env ρ
  | .disj φ ψ, env, ρ => evalD H D N S P φ env ρ || evalD H D N S P ψ env ρ
  | .ex x s φ, env, ρ => (domS D N s).any (fun v => evalD H D N S P φ (setE env x v) ρ)
  | .all x s φ, env, ρ => (domS D N s).all (fun v => evalD H D N S P φ (setE env x v) ρ)
  | .ifp X xs φ ts, env, ρ =>
    atomIn (ts.map (evalT H P env))
      (ifpLoop (tuples D N (xs.map Prod.snd))
        (fun R a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)))
  | .tc xs ys φ ss ts, env, ρ =>
    atomIn (ts.map (evalT H P env))
      (tcReachC (tuples D N (xs.map Prod.snd))
        (fun a b => evalD H D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (ss.map (evalT H P env)))
  | .count t xs φ, env, ρ =>
    decide (evalT H P env t = .num ((tuples D N (xs.map Prod.snd)).countP
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
  | .sum t xs u φ, env, ρ =>
    decide (evalT H P env t = .int (sumI ((tuples D N (xs.map Prod.snd)).map
      (fun a => if evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ
        then (evalT H P (bindL env (xs.map Prod.fst) a) u).toInt else 0))))
  | .argRel i ts, env, _ => atomIn (ts.map (evalT H P env)) (argRel P i)
  | .letSum y xs u φ ψ, env, ρ =>
    evalD H D N S P ψ (setE env y (sumOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    evalD H D N S P ψ (setE env y (catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ

/-- The assignment extended by a formula's **let prefix** (Δ9 "Let prefix of a query"). -/
def letEnv (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → (Nat → Val)
  | .letSum y xs u φ ψ, env, ρ =>
    letEnv H D N S P ψ (setE env y (sumOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    letEnv H D N S P ψ (setE env y (catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | _, env, _ => env

/-! ## Domains, sentences, queries -/

/-- `mvals` (Δ2): C-4.12's list, then every value in a tuple of `args[i]` for each `ARG_i`
that occurs. -/
def mvals (as ars ms ws : List Nat) (pr iv : Bool) (P : Params) : List Val :=
  as.map (argAtom P) ++
    ws.flatMap (fun j => (P.wit.filter (fun e => decide (e.1 = j))).flatMap Prod.snd) ++
    ms.flatMap (fun j => (P.minted.filter (fun e => decide (e.1 = j))).map
      (fun e => Val.id e.2.2)) ++
    (if pr then [P.principal] else []) ++
    (if iv then (P.invoked.map Val.id).toList else []) ++
    ars.flatMap (fun i => (argRel P i).flatten)

/-- **R-DOM** `D(φ, S, π̄) := vals(S, refs(φ)) ∪ consts(φ, ū) ∪ mvals(φ, ū, π̄)`. -/
def dom (φ : Formula) (ts : List Term) (S : Struct) (P : Params) : List Val :=
  dedup ((headVals φ.refs S ++ (φ.consts ++ Terms.consts ts) ++
    mvals (φ.args ++ Terms.args ts) φ.argRels (φ.mints ++ Terms.mints ts) φ.wits
      (φ.usesPrin || Terms.usesPrin ts) φ.usesInvk P).filter domOK)

def numBound (D : List Val) (φ : Formula) : Nat := D.length ^ (max 1 φ.cntAr)

/-- Sentence satisfaction `eval_H(φ, S, π̄)`. -/
def eval (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) : Bool :=
  let D := dom φ [] S P
  evalD H D (numBound D φ) S P φ env0 ρ0

/-- Query answer: assignments of `x̄` satisfying the body (lets included), outputs read under
the assignment extended by the let prefix, tuples with a `⊥` component dropped. -/
def evalQ (H : Str → Str) (q : Query) (S : Struct) (P : Params) : List (List Val) :=
  let D := dom q.φ q.out S P
  let N := numBound D q.φ
  (((tuples D N (q.xs.map Prod.snd)).filter
      (fun a => evalD H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).map
    (fun a => q.out.map (evalT H P (letEnv H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)))).filter noBot

end Quintessence.C5
