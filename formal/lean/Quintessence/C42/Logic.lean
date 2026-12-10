import Quintessence.C42.Lists

/-!
# C-4.2 FS-1 / FS-4 / FS-12.7: the logic L₀ and the E₀ table (Model-C4.2)

Status: **Definition.** A model of `foundations/candidates/C-4.2.md` FS-1.1–FS-1.4,
FS-4.1–FS-4.3 and FS-12.7, derived from `Quintessence.C41.Logic` (kept unchanged
as the record for F-007). Properties are in `C42/LogicInv.lean`.

## Faithfulness rows handled here (C-4.2 §4.0)

* **F2 (strings as bytes).** `Str := List UInt8`. FS-1.2: "`Str` (finite byte
  strings)"; FS-1.3: "`len : Str → Int` (number of bytes)", "`<` on `Str`
  (bytewise lexicographic, a proper prefix smaller [Fix])". `ltV` uses Lean's
  lexicographic `List` order on `UInt8` (a proper prefix is smaller).
* **F3 (cells).** `cellsV`, `cellsT` exactly as FS-1.4. `⊥` is "every other atom"
  and costs 1 (only reachable in E₀'s term charges of ill-formed terms).
* **F8 (semantics).** As C41 (R-DOM, `⊥`, `D_Num`). An out-of-range `WIT_j`
  denotes `∅` (no witness tuple carries index `j`).
* **F10 (E₀ table, M11).** `costE` is FS-12.7's `E(φ, b)` **row by row**, with
  the cell width `u` as a parameter, including the TC row's step 1 (R4 Q2) and
  `costQ`'s `Enum(x̄ \ fv φ)`. See the row comments on `costE`.

## Encoding of bindings (FS-12.7 "Bindings")

A binding `b` is an environment `env : Nat → Val` in which `⊥` means *unbound*
(every value a variable is bound to comes from a sorted domain `D_s` and is never
`⊥`), together with a sort context `Γ : Nat → Option Srt` giving each variable the
sort of its binder ("`Enum(U) := ∏_{x ∈ U} D_{sort(x)}`"). A variable with no
binder (ill-formed input only, FS-4.3 "A variable that is free and unassigned
denotes ⊥") has no sort and is never enumerated [model choice; ill-formed input
only].

## Forced choices (recorded in F-008)

* L2. Minted constants `z_j(x̄)` take a tuple of variables.
* L5. IFP / TC / BFS by iteration with fuel `|candidates| + 1` (enough: every
  non-final round adds a new candidate).
* L8. Out-of-range `$i` is `⊥` (FS-4.3 [Fix]).
* E1 (TC step 2, "bare"). FS-12.7 calls `s̄` *bare* if it "is a tuple of distinct
  bare variables not occurring in `t̄`". The model reads this as *distinct
  **unbound** variables*; a tuple mixing bound and unbound bare variables is
  enumerated (made ground). Without this reading Step 3's case split ("ground" /
  "bare") is not exhaustive (F-008 U-g).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C42

/-- FS-1.2: "`Str` (finite byte strings)". -/
abbrev Str := List UInt8

/-- FS-1.2 storable sorts plus the counting sort `Num` (FS-4.3). -/
inductive Srt where
  | ident | int | str | bool | prin | num
  deriving DecidableEq, Repr

/-- FS-1.1/1.2 values, `Num`, and `⊥` (FS-4.3). -/
inductive Val where
  | id (i : Nat)
  | int (z : Int)
  | str (s : Str)
  | bool (b : Bool)
  | prin (p : Nat)
  | num (n : Nat)
  | bot
  deriving DecidableEq, Repr

namespace Val

/-- The sort of a value; `⊥` has none. -/
def srt? : Val → Option Srt
  | .id _ => some .ident | .int _ => some .int | .str _ => some .str
  | .bool _ => some .bool | .prin _ => some .prin | .num _ => some .num | .bot => none

def ident? : Val → Option Nat
  | .id i => some i
  | _ => none

/-- `⊥` summands count as 0 (FS-4.3 SUM). -/
def toInt : Val → Int
  | .int z => z
  | _ => 0

def isBot : Val → Bool
  | .bot => true
  | _ => false

/-- Renaming of `Ident`s (𝓛1, Th-G, MC-T2c): only `Ident` values move. -/
def ren (π : Nat → Nat) : Val → Val
  | .id i => .id (π i)
  | .int z => .int z
  | .str s => .str s
  | .bool b => .bool b
  | .prin p => .prin p
  | .num n => .num n
  | .bot => .bot

end Val

/-- No component is `⊥`. -/
def noBot (vs : List Val) : Bool := vs.all (fun v => !v.isBot)

/-! ## FS-1.4 cells [Fix] -/

/-- `bitlen(0) = 0`, `bitlen(m) = ⌊log₂ m⌋ + 1`. -/
def bitlen (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- FS-1.4: "`cells_u(v) = 1` for `v` of sort `Ident`, `Bool`, `Prin` or `Num`;
`cells_u(z) = 1 + ⌊bitlen(|z|)/u⌋`; `cells_u(s) = 1 + ⌊8·|s|/u⌋`". -/
def cellsV (u : Nat) : Val → Nat
  | .int z => 1 + bitlen z.natAbs / u
  | .str s => 1 + 8 * s.length / u
  | _ => 1

/-- "for a tuple, `cells_u(v₁, …, v_k) = 1 + Σᵢ cells_u(vᵢ)`". -/
def cellsT (u : Nat) (vs : List Val) : Nat := 1 + (vs.map (cellsV u)).sum

/-- FS-4.1 head references: plain `h`, `h^post`, `h^ins`, `h^del`. -/
inductive Ref where
  | pre (h : Nat)
  | post (h : Nat)
  | ins (h : Nat)
  | del (h : Nat)
  deriving DecidableEq, Repr

def Ref.head : Ref → Nat
  | .pre h | .post h | .ins h | .del h => h

def Ref.ren (π : Nat → Nat) : Ref → Ref
  | .pre h => .pre (π h)
  | .post h => .post (π h)
  | .ins h => .ins (π h)
  | .del h => .del (π h)

/-- FS-4.2 terms. -/
inductive Term where
  | var (x : Nat)
  | const (v : Val)
  | arg (i : Nat)
  | mint (j : Nat) (xs : List Nat)
  | principal
  | add (a b : Term)
  | sub (a b : Term)
  | len (a : Term)
  deriving DecidableEq, Repr

/-- FS-4.2 formulas. `invk o` is `invoked = o`; `invkBot` is `invoked = ⊥`. -/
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
  deriving DecidableEq, Repr

/-- FS-4.2 queries `{ ū : φ }`. -/
structure Query where
  xs : List (Nat × Srt)
  out : List Term
  φ : Formula
  deriving DecidableEq, Repr

/-- FS-4.3 parameter tuple `π̄ = (args, w, Z, p, inv)`. -/
structure Params where
  args : List Val
  wit : List (Nat × List Val)
  minted : List (Nat × List Val × Nat)
  principal : Val
  invoked : Option Nat
  deriving DecidableEq, Repr

/-- A local structure: the value of every head reference (FS-4.3). Each value is
a finite **set** of tuples, stored as a list (accepted encoding F4, obligation
MC-T4(d)). -/
abbrev Struct := Ref → List (List Val)

/-! ## Syntax functions -/

def Term.consts : Term → List Val
  | .const v => [v]
  | .add a b | .sub a b => a.consts ++ b.consts
  | .len a => a.consts
  | _ => []

def Term.args : Term → List Nat
  | .arg i => [i]
  | .add a b | .sub a b => a.args ++ b.args
  | .len a => a.args
  | _ => []

def Term.mints : Term → List Nat
  | .mint j _ => [j]
  | .add a b | .sub a b => a.mints ++ b.mints
  | .len a => a.mints
  | _ => []

/-- `(j, |t̄|)` for every `z_j(t̄)` in a term (FS-5.2(3) arity check). -/
def Term.mintAr : Term → List (Nat × Nat)
  | .mint j xs => [(j, xs.length)]
  | .add a b | .sub a b => a.mintAr ++ b.mintAr
  | .len a => a.mintAr
  | _ => []

def Term.usesPrin : Term → Bool
  | .principal => true
  | .add a b | .sub a b => a.usesPrin || b.usesPrin
  | .len a => a.usesPrin
  | _ => false

/-- The individual variables of a term. -/
def Term.vars : Term → List Nat
  | .var x => [x]
  | .mint _ xs => xs
  | .add a b | .sub a b => a.vars ++ b.vars
  | .len a => a.vars
  | _ => []

def Terms.consts (ts : List Term) : List Val := ts.flatMap Term.consts
def Terms.args (ts : List Term) : List Nat := ts.flatMap Term.args
def Terms.mints (ts : List Term) : List Nat := ts.flatMap Term.mints
def Terms.mintAr (ts : List Term) : List (Nat × Nat) := ts.flatMap Term.mintAr
def Terms.usesPrin (ts : List Term) : Bool := ts.any Term.usesPrin
def Terms.vars (ts : List Term) : List Nat := ts.flatMap Term.vars

namespace Formula

/-- `refs(φ)` (FS-4.2 "Heads and references"). -/
def refs : Formula → List Ref
  | .rel r _ => [r]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.refs
  | .conj φ ψ | .disj φ ψ => φ.refs ++ ψ.refs
  | _ => []

/-- `consts(φ)`; `invoked = o` contributes the Ident `o`. -/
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

def wits : Formula → List Nat
  | .wit j _ => [j]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.wits
  | .conj φ ψ | .disj φ ψ => φ.wits ++ ψ.wits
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

/-- Does an `invoked` atom occur. -/
def usesInvk : Formula → Bool
  | .invk _ | .invkBot => true
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.usesInvk
  | .conj φ ψ | .disj φ ψ => φ.usesInvk || ψ.usesInvk
  | _ => false

/-- `a` of FS-4.3: the largest length of `x̄` in a counting subformula. -/
def cntAr : Formula → Nat
  | .count _ xs φ => max xs.length φ.cntAr
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .sum _ _ _ φ => φ.cntAr
  | .conj φ ψ | .disj φ ψ => max φ.cntAr ψ.cntAr
  | _ => 0

/-- `fv(φ)`: the free individual variables (FS-12.7 `U_φ(b) := fv(φ) \ B`). -/
def fv : Formula → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.vars ts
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

end Formula

/-! ## Semantics (FS-4.3) -/

/-- `D_s`: "for a storable sort `s`, `D_s := {v ∈ D : sort(v) = s}`;
`D_Num := {0, 1, …, N}`". -/
def domS (D : List Val) (N : Nat) (s : Srt) : List Val :=
  if s = .num then (List.range (N + 1)).map Val.num
  else D.filter (fun v => decide (v.srt? = some s))

def tuples (D : List Val) (N : Nat) : List Srt → List (List Val)
  | [] => [[]]
  | s :: ss => (domS D N s).flatMap (fun v => (tuples D N ss).map (v :: ·))

def setE (env : Nat → Val) (x : Nat) (v : Val) : Nat → Val :=
  fun y => if y = x then v else env y

def bindL (env : Nat → Val) : List Nat → List Val → (Nat → Val)
  | x :: xs, v :: vs => bindL (setE env x v) xs vs
  | _, _ => env

/-- Unbind the variables `xs` ("renamed apart from `B`", "with `x̄` unbound"). -/
def unbind (env : Nat → Val) (xs : List Nat) : Nat → Val :=
  fun y => if y ∈ xs then .bot else env y

def setR (ρ : Nat → List (List Val)) (X : Nat) (R : List (List Val)) :
    Nat → List (List Val) :=
  fun Y => if Y = X then R else ρ Y

/-- Β₀ `+`; any other input (including `⊥`) gives `⊥`. -/
def addV : Val → Val → Val
  | .int a, .int b => .int (a + b)
  | _, _ => .bot

def subV : Val → Val → Val
  | .int a, .int b => .int (a - b)
  | _, _ => .bot

/-- FS-1.3: "`len : Str → Int` (number of bytes)". -/
def lenV : Val → Val
  | .str s => .int s.length
  | _ => .bot

/-- FS-1.3: "`<` on `Int` (numeric), on `Str` (bytewise lexicographic, a proper
prefix smaller [Fix]) and on `Num`". False on every other input. -/
def ltV : Val → Val → Bool
  | .int a, .int b => decide (a < b)
  | .str a, .str b => decide (a < b)
  | .num a, .num b => decide (a < b)
  | _, _ => false

/-- FS-4.3 "`z_j(t̄)` denotes `z` if `(j, val(t̄), z) ∈ Z`, and `⊥` otherwise". -/
def mintLookup (P : Params) (j : Nat) (t : List Val) : Val :=
  match P.minted.find? (fun e => decide (e.1 = j) && decide (e.2.1 = t)) with
  | some e => .id e.2.2
  | none => .bot

def evalT (P : Params) (env : Nat → Val) : Term → Val
  | .var x => env x
  | .const v => v
  | .arg i => P.args.getD i .bot
  | .mint j xs => mintLookup P j (xs.map env)
  | .principal => P.principal
  | .add a b => addV (evalT P env a) (evalT P env b)
  | .sub a b => subV (evalT P env a) (evalT P env b)
  | .len a => lenV (evalT P env a)

def ifpIter (cands : List (List Val)) (step : List (List Val) → List Val → Bool) :
    Nat → List (List Val) → List (List (List Val))
  | 0, X => [X]
  | n + 1, X =>
    let new := cands.filter (fun a => !decide (a ∈ X) && step X a)
    if new = [] then [X] else X :: ifpIter cands step n (X ++ new)

/-- The IFP stages `X₀ = ∅, X₁, …, X_m` (`X_{m+1} = X_m`). -/
def ifpStages (cands : List (List Val)) (step : List (List Val) → List Val → Bool) :
    List (List (List Val)) :=
  ifpIter cands step (cands.length + 1) []

def ifpLoop (cands : List (List Val)) (step : List (List Val) → List Val → Bool) :
    List (List Val) :=
  (ifpStages cands step).getLastD []

def tcReach (cands : List (List Val)) (edge : List Val → List Val → Bool) (s : List Val) :
    List (List Val) :=
  ifpLoop cands (fun X b => edge s b || X.any (fun a => edge a b))

def sumI : List Int → Int
  | [] => 0
  | z :: zs => z + sumI zs

/-- An atom holds iff no argument is `⊥` and the tuple is in the relation. -/
def atomIn (vs : List Val) (R : List (List Val)) : Bool := noBot vs && decide (vs ∈ R)

/-- The witness relation `W_j` (an out-of-range `j` gives `∅`). -/
def witRel (P : Params) (j : Nat) : List (List Val) :=
  (P.wit.filter (fun e => decide (e.1 = j))).map Prod.snd

/-- Satisfaction over a fixed local domain `D` with `Num` bound `N` (FS-4.3). -/
def evalD (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => atomIn (ts.map (evalT P env)) (S r)
  | .wit j ts, env, _ => atomIn (ts.map (evalT P env)) (witRel P j)
  | .xrel X ts, env, ρ => atomIn (ts.map (evalT P env)) (ρ X)
  | .eq a b, env, _ =>
    !(evalT P env a).isBot && !(evalT P env b).isBot && decide (evalT P env a = evalT P env b)
  | .lt a b, env, _ => ltV (evalT P env a) (evalT P env b)
  | .invk o, _, _ => decide (P.invoked = some o)
  | .invkBot, _, _ => decide (P.invoked = none)
  | .neg φ, env, ρ => !evalD D N S P φ env ρ
  | .conj φ ψ, env, ρ => evalD D N S P φ env ρ && evalD D N S P ψ env ρ
  | .disj φ ψ, env, ρ => evalD D N S P φ env ρ || evalD D N S P ψ env ρ
  | .ex x s φ, env, ρ => (domS D N s).any (fun v => evalD D N S P φ (setE env x v) ρ)
  | .all x s φ, env, ρ => (domS D N s).all (fun v => evalD D N S P φ (setE env x v) ρ)
  | .ifp X xs φ ts, env, ρ =>
    atomIn (ts.map (evalT P env))
      (ifpLoop (tuples D N (xs.map Prod.snd))
        (fun R a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)))
  | .tc xs ys φ ss ts, env, ρ =>
    atomIn (ts.map (evalT P env))
      (tcReach (tuples D N (xs.map Prod.snd))
        (fun a b => evalD D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (ss.map (evalT P env)))
  | .count t xs φ, env, ρ =>
    decide (evalT P env t = .num ((tuples D N (xs.map Prod.snd)).countP
      (fun a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
  | .sum t xs u φ, env, ρ =>
    decide (evalT P env t = .int (sumI ((tuples D N (xs.map Prod.snd)).map
      (fun a => if evalD D N S P φ (bindL env (xs.map Prod.fst) a) ρ
        then (evalT P (bindL env (xs.map Prod.fst) a) u).toInt else 0))))

/-! ## FS-12.7 E₀^u, the step-count cost function -/

/-- A sort context: the sort of each variable's binder. -/
abbrev SCtx := Nat → Option Srt

def setG (Γ : SCtx) (x : Nat) (s : Srt) : SCtx := fun y => if y = x then some s else Γ y

def setGL (Γ : SCtx) : List (Nat × Srt) → SCtx
  | [] => Γ
  | (x, s) :: xs => setGL (setG Γ x s) xs

def Γ0 : SCtx := fun _ => none

/-- `U(b)`: the unbound (sorted) variables among `xs`, as a set. -/
def unboundV (Γ : SCtx) (env : Nat → Val) (xs : List Nat) : List Nat :=
  dedup (xs.filter (fun x => (env x).isBot && (Γ x).isSome))

/-- `U_φ(b) := fv(φ) \ B`. -/
def Uf (Γ : SCtx) (env : Nat → Val) (φ : Formula) : List Nat := unboundV Γ env φ.fv

/-- "`Enum(U) := ∏_{x ∈ U} D_{sort(x)}` … `Enum(∅) = {∅}`", as the list of the
extended bindings `b ∪ a`. -/
def enumE (D : List Val) (N : Nat) (Γ : SCtx) : List Nat → (Nat → Val) → List (Nat → Val)
  | [], env => [env]
  | x :: xs, env => match Γ x with
    | some s => (domS D N s).flatMap (fun v => enumE D N Γ xs (setE env x v))
    | none => enumE D N Γ xs env

/-- "A term is **ground** under `b` iff all its variables are in `B`". -/
def groundT (env : Nat → Val) (t : Term) : Bool := t.vars.all (fun x => !(env x).isBot)

/-- "A position of an atom is **bare** iff its term is a single variable". -/
def isBare : Term → Bool
  | .var _ => true
  | _ => false

def isVar? : Term → Option Nat
  | .var x => some x
  | _ => none

/-- **Term cost** `tc(t, b)`: "a variable, a constant, `principal` or `$i`
costs 0; `z_j(t̄)` costs `1 + Σ tc(tᵢ) + cells_u(val t̄)`; `t ± t′` costs
`1 + tc(t) + tc(t′) + cells_u(val t) + cells_u(val t′)`; `len(t)` costs
`1 + tc(t)`." (The arguments of `z_j` are variables, L2, so `Σ tc(tᵢ) = 0`.) -/
def tcost (u : Nat) (P : Params) (env : Nat → Val) : Term → Nat
  | .mint _ xs => 1 + cellsT u (xs.map env)
  | .add a b | .sub a b => 1 + tcost u P env a + tcost u P env b +
      cellsV u (evalT P env a) + cellsV u (evalT P env b)
  | .len a => 1 + tcost u P env a
  | _ => 0

/-- "**Comparison cost:** `cmp(v, v′) := min(cells_u(v), cells_u(v′))`. It is 0
if either side is `⊥`." -/
def cmpC (u : Nat) (v v' : Val) : Nat :=
  if v.isBot || v'.isBot then 0 else min (cellsV u v) (cellsV u v')

/-- Row (A1) for `R(t̄)` over the rows `R` (a finite set): "Let `V₀` be the
unbound variables in non-bare positions. Cost: `Σ_{a ∈ Enum(V₀)} E′(b ∪ a)`,
where `E′(b′) := 1 + Σ_{i ∈ P}(tc(tᵢ, b′) + cells_u(val tᵢ)) + |M|`, `P` is the
set of ground positions under `b′`, and `M := {r ∈ R : rᵢ = val(tᵢ) for all
i ∈ P}`. If some ground term is `⊥`, then `M := ∅`." -/
def atomCost (u : Nat) (D : List Val) (N : Nat) (P : Params) (Γ : SCtx) (env : Nat → Val)
    (ts : List Term) (R : List (List Val)) : Nat :=
  sumL (enumE D N Γ (unboundV Γ env (Terms.vars (ts.filter (fun t => !isBare t)))) env)
    (fun e =>
      let gp := ts.zipIdx.filter (fun ti => groundT e ti.1)
      1 + sumL gp (fun ti => tcost u P e ti.1 + cellsV u (evalT P e ti.1)) +
        (if gp.any (fun ti => (evalT P e ti.1).isBot) then 0
         else ((dedup R).filter (fun r =>
           gp.all (fun ti => decide (r[ti.2]? = some (evalT P e ti.1))))).length))

/-- Breadth-first layers of `Reach⁺(a)`: layer `k` (from 1) is the set of
candidates at shortest path length exactly `k` (paths of length ≥ 1). -/
def bfs (cands : List (List Val)) (edge : List Val → List Val → Bool) :
    Nat → List (List Val) → List (List Val) → List (List (List Val))
  | 0, _, _ => []
  | n + 1, frontier, visited =>
    let nxt := cands.filter (fun b => !decide (b ∈ visited) && frontier.any (fun a => edge a b))
    if nxt = [] then [] else nxt :: bfs cands edge n nxt (visited ++ nxt)

def layers (cands : List (List Val)) (edge : List Val → List Val → Bool) (a : List Val) :
    List (List (List Val)) :=
  bfs cands edge (cands.length + 1) [a] []

/-- Index of the first layer containing `c`. -/
def firstIdx (c : List Val) : List (List (List Val)) → Option Nat
  | [] => none
  | L :: Ls => if c ∈ L then some 0 else (firstIdx c Ls).map (· + 1)

/-- `d⁺(ā, c̄)`: "the shortest path length ≥ 1, or ∞" (`none`). -/
def dplus (cands : List (List Val)) (edge : List Val → List Val → Bool) (a c : List Val) :
    Option Nat :=
  (firstIdx c (layers cands edge a)).map (· + 1)

/-- `lev(ā, ā′)`: "0 if `ā′ = ā` and otherwise the shortest path length". -/
def lev (cands : List (List Val)) (edge : List Val → List Val → Bool) (a a' : List Val) :
    Option Nat :=
  if a' = a then some 0 else dplus cands edge a a'

/-- `n < m` with `none = ∞`. -/
def ltO : Option Nat → Option Nat → Bool
  | some n, some m => decide (n < m)
  | some _, none => true
  | none, _ => false

/-- `Exp(ā) := {ā} ∪ Reach⁺(ā)`. -/
def expS (cands : List (List Val)) (edge : List Val → List Val → Bool) (a : List Val) :
    List (List Val) :=
  dedup (a :: (layers cands edge a).flatten)

/-- `Fwd_all(ā) := Σ_{ā′ ∈ Exp(ā)} fx(ā′)`. -/
def fwdAll (cands : List (List Val)) (edge : List Val → List Val → Bool)
    (fx : List Val → Nat) (a : List Val) : Nat :=
  sumL (expS cands edge a) fx

/-- `Fwd_until(ā, c̄) := Σ_{ā′ ∈ Exp(ā), lev(ā, ā′) < d⁺(ā, c̄)} fx(ā′)`. -/
def fwdUntil (cands : List (List Val)) (edge : List Val → List Val → Bool)
    (fx : List Val → Nat) (a c : List Val) : Nat :=
  sumL (expS cands edge a)
    (fun a' => if ltO (lev cands edge a a') (dplus cands edge a c) then fx a' else 0)

/-- `|X_{i+1} \ X_i|` as sets. -/
def cardDiff (Y X : List (List Val)) : Nat := (dedup (Y.filter (fun t => !decide (t ∈ X)))).length

/-- `Σ_{i=0}^{m} (F(X_i) + c·|X_{i+1} \ X_i|)` over the stage list `X₀ … X_m`
(with `X_{m+1} = X_m`). -/
def stageSum (F : List (List Val) → Nat) (c : Nat) : List (List (List Val)) → Nat
  | [] => 0
  | [X] => F X
  | X :: Y :: Xs => F X + c * cardDiff Y X + stageSum F c (Y :: Xs)

/-- **FS-12.7 `E(φ, b)`, row by row.** `u` is the cell width; `D`, `N` are the
sorted domains "of the enclosing sentence or query"; `Γ` the binder sorts; `env`
the binding (`⊥` = unbound); `ρ` the relation variables. -/
def costE (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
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
    sumL (enumE D N Γ (Uf Γ env φ) env) (fun e => 1 + costE u D N S P φ Γ e ρ)
  -- (C) "`E(φ, b) + Σ_{b′ ∈ gen(φ, b)} E(ψ, b′)`"
  | .conj φ ψ, Γ, env, ρ =>
    costE u D N S P φ Γ env ρ +
      sumL (enumE D N Γ (Uf Γ env φ) env)
        (fun e => if evalD D N S P φ e ρ then costE u D N S P ψ Γ e ρ else 0)
  -- (D) "If `U_φ(b) = U_ψ(b)`: `1 + E(φ, b) + E(ψ, b)`. Otherwise:
  -- `Σ_{a ∈ Enum(U_{φ∨ψ}(b))} (1 + E(φ, b ∪ a) + E(ψ, b ∪ a))`"
  | .disj φ ψ, Γ, env, ρ =>
    if (Uf Γ env φ).all (· ∈ Uf Γ env ψ) && (Uf Γ env ψ).all (· ∈ Uf Γ env φ) then
      1 + costE u D N S P φ Γ env ρ + costE u D N S P ψ Γ env ρ
    else sumL (enumE D N Γ (unboundV Γ env (φ.fv ++ ψ.fv)) env)
      (fun e => 1 + costE u D N S P φ Γ e ρ + costE u D N S P ψ Γ e ρ)
  -- (E) "`∃x:s.φ` (x renamed apart from B): `1 + E(φ, b)`"
  | .ex x s φ, Γ, env, ρ => 1 + costE u D N S P φ (setG Γ x s) (unbind env [x]) ρ
  -- (F) "`∀x:s.φ`: `E(¬∃x:s.¬φ, b)`", expanded through rows (N), (E), (N)
  | .all x s φ, Γ, env, ρ =>
    sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y = x)))) env)
      (fun e => 2 + sumL (enumE D N (setG Γ x s) (Uf (setG Γ x s) (unbind e [x]) φ)
        (unbind e [x])) (fun e' => 1 + costE u D N S P φ (setG Γ x s) e' ρ))
  -- (IFP) "Enumerate the unbound free variables of φ other than `x̄`: `Σ_a(…)`.
  -- With them bound, and with stages `X_i`: `1 + Σ_{i=0}^{m} (E(φ, b; X := X_i)
  -- + 2^{|x̄|}·|X_{i+1} \ X_i|)`, with `x̄` unbound in each stage, plus the cost of
  -- atom (A1) `X_∞(t̄)`"
  | .ifp X xs φ ts, Γ, env, ρ =>
    sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let st := ifpStages (tuples D N (xs.map Prod.snd))
          (fun R a => evalD D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
        1 + stageSum (fun R => costE u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) (setR ρ X R))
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
          let edge := fun a b => evalD D N S P φ (bindL (bindL e2 xv a) yv b) ρ
          let redge := fun a b => edge b a
          let fx := fun a => 1 + costE u D N S P φ Γ' (bindL (unbind e2 yv) xv a) ρ
          let bx := fun a => 1 + costE u D N S P φ Γ' (bindL (unbind e2 xv) yv a) ρ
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
        2 + tcost u P e t + costE u D N S P φ Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf Γ' e0 φ) e0) (fun e' => if evalD D N S P φ e' ρ then 1 else 0))
  -- (SUM) "As (CNT), plus `Σ_{b′ ∈ gen} (1 + tc(u, b′) + cells_u(val u))`"
  | .sum t xs w φ, Γ, env, ρ =>
    sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare t then [] else t.vars))) env)
      (fun e =>
        let Γ' := setGL Γ xs
        let e0 := unbind e (xs.map Prod.fst)
        2 + tcost u P e t + costE u D N S P φ Γ' e0 ρ +
          sumL (enumE D N Γ' (Uf Γ' e0 φ) e0) (fun e' => if evalD D N S P φ e' ρ then 1 else 0) +
          sumL (enumE D N Γ' (Uf Γ' e0 φ) e0) (fun e' =>
            if evalD D N S P φ e' ρ then 1 + tcost u P e' w + cellsV u (evalT P e' w) else 0))

/-! ## Domains, sentences and queries -/

/-- `vals(S, refs(φ))`. -/
def headVals (rs : List Ref) (S : Struct) : List Val :=
  rs.flatMap (fun r => (S r).flatten)

/-- `mvals(φ, ū, π̄)` (R-DOM): "`args[i]` for each `$i` that occurs (if it is
defined); every value in `W_j` for each `WIT_j` that occurs; every `z` with
`(j, ·, z) ∈ Z` for each `z_j` that occurs; `p`, if `principal` occurs; `inv`,
if an `invoked` atom occurs and `inv ≠ ⊥`." -/
def mvals (as ms ws : List Nat) (pr iv : Bool) (P : Params) : List Val :=
  as.map (fun i => P.args.getD i .bot) ++
    ws.flatMap (fun j => (P.wit.filter (fun e => decide (e.1 = j))).flatMap Prod.snd) ++
    ms.flatMap (fun j => (P.minted.filter (fun e => decide (e.1 = j))).map
      (fun e => Val.id e.2.2)) ++
    (if pr then [P.principal] else []) ++
    (if iv then (P.invoked.map Val.id).toList else [])

/-- Members of `D`: storable values only (no `⊥`, no `Num` literal). -/
def domOK (v : Val) : Bool := match v.srt? with | some .num => false | some _ => true | none => false

/-- **The local domain** `D(φ, S, π̄) := vals(S, refs(φ)) ∪ consts(φ, ū) ∪
mvals(φ, ū, π̄)` (FS-4.3), "excluding `Num` literals". -/
def dom (φ : Formula) (ts : List Term) (S : Struct) (P : Params) : List Val :=
  dedup ((headVals φ.refs S ++ (φ.consts ++ Terms.consts ts) ++
    mvals (φ.args ++ Terms.args ts) (φ.mints ++ Terms.mints ts) φ.wits
      (φ.usesPrin || Terms.usesPrin ts) φ.usesInvk P).filter domOK)

/-- `N := |D|^a`, `a := max(1, cntAr φ)`. -/
def numBound (D : List Val) (φ : Formula) : Nat := D.length ^ (max 1 φ.cntAr)

def env0 : Nat → Val := fun _ => .bot
def ρ0 : Nat → List (List Val) := fun _ => []

/-- Sentence satisfaction `eval(φ, S, π̄)`. -/
def eval (φ : Formula) (S : Struct) (P : Params) : Bool :=
  let D := dom φ [] S P
  evalD D (numBound D φ) S P φ env0 ρ0

/-- **Sentence cost** "`E₀^u(φ, S, π̄) := E(φ, ∅)`". -/
def costU (u : Nat) (φ : Formula) (S : Struct) (P : Params) : Nat :=
  let D := dom φ [] S P
  costE u D (numBound D φ) S P φ Γ0 env0 ρ0

/-- Fuel is always counted in `E^{64}` steps (FS-4.6, FS-7 step 9). -/
def cost (φ : Formula) (S : Struct) (P : Params) : Nat := costU 64 φ S P

/-- Query answer: "the **set** `{val(ū[b]) : b an assignment of x̄ into D
satisfying φ, with no component ⊥}`". -/
def evalQ (q : Query) (S : Struct) (P : Params) : List (List Val) :=
  let D := dom q.φ q.out S P
  (((tuples D (numBound D q.φ) (q.xs.map Prod.snd)).filter
      (fun a => evalD D (numBound D q.φ) S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).map
    (fun a => q.out.map (evalT P (bindL env0 (q.xs.map Prod.fst) a)))).filter noBot

/-- **Query cost** "`costQ^u({ū : φ}) := 1 + E(φ, ∅) + Σ_{b ∈ gen(φ, ∅)}
Σ_{a ∈ Enum(x̄ \ fv(φ))} (1 + Σᵢ tc(uᵢ, b ∪ a))`". -/
def costQU (u : Nat) (q : Query) (S : Struct) (P : Params) : Nat :=
  let D := dom q.φ q.out S P
  let N := numBound D q.φ
  let Γ := setGL Γ0 q.xs
  1 + costE u D N S P q.φ Γ env0 ρ0 +
    sumL (enumE D N Γ (Uf Γ env0 q.φ) env0) (fun b =>
      if evalD D N S P q.φ b ρ0 then
        sumL (enumE D N Γ (unboundV Γ b ((q.xs.map Prod.fst).filter (fun x => !decide (x ∈ q.φ.fv)))) b)
          (fun a => 1 + sumL q.out (fun t => tcost u P a t))
      else 0)

/-! ## Static checks (FS-5.2(3), F9) -/

/-- The static sort of an output term, given the bound variables' sorts and the
argument signature `Asig`. `none` = not statically sorted (rejected by MO2). -/
def Term.sortOf (xs : List (Nat × Srt)) (asig : List Srt) : Term → Option Srt
  | .var x => (xs.reverse.find? (fun e => decide (e.1 = x))).map Prod.snd
  | .const v => v.srt?
  | .arg i => asig[i]?
  | .mint _ _ => some .ident
  | .principal => some .prin
  | .add _ _ | .sub _ _ | .len _ => some .int

/-- FS-5.2(5): output sorts of a query (`none` if some output term has no static
sort, or the bound variables are not distinct). -/
def Query.outSorts (asig : List Srt) (q : Query) : Option (List Srt) :=
  if (q.xs.map Prod.fst).Nodup then q.out.mapM (Term.sortOf q.xs asig) else none

/-- FS-5.2(3) index ranges: "Every `$i` has `1 ≤ i ≤ |Asig|`. Every `WIT_j` has
`1 ≤ j ≤ |Wsig|`. Every `z_j(t̄)` has `1 ≤ j ≤ |N|`, with `|t̄|` equal to the output
arity of `q_j`." (0-based here.) `mintOK = false` forbids `z_j` (FS-4.1: `z_j` is
allowed only in `D_h`, `I_h` and `Out`); program formulas contain no `invoked`
atom (FS-4.1 context table). Atom-level well-sortedness is **not** checked
(F-008 F9; no core theorem depends on it). -/
def Formula.progOK (nA nW : Nat) (mintArs : List Nat) (mintOK : Bool) (φ : Formula) : Bool :=
  φ.args.all (· < nA) && φ.wits.all (· < nW) && !φ.usesInvk &&
    (if mintOK then φ.mintAr.all (fun e => decide (mintArs[e.1]? = some e.2)) else φ.mintAr.isEmpty)

def Query.progOK (nA nW : Nat) (mintArs : List Nat) (mintOK : Bool) (q : Query) : Bool :=
  q.φ.progOK nA nW mintArs mintOK && (Terms.args q.out).all (· < nA) &&
    (if mintOK then (Terms.mintAr q.out).all (fun e => decide (mintArs[e.1]? = some e.2))
     else (Terms.mintAr q.out).isEmpty)

end Quintessence.C42
