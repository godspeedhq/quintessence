/-!
# C-4.1 FS-1 / FS-4: the logic L₀ as a deep embedding (Model-C4.1)

Status: **Definition.** A model of `foundations/candidates/C-4.1.md` FS-1.1–FS-1.4
and FS-4.1–FS-4.3, derived from F-006's `Quintessence.C4.Logic` (which is kept
unchanged as the record for F-006). Properties are in `C41/LogicProps.lean`.

## Model changes applied here (C-4.1 §8′.0)

* **M7 (R-DOM).** Only the repaired local domain exists: the parameter part of
  `D(φ, S, π̄)` is `mvals(φ, ū, π̄)`, "exactly the parameter values that φ or ū
  **mentions**" (FS-4.3). There is no `lit` switch.
* **M8 (⊥).** `Val.bot` is `⊥`. FS-4.3: "`z_j(t̄)` denotes `z` if
  `(j, val(t̄), z) ∈ Z`, and `⊥` otherwise. A Β₀ application with a `⊥` argument
  is `⊥`. An atom with a `⊥` argument is **false**. A query output tuple with a
  `⊥` component is omitted." `⊥` has no sort, so it is never in any `D_s`.
* **M9 (Num).** FS-4.3: "`D_Num := {0, 1, …, N}` with `N := |D|^a` and
  `a := max(1, the largest length of x̄ in any counting subformula)`".
* **M10 (bytes).** FS-1.3: "`len : Str → Int` (number of bytes)" and "`<` on
  `Str` (bytewise lexicographic, with a proper prefix smaller)". Strings are
  compared and measured on `String.toUTF8`.
* **M11 (E₀ table) — NOT applied.** `costD` below is F-006's total-binding upper
  bound (C4 L6), with two fixes: an atom's match count is `0/1` membership
  (FS-12.7 A1 with every position ground: `M ⊆ {val t̄}`), and a `⊥` argument
  makes `M = ∅`. It does not take the cell width `u`. FS-12.7's binding-based
  table is **not** modelled (recorded in F-007 §3 as deviation D-E0). Every core
  theorem is stated for an arbitrary `Logic` record, so it covers any E₀ that is
  a function of `(φ, S|refs φ, π̄)`; only MC-T4/T10a′ (about *this* `costD`) and
  the cost targets depend on the table.

## Forced choices carried over from F-006 (L1, L2, L5) or new

* L1. Well-sortedness of formulas (𝓛0) is not checked here; ill-sorted atoms
  evaluate (e.g. `<` on Idents is false). Output-term sorts *are* checked by the
  core (MO2, FS-5.2(5)), via `Query.outSorts`.
* L2. Minted constants `z_j(x̄)` take a tuple of variables.
* L5. IFP / TC by inflationary iteration with fuel `|candidates| + 1`.
* L8 (new). An out-of-range `$i` is ill-formed (FS-5.2(3)); the model evaluates
  it to `⊥` so that it is total. An unbound variable is `⊥`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C41

/-- FS-1.2 storable sorts plus the counting sort `Num` (FS-4.3). -/
inductive Srt where
  | ident | int | str | bool | prin | num
  deriving DecidableEq, Repr

/-- FS-1.1/1.2 values, `Num`, and `⊥` (M8). -/
inductive Val where
  | id (i : Nat)
  | int (z : Int)
  | str (s : String)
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

/-- FS-4.2 formulas (as in F-006). `invk o` is `invoked = o`; `invk⊥` is
`invoked = ⊥` (new in FS-4.1 of C-4.1). -/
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

/-- A local structure: the value of every head reference (FS-4.3). -/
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

def Term.usesPrin : Term → Bool
  | .principal => true
  | .add a b | .sub a b => a.usesPrin || b.usesPrin
  | .len a => a.usesPrin
  | _ => false

def Terms.consts (ts : List Term) : List Val := ts.flatMap Term.consts
def Terms.args (ts : List Term) : List Nat := ts.flatMap Term.args
def Terms.mints (ts : List Term) : List Nat := ts.flatMap Term.mints
def Terms.usesPrin (ts : List Term) : Bool := ts.any Term.usesPrin

namespace Formula

/-- `refs(φ)` (FS-4.2 "Heads"). -/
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

end Formula

/-! ## Semantics (FS-4.3) -/

/-- Remove duplicates (keeps the last occurrence). -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

/-- `D_s`: "for a storable sort `s`, `D_s := {v ∈ D : sort(v) = s}`; for `Num`,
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

/-- M10: "`len : Str → Int` (number of bytes)". -/
def lenV : Val → Val
  | .str s => .int s.utf8ByteSize
  | _ => .bot

/-- M10: "`<` on `Int` (numeric), on `Str` (bytewise lexicographic, with a proper
prefix smaller), and on `Num` (numeric)". False on every other input. -/
def ltV : Val → Val → Bool
  | .int a, .int b => decide (a < b)
  | .str a, .str b => decide (a.toUTF8.toList < b.toUTF8.toList)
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

/-- An atom holds iff no argument is `⊥` and the tuple is in the relation (M8). -/
def atomIn (vs : List Val) (R : List (List Val)) : Bool := noBot vs && decide (vs ∈ R)

/-- Satisfaction over a fixed local domain `D` with `Num` bound `N` (FS-4.3). -/
def evalD (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => atomIn (ts.map (evalT P env)) (S r)
  | .wit j ts, env, _ =>
    noBot (ts.map (evalT P env)) && decide ((j, ts.map (evalT P env)) ∈ P.wit)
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

def Term.cost : Term → Nat
  | .add a b | .sub a b => 1 + a.cost + b.cost
  | .len a => 1 + a.cost
  | _ => 0

def Terms.cost (ts : List Term) : Nat := (ts.map Term.cost).sum

/-- The E₀ charge of this model: F-006's total-binding upper bound (M11 **not**
applied; see the module doc). -/
def costD (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → Nat
  | .rel r ts, env, _ =>
    1 + (if atomIn (ts.map (evalT P env)) (S r) then 1 else 0) + Terms.cost ts
  | .wit j ts, env, _ =>
    1 + (if decide ((j, ts.map (evalT P env)) ∈ P.wit) then 1 else 0) + Terms.cost ts
  | .xrel _ ts, _, _ => 1 + Terms.cost ts
  | .eq a b, _, _ | .lt a b, _, _ => 1 + a.cost + b.cost
  | .invk _, _, _ | .invkBot, _, _ => 1
  | .neg φ, env, ρ => 1 + costD D N S P φ env ρ
  | .conj φ ψ, env, ρ =>
    costD D N S P φ env ρ + (if evalD D N S P φ env ρ then costD D N S P ψ env ρ else 0)
  | .disj φ ψ, env, ρ => 1 + costD D N S P φ env ρ + costD D N S P ψ env ρ
  | .ex x s φ, env, ρ | .all x s φ, env, ρ =>
    1 + ((domS D N s).map (fun v => costD D N S P φ (setE env x v) ρ)).sum
  | .ifp X xs φ ts, env, ρ =>
    1 + Terms.cost ts +
      ((ifpStages (tuples D N (xs.map Prod.snd))
          (fun R a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R))).map
        (fun R => ((tuples D N (xs.map Prod.snd)).map
          (fun a => costD D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R))).sum)).sum
  | .tc xs ys φ ss ts, env, ρ =>
    1 + Terms.cost ss + Terms.cost ts +
      ((tuples D N (xs.map Prod.snd)).map (fun a => ((tuples D N (xs.map Prod.snd)).map
        (fun b => costD D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b)
          ρ)).sum)).sum
  | .count t xs φ, env, ρ =>
    2 + t.cost + ((tuples D N (xs.map Prod.snd)).map
      (fun a => costD D N S P φ (bindL env (xs.map Prod.fst) a) ρ)).sum
  | .sum t xs u φ, env, ρ =>
    2 + t.cost + u.cost + ((tuples D N (xs.map Prod.snd)).map
      (fun a => costD D N S P φ (bindL env (xs.map Prod.fst) a) ρ)).sum

/-- `vals(S, refs(φ))`. -/
def headVals (rs : List Ref) (S : Struct) : List Val :=
  rs.flatMap (fun r => (S r).flatten)

/-- `mvals(φ, ū, π̄)` (R-DOM, M7): "`args[i]` for each `$i` occurring; every value
in the tuples of `W_j`, for each `WIT_j` occurring; every `z` with `(j, ·, z) ∈ Z`,
for each `z_j` occurring; `p`, if `principal` occurs; `inv`, if an `invoked`
atom occurs and `inv ≠ ⊥`." -/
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
mvals(φ, ū, π̄)` (FS-4.3). `⊥` and `Num` literals are removed (they have no
storable sort and never range over `D_s`). -/
def dom (φ : Formula) (ts : List Term) (S : Struct) (P : Params) : List Val :=
  dedup ((headVals φ.refs S ++ (φ.consts ++ Terms.consts ts) ++
    mvals (φ.args ++ Terms.args ts) (φ.mints ++ Terms.mints ts) φ.wits
      (φ.usesPrin || Terms.usesPrin ts) φ.usesInvk P).filter domOK)

/-- `N := |D|^a`, `a := max(1, cntAr φ)` (M9). -/
def numBound (D : List Val) (φ : Formula) : Nat := D.length ^ (max 1 φ.cntAr)

def env0 : Nat → Val := fun _ => .bot
def ρ0 : Nat → List (List Val) := fun _ => []

/-- Sentence satisfaction `eval(φ, S, π̄)`. -/
def eval (φ : Formula) (S : Struct) (P : Params) : Bool :=
  let D := dom φ [] S P
  evalD D (numBound D φ) S P φ env0 ρ0

/-- This model's E₀ charge of a sentence. -/
def cost (φ : Formula) (S : Struct) (P : Params) : Nat :=
  let D := dom φ [] S P
  costD D (numBound D φ) S P φ env0 ρ0

/-- Query answer: "`{val(ū[b]) : b an assignment of x̄ into D satisfying φ, no
component ⊥}`". -/
def evalQ (q : Query) (S : Struct) (P : Params) : List (List Val) :=
  let D := dom q.φ q.out S P
  (((tuples D (numBound D q.φ) (q.xs.map Prod.snd)).filter
      (fun a => evalD D (numBound D q.φ) S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).map
    (fun a => q.out.map (evalT P (bindL env0 (q.xs.map Prod.fst) a)))).filter noBot

def costQ (q : Query) (S : Struct) (P : Params) : Nat :=
  let D := dom q.φ q.out S P
  1 + Terms.cost q.out + ((tuples D (numBound D q.φ) (q.xs.map Prod.snd)).map
    (fun a => costD D (numBound D q.φ) S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).sum

/-! ## Output sorts (FS-5.2(5), M2) -/

/-- The static sort of an output term, given the bound variables' sorts and the
argument signature `Asig`. `none` = not statically sorted (rejected by MO2). -/
def Term.sortOf (xs : List (Nat × Srt)) (asig : List Srt) : Term → Option Srt
  | .var x => (xs.reverse.find? (fun e => decide (e.1 = x))).map Prod.snd
  | .const v => v.srt?
  | .arg i => asig[i]?
  | .mint _ _ => some .ident
  | .principal => some .prin
  | .add _ _ | .sub _ _ | .len _ => some .int

/-- Output sorts of a query (`none` if some output term has no static sort, or
the bound variables are not distinct). -/
def Query.outSorts (asig : List Srt) (q : Query) : Option (List Srt) :=
  if (q.xs.map Prod.fst).Nodup then q.out.mapM (Term.sortOf q.xs asig) else none

end Quintessence.C41
