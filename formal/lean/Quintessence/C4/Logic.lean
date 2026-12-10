/-!
# C-4 FS-4: the logic L₀ as a deep embedding

Status: **Definition** (a model of `foundations/candidates/C-4.md` FS-1, FS-4,
FS-12.7) plus the machine-checked properties MC-T4 (locality) and MC-T10(a)
(genericity) in `Quintessence.C4.LogicProps`.

§8 "Model-C4": "L₀ as a **deep embedding** (syntax, local-domain semantics, the
E₀ step function). F-004's S1 (`L` arbitrary) is *not* acceptable for MC-T4,
T5, T10 or T11." This file is that deep embedding.

## Simplifications and forced choices (recorded; repeated in F-006 §3)

* L1. **Sorting is dynamic.** Variables carry a sort (`Srt`) and range over the
  part of the local domain of that sort, as FS-4.3 says; but well-formedness
  (𝓛0) is not checked: an ill-sorted atom simply evaluates (e.g. `<` on an
  `Ident` is false). FS-4.2's "well-formedness is decidable in linear time" is
  therefore not formalised.
* L2. **Minted constants** `z_j(t̄)` take a tuple of *variables* (not terms).
* L3. **Undefined terms** (`$i` out of range, `z_j(t̄)` for a tuple that `q_j`
  did not return, `Β₀` ops on ill-sorted inputs) evaluate to the fixed
  non-`Ident` value `Val.dflt = bool false`. FS-4 does not say what they denote
  (**under-specification U-L1**).
* L4. **`Str` length** is `String.length` (characters, not bytes).
* L5. **IFP / TC** are computed by inflationary iteration with fuel
  `|candidates| + 1`, which always suffices because each non-final stage adds at
  least one new candidate tuple (Informal argument; standard).
* L6. **E₀ (FS-12.7)** is modelled under *total* bindings (every variable bound
  by enumeration over its sort's domain). Consequences: an atom costs
  `1 + |matching tuples|`; `∃x`/`∀x` cost the sum over the domain (the
  "no atom binds x" branch); `φ ∧ ψ` costs `E(φ) + [φ true]·E(ψ)` (the total-
  binding reading of `E(φ) + Σ_{b ∈ φ-bindings} E(ψ[b])`); TC is charged the
  "neither endpoint bound" naive cost `1 + Σ_a Σ_b E(φ(a,b))`; IFP is charged
  `1 + Σ_{stages} Σ_{candidates} E(φ)`. This is an upper bound on FS-12.7's
  binding-based charges; it is deterministic, computable and compositional
  (𝓛7), which is all MC-T14/T15 use. **FS-12.7 itself is under-specified** for
  bindings of `¬`, `∨` and nested quantifiers (**U-L2**).
* L7. **The local domain's parameter part** comes in two readings (`lit`):
  - `lit = true` (**literal FS-4.3**): `vals(π̄)` is *every* parameter value
    (arguments, witness values, minted Idents, principal, invoked);
  - `lit = false` (**repair**): only the parameter values the formula mentions.
  The difference is load-bearing for Inv-STATE (see `Frame.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C4

/-- FS-1 sorts, plus the counting sort `Num` of FS-4.3. -/
inductive Srt where
  | ident | int | str | bool | prin | num
  deriving DecidableEq, Repr

/-- FS-1.1/1.2 values: `Ident` (equality only), `Int`, `Str`, `Bool`, `Prin`,
and the counting sort `Num`. -/
inductive Val where
  | id (i : Nat)
  | int (z : Int)
  | str (s : String)
  | bool (b : Bool)
  | prin (p : Nat)
  | num (n : Nat)
  deriving DecidableEq, Repr

namespace Val

def srt : Val → Srt
  | .id _ => .ident | .int _ => .int | .str _ => .str
  | .bool _ => .bool | .prin _ => .prin | .num _ => .num

/-- The value of an undefined term (L3). -/
def dflt : Val := .bool false

def ident? : Val → Option Nat
  | .id i => some i
  | _ => none

def toInt : Val → Int
  | .int z => z
  | _ => 0

/-- Renaming of `Ident`s (FS-4.4 𝓛1, Th-G): only `Ident` values move. -/
def ren (π : Nat → Nat) : Val → Val
  | .id i => .id (π i)
  | .int z => .int z
  | .str s => .str s
  | .bool b => .bool b
  | .prin p => .prin p
  | .num n => .num n

end Val

/-- FS-4.1 head constants: plain `h` (pre-state), `h^post`, `h^ins`, `h^del`. -/
inductive Ref where
  | pre (h : Nat)
  | post (h : Nat)
  | ins (h : Nat)
  | del (h : Nat)
  deriving DecidableEq, Repr

def Ref.head : Ref → Nat
  | .pre h | .post h | .ins h | .del h => h

/-- FS-4.2 terms: "variables (sorted `Ident`, valued, or `Num`), constants, and
Β₀ applications", plus the parameters of FS-4.1: `$i` (`ARG`), minted constants
`z_j(x̄)` (L2) and `principal`. -/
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

/-- FS-4.2 formulas. `≤` is `lt ∨ eq`; `invk o` is the atom `invoked = o`;
`wit j` is the witness relation `WIT_j`; `xrel X` is an IFP relation variable.
`tc xs ys φ ss ts` is `[TC_{x̄,ȳ} φ](s̄, t̄)`; `count t xs φ` is `t = #x̄.φ`;
`sum t xs u φ` is `t = Σ_{x̄}[u : φ]`. -/
inductive Formula where
  | rel (r : Ref) (ts : List Term)
  | wit (j : Nat) (ts : List Term)
  | xrel (X : Nat) (ts : List Term)
  | eq (a b : Term)
  | lt (a b : Term)
  | invk (o : Nat)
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

/-- FS-4.2 queries `{ ū : φ }` with the bound variables `xs` listed. -/
structure Query where
  xs : List (Nat × Srt)
  out : List Term
  φ : Formula
  deriving DecidableEq, Repr

/-- The parameter tuple π̄ of §3.1: "(arguments, witness, minted identities,
principal, invoked)". `minted` lists `(j, t̄, z_j(t̄))`. -/
structure Params where
  args : List Val
  wit : List (Nat × List Val)
  minted : List (Nat × List Val × Nat)
  principal : Val
  invoked : Option Nat
  deriving DecidableEq, Repr

/-- A local structure: the value of every head constant (FS-4.1). -/
abbrev Struct := Ref → List (List Val)

/-! ## Syntax functions: heads, constants, mentioned parameters -/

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

/-- `heads(φ)` (𝓛4): the head constants named, with their state tag. -/
def refs : Formula → List Ref
  | .rel r _ => [r]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.refs
  | .conj φ ψ | .disj φ ψ => φ.refs ++ ψ.refs
  | _ => []

/-- `consts(φ)`; `invoked = o` contributes the `Ident` `o`. -/
def consts : Formula → List Val
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.consts ts
  | .eq a b | .lt a b => a.consts ++ b.consts
  | .invk o => [.id o]
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.consts
  | .conj φ ψ | .disj φ ψ => φ.consts ++ ψ.consts
  | .ifp _ _ φ ts => φ.consts ++ Terms.consts ts
  | .tc _ _ φ ss ts => φ.consts ++ Terms.consts ss ++ Terms.consts ts
  | .count t _ φ => t.consts ++ φ.consts
  | .sum t _ u φ => t.consts ++ u.consts ++ φ.consts

/-- Parameter mentions (used only by the repaired domain, L7). -/
def args : Formula → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.args ts
  | .eq a b | .lt a b => a.args ++ b.args
  | .invk _ => []
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.args
  | .conj φ ψ | .disj φ ψ => φ.args ++ ψ.args
  | .ifp _ _ φ ts => φ.args ++ Terms.args ts
  | .tc _ _ φ ss ts => φ.args ++ Terms.args ss ++ Terms.args ts
  | .count t _ φ => t.args ++ φ.args
  | .sum t _ u φ => t.args ++ u.args ++ φ.args

def mints : Formula → List Nat
  | .rel _ ts | .wit _ ts | .xrel _ ts => Terms.mints ts
  | .eq a b | .lt a b => a.mints ++ b.mints
  | .invk _ => []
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
  | .invk _ => false
  | .neg φ | .ex _ _ φ | .all _ _ φ => φ.usesPrin
  | .conj φ ψ | .disj φ ψ => φ.usesPrin || ψ.usesPrin
  | .ifp _ _ φ ts => φ.usesPrin || Terms.usesPrin ts
  | .tc _ _ φ ss ts => φ.usesPrin || Terms.usesPrin ss || Terms.usesPrin ts
  | .count t _ φ => t.usesPrin || φ.usesPrin
  | .sum t _ u φ => t.usesPrin || u.usesPrin || φ.usesPrin

def usesInvk : Formula → Bool
  | .invk _ => true
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.usesInvk
  | .conj φ ψ | .disj φ ψ => φ.usesInvk || ψ.usesInvk
  | _ => false

end Formula

/-! ## Semantics (FS-4.3) -/

/-- Remove duplicates, keeping the last occurrence. -/
def dedup : List Val → List Val
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

/-- "Each sort ranges over its part of `D`"; "`Num = {0, …, |D|}`". -/
def domS (D : List Val) (s : Srt) : List Val :=
  if s = .num then (List.range (D.length + 1)).map Val.num
  else D.filter (fun v => decide (v.srt = s))

/-- `D^{s̄}`: the tuples ranged over by quantified tuples, IFP/TC, counting. -/
def tuples (D : List Val) : List Srt → List (List Val)
  | [] => [[]]
  | s :: ss => (domS D s).flatMap (fun v => (tuples D ss).map (v :: ·))

def setE (env : Nat → Val) (x : Nat) (v : Val) : Nat → Val :=
  fun y => if y = x then v else env y

def bindL (env : Nat → Val) : List Nat → List Val → (Nat → Val)
  | x :: xs, v :: vs => bindL (setE env x v) xs vs
  | _, _ => env

def setR (ρ : Nat → List (List Val)) (X : Nat) (R : List (List Val)) :
    Nat → List (List Val) :=
  fun Y => if Y = X then R else ρ Y

def addV : Val → Val → Val
  | .int a, .int b => .int (a + b)
  | _, _ => Val.dflt

def subV : Val → Val → Val
  | .int a, .int b => .int (a - b)
  | _, _ => Val.dflt

def lenV : Val → Val
  | .str s => .int s.length
  | _ => Val.dflt

/-- FS-4.2 `<` "(`Int`, `Str` or `Num`)"; false on other sorts (L1). -/
def ltV : Val → Val → Bool
  | .int a, .int b => decide (a < b)
  | .str a, .str b => decide (a < b)
  | .num a, .num b => decide (a < b)
  | _, _ => false

def mintLookup (P : Params) (j : Nat) (t : List Val) : Val :=
  match P.minted.find? (fun e => decide (e.1 = j) && decide (e.2.1 = t)) with
  | some e => .id e.2.2
  | none => Val.dflt

def evalT (P : Params) (env : Nat → Val) : Term → Val
  | .var x => env x
  | .const v => v
  | .arg i => P.args.getD i Val.dflt
  | .mint j xs => mintLookup P j (xs.map env)
  | .principal => P.principal
  | .add a b => addV (evalT P env a) (evalT P env b)
  | .sub a b => subV (evalT P env a) (evalT P env b)
  | .len a => lenV (evalT P env a)

/-- Inflationary iteration; returns the list of stages `X₀ = ∅, X₁, …`, the last
being the fixpoint (L5). -/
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

/-- Tuples reachable from `s` in ≥ 1 `edge`-steps (TC as an IFP). -/
def tcReach (cands : List (List Val)) (edge : List Val → List Val → Bool) (s : List Val) :
    List (List Val) :=
  ifpLoop cands (fun X b => edge s b || X.any (fun a => edge a b))

def sumI : List Int → Int
  | [] => 0
  | z :: zs => z + sumI zs

/-- Satisfaction over a fixed local domain `D` (FS-4.3). -/
def evalD (D : List Val) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => decide (ts.map (evalT P env) ∈ S r)
  | .wit j ts, env, _ => decide ((j, ts.map (evalT P env)) ∈ P.wit)
  | .xrel X ts, env, ρ => decide (ts.map (evalT P env) ∈ ρ X)
  | .eq a b, env, _ => decide (evalT P env a = evalT P env b)
  | .lt a b, env, _ => ltV (evalT P env a) (evalT P env b)
  | .invk o, _, _ => decide (P.invoked = some o)
  | .neg φ, env, ρ => !evalD D S P φ env ρ
  | .conj φ ψ, env, ρ => evalD D S P φ env ρ && evalD D S P ψ env ρ
  | .disj φ ψ, env, ρ => evalD D S P φ env ρ || evalD D S P ψ env ρ
  | .ex x s φ, env, ρ => (domS D s).any (fun v => evalD D S P φ (setE env x v) ρ)
  | .all x s φ, env, ρ => (domS D s).all (fun v => evalD D S P φ (setE env x v) ρ)
  | .ifp X xs φ ts, env, ρ =>
    decide (ts.map (evalT P env) ∈
      ifpLoop (tuples D (xs.map Prod.snd))
        (fun R a => evalD D S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)))
  | .tc xs ys φ ss ts, env, ρ =>
    decide (ts.map (evalT P env) ∈
      tcReach (tuples D (xs.map Prod.snd))
        (fun a b => evalD D S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (ss.map (evalT P env)))
  | .count t xs φ, env, ρ =>
    decide (evalT P env t = .num ((tuples D (xs.map Prod.snd)).countP
      (fun a => evalD D S P φ (bindL env (xs.map Prod.fst) a) ρ)))
  | .sum t xs u φ, env, ρ =>
    decide (evalT P env t = .int (sumI ((tuples D (xs.map Prod.snd)).map
      (fun a => if evalD D S P φ (bindL env (xs.map Prod.fst) a) ρ
        then (evalT P (bindL env (xs.map Prod.fst) a) u).toInt else 0))))

def Term.cost : Term → Nat
  | .add a b | .sub a b => 1 + a.cost + b.cost
  | .len a => 1 + a.cost
  | _ => 0

def Terms.cost (ts : List Term) : Nat := (ts.map Term.cost).sum

/-- **E₀ (FS-12.7)**, the deterministic step count, under total bindings (L6). -/
def costD (D : List Val) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → Nat
  | .rel r ts, env, _ =>
    1 + (S r).countP (fun t => decide (t = ts.map (evalT P env))) + Terms.cost ts
  | .wit j ts, env, _ =>
    1 + P.wit.countP (fun t => decide (t = (j, ts.map (evalT P env)))) + Terms.cost ts
  | .xrel _ ts, _, _ => 1 + Terms.cost ts
  | .eq a b, _, _ | .lt a b, _, _ => 1 + a.cost + b.cost
  | .invk _, _, _ => 1
  | .neg φ, env, ρ => 1 + costD D S P φ env ρ
  | .conj φ ψ, env, ρ =>
    costD D S P φ env ρ + (if evalD D S P φ env ρ then costD D S P ψ env ρ else 0)
  | .disj φ ψ, env, ρ => costD D S P φ env ρ + costD D S P ψ env ρ
  | .ex x s φ, env, ρ | .all x s φ, env, ρ =>
    1 + ((domS D s).map (fun v => costD D S P φ (setE env x v) ρ)).sum
  | .ifp X xs φ ts, env, ρ =>
    1 + Terms.cost ts +
      ((ifpStages (tuples D (xs.map Prod.snd))
          (fun R a => evalD D S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R))).map
        (fun R => ((tuples D (xs.map Prod.snd)).map
          (fun a => costD D S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R))).sum)).sum
  | .tc xs ys φ ss ts, env, ρ =>
    1 + Terms.cost ss + Terms.cost ts +
      ((tuples D (xs.map Prod.snd)).map (fun a => ((tuples D (xs.map Prod.snd)).map
        (fun b => costD D S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b)
          ρ)).sum)).sum
  | .count t xs φ, env, ρ =>
    2 + t.cost + ((tuples D (xs.map Prod.snd)).map
      (fun a => costD D S P φ (bindL env (xs.map Prod.fst) a) ρ)).sum
  | .sum t xs u φ, env, ρ =>
    2 + t.cost + u.cost + ((tuples D (xs.map Prod.snd)).map
      (fun a => costD D S P φ (bindL env (xs.map Prod.fst) a) ρ)).sum

/-- `vals(F|heads(φ))`. -/
def headVals (rs : List Ref) (S : Struct) : List Val :=
  rs.flatMap (fun r => (S r).flatten)

/-- `vals(π̄)`: literal (all parameters) or repaired (mentioned ones only), L7. -/
def paramVals (lit : Bool) (as ms ws : List Nat) (pr iv : Bool) (P : Params) : List Val :=
  if lit then
    P.args ++ P.wit.flatMap Prod.snd ++ P.minted.map (fun e => Val.id e.2.2) ++
      [P.principal] ++ (P.invoked.map Val.id).toList
  else
    as.map (fun i => P.args.getD i Val.dflt) ++
      ws.flatMap (fun j => (P.wit.filter (fun e => decide (e.1 = j))).flatMap Prod.snd) ++
      ms.flatMap (fun j => (P.minted.filter (fun e => decide (e.1 = j))).map
        (fun e => Val.id e.2.2)) ++
      (if pr then [P.principal] else []) ++
      (if iv then (P.invoked.map Val.id).toList else [])

/-- **The local domain** `D(φ, F, π̄) := vals(F|heads(φ)) ∪ consts(φ) ∪ vals(π̄)`
(§3.1, FS-4.3), extended by the constants and parameters of the output terms
`ts` of a query. -/
def dom (lit : Bool) (φ : Formula) (ts : List Term) (S : Struct) (P : Params) : List Val :=
  dedup (headVals φ.refs S ++ (φ.consts ++ Terms.consts ts) ++
    paramVals lit (φ.args ++ Terms.args ts) (φ.mints ++ Terms.mints ts) φ.wits
      (φ.usesPrin || Terms.usesPrin ts) φ.usesInvk P)

def env0 : Nat → Val := fun _ => Val.dflt
def ρ0 : Nat → List (List Val) := fun _ => []

/-- Sentence satisfaction `eval(φ, F, π̄)`. -/
def eval (lit : Bool) (φ : Formula) (S : Struct) (P : Params) : Bool :=
  evalD (dom lit φ [] S P) S P φ env0 ρ0

/-- E₀ charge of a sentence. -/
def cost (lit : Bool) (φ : Formula) (S : Struct) (P : Params) : Nat :=
  costD (dom lit φ [] S P) S P φ env0 ρ0

/-- Query answer `{ū[b] : b ⊨ φ}` (as a list; only membership is used). -/
def evalQ (lit : Bool) (q : Query) (S : Struct) (P : Params) : List (List Val) :=
  let D := dom lit q.φ q.out S P
  ((tuples D (q.xs.map Prod.snd)).filter
      (fun a => evalD D S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).map
    (fun a => q.out.map (evalT P (bindL env0 (q.xs.map Prod.fst) a)))

def costQ (lit : Bool) (q : Query) (S : Struct) (P : Params) : Nat :=
  let D := dom lit q.φ q.out S P
  1 + Terms.cost q.out + ((tuples D (q.xs.map Prod.snd)).map
    (fun a => costD D S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).sum

end Quintessence.C4
