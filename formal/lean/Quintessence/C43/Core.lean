import Quintessence.C43.Logic

/-!
# Model-C4.3 core: FS-1.4 sizes, FS-2/FS-3 state, FS-6 meta-operations MO1–MO10,
FS-7 invocation steps 1–10, `Step`, `Reachable`

Status: **Definition.** A model of `foundations/candidates/C-4.3.md` (FS‴) FS-0 to
FS-8, derived from `Quintessence.C42.Core` (kept unchanged as F-008's record).

## C-4.3 changes (part A rows marked **change**)

* C-0-ADM: `admissible L σ ls zs := fresh (σ.alloc ++ live L σ.F ++ ls) zs`
  (FS-0: outside `Alloc ∪ live(F) ∪ lits(κ)`).
* C-0-ADM-INV / C-7-6: `invoke` checks `admissible L σ (litsI o args w) zs` at step 6.
* C-0-ADM-META / C-6-PH: meta-commits are written with placeholders (`PH`,
  `MetaOpP`); `metaCommitP` checks `admissibleMP` (the batch's mint list avoids
  `Alloc ∪ live(F) ∪ litsP`, and has the syntactic length), resolves placeholders
  (`resolveP`; an ill-defined one gives `unauthorized(i)`), then runs `metaCommit`
  on the resolved batch. `Step` uses `metaCommitP`.
* C-6-IC: the installation check filters the commit's new guards by membership in
  the final `F_ws` (R5 P16.3).
* C-6-MO5: one guard per grant (`guardUnder`).

Each definition quotes the FS clause it models. C-4.2 faithfulness rows:

* **F5/F7.** `Fact.guard c p g code` (no sequence number); `Fact.grant g a b H kind
  b0 b1 rev` (no co-scope); `idents(GRANT) = {GRANT, g} ∪ H`.
* **F6 (FS-2.4 unique-or-undefined).** `relOf`, `opOf`, `guardOf`, `grantOf` return
  the payload of the unique defining fact (as a set: duplicates of the same fact
  count once) and `none` otherwise (`uniq?`). `owns`, `hasMode`, `sortsOf`,
  `registered`, `findOp`, `fuel`, MO3, MO5, MO6, MO7, MO8 read only through them.
* **F9/F11 (FS-5.2).** `codeOK` checks 1, 2, 4, 5 (incl. distinct keys), 6, and from
  3 the index ranges and context vocabulary (`L.progOK`). Atom-level
  well-sortedness is not checked (no core theorem needs it; recorded in F-008).
* **F13/F14.** MO5 under a grant: `scope ⊆ H`; MO7: `H ≠ ∅`, no `C`.
* **F15.** `install(C′)` with `C′` the (duplicate-free list for the) set of failing
  installed guards.
* **F17.** Step 7 ignores `Dl`/`In` entries whose key is not in `W ∩ Rd`.
* **F18.** Step 9 evaluates every triggered guard; result `veto(B, V)`.
* **F19/M5.** Set payloads are duplicate-free lists; `ResEquiv` compares them as
  sets.
* **F20/M13.** `inadmissible` is not a core label; `Step` only uses admissible
  choices.

## Forced choices (recorded in F-008)

* C1. `F` is a `List` (a set up to order/duplicates, MC-T2b(b′)); principals are
  `Nat`; Idents `0..5` are the meta heads and `6` is `self`.
* C2. Minting meta-operations carry the allocator's chosen Idents (`register rs`,
  `installOp o`, `installGuard c`, `grant g`); batch admissibility is checked
  up front (`admissibleM`).
* C12. Placeholders `#(i′, j)` are resolved before the core (`C42/Placeholders.lean`
  proves the resolution lemma).
* C13. The installation check evaluates every guard installed by an operation of
  the commit, at the final `F_ws` (a guard installed and removed in the same
  commit is still checked: the literal reading of "every guard … installed in
  this commit").
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

/-- FS-1.1: "`Gen = {REL, OP, SEAL, GUARD, GRANT, NAME, self}`". -/
def REL : Nat := 0
def OP : Nat := 1
def SEAL : Nat := 2
def GUARD : Nat := 3
def GRANT : Nat := 4
def NAME : Nat := 5
def SELF : Nat := 6
def genesisIds : List Nat := [0, 1, 2, 3, 4, 5, 6]
/-- "The first six are the **meta heads**." -/
def isMetaHead (h : Nat) : Bool := decide (h < 6)

inductive Mode where
  | frozen | owner
  deriving DecidableEq, Repr

inductive Kind where
  | state | transition
  deriving DecidableEq, Repr

/-- FS-5.1: `code = (Asig, W, Rd, Wsig, β, G, N, Dl, In, Out)`; labels `λᵢ ∈ Str`. -/
structure Code (Fm Qm : Type) where
  Asig : List Srt
  W : List Nat
  Rd : List Nat
  Wsig : List (List Srt)
  β : Nat × Nat × Nat
  G : List (Str × Fm)
  N : List Qm
  Dl : List (Nat × Qm)
  In : List (Nat × Qm)
  Out : List Qm
  deriving DecidableEq, Repr

/-- FS-2.1 / FS-3 facts (F7). -/
inductive Fact (Fm Qm : Type) where
  /-- user fact `h(v₁, …, v_k)` -/
  | user (h : Nat) (vs : List Val)
  /-- `REL(r, p, mode, sorts)` -/
  | rel (r p : Nat) (mode : Mode) (sorts : List Srt)
  /-- `OP(o, p, code)` -/
  | op (o p : Nat) (code : Code Fm Qm)
  /-- `SEAL(r, o)` -/
  | seal (r o : Nat)
  /-- `GUARD(c, p, g, code)` -/
  | guard (c p g : Nat) (code : Fm)
  /-- `GRANT(g, a, b, H, kind, b₀, b₁, rev)` -/
  | grant (g a b : Nat) (H : List Nat) (kind : Kind) (b0 b1 : Nat) (rev : Bool)
  /-- `NAME(p, s, r)`, `s : Str` -/
  | name (p : Nat) (s : Str) (r : Nat)
  deriving DecidableEq, Repr

/-- A logic as the core sees it (FS-4.6 `F[L, Β, E]`). `cost` is `E^{64}`. -/
structure Logic (Fm Qm : Type) where
  eval : Fm → Struct → Params → Bool
  cost : Fm → Struct → Params → Nat
  evalQ : Qm → Struct → Params → List (List Val)
  refs : Fm → List Ref
  refsQ : Qm → List Ref
  /-- every Ident in the formula: heads named and Ident constants (FS-2.3) -/
  idents : Fm → List Nat
  identsQ : Qm → List Nat
  /-- FS-5.2(5) output sorts, given `Asig` -/
  outSorts : List Srt → Qm → Option (List Srt)
  /-- output arity of a query (FS-5.2(3) "the output arity of `q_j`") -/
  arity : Qm → Nat
  /-- FS-5.2(3) index ranges and context vocabulary: `progOK |Asig| |Wsig| ars mintOK` -/
  progOK : Nat → Nat → List Nat → Bool → Fm → Bool
  progOKQ : Nat → Nat → List Nat → Bool → Qm → Bool
  /-- constraint vocabulary: no `$i`, `WIT_j`, `z_j` (FS-4.1 context table) -/
  cvocab : Fm → Bool
  /-- FS-4.5 state constraint -/
  stateC : Fm → Bool

variable {Fm Qm : Type}

namespace Fact

def head : Fact Fm Qm → Nat
  | .user h _ => h
  | .rel .. => REL
  | .op .. => OP
  | .seal .. => SEAL
  | .guard .. => GUARD
  | .grant .. => GRANT
  | .name .. => NAME

def isUser : Fact Fm Qm → Bool
  | .user .. => true
  | _ => false

/-- Ident values at value positions of a user fact. -/
def vals : Fact Fm Qm → List Nat
  | .user _ vs => vs.filterMap Val.ident?
  | _ => []

/-- The subject of a defining fact (FS-2.4/FS-2.5): `REL(i, …)`, `OP(i, …)`,
`GUARD(i, …)`, `GRANT(i, …)`. -/
def subj : Fact Fm Qm → Option Nat
  | .rel r .. => some r
  | .op o .. => some o
  | .guard c .. => some c
  | .grant g .. => some g
  | _ => none

end Fact

def Code.idents (L : Logic Fm Qm) (c : Code Fm Qm) : List Nat :=
  c.W ++ c.Rd ++ c.G.flatMap (fun e => L.idents e.2) ++ c.N.flatMap L.identsQ ++
    c.Dl.flatMap (fun e => e.1 :: L.identsQ e.2) ++ c.In.flatMap (fun e => e.1 :: L.identsQ e.2) ++
    c.Out.flatMap L.identsQ

/-- FS-2.3 `idents(f)`: "every Ident occurring anywhere in fact `f`". -/
def Fact.idents (L : Logic Fm Qm) : Fact Fm Qm → List Nat
  | .user h vs => h :: vs.filterMap Val.ident?
  | .rel r _ _ _ => [REL, r]
  | .op o _ code => OP :: o :: code.idents L
  | .seal r o => [SEAL, r, o]
  | .guard c _ g code => GUARD :: c :: g :: L.idents code
  | .grant g _ _ H _ _ _ _ => GRANT :: g :: H
  | .name _ _ r => [NAME, r]

/-- FS-2.3 global liveness `live(F) := ⋃ idents(f)`. -/
def live (L : Logic Fm Qm) (F : List (Fact Fm Qm)) : List Nat := F.flatMap (Fact.idents L)

/-- FS-2.3 read-set liveness: "`live_X(F) := X ∪ {i : i is an Ident value at a
value position of some user fact in F|X}`". -/
def liveRd (X : List Nat) (F : List (Fact Fm Qm)) : List Nat :=
  X ++ (F.filter (fun f => f.isUser && decide (f.head ∈ X))).flatMap Fact.vals

/-- FS-2.1: `σ = (F, Alloc)`. -/
structure State (Fm Qm : Type) where
  F : List (Fact Fm Qm)
  alloc : List Nat
  deriving DecidableEq, Repr

/-- FS-2.7: `σ_g := (∅, Gen)`. -/
def genesis : State Fm Qm := ⟨[], genesisIds⟩

/-- The payload of a `GRANT` fact. -/
structure GrantP where
  a : Nat
  b : Nat
  H : List Nat
  kind : Kind
  b0 : Nat
  b1 : Nat
  rev : Bool
  deriving DecidableEq, Repr

/-! ## FS-2.4 defining facts: the unique-or-undefined rule (F6) -/

section Meta
variable [DecidableEq Fm] [DecidableEq Qm]

/-- "`REL[i]` is the unique fact of the form `REL(i, …)` in `F` if exactly one
exists, and is **undefined** otherwise." Payload `(p, mode, sorts)`. -/
def relOf (F : List (Fact Fm Qm)) (i : Nat) : Option (Nat × Mode × List Srt) :=
  uniq? (F.filterMap fun f => match f with
    | .rel r p m s => if r = i then some (p, m, s) else none
    | _ => none)

/-- `OP[i]`, payload `(p, code)`. -/
def opOf (F : List (Fact Fm Qm)) (i : Nat) : Option (Nat × Code Fm Qm) :=
  uniq? (F.filterMap fun f => match f with
    | .op o p code => if o = i then some (p, code) else none
    | _ => none)

/-- `GUARD[i]`, payload `(p, g, code)`. -/
def guardOf (F : List (Fact Fm Qm)) (i : Nat) : Option (Nat × Nat × Fm) :=
  uniq? (F.filterMap fun f => match f with
    | .guard c p g code => if c = i then some (p, g, code) else none
    | _ => none)

/-- `GRANT[i]`, payload `(a, b, H, kind, b₀, b₁, rev)`. -/
def grantOf (F : List (Fact Fm Qm)) (i : Nat) : Option GrantP :=
  uniq? (F.filterMap fun f => match f with
    | .grant g a b H kind b0 b1 rev => if g = i then some ⟨a, b, H, kind, b0, b1, rev⟩ else none
    | _ => none)

/-- "`owner(i)` … read from `REL[i]`": `owner(r) = p`. -/
def owns (F : List (Fact Fm Qm)) (p r : Nat) : Bool :=
  match relOf F r with
  | some e => decide (e.1 = p)
  | none => false

/-- `mode(r) = m`. -/
def hasMode (F : List (Fact Fm Qm)) (r : Nat) (m : Mode) : Bool :=
  match relOf F r with
  | some e => decide (e.2.1 = m)
  | none => false

/-- `sorts(r)`. -/
def sortsOf (F : List (Fact Fm Qm)) (r : Nat) : Option (List Srt) :=
  (relOf F r).map (fun e => e.2.2)

/-- "`i` is **registered** iff `REL[i]` is defined." -/
def registered (F : List (Fact Fm Qm)) (r : Nat) : Bool := (relOf F r).isSome

/-- The code of `OP[o]`. -/
def findOp (F : List (Fact Fm Qm)) (o : Nat) : Option (Code Fm Qm) :=
  (opOf F o).map Prod.snd

def sealedBy (F : List (Fact Fm Qm)) (h o : Nat) : Bool := decide (Fact.seal h o ∈ F)

/-- `scope(c) := heads(code_c)`. -/
def scope (L : Logic Fm Qm) (c : Fm) : List Nat := (L.refs c).map Ref.head

/-- `F|h` as a list of tuples. -/
def rows (F : List (Fact Fm Qm)) (h : Nat) : List (List Val) :=
  F.filterMap fun f => match f with
    | .user h' vs => if h' = h then some vs else none
    | _ => none

/-- FS-7 step 5 [Fix]: "`S_pre(h) := F|h` for `h ∈ Rd`, every other reference
reads `∅`". Also step 10's `S_post` (with `F′`). -/
def progS (F : List (Fact Fm Qm)) (H : List Nat) : Struct
  | .pre h => if h ∈ H then rows F h else []
  | _ => []

/-- FS-7 step 9: "`S_c(h) := F|h`, `S_c(h^post) := F′|h`, `S_c(h^ins) := Δ⁺|h`,
`S_c(h^del) := Δ⁻|h`". -/
def conS (F F' dm dp : List (Fact Fm Qm)) : Struct
  | .pre h => rows F h
  | .post h => rows F' h
  | .ins h => rows dp h
  | .del h => rows dm h

def fresh (alloc zs : List Nat) : Bool :=
  decide zs.Nodup && zs.all (fun z => decide (z ∉ alloc))

/-- **FS-0 admissible choice [Fix]**: "a list of `k` pairwise-distinct Idents, none
of them in `Alloc ∪ live(F) ∪ lits(κ)`" (`ls` = `lits(κ)`). -/
def admissible (L : Logic Fm Qm) (σ : State Fm Qm) (ls zs : List Nat) : Bool :=
  fresh (σ.alloc ++ live L σ.F ++ ls) zs

/-- FS-7 step 9: "`fuel_c := b₀ + b₁·δ_c` if `GRANT[g]` is defined, else `0`
[Fix]". -/
def fuel (F : List (Fact Fm Qm)) (g δ : Nat) : Nat :=
  match grantOf F g with
  | some e => e.b0 + e.b1 * δ
  | none => 0

end Meta

/-! ## FS-6 meta-operations -/

inductive MetaOp (Fm Qm : Type) where
  | register (rs : List Nat) (sorts : List (List Srt)) (mode : Mode)
  | installOp (o : Nat) (code : Code Fm Qm)
  | seal (r o : Nat)
  | unseal (r o : Nat)
  | installGuard (c : Nat) (code : Fm) (g : Nat)
  | removeGuard (c : Nat)
  | grant (g b : Nat) (H : List Nat) (kind : Kind) (b0 b1 : Nat) (rev : Bool)
  | revoke (g : Nat)
  | name (s : Str) (r : Nat)
  | unname (s : Str)
  deriving DecidableEq, Repr

/-- The Idents an operation mints, in order (FS-6 "Mints and placeholders"). -/
def MetaOp.mints : MetaOp Fm Qm → List Nat
  | .register rs _ _ => rs
  | .installOp o _ => [o]
  | .installGuard c _ _ => [c]
  | .grant g .. => [g]
  | _ => []

/-- FS-6 working copy `ws = (F_ws, Alloc_ws, regc_ws)`, plus the guards installed
so far in this commit (for the installation check). -/
structure WS (Fm Qm : Type) where
  F : List (Fact Fm Qm)
  alloc : List Nat
  regc : List Nat
  /-- `(c, g, κ)` for every MO5 of this commit so far -/
  newGuards : List (Nat × Nat × Fm)

section Ops
variable [DecidableEq Fm] [DecidableEq Qm]

def refsIn (rs : List Ref) (H : List Nat) : Bool :=
  rs.all fun r => match r with
    | .pre h => decide (h ∈ H)
    | _ => false

/-- A storable sort (FS-1.2): not `Num`. -/
def storable (s : Srt) : Bool := !decide (s = .num)

/-- The formulas and queries of a code, for FS-5.2(3)/(4). -/
def Code.allRefs (L : Logic Fm Qm) (c : Code Fm Qm) : List Ref :=
  c.G.flatMap (fun e => L.refs e.2) ++ c.N.flatMap L.refsQ ++
    c.Dl.flatMap (fun e => L.refsQ e.2) ++ c.In.flatMap (fun e => L.refsQ e.2) ++
    c.Out.flatMap L.refsQ

/-- **FS-5.2 static checks** (MO2), against `F_ws`:
"1. `W ⊆ Rd`. 2. Every `h ∈ Rd` is registered in `F_ws` and is not a meta head.
3. … Every `$i` has `1 ≤ i ≤ |Asig|`. Every `WIT_j` has `1 ≤ j ≤ |Wsig|`. Every
`z_j(t̄)` has `1 ≤ j ≤ |N|`, with `|t̄|` equal to the output arity of `q_j`.
4. `heads(G ∪ N ∪ Dl ∪ In ∪ Out) ⊆ Rd`. 5. Every key `h` of `Dl` and of `In` is in
`W`. Keys are distinct within `Dl`, and within `In`. The output sorts of each
`D_h` and `I_h` equal `sorts(h)`. 6. Every element of `Asig` and of `Wsig` is
storable." Context vocabulary (FS-4.1): `z_j` only in `D_h`, `I_h`, `Out`;
program formulas use plain references only. -/
def codeOK (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (c : Code Fm Qm) : Bool :=
  let ars := c.N.map L.arity
  c.W.all (fun h => decide (h ∈ c.Rd)) &&
  c.Rd.all (fun h => !isMetaHead h && registered F h) &&
  refsIn (c.allRefs L) c.Rd &&
  c.G.all (fun e => L.progOK c.Asig.length c.Wsig.length ars false e.2) &&
  c.N.all (L.progOKQ c.Asig.length c.Wsig.length ars false) &&
  (c.Dl ++ c.In).all (fun e => L.progOKQ c.Asig.length c.Wsig.length ars true e.2) &&
  c.Out.all (L.progOKQ c.Asig.length c.Wsig.length ars true) &&
  c.Asig.all storable && c.Wsig.all (fun ss => ss.all storable) &&
  decide (c.Dl.map Prod.fst).Nodup && decide (c.In.map Prod.fst).Nodup &&
  (c.Dl ++ c.In).all (fun e => decide (e.1 ∈ c.W) &&
    match sortsOf F e.1 with
    | some ss => decide (L.outSorts c.Asig e.2 = some ss)
    | none => false)

/-- **H1**: "Every Ident in `idents(f)`, for each fact `f` that `op_i` inserts,
lies in `live(F_ws) ∪ Gen ∪ minted(op_i)`." -/
def H1 (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (ids minted : List Nat) : Bool :=
  ids.all (fun i => decide (i ∈ live L F ∨ i ∈ minted ∨ i ∈ genesisIds))

/-- **H2**: "Every element of `H` (MO7), and every head named in code (MO2, MO5),
is registered in `F_ws`." -/
def H2 (F : List (Fact Fm Qm)) (hs : List Nat) : Bool := hs.all (registered F)

/-- Heads named in a code (for H2). -/
def Code.heads (L : Logic Fm Qm) (c : Code Fm Qm) : List Nat :=
  c.W ++ c.Rd ++ (c.allRefs L).map Ref.head

/-- Add a fact (set insertion). -/
def addF (F : List (Fact Fm Qm)) (f : Fact Fm Qm) : List (Fact Fm Qm) :=
  if f ∈ F then F else F ++ [f]

/-- MO5 one-guard-per-grant test: "some fact `GUARD(·, ·, g, ·)` is in `F_ws`"
(FS-2.4's third exception: ranges over the facts of `F_ws`). -/
def guardUnder (F : List (Fact Fm Qm)) (g : Nat) : Bool :=
  F.any (fun f => match f with
    | .guard _ _ g' _ => decide (g' = g)
    | _ => false)

/-- MO5's authorisation, factored out. C-4.3: under a grant, "**and no fact
`GUARD(·, ·, g, ·)` is in `F_ws`** [Fix: one guard per grant]". -/
def guardAuth (L : Logic Fm Qm) (p : Nat) (ws : WS Fm Qm) (code : Fm) (g : Nat) : Bool :=
  let sc := scope L code
  let vocabOK := L.cvocab code && decide (sc ≠ []) && sc.all (fun h => !isMetaHead h)
  let own := decide (g = SELF) &&
    sc.all (fun h => owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc)))
  let underGrant := decide (g ≠ SELF) && (match grantOf ws.F g with
    | some e =>
      decide (e.b = p) && sc.all (fun h => decide (h ∈ e.H)) && (!decide (e.kind = .state) || L.stateC code)
    | none => false) && !guardUnder ws.F g
  vocabOK && (own || underGrant)

/-- MO6's authorisation, factored out (given `GUARD[c] = GUARD(c, q, g, code)`). -/
def removeAuth (L : Logic Fm Qm) (p : Nat) (F : List (Fact Fm Qm)) (q g : Nat) (code : Fm) : Bool :=
  (decide (p = q) && (!decide (g = SELF) || (scope L code).all (fun h => !hasMode F h .frozen))) ||
  (decide (g ≠ SELF) && match grantOf F g with
    | some e => e.rev && (scope L code).any (fun h => decide (h ∈ e.H) && owns F p h)
    | none => false)

/-- One meta-operation by `p`, "authorised against the working copy *before*
it" (FS-6). `none` is `unauthorized`. -/
def applyOp (L : Logic Fm Qm) (p : Nat) (ws : WS Fm Qm) : MetaOp Fm Qm → Option (WS Fm Qm)
  /- MO1 `register([sorts₁, …, sorts_k], mode)`, k ≥ 1: "Mints `r₁, …, r_k`.
  Inserts `REL(rᵢ, p, mode, sortsᵢ)`. Adds each `rᵢ` to `regc_ws`" iff "every sort
  is storable". -/
  | .register rs sorts mode =>
    if fresh ws.alloc rs && decide (rs.length = sorts.length) && decide (rs ≠ []) &&
        sorts.all (fun ss => ss.all storable) then
      some { ws with F := ws.F ++ (rs.zip sorts).map (fun e => Fact.rel e.1 p mode e.2),
                     alloc := ws.alloc ++ rs, regc := ws.regc ++ rs }
    else none
  /- MO2 `installOp(code)`: "Mints `o`. Inserts `OP(o, p, code)`" iff "`code`
  passes FS-5.2 in `F_ws`"; plus H1, H2. -/
  | .installOp o code =>
    if fresh ws.alloc [o] && codeOK L ws.F code && H2 ws.F (code.heads L) &&
        H1 L ws.F (Fact.idents L (.op o p code)) [o] then
      some { ws with F := ws.F ++ [.op o p code], alloc := ws.alloc ++ [o] }
    else none
  /- MO3 `seal(r, o)`: "`owner(r) = p`; `OP[o]` is defined with `r ∈ W(code)`; and
  `mode(r) = owner` or `r ∈ regc_ws`." -/
  | .seal r o =>
    if owns ws.F p r &&
        (match findOp ws.F o with | some code => decide (r ∈ code.W) | none => false) &&
        (hasMode ws.F r .owner || decide (r ∈ ws.regc)) &&
        H1 L ws.F (Fact.idents L (.seal r o : Fact Fm Qm)) [] then
      some { ws with F := addF ws.F (.seal r o) }
    else none
  /- MO4 `unseal(r, o)`: "Deletes `SEAL(r, o)` if present [Fix]" iff "`owner(r) = p`
  and `mode(r) = owner`". -/
  | .unseal r o =>
    if owns ws.F p r && hasMode ws.F r .owner then
      some { ws with F := ws.F.filter (fun f => decide (f ≠ .seal r o)) }
    else none
  /- MO5 `installGuard(code_c, g)`: "Mints `c`. Inserts `GUARD(c, p, g, code_c)`"
  iff `guardAuth` (see above); plus H1, H2. -/
  | .installGuard c code g =>
    if fresh ws.alloc [c] && guardAuth L p ws code g && H2 ws.F (scope L code) &&
        H1 L ws.F (Fact.idents L (.guard c p g code)) [c] then
      some { ws with F := ws.F ++ [.guard c p g code], alloc := ws.alloc ++ [c],
                     newGuards := ws.newGuards ++ [(c, g, code)] }
    else none
  /- MO6 `removeGuard(c)`: "Deletes `GUARD[c]`" iff "`GUARD[c] = GUARD(c, q, g,
  code)` is defined, and **either** `p = q` and (`g ≠ self`, or no `h ∈ scope(c)`
  has `mode(h) = frozen`); **or** `g ≠ self`, `GRANT[g]` is defined with
  `rev = true`, and `p` owns some `h ∈ scope(c) ∩ H`". -/
  | .removeGuard c =>
    match guardOf ws.F c with
    | some (q, g, code) =>
      if removeAuth L p ws.F q g code then
        some { ws with F := ws.F.filter (fun f => decide (f ≠ .guard c q g code)) }
      else none
    | none => none
  /- MO7 `grant(b, H, kind, b₀, b₁, rev)`: "Mints `g`. Inserts `GRANT(g, p, b, H,
  kind, b₀, b₁, rev)`" iff "`b ≠ p`; `H ≠ ∅` [Fix]; every `h ∈ H` has
  `owner(h) = p` and (`mode(h) = owner` or `h ∈ regc_ws`)"; plus H1, H2. -/
  | .grant g b H kind b0 b1 rev =>
    if fresh ws.alloc [g] && decide (b ≠ p) && decide (H ≠ []) &&
        H.all (fun h => owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc))) &&
        H2 ws.F H &&
        H1 L ws.F (Fact.idents L (.grant g p b H kind b0 b1 rev)) [g] then
      some { ws with F := ws.F ++ [.grant g p b H kind b0 b1 rev], alloc := ws.alloc ++ [g] }
    else none
  /- MO8 `revoke(g)`: "Deletes every `GRANT(g, …)` fact **and every**
  `GUARD(·, ·, g, ·)` fact" iff "`GRANT[g]` is defined, with grantor `p` and
  `rev = true`". -/
  | .revoke g =>
    if (match grantOf ws.F g with
        | some e => decide (e.a = p) && e.rev
        | none => false) then
      some { ws with F := ws.F.filter (fun f => match f with
        | .grant g' .. => !decide (g' = g)
        | .guard _ _ g' _ => !decide (g' = g)
        | _ => true) }
    else none
  /- MO9 `name(s, r)`: "Inserts `NAME(p, s, r)`" iff "`owner(r) = p`, and no
  `NAME(p, s, ·) ∈ F_ws`". -/
  | .name s r =>
    if owns ws.F p r && !ws.F.any (fun f => match f with
        | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) &&
        H1 L ws.F (Fact.idents L (.name p s r : Fact Fm Qm)) [] then
      some { ws with F := ws.F ++ [.name p s r] }
    else none
  /- MO10 `unname(s)`: "Deletes every `NAME(p, s, ·)` [Fix]" iff "some
  `NAME(p, s, r) ∈ F_ws`". -/
  | .unname s =>
    if ws.F.any (fun f => match f with
        | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) then
      some { ws with F := ws.F.filter (fun f => match f with
        | .name p' s' _ => !(decide (p' = p) && decide (s' = s)) | _ => true) }
    else none

def applyOps (L : Logic Fm Qm) (p : Nat) : WS Fm Qm → List (MetaOp Fm Qm) → Nat →
    Except Nat (WS Fm Qm)
  | ws, [], _ => .ok ws
  | ws, op :: ops, i => match applyOp L p ws op with
    | some ws' => applyOps L p ws' ops (i + 1)
    | none => .error i

/-- The identity transition at `F` (installation check): "`h ↦ F_ws|h` and
`h^post ↦ F_ws|h`; `h^ins ↦ ∅` and `h^del ↦ ∅`". -/
def idS (F : List (Fact Fm Qm)) : Struct := conS F F [] []

/-- Installation-check parameters: "`principal = p`, `invoked = ⊥`". -/
def metaParams (p : Nat) : Params := ⟨[], [], [], .prin p, none⟩

inductive MRes (Fm Qm : Type) where
  | ok (σ' : State Fm Qm) (M : List Nat)
  | unauthorized (i : Nat)
  /-- `install(C′)`, `C′` a set (F15) -/
  | install (C : List Nat)
  /-- not a core label: the allocator's choice was not admissible (M13) -/
  | inadmissible

/-- Admissibility of the allocator's choices in a batch (M13): all minted Idents
are pairwise distinct and outside `Alloc`. -/
def admissibleM (alloc : List Nat) (ops : List (MetaOp Fm Qm)) : Bool :=
  fresh alloc (ops.flatMap MetaOp.mints)

/-- The failing installed guards `C′` (as a duplicate-free list). C-4.3 (R5 P16.3):
only guards "minted by this commit and present in the final `F_ws`" are checked. -/
def installFails (L : Logic Fm Qm) (p : Nat) (ws : WS Fm Qm) : List Nat :=
  dedup ((ws.newGuards.filter (fun e => decide (Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F) &&
    !L.eval e.2.2 (idS ws.F) (metaParams p))).map Prod.fst)

/-- **FS-6 meta-commit.** Operations in order; then the installation check: "Let
`C′` be the set of guards that evaluate to false. If `C′ ≠ ∅`, the commit fails
with `install(C′)`". "On success the result is `ok(σ′, M)`". -/
def metaCommit (L : Logic Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    MRes Fm Qm :=
  if !admissibleM σ.alloc ops then .inadmissible else
  match applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
  | .error i => .unauthorized i
  | .ok ws =>
    if installFails L p ws ≠ [] then .install (installFails L p ws)
    else .ok ⟨ws.F, ws.alloc⟩ (ops.flatMap MetaOp.mints)

/-! ## FS-6 batch placeholders (C-6-PH, C12): the pre-substitution form -/

/-- An Ident argument of a meta-operation: a literal, or a batch placeholder
`#(i′, j)` ("the j-th Ident minted by `op_{i′}`", 0-based). -/
inductive PH where
  | lit (x : Nat)
  | ph (i j : Nat)
  deriving DecidableEq, Repr

/-- A meta-operation as written by the principal: Ident arguments are `PH`; the
minting operations carry no Ident (the allocator chooses them). Ident constants
inside a code or a constraint are literals (model choice: placeholders occur only
in Ident argument positions). Principals (`b` of MO7) are not Idents. -/
inductive MetaOpP (Fm Qm : Type) where
  | register (sorts : List (List Srt)) (mode : Mode)
  | installOp (code : Code Fm Qm)
  | seal (r o : PH)
  | unseal (r o : PH)
  | installGuard (code : Fm) (g : PH)
  | removeGuard (c : PH)
  | grant (b : Nat) (H : List PH) (kind : Kind) (b0 b1 : Nat) (rev : Bool)
  | revoke (g : PH)
  | name (s : Str) (r : PH)
  | unname (s : Str)
  deriving DecidableEq, Repr

/-- FS-6: "The number of Idents each operation mints is syntactic: MO1 mints `k`;
MO2, MO5 and MO7 mint one; the others mint none." -/
def MetaOpP.nMints : MetaOpP Fm Qm → Nat
  | .register sorts _ => sorts.length
  | .installOp _ => 1
  | .installGuard _ _ => 1
  | .grant .. => 1
  | _ => 0

def PH.lits : PH → List Nat
  | .lit x => [x]
  | .ph _ _ => []

/-- FS-0 `lits(κ)` for one operation: "every Ident written in an operation argument,
a code or a constraint". Placeholders are not literals. -/
def MetaOpP.litIdents (L : Logic Fm Qm) : MetaOpP Fm Qm → List Nat
  | .register _ _ => []
  | .installOp code => code.idents L
  | .seal r o => r.lits ++ o.lits
  | .unseal r o => r.lits ++ o.lits
  | .installGuard code g => L.idents code ++ g.lits
  | .removeGuard c => c.lits
  | .grant _ H _ _ _ _ => H.flatMap PH.lits
  | .revoke g => g.lits
  | .name _ r => r.lits
  | .unname _ => []

/-- FS-0 `lits(κ)` of a meta-commit. -/
def litsP (L : Logic Fm Qm) (ops : List (MetaOpP Fm Qm)) : List Nat := ops.flatMap (MetaOpP.litIdents L)

/-- Resolve one argument, given the slices of the earlier operations. An
out-of-range `#(i′, j)` (including `i′ ≥ i`) is ill-defined. -/
def PH.res (prev : List (List Nat)) : PH → Option Nat
  | .lit x => some x
  | .ph i j => (prev[i]?).bind (fun l => l[j]?)

/-- Resolve one operation: `prev` are the earlier slices, `mine` its own mints. -/
def resolveOne (prev : List (List Nat)) (mine : List Nat) : MetaOpP Fm Qm → Option (MetaOp Fm Qm)
  | .register sorts mode => some (.register mine sorts mode)
  | .installOp code => match mine with
    | [o] => some (.installOp o code)
    | _ => none
  | .seal r o => (r.res prev).bind fun r => (o.res prev).map fun o => .seal r o
  | .unseal r o => (r.res prev).bind fun r => (o.res prev).map fun o => .unseal r o
  | .installGuard code g => match mine with
    | [c] => (g.res prev).map fun g => .installGuard c code g
    | _ => none
  | .removeGuard c => (c.res prev).map .removeGuard
  | .grant b H kind b0 b1 rev => match mine with
    | [g] => (H.mapM (PH.res prev)).map fun H => .grant g b H kind b0 b1 rev
    | _ => none
  | .revoke g => (g.res prev).map .revoke
  | .name s r => (r.res prev).map (.name s)
  | .unname s => some (.unname s)

/-- Resolve the operations in order; `prev` are the earlier operations' mint
slices, `M` the rest of the batch's mint list, `i` the operation index. -/
def resolveGo (prev : List (List Nat)) : Nat → List (MetaOpP Fm Qm) → List Nat →
    Except Nat (List (MetaOp Fm Qm))
  | _, [], _ => .ok []
  | i, op :: ops, M => match resolveOne prev (M.take op.nMints) op with
    | none => .error i
    | some op' => match resolveGo (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) with
      | .ok l => .ok (op' :: l)
      | .error k => .error k

/-- **FS-6 placeholder substitution** "before any authorisation. An ill-defined
placeholder (`i′ ≥ i`, or `j` out of range) makes the commit fail with
`unauthorized(i)`" (the first such `i`). -/
def resolveP (ops : List (MetaOpP Fm Qm)) (M : List Nat) : Except Nat (List (MetaOp Fm Qm)) :=
  resolveGo [] 0 ops M

/-- FS-0 + FS-6: "The allocator chooses one admissible list (FS-0) of all the
batch's mints": length = the syntactic mint count, admissible for `litsP`. -/
def admissibleMP (L : Logic Fm Qm) (σ : State Fm Qm) (ops : List (MetaOpP Fm Qm)) (M : List Nat) : Bool :=
  admissible L σ (litsP L ops) M && decide (M.length = (ops.map MetaOpP.nMints).sum)

/-- **FS-6 meta-commit as written** (with placeholders), with the allocator's
mint list `M`. -/
def metaCommitP (L : Logic Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOpP Fm Qm))
    (M : List Nat) : MRes Fm Qm :=
  if !admissibleMP L σ ops M then .inadmissible else
  match resolveP ops M with
  | .error i => .unauthorized i
  | .ok ops' => metaCommit L σ p ops'

/-! ## FS-7 invocation -/

inductive Res (Fm Qm : Type) where
  | ok (σ' : State Fm Qm) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
  | unknown
  | malformed
  | tooLarge
  | forged
  | fail (label : Str)
  /-- not a core label (M13) -/
  | inadmissible
  | sealed (H : List Nat)
  | dead (I : List Nat)
  /-- `veto(B, V)` (F18) -/
  | veto (B V : List Nat)
  deriving DecidableEq, Repr

/-- FS-7 step 7: `F′ := (F \ del) ∪ ins` (as a duplicate-free extension). -/
def applyΔ (F del ins : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  F.filter (fun f => decide (f ∉ del) || decide (f ∈ ins)) ++ dedup (ins.filter (fun f => decide (f ∉ F)))

/-- Sorts of a tuple match. -/
def sortsMatch (ss : List Srt) (vs : List Val) : Bool :=
  decide (vs.map Val.srt? = ss.map some)

/-- FS-7 step 2: "`args` does not match `Asig` in length and sorts, or some
witness tuple is in a relation `j` with `j > |Wsig|` or does not match
`Wsig[j]`". `w` is a list of `(j, tuple)` (0-based `j`). -/
def wellShaped (code : Code Fm Qm) (args : List Val) (w : List (Nat × List Val)) : Bool :=
  sortsMatch code.Asig args &&
  w.all (fun e => match code.Wsig[e.1]? with | some ss => sortsMatch ss e.2 | none => false)

def argIdents (args : List Val) (w : List (Nat × List Val)) : List Nat :=
  (args ++ w.flatMap Prod.snd).filterMap Val.ident?

/-- FS-0 `lits(κ)` of an invocation: "the Idents occurring in `o`, `args` and `w`". -/
def litsI (o : Nat) (args : List Val) (w : List (Nat × List Val)) : List Nat :=
  o :: argIdents args w

/-- `‖w‖ := Σ_j Σ_{t̄ ∈ W_j} cells₆₄(t̄)` "with no outer header". -/
def wCells (w : List (Nat × List Val)) : Nat := ((dedup w).map (fun e => cellsT 64 e.2)).sum

/-- `‖F|Rd‖`: the sum over the facts of `F|Rd`. -/
def rdCells (F : List (Fact Fm Qm)) (Rd : List Nat) : Nat :=
  ((dedup (F.filter (fun f => f.isUser && decide (f.head ∈ Rd)))).map (fun f => match f with
    | .user _ vs => cellsT 64 vs | _ => 0)).sum

/-- FS-7 step 3: "`‖w‖ > β₀ + β₁·‖args‖ + β₂·‖F|Rd‖`". -/
def tooBig (code : Code Fm Qm) (F : List (Fact Fm Qm)) (args : List Val)
    (w : List (Nat × List Val)) : Bool :=
  decide (code.β.1 + code.β.2.1 * cellsT 64 args + code.β.2.2 * rdCells F code.Rd < wCells w)

/-- Step 5: the first false guard "in list order". -/
def firstFail (L : Logic Fm Qm) (G : List (Str × Fm)) (S : Struct) (P : Params) : Option Str :=
  G.findSome? fun e => if L.eval e.2 S P then none else some e.1

/-- Step 6: `T := {(j, t̄) : t̄ ∈ evalQ(q_j, S_pre, π̄₀)}`. -/
def mintReqs (L : Logic Fm Qm) (N : List Qm) (S : Struct) (P : Params) : List (Nat × List Val) :=
  dedup (N.zipIdx.map fun e => (L.evalQ e.1 S P).map fun t => (e.2, t)).flatten

/-- Step 7: "`⋃ {h(v̄) : (h, D) ∈ Dl, h ∈ W ∩ Rd, v̄ ∈ evalQ(D, S_pre, π̄_Z)}`";
"Entries whose head is not in `W ∩ Rd` are ignored [Fix]". -/
def deltaFacts (L : Logic Fm Qm) (code : Code Fm Qm) (E : List (Nat × Qm)) (S : Struct) (P : Params) :
    List (Fact Fm Qm) :=
  (E.filter (fun e => decide (e.1 ∈ code.W) && decide (e.1 ∈ code.Rd))).flatMap
    fun e => (L.evalQ e.2 S P).map (Fact.user e.1)

def touches (sc : List Nat) (Δ : List (Fact Fm Qm)) : Bool := Δ.any fun f => decide (f.head ∈ sc)

/-- Step 9 parameters "`π̄_c := ([], (), ∅, p, o)`". -/
def conParams (p o : Nat) : Params := ⟨[], [], [], .prin p, some o⟩

/-- `δ_c := |Δ|scope(κ)|` (as a set). -/
def deltaC (sc : List Nat) (dm dp : List (Fact Fm Qm)) : Nat :=
  (dedup ((dm ++ dp).filter (fun f => decide (f.head ∈ sc)))).length

/-- Step 9 for one triggered guard `GUARD(c, q, g, κ)`: "**if `g ≠ self`:** …
If `E₀^{64}(κ, S_c, π̄_c) > fuel_c`, then `c ∈ B`" — `budgetHit`; "**otherwise**,
if `eval(κ, S_c, π̄_c)` is false, then `c ∈ V`" — `violHit`. -/
def budgetHit (L : Logic Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm) : Bool :=
  decide (g ≠ SELF) &&
    decide (fuel F g (deltaC (scope L κ) dm dp) < L.cost κ (conS F F' dm dp) (conParams p o))

def violHit (L : Logic Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm) : Bool :=
  !budgetHit L F F' dm dp p o g κ && !L.eval κ (conS F F' dm dp) (conParams p o)

/-- `𝒢 := {GUARD(c, q, g, κ) ∈ F : scope(κ) ∩ heads(Δ) ≠ ∅}`, as `(c, g, κ)`. -/
def trig (L : Logic Fm Qm) (F dm dp : List (Fact Fm Qm)) : List (Nat × Nat × Fm) :=
  F.filterMap fun f => match f with
    | .guard c _ g κ => if touches (scope L κ) (dm ++ dp) then some (c, g, κ) else none
    | _ => none

/-- `B` and `V` of step 9 (duplicate-free lists standing for sets). -/
def vetoB (L : Logic Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) : List Nat :=
  dedup (((trig L F dm dp).filter (fun e => budgetHit L F F' dm dp p o e.2.1 e.2.2)).map Prod.fst)

def vetoV (L : Logic Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) : List Nat :=
  dedup (((trig L F dm dp).filter (fun e => violHit L F F' dm dp p o e.2.1 e.2.2)).map Prod.fst)

/-- **FS-7 `invoke(p, o, args, w)` with allocator choice `zf`.** -/
def invoke (L : Logic Fm Qm) (σ : State Fm Qm) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) : Res Fm Qm :=
  match findOp σ.F o with
  | none => .unknown                                                          -- 1
  | some code =>
  if !wellShaped code args w then .malformed                                  -- 2
  else if tooBig code σ.F args w then .tooLarge                               -- 3
  else if !(argIdents args w).all (fun i => decide (i ∈ σ.alloc)) then .forged -- 4
  else
  let S := progS σ.F code.Rd
  let P0 : Params := ⟨args, w, [], .prin p, none⟩
  match firstFail L code.G S P0 with                                          -- 5
  | some l => .fail l
  | none =>
  let T := mintReqs L code.N S P0                                             -- 6
  let Z := T.map fun e => (e.1, e.2, zf e)
  let zs := Z.map (fun e => e.2.2)
  if !admissible L σ (litsI o args w) zs then .inadmissible
  else
  let P1 : Params := { P0 with minted := Z }
  let del := deltaFacts L code code.Dl S P1                                   -- 7
  let ins := deltaFacts L code code.In S P1
  let F' := applyΔ σ.F del ins
  let dm := σ.F.filter (fun f => decide (f ∉ F'))
  let dp := F'.filter (fun f => decide (f ∉ σ.F))
  let H' := dedup ((dm ++ dp).map Fact.head |>.filter (fun h => !sealedBy σ.F h o))
  if H' ≠ [] then .sealed H' else
  let I := dedup ((dp.flatMap Fact.vals).filter                               -- 8
    (fun i => decide (i ∉ liveRd code.Rd σ.F) && decide (i ∉ zs)))
  if I ≠ [] then .dead I else
  let B := vetoB L σ.F F' dm dp p o                                           -- 9
  let V := vetoV L σ.F F' dm dp p o
  if B ≠ [] ∨ V ≠ [] then .veto B V else
  .ok ⟨F', σ.alloc ++ zs⟩ Z                                                   -- 10
      (code.Out.map fun q => L.evalQ q (progS F' code.Rd) P1)

/-! ## Label equivalence (F19) -/

/-- Results equal up to set payloads. On `ok`, `Z` and each output set are
compared as sets and the post-states' fact sets and `Alloc`s as sets. -/
def ResEquiv : Res Fm Qm → Res Fm Qm → Prop
  | .ok σ1 Z1 o1, .ok σ2 Z2 o2 =>
    SetEq σ1.F σ2.F ∧ SetEq σ1.alloc σ2.alloc ∧ SetEq Z1 Z2 ∧ LRel SetEq o1 o2
  | .unknown, .unknown | .malformed, .malformed | .tooLarge, .tooLarge | .forged, .forged
  | .inadmissible, .inadmissible => True
  | .fail l1, .fail l2 => l1 = l2
  | .sealed H1, .sealed H2 => SetEq H1 H2
  | .dead I1, .dead I2 => SetEq I1 I2
  | .veto B1 V1, .veto B2 V2 => SetEq B1 B2 ∧ SetEq V1 V2
  | _, _ => False

/-- Label equivalence: as `ResEquiv`, but on `ok` only `Z` and `outs` (used when
the pre-states differ, FS-9.2). -/
def LabelEquiv : Res Fm Qm → Res Fm Qm → Prop
  | .ok _ Z1 o1, .ok _ Z2 o2 => SetEq Z1 Z2 ∧ LRel SetEq o1 o2
  | r1, r2 => ResEquiv r1 r2

def MResEquiv : MRes Fm Qm → MRes Fm Qm → Prop
  | .ok σ1 M1, .ok σ2 M2 => SetEq σ1.F σ2.F ∧ SetEq σ1.alloc σ2.alloc ∧ M1 = M2
  | .unauthorized i, .unauthorized j => i = j
  | .install C1, .install C2 => SetEq C1 C2
  | .inadmissible, .inadmissible => True
  | _, _ => False

/-! ## Steps and reachability -/

/-- One admitted commit, by any principal, with an admissible allocator choice. -/
inductive Step (L : Logic Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | inv {σ σ'} (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
      (h : invoke L σ p o args w zf = .ok σ' Z outs) : Step L σ σ'
  | mc {σ σ'} (p : Nat) (ops : List (MetaOpP Fm Qm)) (M : List Nat)
      (h : metaCommitP L σ p ops M = .ok σ' M) : Step L σ σ'

inductive Steps (L : Logic Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | refl (σ) : Steps L σ σ
  | tail {σ σ' σ''} : Steps L σ σ' → Step L σ' σ'' → Steps L σ σ''

def Reachable (L : Logic Fm Qm) (σ : State Fm Qm) : Prop := Steps L genesis σ

end Ops

end Quintessence.C43
