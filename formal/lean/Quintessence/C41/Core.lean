import Quintessence.C41.LogicProps

/-!
# Model-C4.1 core: FS-1.4 sizes, FS-2/FS-3 state, FS-6 meta-operations MO1–MO10,
FS-7 invocation steps 1–10, `Step`, `Reachable`, and the instance `F41`

Status: **Definition.** A model of `foundations/candidates/C-4.1.md` FS-1 to FS-8,
derived from F-006's `Quintessence.C4.Core` (kept unchanged). Each definition
quotes the FS′ clause it models.

## Model changes applied (C-4.1 §8′.0)

* **M1.** `Code.Asig`, `Code.β : ℕ × ℕ × ℕ`; FS-7 step 2 `malformed` (argument
  and witness shapes *and sorts*); step 3 `tooLarge` iff
  `‖w‖ > β₀ + β₁·‖args‖ + β₂·‖F|Rd‖` with `‖·‖ = cells₆₄` (FS-1.4).
* **M2.** MO2 requires `W ⊆ Rd`, checks that the output *sorts* of every
  `D_h`/`I_h` equal `REL` sorts of `h` (via `Logic.outSorts`).
* **M3.** Step 8 `dead` uses `live_Rd(F)` (FS-2.3).
* **M4.** `GUARD(c, p, g, n, code)` with `n := 1 + max(existing ∪ {0})`; step 9
  returns the failure with the least `n` ("The first such result in `n` order").
* **M5.** `sealed(H′)` and `dead(I)` carry lists standing for the full sets
  (duplicate-free); results are compared up to set equality where it matters.
* **M6.** H1 and H2 are always on; MO7 co-scope `C` must be registered, frozen,
  owned by `b`, `∉ regc`; MO5 without the co-scope owner-mode clause, plus
  `scope ≠ ∅` and the state-constraint check for `kind = state`; MO10 `unname`
  authorised iff some `NAME(p, s, r)` is present.
* **M7.** Only the R-DOM domain (in `Logic.lean`).
* **M12.** `metaCommit` returns `ok σ′ M`, `M` the minted Idents in op order.
  Batch placeholders are resolved before the core (forced choice C12 below).
* **M13.** The allocator's choice for an invocation is a function
  `zf : (j, t̄) ↦ Ident`; it is *admissible* iff injective on `T` and fresh.
  An inadmissible choice yields `inadmissible`, which is **not** a core label:
  `Step` only uses admissible choices, so every theorem quantifies over every
  admissible allocator choice.

## Forced choices (recorded in F-007 §3)

* C1. `F` is a `List`; only membership matters for the core rules. Principals are
  `Nat`. Idents `0..5` are the meta heads, `6` is `self`.
* C2. Minting meta-operations carry the allocator's chosen Idents as arguments
  (`register rs`, `installOp o`, `installGuard c`, `grant g`), checked fresh.
* C3. Formula well-formedness (𝓛0) beyond reference kinds, constraint
  vocabulary and output sorts is not checked (L1 of `Logic.lean`).
* C8. Fuel of a guard whose `GRANT` is absent is 0 (FS-7 step 9 [Fix]).
* C10. Guard labels `λᵢ` are `String`s.
* C11. Step 9 ties (two failing guards with the same `n`, impossible in reachable
  states by Inv-ORDER) are broken by list order. FS′ does not define this case.
* C12. Batch placeholders `#(i′, j)` (FS-6) are not core syntax: a commit with
  placeholders and an allocator choice denotes the commit with the chosen Idents
  substituted (the script layer resolves them).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C41

/-- FS-1.1: "`Gen = {REL, OP, SEAL, GUARD, GRANT, NAME, self}`". -/
def REL : Nat := 0
def OP : Nat := 1
def SEAL : Nat := 2
def GUARD : Nat := 3
def GRANT : Nat := 4
def NAME : Nat := 5
def SELF : Nat := 6
def genesisIds : List Nat := [0, 1, 2, 3, 4, 5, 6]
def isMetaHead (h : Nat) : Bool := decide (h < 6)

inductive Mode where
  | frozen | owner
  deriving DecidableEq, Repr

inductive Kind where
  | state | transition
  deriving DecidableEq, Repr

/-! ## FS-1.4 cells -/

/-- `bitlen(0) = 0`. -/
def bitlen (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- FS-1.4: "`cells_u(v) = 1` for `Ident`, `Bool`, `Prin`, `Num`;
`cells_u(z) = 1 + ⌊bitlen(|z|)/u⌋`; `cells_u(s) = 1 + ⌊8·|s|/u⌋`". -/
def cellsV (u : Nat) : Val → Nat
  | .int z => 1 + bitlen z.natAbs / u
  | .str s => 1 + 8 * s.utf8ByteSize / u
  | _ => 1

/-- "for a tuple, `cells_u(v₁, …, v_k) = 1 + Σᵢ cells_u(vᵢ)`". -/
def cellsT (u : Nat) (vs : List Val) : Nat := 1 + (vs.map (cellsV u)).sum

/-- FS-5.1: `code = (Asig, W, Rd, Wsig, β, G, N, Dl, In, Out)`. -/
structure Code (Fm Qm : Type) where
  Asig : List Srt
  W : List Nat
  Rd : List Nat
  Wsig : List (List Srt)
  β : Nat × Nat × Nat
  G : List (String × Fm)
  N : List Qm
  Dl : List (Nat × Qm)
  In : List (Nat × Qm)
  Out : List Qm
  deriving DecidableEq, Repr

/-- FS-2.1 / FS-3 facts. -/
inductive Fact (Fm Qm : Type) where
  /-- user fact `h(v₁, …, v_k)` -/
  | user (h : Nat) (vs : List Val)
  /-- `REL(r, p, mode, sorts)` -/
  | rel (r p : Nat) (mode : Mode) (sorts : List Srt)
  /-- `OP(o, p, code)` -/
  | op (o p : Nat) (code : Code Fm Qm)
  /-- `SEAL(r, o)` -/
  | seal (r o : Nat)
  /-- `GUARD(c, p, g, n, code)` (M4) -/
  | guard (c p g n : Nat) (code : Fm)
  /-- `GRANT(g, a, b, H, C, kind, b₀, b₁, rev)` -/
  | grant (g a b : Nat) (H C : List Nat) (kind : Kind) (b0 b1 : Nat) (rev : Bool)
  /-- `NAME(p, s, r)` -/
  | name (p : Nat) (s : String) (r : Nat)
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
  /-- constraint vocabulary: no `$i`, `WIT_j`, `z_j` (FS-4.1) -/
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

end Fact

def Code.idents (L : Logic Fm Qm) (c : Code Fm Qm) : List Nat :=
  c.W ++ c.Rd ++ c.G.flatMap (fun e => L.idents e.2) ++ c.N.flatMap L.identsQ ++
    c.Dl.flatMap (fun e => e.1 :: L.identsQ e.2) ++ c.In.flatMap (fun e => e.1 :: L.identsQ e.2) ++
    c.Out.flatMap L.identsQ

/-- FS-2.3 `idents(f)`: "every Ident occurring anywhere in fact `f`", including
code constants, `H`, `C`, and "in every meta fact: its meta head". -/
def Fact.idents (L : Logic Fm Qm) : Fact Fm Qm → List Nat
  | .user h vs => h :: vs.filterMap Val.ident?
  | .rel r _ _ _ => [REL, r]
  | .op o _ code => OP :: o :: code.idents L
  | .seal r o => [SEAL, r, o]
  | .guard c _ g _ code => GUARD :: c :: g :: L.idents code
  | .grant g _ _ H C _ _ _ _ => GRANT :: g :: (H ++ C)
  | .name _ _ r => [NAME, r]

/-- FS-2.3 global liveness `live(F) := ⋃ idents(f)`. -/
def live (L : Logic Fm Qm) (F : List (Fact Fm Qm)) : List Nat := F.flatMap (Fact.idents L)

/-- FS-2.3 read-set liveness: "`live_X(F) := X ∪ {i : i is an Ident value at a
value position of some user fact of F|X}`". -/
def liveRd (X : List Nat) (F : List (Fact Fm Qm)) : List Nat :=
  X ++ (F.filter (fun f => f.isUser && decide (f.head ∈ X))).flatMap Fact.vals

/-- FS-2.1: `σ = (F, Alloc)`. -/
structure State (Fm Qm : Type) where
  F : List (Fact Fm Qm)
  alloc : List Nat
  deriving DecidableEq, Repr

/-- FS-2.6: `σ_g := (∅, Gen)`. -/
def genesis : State Fm Qm := ⟨[], genesisIds⟩

/-! ## Meta queries -/

section Meta
variable [DecidableEq Fm] [DecidableEq Qm]

def owns (F : List (Fact Fm Qm)) (p r : Nat) : Bool :=
  F.any fun f => match f with
    | .rel r' p' _ _ => decide (r' = r) && decide (p' = p)
    | _ => false

def hasMode (F : List (Fact Fm Qm)) (r : Nat) (m : Mode) : Bool :=
  F.any fun f => match f with
    | .rel r' _ m' _ => decide (r' = r) && decide (m' = m)
    | _ => false

def sortsOf (F : List (Fact Fm Qm)) (r : Nat) : Option (List Srt) :=
  F.findSome? fun f => match f with
    | .rel r' _ _ s => if r' = r then some s else none
    | _ => none

def registered (F : List (Fact Fm Qm)) (r : Nat) : Bool := (sortsOf F r).isSome

def findOp (F : List (Fact Fm Qm)) (o : Nat) : Option (Code Fm Qm) :=
  F.findSome? fun f => match f with
    | .op o' _ code => if o' = o then some code else none
    | _ => none

def sealedBy (F : List (Fact Fm Qm)) (h o : Nat) : Bool := decide (Fact.seal h o ∈ F)

/-- `scope(c) := heads(code_c)`. -/
def scope (L : Logic Fm Qm) (c : Fm) : List Nat := (L.refs c).map Ref.head

/-- `F|h` as a list of tuples. -/
def rows (F : List (Fact Fm Qm)) (h : Nat) : List (List Val) :=
  F.filterMap fun f => match f with
    | .user h' vs => if h' = h then some vs else none
    | _ => none

/-- Program structure: "`S_pre(h) := F|h` for `h ∈ Rd`" (plain refs only). -/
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

/-- FS-7 step 9: "`fuel_c := b₀ + b₁·δ_c` from `GRANT(g, …) ∈ F` (0 if absent)". -/
def fuel (F : List (Fact Fm Qm)) (g δ : Nat) : Nat :=
  match F.findSome? (fun f => match f with
      | .grant g' _ _ _ _ _ b0 b1 _ => if g' = g then some (b0 + b1 * δ) else none
      | _ => none) with
  | some n => n
  | none => 0

/-- The largest sequence number present (0 if none). -/
def maxSeq (F : List (Fact Fm Qm)) : Nat :=
  F.foldr (fun f m => match f with | .guard _ _ _ n _ => max n m | _ => m) 0

end Meta

/-! ## FS-6 meta-operations -/

inductive MetaOp (Fm Qm : Type) where
  | register (rs : List Nat) (sorts : List (List Srt)) (mode : Mode)
  | installOp (o : Nat) (code : Code Fm Qm)
  | seal (r o : Nat)
  | unseal (r o : Nat)
  | installGuard (c : Nat) (code : Fm) (g : Nat)
  | removeGuard (c : Nat)
  | grant (g b : Nat) (H C : List Nat) (kind : Kind) (b0 b1 : Nat) (rev : Bool)
  | revoke (g : Nat)
  | name (s : String) (r : Nat)
  | unname (s : String)
  deriving DecidableEq, Repr

/-- The Idents an operation mints, in order (FS-6 "minting order"). -/
def MetaOp.mints : MetaOp Fm Qm → List Nat
  | .register rs _ _ => rs
  | .installOp o _ => [o]
  | .installGuard c _ _ => [c]
  | .grant g .. => [g]
  | _ => []

/-- FS-6 working copy `ws = (F_ws, Alloc_ws, regc_ws, new_ws)`; `newGuards`
lists `(c, code)` of guards installed in this commit, in order. -/
structure WS (Fm Qm : Type) where
  F : List (Fact Fm Qm)
  alloc : List Nat
  regc : List Nat
  newGuards : List (Nat × Fm)

section Ops
variable [DecidableEq Fm] [DecidableEq Qm]

def refsIn (rs : List Ref) (H : List Nat) : Bool :=
  rs.all fun r => match r with
    | .pre h => decide (h ∈ H)
    | _ => false

/-- A storable sort (FS-1.2): not `Num`. -/
def storable (s : Srt) : Bool := !decide (s = .num)

/-- **FS-5.2 static checks** (MO2): "1. `W ⊆ Rd`. 2. Every `h ∈ Rd` is registered
in `F_ws` and is not a meta head. 3. … every `$i` …. 4. `heads(G ∪ N ∪ Dl ∪ In ∪
Out) ⊆ Rd`. 5. The output sorts of `D_h` and `I_h` equal the `REL` sorts of `h`."
Plain references only (FS-4.1 program contexts). -/
def codeOK (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (c : Code Fm Qm) : Bool :=
  c.W.all (fun h => decide (h ∈ c.Rd)) &&
  c.Rd.all (fun h => !isMetaHead h && registered F h) &&
  refsIn (c.G.flatMap (fun e => L.refs e.2) ++ c.N.flatMap L.refsQ ++
      c.Dl.flatMap (fun e => L.refsQ e.2) ++ c.In.flatMap (fun e => L.refsQ e.2) ++
      c.Out.flatMap L.refsQ) c.Rd &&
  c.Asig.all storable && c.Wsig.all (fun ss => ss.all storable) &&
  (c.Dl ++ c.In).all (fun e => decide (e.1 ∈ c.W) &&
    match sortsOf F e.1 with
    | some ss => decide (L.outSorts c.Asig e.2 = some ss)
    | none => false)

/-- **H1**: "Every Ident in `idents(f)` … must lie in `live(F_ws) ∪ Gen ∪
minted(op_i)`". -/
def H1 (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (ids minted : List Nat) : Bool :=
  ids.all (fun i => decide (i ∈ live L F ∨ i ∈ minted ∨ i ∈ genesisIds))

/-- **H2**: "Every element of `H` and `C` (MO7), and every head named in code
(MO2, MO5), is a registered head in `F_ws`." -/
def H2 (F : List (Fact Fm Qm)) (hs : List Nat) : Bool := hs.all (registered F)

/-- Heads named in a code (for H2). -/
def Code.heads (L : Logic Fm Qm) (c : Code Fm Qm) : List Nat :=
  c.W ++ c.Rd ++ (c.G.flatMap (fun e => L.refs e.2) ++ c.N.flatMap L.refsQ ++
    c.Dl.flatMap (fun e => L.refsQ e.2) ++ c.In.flatMap (fun e => L.refsQ e.2) ++
    c.Out.flatMap L.refsQ).map Ref.head

/-- Add a fact (set insertion). -/
def addF (F : List (Fact Fm Qm)) (f : Fact Fm Qm) : List (Fact Fm Qm) :=
  if f ∈ F then F else F ++ [f]

/-- One meta-operation by `p`, "authorised against the working copy *before*
it" (FS-6). `none` is `unauthorized`. -/
def applyOp (L : Logic Fm Qm) (p : Nat) (ws : WS Fm Qm) : MetaOp Fm Qm → Option (WS Fm Qm)
  /- MO1 `register([sorts₁, …, sorts_k], mode)` (k ≥ 1): "Mints `r₁, …, r_k`.
  Inserts `REL(rᵢ, p, mode, sortsᵢ)`. Adds `rᵢ` to `regc_ws`" — "always".
  Sorts in `REL` are storable (FS-2.2). -/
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
  /- MO3 `seal(r, o)`: "`owner(r) = p`; `OP(o, ·, code) ∈ F_ws` with
  `r ∈ W(code)`; and `mode(r) = owner` or `r ∈ regc_ws`." -/
  | .seal r o =>
    if owns ws.F p r &&
        (match findOp ws.F o with | some code => decide (r ∈ code.W) | none => false) &&
        (hasMode ws.F r .owner || decide (r ∈ ws.regc)) &&
        H1 L ws.F (Fact.idents L (.seal r o : Fact Fm Qm)) [] then
      some { ws with F := addF ws.F (.seal r o) }
    else none
  /- MO4 `unseal(r, o)`: "`owner(r) = p` and `mode(r) = owner`". -/
  | .unseal r o =>
    if owns ws.F p r && hasMode ws.F r .owner then
      some { ws with F := ws.F.filter (fun f => decide (f ≠ .seal r o)) }
    else none
  /- MO5 `installGuard(code_c, g)`: "`code_c` is a well-formed constraint
  sentence; `scope(c) := heads(code_c) ≠ ∅`; no meta head in it; and either
  (own) `g = self`, `owner(h) = p` for every `h ∈ scope(c)`, and each such `h`
  has `mode(h) = owner` or `h ∈ regc_ws`; or (under grant)
  `GRANT(g, a, p, H, C, kind, ·, ·, ·) ∈ F_ws`, `scope(c) ⊆ H ∪ C`, and if
  `kind = state` then `code_c` is a state constraint". Sequence number
  `n := 1 + max({n′} ∪ {0})`. -/
  | .installGuard c code g =>
    let sc := scope L code
    let n := maxSeq ws.F + 1
    let vocabOK := L.cvocab code && decide (sc ≠ []) && sc.all (fun h => !isMetaHead h)
    let own := decide (g = SELF) &&
      sc.all (fun h => owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc)))
    let underGrant := decide (g ≠ SELF) && ws.F.any (fun f => match f with
      | .grant g' _ b H Cs kind _ _ _ =>
        decide (g' = g) && decide (b = p) && sc.all (fun h => decide (h ∈ H ∨ h ∈ Cs)) &&
        (!decide (kind = .state) || L.stateC code)
      | _ => false)
    if fresh ws.alloc [c] && vocabOK && (own || underGrant) && H2 ws.F sc &&
        H1 L ws.F (Fact.idents L (.guard c p g n code)) [c] then
      some { ws with F := ws.F ++ [.guard c p g n code], alloc := ws.alloc ++ [c],
                     newGuards := ws.newGuards ++ [(c, code)] }
    else none
  /- MO6 `removeGuard(c)`: "`GUARD(c, q, g, n, code) ∈ F_ws`, and either `p = q`
  and (`g ≠ self` or no `h ∈ scope(c)` has `mode(h) = frozen`); or `g ≠ self`,
  `GRANT(g, ·, ·, H, ·, ·, ·, ·, true) ∈ F_ws`, and `p` owns some
  `h ∈ scope(c) ∩ H`". -/
  | .removeGuard c =>
    match ws.F.find? (fun f => match f with | .guard c' _ _ _ _ => decide (c' = c) | _ => false) with
    | some (.guard _ q g n code) =>
      if (decide (p = q) &&
            (!decide (g = SELF) || (scope L code).all (fun h => !hasMode ws.F h .frozen))) ||
          (decide (g ≠ SELF) && ws.F.any (fun f => match f with
            | .grant g' _ _ H _ _ _ _ rev =>
              decide (g' = g) && rev && (scope L code).any (fun h => decide (h ∈ H) && owns ws.F p h)
            | _ => false)) then
        some { ws with F := ws.F.filter (fun f => decide (f ≠ .guard c q g n code)) }
      else none
    | _ => none
  /- MO7 `grant(b, H, C, kind, b₀, b₁, rev)`: "`b ≠ p`; for every `h ∈ H`:
  `owner(h) = p` and (`mode(h) = owner` or `h ∈ regc_ws`); for every `h ∈ C`
  (I1): `owner(h) = b`, `mode(h) = frozen`, and `h ∉ regc_ws`"; plus H1, H2. -/
  | .grant g b H Cs kind b0 b1 rev =>
    if fresh ws.alloc [g] && decide (b ≠ p) &&
        H.all (fun h => owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc))) &&
        Cs.all (fun h => owns ws.F b h && hasMode ws.F h .frozen && !decide (h ∈ ws.regc)) &&
        H2 ws.F (H ++ Cs) &&
        H1 L ws.F (Fact.idents L (.grant g p b H Cs kind b0 b1 rev)) [g] then
      some { ws with F := ws.F ++ [.grant g p b H Cs kind b0 b1 rev], alloc := ws.alloc ++ [g] }
    else none
  /- MO8 `revoke(g)`: "Deletes `GRANT(g, …)` **and every** `GUARD(·, ·, g, ·, ·)`"
  iff "`GRANT(g, p, ·, …, true) ∈ F_ws`". -/
  | .revoke g =>
    if ws.F.any (fun f => match f with
        | .grant g' a _ _ _ _ _ _ rev => decide (g' = g) && decide (a = p) && rev
        | _ => false) then
      some { ws with F := ws.F.filter (fun f => match f with
        | .grant g' .. => !decide (g' = g)
        | .guard _ _ g' _ _ => !decide (g' = g)
        | _ => true) }
    else none
  /- MO9 `name(s, r)`: "`owner(r) = p` and no `NAME(p, s, ·) ∈ F_ws`". -/
  | .name s r =>
    if owns ws.F p r && !ws.F.any (fun f => match f with
        | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) &&
        H1 L ws.F (Fact.idents L (.name p s r : Fact Fm Qm)) [] then
      some { ws with F := ws.F ++ [.name p s r] }
    else none
  /- MO10 `unname(s)`: "Deletes `NAME(p, s, r)`" iff "`NAME(p, s, r) ∈ F_ws`
  for some `r` (U-7)". -/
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

/-- The identity transition at `F` (installation check). -/
def idS (F : List (Fact Fm Qm)) : Struct := conS F F [] []

/-- Installation-check parameters: "`principal = p`, `invoked = ⊥`". -/
def metaParams (p : Nat) : Params := ⟨[], [], [], .prin p, none⟩

inductive MRes (Fm Qm : Type) where
  | ok (σ' : State Fm Qm) (M : List Nat)
  | unauthorized (i : Nat)
  | install (c : Nat)
  /-- not a core label: the allocator's choice was not admissible (M13) -/
  | inadmissible

/-- Admissibility of the allocator's choices in a batch (M13): all minted Idents
are pairwise distinct and outside `Alloc`. -/
def admissibleM (alloc : List Nat) (ops : List (MetaOp Fm Qm)) : Bool :=
  fresh alloc (ops.flatMap MetaOp.mints)

/-- **FS-6 meta-commit.** Operations applied in order; then the installation
check: "for each guard … installed in this commit, in installation order:
evaluate `code` on the identity transition at the final `F_ws` … If it is false,
the commit fails with `install(c)` for the first such `c`". "On success:
`ok(σ′, M)`". -/
def metaCommit (L : Logic Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    MRes Fm Qm :=
  if !admissibleM σ.alloc ops then .inadmissible else
  match applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
  | .error i => .unauthorized i
  | .ok ws =>
    match ws.newGuards.find? (fun e => !L.eval e.2 (idS ws.F) (metaParams p)) with
    | some e => .install e.1
    | none => .ok ⟨ws.F, ws.alloc⟩ (ops.flatMap MetaOp.mints)

/-! ## FS-7 invocation -/

inductive Res (Fm Qm : Type) where
  | ok (σ' : State Fm Qm) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
  | unknown
  | malformed
  | tooLarge
  | forged
  | fail (label : String)
  /-- not a core label (M13) -/
  | inadmissible
  | sealed (H : List Nat)
  | dead (I : List Nat)
  | budget (c : Nat)
  | violation (c : Nat)
  deriving DecidableEq, Repr

/-- FS-7 step 7: `F′ := (F \ del) ∪ ins` (as a duplicate-free extension). -/
def applyΔ (F del ins : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  F.filter (fun f => decide (f ∉ del) || decide (f ∈ ins)) ++ dedup (ins.filter (fun f => decide (f ∉ F)))

/-- Sorts of a tuple match. -/
def sortsMatch (ss : List Srt) (vs : List Val) : Bool :=
  decide (vs.map Val.srt? = ss.map some)

/-- FS-7 step 2: "`args` does not match `Asig` (length and sorts), or `w` is not
a tuple of finite relations matching `Wsig`". `w` is a list of `(j, tuple)`. -/
def wellShaped (code : Code Fm Qm) (args : List Val) (w : List (Nat × List Val)) : Bool :=
  sortsMatch code.Asig args &&
  w.all (fun e => match code.Wsig[e.1]? with | some ss => sortsMatch ss e.2 | none => false)

def argIdents (args : List Val) (w : List (Nat × List Val)) : List Nat :=
  (args ++ w.flatMap Prod.snd).filterMap Val.ident?

/-- `‖w‖`: the sum over its tuples. -/
def wCells (w : List (Nat × List Val)) : Nat := ((dedup w).map (fun e => cellsT 64 e.2)).sum

/-- `‖F|Rd‖`: the sum over the facts of `F|Rd`. -/
def rdCells (F : List (Fact Fm Qm)) (Rd : List Nat) : Nat :=
  ((dedup (F.filter (fun f => f.isUser && decide (f.head ∈ Rd)))).map (fun f => match f with
    | .user _ vs => cellsT 64 vs | _ => 0)).sum

/-- FS-7 step 3 (B1): "`‖w‖ > β₀ + β₁·‖args‖ + β₂·‖F|Rd‖`". -/
def tooBig (code : Code Fm Qm) (F : List (Fact Fm Qm)) (args : List Val)
    (w : List (Nat × List Val)) : Bool :=
  decide (code.β.1 + code.β.2.1 * cellsT 64 args + code.β.2.2 * rdCells F code.Rd < wCells w)

/-- Step 5: the first false guard. -/
def firstFail (L : Logic Fm Qm) (G : List (String × Fm)) (S : Struct) (P : Params) :
    Option String :=
  G.findSome? fun e => if L.eval e.2 S P then none else some e.1

/-- Step 6: `T := {(j, t̄) : t̄ ∈ q_j(S_pre, …)}`. -/
def mintReqs (L : Logic Fm Qm) (N : List Qm) (S : Struct) (P : Params) : List (Nat × List Val) :=
  dedup (N.zipIdx.map fun e => (L.evalQ e.1 S P).map fun t => (e.2, t)).flatten

def touches (sc : List Nat) (Δ : List (Fact Fm Qm)) : Bool := Δ.any fun f => decide (f.head ∈ sc)

/-- Step 9 parameters "`(∅, (), ∅, p, o)`". -/
def conParams (p o : Nat) : Params := ⟨[], [], [], .prin p, some o⟩

/-- Step 9 for one guard fact: `some (n, label)` if it fails. "if `g ≠ self`:
`δ_c := |(Δ⁻ ∪ Δ⁺)|scope(c)|` and `fuel_c := b₀ + b₁·δ_c` … If
`E₀^{64}(code_c, S_c, ·) > fuel_c`, the result is `budget(c)`; otherwise, if
`eval(code_c, S_c, ·)` is false, the result is `violation(c)`." -/
def guardStep (L : Logic Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) (f : Fact Fm Qm) : Option (Nat × Res Fm Qm) :=
  match f with
    | .guard c _ g n code =>
      if touches (scope L code) (dm ++ dp) then
        if decide (g ≠ SELF) && decide (fuel F g (dedup ((dm ++ dp).filter
            (fun f => decide (f.head ∈ scope L code)))).length < L.cost code (conS F F' dm dp) (conParams p o))
        then some (n, .budget c)
        else if L.eval code (conS F F' dm dp) (conParams p o) then none
        else some (n, .violation c)
      else none
    | _ => none

/-- The failure with least `n` (ties: first in list order, C11). -/
def pickMin {α : Type} : List (Nat × α) → Option (Nat × α)
  | [] => none
  | x :: l => match pickMin l with
    | none => some x
    | some y => if y.1 < x.1 then some y else some x

/-- Step 9: "The first such result in `n` order is returned." -/
def checkGuards (L : Logic Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) : Option (Res Fm Qm) :=
  (pickMin (F.filterMap (guardStep L F F' dm dp p o))).map Prod.snd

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
  if !fresh σ.alloc zs then .inadmissible
  else
  let P1 : Params := { P0 with minted := Z }
  let del := code.Dl.flatMap fun e => (L.evalQ e.2 S P1).map (Fact.user e.1)    -- 7
  let ins := code.In.flatMap fun e => (L.evalQ e.2 S P1).map (Fact.user e.1)
  let F' := applyΔ σ.F del ins
  let dm := σ.F.filter (fun f => decide (f ∉ F'))
  let dp := F'.filter (fun f => decide (f ∉ σ.F))
  let H' := dedup ((dm ++ dp).map Fact.head |>.filter (fun h => !sealedBy σ.F h o))
  if H' ≠ [] then .sealed H' else
  let I := dedup ((dp.flatMap Fact.vals).filter                               -- 8
    (fun i => decide (i ∉ liveRd code.Rd σ.F) && decide (i ∉ zs)))
  if I ≠ [] then .dead I else
  match checkGuards L σ.F F' dm dp p o with                                   -- 9
  | some r => r
  | none => .ok ⟨F', σ.alloc ++ zs⟩ Z                                         -- 10
      (code.Out.map fun q => L.evalQ q (progS F' code.Rd) P1)

/-! ## Steps and reachability -/

/-- One admitted commit, by any principal, with an admissible allocator choice. -/
inductive Step (L : Logic Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | inv {σ σ'} (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
      (h : invoke L σ p o args w zf = .ok σ' Z outs) : Step L σ σ'
  | mc {σ σ'} (p : Nat) (ops : List (MetaOp Fm Qm)) (M : List Nat)
      (h : metaCommit L σ p ops = .ok σ' M) : Step L σ σ'

inductive Steps (L : Logic Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | refl (σ) : Steps L σ σ
  | tail {σ σ' σ''} : Steps L σ σ' → Step L σ' σ'' → Steps L σ σ''

def Reachable (L : Logic Fm Qm) (σ : State Fm Qm) : Prop := Steps L genesis σ

end Ops

/-! ## The frozen instance F₄.₁ -/

def Formula.idents (φ : Formula) : List Nat :=
  φ.refs.map Ref.head ++ φ.consts.filterMap Val.ident?

def Query.idents (q : Query) : List Nat :=
  q.φ.refs.map Ref.head ++ (q.φ.consts ++ Terms.consts q.out).filterMap Val.ident?

def isPost : Ref → Bool
  | .post _ => true
  | _ => false

/-- FS-4.5: "every relational atom of `c` with a head reference is an `h^post`
atom; `c` contains no `principal` term and no `invoked` atom." -/
def Formula.stateC (φ : Formula) : Bool :=
  φ.refs.all isPost && !φ.usesPrin && !φ.usesInvk

/-- `L₀` (R-DOM) as a core logic. -/
def L0 : Logic Formula Query where
  eval := eval
  cost := cost
  evalQ := evalQ
  refs := Formula.refs
  refsQ := fun q => q.φ.refs
  idents := Formula.idents
  identsQ := Query.idents
  outSorts := Query.outSorts
  cvocab := fun φ => φ.args.isEmpty && φ.mints.isEmpty && φ.wits.isEmpty
  stateC := Formula.stateC

end Quintessence.C41
