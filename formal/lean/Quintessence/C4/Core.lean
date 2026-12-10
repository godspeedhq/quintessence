import Quintessence.C4.LogicProps

/-!
# C-4 core: state, meta-operations MO1–MO9, invocation (FS-7 steps 1–9), Step

Status: **Definition** ("Model-C4" of §8: a model of FS-1–FS-8).

The core is parametric in a `Logic` record (evaluation, E-cost, heads, Idents),
so that the conservative-upgrade theorem (MC-T15) can compare two logics. The
frozen instance is `L0 lit` (`Instances` below), the deep embedding of
`Logic.lean`. Theorems about core invariants hold for every logic; theorems
about L₀ (locality, frame, genericity) are proved for `L0`.

## Simplifications and forced choices (recorded; repeated in F-006 §3)

* C1. `F` is a `List` (only membership matters), `Alloc` a `List Nat`. Principals
  are `Nat` (sort `Prin`). Idents `0..5` are `REL, OP, SEAL, GUARD, GRANT, NAME`
  and `6` is `self` (FS-1.1, FS-2.6).
* C2. **Allocator choice is an input.** Meta-operations that mint carry their
  fresh Idents (`register rs`, `installOp o`, `installGuard c`, `grant g`); an
  invocation carries `zs`. They are admitted only if duplicate-free and outside
  `Alloc`. Every theorem quantifies over all such choices, i.e. over every
  admissible allocator (FS-7 step 5: "Every guarantee holds for every admissible
  choice").
* C3. Typing (FS-2.2) is reduced to arity: `installOp` checks that each `D_h`,
  `I_h` has `h`'s arity; column sorts are not checked (L1 in `Logic.lean`).
* C4. `|args| + |w|` is counted in values / witness tuples, not words (FS-1.4).
* C5. FS-6's "constraints in scope are evaluated (none are)" is not executed by
  `metaCommit`; `Invariants.lean` proves the "none are" part (no guard names a
  meta head, and meta-commits change only meta facts).
* C6. `unname(s)` is always authorised (FS-6 gives no condition).
* C7. `removeGuard` deletes the `GUARD` fact it found; `revoke`, `unseal`, `unname`
  delete *every* matching fact.
* C8. A guard under a grant whose `GRANT` fact is absent gets fuel 0 (this never
  happens in a reachable state: `Invariants.noOrphan`).
* C9. `metaDead` is a **repair switch** (R-ID, F-006 §2.2): when on, every Ident
  in a fact inserted by a meta-operation must be live, minted by that operation,
  or one of the seven genesis Idents. FS-6 as written has no such check
  (`metaDead = false` is the literal specification).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C4

/-- FS-1.1: the six meta heads and `self`, allocated at genesis. -/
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

/-- FS-5.1: "`code = (W, Rd, Wsig, bound, G, N, Dl, In, Out)`". `wsig` lists the
arity of each witness relation `WIT_j`. -/
structure Code (Fm Qm : Type) where
  W : List Nat
  Rd : List Nat
  wsig : List Nat
  bound : Nat
  G : List (Nat × Fm)
  N : List Qm
  Dl : List (Nat × Qm)
  In : List (Nat × Qm)
  Out : List Qm
  deriving DecidableEq, Repr

/-- FS-2.1 / FS-3 facts. -/
inductive Fact (Fm Qm : Type) where
  /-- a user fact `h(v₁, …, v_k)` -/
  | user (h : Nat) (vs : List Val)
  /-- `REL(r, p, mode, arity, sorts)` (arity = `sorts.length`) -/
  | rel (r p : Nat) (mode : Mode) (sorts : List Srt)
  /-- `OP(o, p, code)` -/
  | op (o p : Nat) (code : Code Fm Qm)
  /-- `SEAL(r, o)` -/
  | seal (r o : Nat)
  /-- `GUARD(c, p, g, code)` -/
  | guard (c p g : Nat) (code : Fm)
  /-- `GRANT(g, a, b, H, C, kind, (b₀, b₁), rev)` -/
  | grant (g a b : Nat) (H C : List Nat) (kind : Kind) (b0 b1 : Nat) (rev : Bool)
  /-- `NAME(p, s, r)` -/
  | name (p : Nat) (s : String) (r : Nat)
  deriving DecidableEq, Repr

/-- A logic as the core sees it (the parameters of F[L, Β, E], FS-0/§5.4). -/
structure Logic (Fm Qm : Type) where
  eval : Fm → Struct → Params → Bool
  cost : Fm → Struct → Params → Nat
  evalQ : Qm → Struct → Params → List (List Val)
  refs : Fm → List Ref
  refsQ : Qm → List Ref
  /-- every `Ident` occurring in the formula (head constants and constants) -/
  idents : Fm → List Nat
  identsQ : Qm → List Nat
  arityQ : Qm → Nat
  /-- "a well-formed L₀ sentence over the constraint vocabulary" (no `ARG`,
  `WIT`, minted constants) -/
  cvocab : Fm → Bool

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

end Fact

def Code.idents (L : Logic Fm Qm) (c : Code Fm Qm) : List Nat :=
  c.W ++ c.Rd ++ c.G.flatMap (fun e => L.idents e.2) ++ c.N.flatMap L.identsQ ++
    c.Dl.flatMap (fun e => e.1 :: L.identsQ e.2) ++ c.In.flatMap (fun e => e.1 :: L.identsQ e.2) ++
    c.Out.flatMap L.identsQ

/-- FS-2.3: "`live(F)` := the set of Idents occurring in any fact of `F`, heads
included." -/
def Fact.idents (L : Logic Fm Qm) : Fact Fm Qm → List Nat
  | .user h vs => h :: vs.filterMap Val.ident?
  | .rel r _ _ _ => [REL, r]
  | .op o _ code => OP :: o :: code.idents L
  | .seal r o => [SEAL, r, o]
  | .guard c _ g code => GUARD :: c :: g :: L.idents code
  | .grant g _ _ H C _ _ _ _ => GRANT :: g :: (H ++ C)
  | .name _ _ r => [NAME, r]

def live (L : Logic Fm Qm) (F : List (Fact Fm Qm)) : List Nat := F.flatMap (Fact.idents L)

/-- FS-2.1: `σ = (F, Alloc)`. -/
structure State (Fm Qm : Type) where
  F : List (Fact Fm Qm)
  alloc : List Nat
  deriving DecidableEq, Repr

/-- FS-2.6: `σ_g = (∅, {REL, OP, SEAL, GUARD, GRANT, NAME, self})`. -/
def genesis : State Fm Qm := ⟨[], genesisIds⟩

/-- The core: a logic, plus the repair switch C9. -/
structure Core (Fm Qm : Type) where
  L : Logic Fm Qm
  metaDead : Bool

/-! ## Queries on the meta vocabulary -/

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

def arityOf (F : List (Fact Fm Qm)) (r : Nat) : Option Nat :=
  F.findSome? fun f => match f with
    | .rel r' _ _ s => if r' = r then some s.length else none
    | _ => none

def registered (F : List (Fact Fm Qm)) (r : Nat) : Bool := (arityOf F r).isSome

def findOp (F : List (Fact Fm Qm)) (o : Nat) : Option (Code Fm Qm) :=
  F.findSome? fun f => match f with
    | .op o' _ code => if o' = o then some code else none
    | _ => none

def sealedBy (F : List (Fact Fm Qm)) (h o : Nat) : Bool := decide (Fact.seal h o ∈ F)

/-- `scope(c) := heads(c)` (§3.3). -/
def scope (L : Logic Fm Qm) (c : Fm) : List Nat := (L.refs c).map Ref.head

def rows (F : List (Fact Fm Qm)) (h : Nat) : List (List Val) :=
  F.filterMap fun f => match f with
    | .user h' vs => if h' = h then some vs else none
    | _ => none

/-- `F|H` as a program sees it: plain head constants only. -/
def progS (F : List (Fact Fm Qm)) (H : List Nat) : Struct
  | .pre h => if h ∈ H then rows F h else []
  | _ => []

/-- FS-7 step 8's constraint structure:
`h := F|h, h^post := F′|h, h^ins := Δ⁺|h, h^del := Δ⁻|h`. -/
def conS (F F' dm dp : List (Fact Fm Qm)) : Struct
  | .pre h => rows F h
  | .post h => rows F' h
  | .ins h => rows dp h
  | .del h => rows dm h

def fresh (alloc zs : List Nat) : Bool :=
  decide zs.Nodup && zs.all (fun z => decide (z ∉ alloc))

/-- The fuel of a grant: `b₀ + b₁·δ`. -/
def fuel (F : List (Fact Fm Qm)) (g δ : Nat) : Nat :=
  match F.findSome? (fun f => match f with
      | .grant g' _ _ _ _ _ b0 b1 _ => if g' = g then some (b0 + b1 * δ) else none
      | _ => none) with
  | some n => n
  | none => 0

end Meta

/-! ## Meta-operations (FS-6) -/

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

/-- The working copy of a meta-commit: facts, `Alloc`, the heads registered in
this commit (`regc`), and the guards installed in it (for the final
installation checks). -/
structure WS (Fm Qm : Type) where
  F : List (Fact Fm Qm)
  alloc : List Nat
  regc : List Nat
  newGuards : List Fm

section Ops
variable [DecidableEq Fm] [DecidableEq Qm]

def refsIn (rs : List Ref) (H : List Nat) : Bool :=
  rs.all fun r => match r with
    | .pre h => decide (h ∈ H)
    | _ => false

def isPost : Ref → Bool
  | .post _ => true
  | _ => false

/-- FS-5.2 static checks. -/
def codeOK (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (c : Code Fm Qm) : Bool :=
  refsIn (c.G.flatMap (fun e => L.refs e.2) ++ c.N.flatMap L.refsQ ++
      c.Dl.flatMap (fun e => L.refsQ e.2) ++ c.In.flatMap (fun e => L.refsQ e.2)) c.Rd &&
  refsIn (c.Out.flatMap L.refsQ) (c.Rd ++ c.W) &&
  (c.W ++ c.Rd).all (fun h => !isMetaHead h && registered F h) &&
  (c.Dl ++ c.In).all (fun e => decide (e.1 ∈ c.W) && decide (arityOf F e.1 = some (L.arityQ e.2)))

/-- Repair R-ID (C9): inserted Idents must be live, minted here, or genesis. -/
def idsOK (C : Core Fm Qm) (F : List (Fact Fm Qm)) (ids minted : List Nat) : Bool :=
  !C.metaDead || ids.all (fun i => decide (i ∈ live C.L F ∨ i ∈ minted ∨ i ∈ genesisIds))

/-- One meta-operation by principal `p`, "authorised against the working copy
*before* it" (FS-6). `none` is `unauthorized`. -/
def applyOp (C : Core Fm Qm) (p : Nat) (ws : WS Fm Qm) : MetaOp Fm Qm → Option (WS Fm Qm)
  /- MO1 `register(specs, mode)`: "Mints fresh heads `r₁ … r_k` and inserts
  `REL(r_i, p, mode, arity_i, sorts_i)`" — "always". -/
  | .register rs sorts mode =>
    if fresh ws.alloc rs && decide (rs.length = sorts.length) then
      some { ws with F := ws.F ++ (rs.zip sorts).map (fun e => Fact.rel e.1 p mode e.2),
                     alloc := ws.alloc ++ rs, regc := ws.regc ++ rs }
    else none
  /- MO2 `installOp(code)`: "Mints `o` and inserts `OP(o, p, code)`" iff "`code`
  passes FS-5.2". -/
  | .installOp o code =>
    if fresh ws.alloc [o] && codeOK C.L ws.F code &&
        idsOK C ws.F (Fact.idents C.L (.op o p code)) [o] then
      some { ws with F := ws.F ++ [.op o p code], alloc := ws.alloc ++ [o] }
    else none
  /- MO3 `seal(r, o)`: "`p` owns `r`; `OP(o, ·, code)` is present with
  `r ∈ W(code)`; and `mode(r) = owner` or this commit is `regc(r)`." -/
  | .seal r o =>
    if owns ws.F p r &&
        (match findOp ws.F o with | some code => decide (r ∈ code.W) | none => false) &&
        (hasMode ws.F r .owner || decide (r ∈ ws.regc)) then
      some { ws with F := ws.F ++ [.seal r o] }
    else none
  /- MO4 `unseal(r, o)`: "`p` owns `r` and `mode(r) = owner`". -/
  | .unseal r o =>
    if owns ws.F p r && hasMode ws.F r .owner then
      some { ws with F := ws.F.filter (fun f => decide (f ≠ .seal r o)) }
    else none
  /- MO5 `installGuard(code_c, g)`. -/
  | .installGuard c code g =>
    let sc := scope C.L code
    let vocabOK := C.L.cvocab code && sc.all (fun h => !isMetaHead h)
    let own := decide (g = SELF) &&
      sc.all (fun h => owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc)))
    let underGrant := decide (g ≠ SELF) && ws.F.any (fun f => match f with
      | .grant g' _ b H Cs kind _ _ _ =>
        decide (g' = g) && decide (b = p) && sc.all (fun h => decide (h ∈ H ∨ h ∈ Cs)) &&
        sc.all (fun h => !decide (h ∈ Cs) ||
          (owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc)))) &&
        (!decide (kind = .state) || (C.L.refs code).all isPost)
      | _ => false)
    if fresh ws.alloc [c] && vocabOK && (own || underGrant) &&
        idsOK C ws.F (Fact.idents C.L (.guard c p g code)) [c] then
      some { ws with F := ws.F ++ [.guard c p g code], alloc := ws.alloc ++ [c],
                     newGuards := ws.newGuards ++ [code] }
    else none
  /- MO6 `removeGuard(c)`: "`p = q`, and if `g = self`, no head in `scope(c)` is
  frozen; or `g ≠ self`, the grant `g` is revocable, and `p` owns some head in
  `scope(c) ∩ H_g`". -/
  | .removeGuard c =>
    match ws.F.find? (fun f => match f with | .guard c' _ _ _ => decide (c' = c) | _ => false) with
    | some (.guard _ q g code) =>
      if (decide (p = q) &&
            (!decide (g = SELF) || (scope C.L code).all (fun h => !hasMode ws.F h .frozen))) ||
          (decide (g ≠ SELF) && ws.F.any (fun f => match f with
            | .grant g' _ _ H _ _ _ _ rev =>
              decide (g' = g) && rev && (scope C.L code).any (fun h => decide (h ∈ H) && owns ws.F p h)
            | _ => false)) then
        some { ws with F := ws.F.filter (fun f => decide (f ≠ .guard c q g code)) }
      else none
    | _ => none
  /- MO7 `grant(b, H, C, kind, fuel, rev)`: "`b ≠ p`; `p` owns every `h ∈ H`;
  each such `h` is owner-mode or registered in this commit. `C` is any set of
  heads". -/
  | .grant g b H Cs kind b0 b1 rev =>
    if fresh ws.alloc [g] && decide (b ≠ p) &&
        H.all (fun h => owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc))) &&
        idsOK C ws.F (Fact.idents C.L (.grant g p b H Cs kind b0 b1 rev)) [g] then
      some { ws with F := ws.F ++ [.grant g p b H Cs kind b0 b1 rev], alloc := ws.alloc ++ [g] }
    else none
  /- MO8 `revoke(g)`: "Deletes `GRANT(g, …)` **and every** `GUARD(·, ·, g, ·)`" iff
  "`p` is `g`'s owner and `g` is revocable". -/
  | .revoke g =>
    if ws.F.any (fun f => match f with
        | .grant g' a _ _ _ _ _ _ rev => decide (g' = g) && decide (a = p) && rev
        | _ => false) then
      some { ws with F := ws.F.filter (fun f => match f with
        | .grant g' .. => !decide (g' = g)
        | .guard _ _ g' _ => !decide (g' = g)
        | _ => true) }
    else none
  /- MO9 `name(s, r)`: "`p` owns `r`; at most one `NAME(p, s, ·)` exists". -/
  | .name s r =>
    if owns ws.F p r && !ws.F.any (fun f => match f with
        | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) then
      some { ws with F := ws.F ++ [.name p s r] }
    else none
  | .unname s =>
    some { ws with F := ws.F.filter (fun f => match f with
      | .name p' s' _ => !(decide (p' = p) && decide (s' = s)) | _ => true) }

def applyOps (C : Core Fm Qm) (p : Nat) : WS Fm Qm → List (MetaOp Fm Qm) → Nat → Option (WS Fm Qm)
  | ws, [], _ => some ws
  | ws, op :: ops, i => match applyOp C p ws op with
    | some ws' => applyOps C p ws' ops (i + 1)
    | none => none

/-- The identity transition at `F` (MO5's installation check context). -/
def idS (F : List (Fact Fm Qm)) : Struct := conS F F [] []

def metaParams (p : Nat) : Params := ⟨[], [], [], .prin p, none⟩

inductive MRes (Fm Qm : Type) where
  | ok (σ' : State Fm Qm)
  | unauthorized
  | install (code : Fm)

/-- **FS-6 meta-commit**: ops applied in order to a working copy; then "installation
checks (MO5) run on the final state": "`c` holds on the identity transition at
the final state (`pre = post`, `ins = del = ∅`, `principal = p`, `invoked = ⊥`)". -/
def metaCommit (C : Core Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    MRes Fm Qm :=
  match applyOps C p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
  | none => .unauthorized
  | some ws =>
    match ws.newGuards.find? (fun c => !C.L.eval c (idS ws.F) (metaParams p)) with
    | some c => .install c
    | none => .ok ⟨ws.F, ws.alloc⟩

/-! ## Invocation (FS-7) -/

inductive Res (Fm Qm : Type) where
  | ok (σ' : State Fm Qm) (outs : List (List (List Val)))
  | unknown
  | tooLarge
  | forged
  | fail (label : Nat)
  | badMint
  | sealed (h : Nat)
  | dead (i : Nat)
  | budget (c : Nat)
  | violation (c : Nat)
  deriving DecidableEq, Repr

/-- FS-7 step 6: "`F′ = (F \ del) ∪ ins`", as a list that keeps every surviving
fact of `F` in place (a fact in `del ∩ ins ∩ F` stays where it was) and appends
the genuinely new ones; membership is exactly `(F \ del) ∪ ins`. -/
def applyΔ (F del ins : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  F.filter (fun f => decide (f ∉ del) || decide (f ∈ ins)) ++ ins.filter (fun f => decide (f ∉ F))

def wsigOK (wsig : List Nat) (w : List (Nat × List Val)) : Bool :=
  w.all fun e => decide (wsig[e.1]? = some e.2.length)

def argIdents (args : List Val) (w : List (Nat × List Val)) : List Nat :=
  (args ++ w.flatMap Prod.snd).filterMap Val.ident?

/-- Step 4: the first false guard. -/
def firstFail (L : Logic Fm Qm) (G : List (Nat × Fm)) (S : Struct) (P : Params) : Option Nat :=
  G.findSome? fun e => if L.eval e.2 S P then none else some e.1

/-- Step 5's mint requests: one per `(j, t)`, `t ∈ q_j(F|Rd, args, w)`. -/
def mintReqs (L : Logic Fm Qm) (N : List Qm) (S : Struct) (P : Params) : List (Nat × List Val) :=
  (N.zipIdx.map fun e => (L.evalQ e.1 S P).map fun t => (e.2, t)).flatten

def touches (sc : List Nat) (Δ : List (Fact Fm Qm)) : Bool := Δ.any fun f => decide (f.head ∈ sc)

def conParams (p o : Nat) : Params := ⟨[], [], [], .prin p, some o⟩

/-- Step 8: "For each `GUARD(c, q, g, code_c)` in **F** whose `scope(c)` meets
`heads(Δ⁻ ∪ Δ⁺)`, in the order the guards were installed: … if `g ≠ self`,
evaluate with fuel `b₀ + b₁·|(Δ⁻ ∪ Δ⁺)|scope(c)|` E-steps; `budget(c)` if the
fuel runs out, and `violation(c)` if `c` is false." -/
def guardStep [DecidableEq Fm] [DecidableEq Qm] (L : Logic Fm Qm)
    (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) (f : Fact Fm Qm) : Option (Res Fm Qm) :=
  match f with
    | .guard c _ g code =>
      if touches (scope L code) (dm ++ dp) then
        if decide (g ≠ SELF) && decide (fuel F g ((dm ++ dp).filter
            (fun f => decide (f.head ∈ scope L code))).length < L.cost code (conS F F' dm dp) (conParams p o))
        then some (.budget c)
        else if L.eval code (conS F F' dm dp) (conParams p o) then none
        else some (.violation c)
      else none
    | _ => none

def checkGuards [DecidableEq Fm] [DecidableEq Qm] (L : Logic Fm Qm)
    (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) : Option (Res Fm Qm) :=
  F.findSome? (guardStep L F F' dm dp p o)

/-- **FS-7 `invoke(p, o, args, w)`**, with the allocator's choice `zs`. -/
def invoke (C : Core Fm Qm) (σ : State Fm Qm) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zs : List Nat) : Res Fm Qm :=
  match findOp σ.F o with
  | none => .unknown                                                        -- step 1
  | some code =>
  if decide (code.bound < args.length + w.length) || !wsigOK code.wsig w then .tooLarge  -- 2
  else if !(argIdents args w).all (fun i => decide (i ∈ σ.alloc)) then .forged          -- 3
  else
  let S := progS σ.F code.Rd
  let P0 : Params := ⟨args, w, [], .prin p, none⟩
  match firstFail C.L code.G S P0 with                                      -- step 4
  | some l => .fail l
  | none =>
  let reqs := mintReqs C.L code.N S P0                                     -- step 5
  if !(decide (zs.length = reqs.length) && fresh σ.alloc zs) then .badMint
  else
  let P1 : Params := { P0 with minted := (reqs.zip zs).map fun e => (e.1.1, e.1.2, e.2) }
  let del := code.Dl.flatMap fun e => (C.L.evalQ e.2 S P1).map (Fact.user e.1)   -- step 6
  let ins := code.In.flatMap fun e => (C.L.evalQ e.2 S P1).map (Fact.user e.1)
  let F' := applyΔ σ.F del ins
  let dm := σ.F.filter (fun f => decide (f ∉ F'))
  let dp := F'.filter (fun f => decide (f ∉ σ.F))
  match (dm ++ dp).find? (fun f => !sealedBy σ.F f.head o) with
  | some f => .sealed f.head
  | none =>
  match (dp.flatMap (Fact.idents C.L)).find?                                -- step 7
      (fun i => decide (i ∉ live C.L σ.F) && decide (i ∉ zs)) with
  | some i => .dead i
  | none =>
  match checkGuards C.L σ.F F' dm dp p o with                               -- step 8
  | some r => r
  | none => .ok ⟨F', σ.alloc ++ zs⟩                                        -- step 9
      (code.Out.map fun q => C.L.evalQ q (progS F' (code.Rd ++ code.W)) P1)

/-! ## Steps and reachability -/

/-- One admitted commit, by any principal. -/
inductive Step (C : Core Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | inv {σ σ'} (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zs : List Nat) (outs : List (List (List Val)))
      (h : invoke C σ p o args w zs = .ok σ' outs) : Step C σ σ'
  | mc {σ σ'} (p : Nat) (ops : List (MetaOp Fm Qm))
      (h : metaCommit C σ p ops = .ok σ') : Step C σ σ'

inductive Steps (C : Core Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | refl (σ) : Steps C σ σ
  | tail {σ σ' σ''} : Steps C σ σ' → Step C σ' σ'' → Steps C σ σ''

def Reachable (C : Core Fm Qm) (σ : State Fm Qm) : Prop := Steps C genesis σ

end Ops

/-! ## The frozen instance F[L₀] -/

def Formula.idents (φ : Formula) : List Nat :=
  φ.refs.map Ref.head ++ φ.consts.filterMap Val.ident?

def Query.idents (q : Query) : List Nat :=
  q.φ.refs.map Ref.head ++ (q.φ.consts ++ Terms.consts q.out).filterMap Val.ident?

/-- `L0 lit`: the deep-embedded L₀ with literal (`true`) or repaired (`false`)
local domain (L7 of `Logic.lean`). -/
def L0 (lit : Bool) : Logic Formula Query where
  eval := eval lit
  cost := cost lit
  evalQ := evalQ lit
  refs := Formula.refs
  refsQ := fun q => q.φ.refs
  idents := Formula.idents
  identsQ := Query.idents
  arityQ := fun q => q.out.length
  cvocab := fun φ => φ.args.isEmpty && φ.mints.isEmpty && φ.wits.isEmpty

/-- **F₄ as written** (literal domain, no R-ID repair). -/
def F4 : Core Formula Query := ⟨L0 true, false⟩

/-- **F₄ repaired** (R-ID and R-DOM, F-006 §2). -/
def F4r : Core Formula Query := ⟨L0 false, true⟩

end Quintessence.C4
