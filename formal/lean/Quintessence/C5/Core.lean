import Quintessence.C5.MIn

/-!
# The C-5 machine, phase 1: FS-2/FS-3 state, FS-6 meta-operations, FS-7 invocation with
`Rel` arguments (C-5.4 Δ0, Δ3, Δ4)

Status: **Definitions.** This file is `C43/Core.lean` (Model-C4.3, the core that the L0E
machine instantiates) copied clause by clause, with these C-5.4 changes (introduced by C-5.2, unchanged since) and **no other**:

* `Code.Asig : List ASrt` (Δ3 FS-5.1: storable sorts and `Rel(s̄)`); FS-5.2 item 6
  (`asrtOK`): every element is an argument sort, every component sort of a `Rel` element
  is storable, and a `Rel` list is non-empty (FS-1.2);
* the logic interface `Logic5` evaluates over `C5.Params` (`Rel` arguments) and its
  `progOK`/`outSorts` receive the whole argument signature (𝓛0's signature test, Δ2);
* FS-7 step 2 (`wellShaped`): `args[i]` matches `Asig[i]` (`AVal.matches`: a `Rel` argument
  is a set of tuples each matching `s̄`); **the core never checks collection shape or argument
  domains** [Fix 47];
* FS-7 step 3: `‖args‖` counts every tuple of every `Rel` argument (Δ1 `cells_u(R) = 1 +
  Σ_{t̄ ∈ R} cells_u(t̄)`, `R` read as a set);
* FS-7 step 4 (`forged`) and FS-0's `lits(κ)` range over Idents inside `Rel` tuples (Δ0, Δ4);
* step 5: `π̄₀ := (args, w, ∅, p, ⊥)` carries the `Rel` arguments; step 9 constraints get
  `π̄_c := ([], ∅, ∅, p, o)` and never see arguments (Δ4, A-ARG-7).

Domain guards (Δ5 "Use", E-7) need no core rule: a domain guard is one element of the
program's guard list `G`, evaluated alone (`firstFail`). `C5/Run.lean` checks the E-7
distinction on concrete formulas.

The cost of a formula is a **field** of `Logic5`. (Phase 1 note, now historical: E₅ (Δ10) was
ported in phase 2, `Cost5.lean`, and is plugged in as `L5 H (cost5 H)`.)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq LRel REL OP SEAL GUARD GRANT NAME SELF
  genesisIds isMetaHead Mode Kind GrantP storable PH cellsV cellsT)

/-- FS-5.1 (Δ3): `code = (Asig, W, Rd, Wsig, β, G, N, Dl, In, Out)`. -/
structure Code (Fm Qm : Type) where
  Asig : List ASrt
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

inductive Fact (Fm Qm : Type) where
  | user (h : Nat) (vs : List Val)
  | rel (r p : Nat) (mode : Mode) (sorts : List Srt)
  | op (o p : Nat) (code : Code Fm Qm)
  | seal (r o : Nat)
  | guard (c p g : Nat) (code : Fm)
  | grant (g a b : Nat) (H : List Nat) (kind : Kind) (b0 b1 : Nat) (rev : Bool)
  | name (p : Nat) (s : Str) (r : Nat)
  deriving DecidableEq, Repr

/-- The logic as the core sees it, over `C5.Params`. `cost` is a parameter (E₅ not ported). -/
structure Logic5 (Fm Qm : Type) where
  eval : Fm → Struct → Params → Bool
  cost : Fm → Struct → Params → Nat
  evalQ : Qm → Struct → Params → List (List Val)
  refs : Fm → List Ref
  refsQ : Qm → List Ref
  idents : Fm → List Nat
  identsQ : Qm → List Nat
  outSorts : List ASrt → Qm → Option (List Srt)
  arity : Qm → Nat
  progOK : List ASrt → Nat → List Nat → Bool → Fm → Bool
  progOKQ : List ASrt → Nat → List Nat → Bool → Qm → Bool
  cvocab : Fm → Bool
  stateC : Fm → Bool
  /-- Ident substitution in a formula (phase 9, spec issue 32): FS-6 item 37 resolves a batch
  placeholder at an Ident position inside an MO5 constraint by substituting the resolved Ident. -/
  renF : (Nat → Nat) → Fm → Fm
  /-- Ident substitution in a query (inside an MO2 code). -/
  renQ : (Nat → Nat) → Qm → Qm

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

def vals : Fact Fm Qm → List Nat
  | .user _ vs => vs.filterMap Val.ident?
  | _ => []

end Fact

def Code.idents (L : Logic5 Fm Qm) (c : Code Fm Qm) : List Nat :=
  c.W ++ c.Rd ++ c.G.flatMap (fun e => L.idents e.2) ++ c.N.flatMap L.identsQ ++
    c.Dl.flatMap (fun e => e.1 :: L.identsQ e.2) ++ c.In.flatMap (fun e => e.1 :: L.identsQ e.2) ++
    c.Out.flatMap L.identsQ

def Fact.idents (L : Logic5 Fm Qm) : Fact Fm Qm → List Nat
  | .user h vs => h :: vs.filterMap Val.ident?
  | .rel r _ _ _ => [REL, r]
  | .op o _ code => OP :: o :: code.idents L
  | .seal r o => [SEAL, r, o]
  | .guard c _ g code => GUARD :: c :: g :: L.idents code
  | .grant g _ _ H _ _ _ _ => GRANT :: g :: H
  | .name _ _ r => [NAME, r]

def live (L : Logic5 Fm Qm) (F : List (Fact Fm Qm)) : List Nat := F.flatMap (Fact.idents L)

def liveRd (X : List Nat) (F : List (Fact Fm Qm)) : List Nat :=
  X ++ (F.filter (fun f => f.isUser && decide (f.head ∈ X))).flatMap Fact.vals

structure State (Fm Qm : Type) where
  F : List (Fact Fm Qm)
  alloc : List Nat
  deriving DecidableEq, Repr

def genesis : State Fm Qm := ⟨[], genesisIds⟩

section Meta
variable [DecidableEq Fm] [DecidableEq Qm]

def relOf (F : List (Fact Fm Qm)) (i : Nat) : Option (Nat × Mode × List Srt) :=
  uniq? (F.filterMap fun f => match f with
    | .rel r p m s => if r = i then some (p, m, s) else none
    | _ => none)

def opOf (F : List (Fact Fm Qm)) (i : Nat) : Option (Nat × Code Fm Qm) :=
  uniq? (F.filterMap fun f => match f with
    | .op o p code => if o = i then some (p, code) else none
    | _ => none)

def guardOf (F : List (Fact Fm Qm)) (i : Nat) : Option (Nat × Nat × Fm) :=
  uniq? (F.filterMap fun f => match f with
    | .guard c p g code => if c = i then some (p, g, code) else none
    | _ => none)

def grantOf (F : List (Fact Fm Qm)) (i : Nat) : Option GrantP :=
  uniq? (F.filterMap fun f => match f with
    | .grant g a b H kind b0 b1 rev => if g = i then some ⟨a, b, H, kind, b0, b1, rev⟩ else none
    | _ => none)

def owns (F : List (Fact Fm Qm)) (p r : Nat) : Bool :=
  match relOf F r with
  | some e => decide (e.1 = p)
  | none => false

def hasMode (F : List (Fact Fm Qm)) (r : Nat) (m : Mode) : Bool :=
  match relOf F r with
  | some e => decide (e.2.1 = m)
  | none => false

def sortsOf (F : List (Fact Fm Qm)) (r : Nat) : Option (List Srt) :=
  (relOf F r).map (fun e => e.2.2)

def registered (F : List (Fact Fm Qm)) (r : Nat) : Bool := (relOf F r).isSome

def findOp (F : List (Fact Fm Qm)) (o : Nat) : Option (Code Fm Qm) :=
  (opOf F o).map Prod.snd

def sealedBy (F : List (Fact Fm Qm)) (h o : Nat) : Bool := decide (Fact.seal h o ∈ F)

def scope (L : Logic5 Fm Qm) (c : Fm) : List Nat := (L.refs c).map Ref.head

def rows (F : List (Fact Fm Qm)) (h : Nat) : List (List Val) :=
  F.filterMap fun f => match f with
    | .user h' vs => if h' = h then some vs else none
    | _ => none

def progS (F : List (Fact Fm Qm)) (H : List Nat) : Struct
  | .pre h => if h ∈ H then rows F h else []
  | _ => []

def conS (F F' dm dp : List (Fact Fm Qm)) : Struct
  | .pre h => rows F h
  | .post h => rows F' h
  | .ins h => rows dp h
  | .del h => rows dm h

def fresh (alloc zs : List Nat) : Bool :=
  decide zs.Nodup && zs.all (fun z => decide (z ∉ alloc))

def admissible (L : Logic5 Fm Qm) (σ : State Fm Qm) (ls zs : List Nat) : Bool :=
  fresh (σ.alloc ++ live L σ.F ++ ls) zs

def fuel (F : List (Fact Fm Qm)) (g δ : Nat) : Nat :=
  match grantOf F g with
  | some e => e.b0 + e.b1 * δ
  | none => 0

end Meta

/-! ## FS-6 meta-operations (unchanged from C-4.12 except the code type) -/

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

def MetaOp.mints : MetaOp Fm Qm → List Nat
  | .register rs _ _ => rs
  | .installOp o _ => [o]
  | .installGuard c _ _ => [c]
  | .grant g .. => [g]
  | _ => []

structure WS (Fm Qm : Type) where
  F : List (Fact Fm Qm)
  alloc : List Nat
  regc : List Nat
  newGuards : List (Nat × Nat × Fm)

section Ops
variable [DecidableEq Fm] [DecidableEq Qm]

def refsIn (rs : List Ref) (H : List Nat) : Bool :=
  rs.all fun r => match r with
    | .pre h => decide (h ∈ H)
    | _ => false

/-- Δ3 FS-5.2 item 6 for one element of `Asig`: an argument sort; a `Rel` has a non-empty
list of storable component sorts. -/
def asrtOK : ASrt → Bool
  | .atom s => storable s
  | .rel ss => !ss.isEmpty && ss.all storable

def Code.allRefs (L : Logic5 Fm Qm) (c : Code Fm Qm) : List Ref :=
  c.G.flatMap (fun e => L.refs e.2) ++ c.N.flatMap L.refsQ ++
    c.Dl.flatMap (fun e => L.refsQ e.2) ++ c.In.flatMap (fun e => L.refsQ e.2) ++
    c.Out.flatMap L.refsQ

/-- **FS-5.2 static checks** (MO2), with Δ3's items 3 and 6. -/
def codeOK (L : Logic5 Fm Qm) (F : List (Fact Fm Qm)) (c : Code Fm Qm) : Bool :=
  let ars := c.N.map L.arity
  c.W.all (fun h => decide (h ∈ c.Rd)) &&
  c.Rd.all (fun h => !isMetaHead h && registered F h) &&
  refsIn (c.allRefs L) c.Rd &&
  c.G.all (fun e => L.progOK c.Asig c.Wsig.length ars false e.2) &&
  c.N.all (L.progOKQ c.Asig c.Wsig.length ars false) &&
  (c.Dl ++ c.In).all (fun e => L.progOKQ c.Asig c.Wsig.length ars true e.2) &&
  c.Out.all (L.progOKQ c.Asig c.Wsig.length ars true) &&
  c.Asig.all asrtOK && c.Wsig.all (fun ss => ss.all storable) &&
  decide (c.Dl.map Prod.fst).Nodup && decide (c.In.map Prod.fst).Nodup &&
  (c.Dl ++ c.In).all (fun e => decide (e.1 ∈ c.W) &&
    match sortsOf F e.1 with
    | some ss => decide (L.outSorts c.Asig e.2 = some ss)
    | none => false)

def H1 (L : Logic5 Fm Qm) (F : List (Fact Fm Qm)) (ids minted : List Nat) : Bool :=
  ids.all (fun i => decide (i ∈ live L F ∨ i ∈ minted ∨ i ∈ genesisIds))

def H2 (F : List (Fact Fm Qm)) (hs : List Nat) : Bool := hs.all (registered F)

def Code.heads (L : Logic5 Fm Qm) (c : Code Fm Qm) : List Nat :=
  c.W ++ c.Rd ++ (c.allRefs L).map Ref.head

def addF (F : List (Fact Fm Qm)) (f : Fact Fm Qm) : List (Fact Fm Qm) :=
  if f ∈ F then F else F ++ [f]

def guardUnder (F : List (Fact Fm Qm)) (g : Nat) : Bool :=
  F.any (fun f => match f with
    | .guard _ _ g' _ => decide (g' = g)
    | _ => false)

def guardAuth (L : Logic5 Fm Qm) (p : Nat) (ws : WS Fm Qm) (code : Fm) (g : Nat) : Bool :=
  let sc := scope L code
  let vocabOK := L.cvocab code && decide (sc ≠ []) && sc.all (fun h => !isMetaHead h)
  let own := decide (g = SELF) &&
    sc.all (fun h => owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc)))
  let underGrant := decide (g ≠ SELF) && (match grantOf ws.F g with
    | some e =>
      decide (e.b = p) && sc.all (fun h => decide (h ∈ e.H)) && (!decide (e.kind = .state) || L.stateC code)
    | none => false) && !guardUnder ws.F g
  vocabOK && (own || underGrant)

def removeAuth (L : Logic5 Fm Qm) (p : Nat) (F : List (Fact Fm Qm)) (q g : Nat) (code : Fm) : Bool :=
  (decide (p = q) && (!decide (g = SELF) || (scope L code).all (fun h => !hasMode F h .frozen))) ||
  (decide (g ≠ SELF) && match grantOf F g with
    | some e => e.rev && (scope L code).any (fun h => decide (h ∈ e.H) && owns F p h)
    | none => false)

def applyOp (L : Logic5 Fm Qm) (p : Nat) (ws : WS Fm Qm) : MetaOp Fm Qm → Option (WS Fm Qm)
  | .register rs sorts mode =>
    if fresh ws.alloc rs && decide (rs.length = sorts.length) && decide (rs ≠ []) &&
        sorts.all (fun ss => ss.all storable) then
      some { ws with F := ws.F ++ (rs.zip sorts).map (fun e => Fact.rel e.1 p mode e.2),
                     alloc := ws.alloc ++ rs, regc := ws.regc ++ rs }
    else none
  | .installOp o code =>
    if fresh ws.alloc [o] && codeOK L ws.F code && H2 ws.F (code.heads L) &&
        H1 L ws.F (Fact.idents L (.op o p code)) [o] then
      some { ws with F := ws.F ++ [.op o p code], alloc := ws.alloc ++ [o] }
    else none
  | .seal r o =>
    if owns ws.F p r &&
        (match findOp ws.F o with | some code => decide (r ∈ code.W) | none => false) &&
        (hasMode ws.F r .owner || decide (r ∈ ws.regc)) &&
        H1 L ws.F (Fact.idents L (.seal r o : Fact Fm Qm)) [] then
      some { ws with F := addF ws.F (.seal r o) }
    else none
  | .unseal r o =>
    if owns ws.F p r && hasMode ws.F r .owner then
      some { ws with F := ws.F.filter (fun f => decide (f ≠ .seal r o)) }
    else none
  | .installGuard c code g =>
    if fresh ws.alloc [c] && guardAuth L p ws code g && H2 ws.F (scope L code) &&
        H1 L ws.F (Fact.idents L (.guard c p g code)) [c] then
      some { ws with F := ws.F ++ [.guard c p g code], alloc := ws.alloc ++ [c],
                     newGuards := ws.newGuards ++ [(c, g, code)] }
    else none
  | .removeGuard c =>
    match guardOf ws.F c with
    | some (q, g, code) =>
      if removeAuth L p ws.F q g code then
        some { ws with F := ws.F.filter (fun f => decide (f ≠ .guard c q g code)) }
      else none
    | none => none
  | .grant g b H kind b0 b1 rev =>
    if fresh ws.alloc [g] && decide (b ≠ p) && decide (H ≠ []) &&
        H.all (fun h => owns ws.F p h && (hasMode ws.F h .owner || decide (h ∈ ws.regc))) &&
        H2 ws.F H &&
        H1 L ws.F (Fact.idents L (.grant g p b H kind b0 b1 rev)) [g] then
      some { ws with F := ws.F ++ [.grant g p b H kind b0 b1 rev], alloc := ws.alloc ++ [g] }
    else none
  | .revoke g =>
    if (match grantOf ws.F g with
        | some e => decide (e.a = p) && e.rev
        | none => false) then
      some { ws with F := ws.F.filter (fun f => match f with
        | .grant g' .. => !decide (g' = g)
        | .guard _ _ g' _ => !decide (g' = g)
        | _ => true) }
    else none
  | .name s r =>
    if owns ws.F p r && !ws.F.any (fun f => match f with
        | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) &&
        H1 L ws.F (Fact.idents L (.name p s r : Fact Fm Qm)) [] then
      some { ws with F := ws.F ++ [.name p s r] }
    else none
  | .unname s =>
    if ws.F.any (fun f => match f with
        | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) then
      some { ws with F := ws.F.filter (fun f => match f with
        | .name p' s' _ => !(decide (p' = p) && decide (s' = s)) | _ => true) }
    else none

def applyOps (L : Logic5 Fm Qm) (p : Nat) : WS Fm Qm → List (MetaOp Fm Qm) → Nat →
    Except Nat (WS Fm Qm)
  | ws, [], _ => .ok ws
  | ws, op :: ops, i => match applyOp L p ws op with
    | some ws' => applyOps L p ws' ops (i + 1)
    | none => .error i

def idS (F : List (Fact Fm Qm)) : Struct := conS F F [] []

/-- Installation-check parameters: no arguments, `principal = p`, `invoked = ⊥`. -/
def metaParams (p : Nat) : Params := ⟨[], [], [], .prin p, none⟩

inductive MRes (Fm Qm : Type) where
  | ok (σ' : State Fm Qm) (M : List Nat)
  | unauthorized (i : Nat)
  /-- FS-6 `install(I)`: 0-based operation indices (`guardIdx`), never Idents. -/
  | install (I : List Nat)
  | inadmissible

def admissibleM (alloc : List Nat) (ops : List (MetaOp Fm Qm)) : Bool :=
  fresh alloc (ops.flatMap MetaOp.mints)

def installFails (L : Logic5 Fm Qm) (p : Nat) (ws : WS Fm Qm) : List Nat :=
  dedup ((ws.newGuards.filter (fun e => decide (Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F) &&
    !L.eval e.2.2 (idS ws.F) (metaParams p))).map Prod.fst)

/-- **`I := {i : op_i is an MO5 whose minted guard is in C′}`** (FS-6, C-4.5 S1, unchanged in
C-5.4), as the increasing list of 0-based operation indices (`Lean i = FS i − 1`), counting from
`i`. Ported from `C45.guardIdx` (phase 8, spec issue 31). -/
def guardIdx (C : List Nat) : Nat → List (MetaOp Fm Qm) → List Nat
  | _, [] => []
  | i, .installGuard c _ _ :: ops => if c ∈ C then i :: guardIdx C (i + 1) ops else guardIdx C (i + 1) ops
  | i, _ :: ops => guardIdx C (i + 1) ops

/-- **FS-6 meta-commit** (C-4.5 S1 form, as C-4.12's `C45.metaCommit5`): after the operations,
`C′ := installFails` (the failing guards minted by this commit and present in `F_ws`) and
`I := guardIdx C′ 0 ops`; "if `I ≠ ∅` the commit fails with `install(I)`". The label carries
operation indices, never an Ident (phase 8 repair of spec issue 31; before it the label was
`C′` itself, C-4.4's `install(C′)`). -/
def metaCommit (L : Logic5 Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    MRes Fm Qm :=
  if !admissibleM σ.alloc ops then .inadmissible else
  match applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
  | .error i => .unauthorized i
  | .ok ws =>
    if guardIdx (installFails L p ws) 0 ops ≠ [] then .install (guardIdx (installFails L p ws) 0 ops)
    else .ok ⟨ws.F, ws.alloc⟩ (ops.flatMap MetaOp.mints)

/-! ### FS-6's install label: lemmas (ported from `C45/Model.lean`) -/

/-- The guard an operation mints and records in `newGuards` (MO5 only). -/
def opGuards : MetaOp Fm Qm → List (Nat × Nat × Fm)
  | .installGuard c code g => [(c, g, code)]
  | _ => []

theorem applyOp_newGuards {L : Logic5 Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ws'.newGuards = ws.newGuards ++ opGuards op := by
  cases op <;> simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [opGuards] <;>
    (try split at h) <;> (try cases h) <;> simp_all

theorem applyOps_newGuards {L : Logic5 Fm Qm} {p : Nat} :
    ∀ {ops : List (MetaOp Fm Qm)} {ws ws' : WS Fm Qm} {i : Nat},
    applyOps L p ws ops i = .ok ws' → ws'.newGuards = ws.newGuards ++ ops.flatMap opGuards
  | [], ws, ws', i, h => by simp only [applyOps, Except.ok.injEq] at h; subst h; simp
  | op :: ops, ws, ws', i, h => by
    simp only [applyOps] at h
    split at h
    · rename_i ws1 h1
      rw [applyOps_newGuards h, applyOp_newGuards h1, List.flatMap_cons, List.append_assoc]
    · cases h

theorem guardIdx_nil_iff (C : List Nat) : ∀ (i : Nat) (ops : List (MetaOp Fm Qm)),
    guardIdx C i ops = [] ↔ ∀ e ∈ ops.flatMap opGuards, e.1 ∉ C
  | _, [] => by simp [guardIdx]
  | i, op :: ops => by
    have ih := guardIdx_nil_iff C (i + 1) ops
    cases op with
    | installGuard c code g =>
      simp only [guardIdx, List.flatMap_cons, opGuards, List.mem_append, List.mem_singleton]
      by_cases hc : c ∈ C
      · simp only [hc, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; exact h (c, g, code) (Or.inl rfl) hc
      · simp only [hc, ↓reduceIte, ih]
        constructor
        · rintro h e (rfl | he)
          · exact hc
          · exact h e he
        · intro h e he; exact h e (Or.inr he)
    | _ => simp only [guardIdx, List.flatMap_cons, opGuards, List.nil_append, ih]

/-- `I` depends on `C′` only through membership. -/
theorem guardIdx_congr {C1 C2 : List Nat} (h : ∀ x, x ∈ C1 ↔ x ∈ C2) :
    ∀ (i : Nat) (ops : List (MetaOp Fm Qm)), guardIdx C1 i ops = guardIdx C2 i ops
  | _, [] => rfl
  | i, op :: ops => by
    cases op <;> simp only [guardIdx, guardIdx_congr h (i + 1) ops]
    rename_i c _ _
    by_cases hc : c ∈ C1
    · simp [hc, (h c).1 hc]
    · have : c ∉ C2 := fun h2 => hc ((h c).2 h2)
      simp [hc, this]

/-- Every index of `I` is below the batch length (so `install(I)` carries no Ident). -/
theorem guardIdx_lt (C : List Nat) : ∀ (i : Nat) (ops : List (MetaOp Fm Qm)) (j : Nat),
    j ∈ guardIdx C i ops → i ≤ j ∧ j < i + ops.length
  | _, [], j, h => by simp [guardIdx] at h
  | i, op :: ops, j, h => by
    have ih := guardIdx_lt C (i + 1) ops j
    have key : j = i ∨ j ∈ guardIdx C (i + 1) ops := by
      cases op <;> simp only [guardIdx] at h <;> (try split at h) <;>
        (try simp only [List.mem_cons] at h) <;> first | exact h | exact Or.inr h
    simp only [List.length_cons]
    rcases key with rfl | hk
    · omega
    · have := ih hk; omega

/-- `c ∈ C′` iff it is a guard of `newGuards` that is present and false. -/
theorem mem_installFails {L : Logic5 Fm Qm} {p : Nat} {ws : WS Fm Qm} {c : Nat} :
    c ∈ installFails L p ws ↔ ∃ e ∈ ws.newGuards, e.1 = c ∧ Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F ∧
      L.eval e.2.2 (idS ws.F) (metaParams p) = false := by
  unfold installFails
  rw [Quintessence.C43.mem_dedup]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨e, ⟨he, h1, h2⟩, rfl⟩; exact ⟨e, he, rfl, h1, h2⟩
  · rintro ⟨e, he, rfl, h1, h2⟩; exact ⟨e, ⟨he, h1, h2⟩, rfl⟩

/-- **`installIdx_ne_nil_iff`**: after the operations of a meta-commit (starting with no new
guards), `I ≠ ∅` iff `C′ ≠ ∅`: the repair changes the payload, not the admission decision. -/
theorem installIdx_ne_nil_iff {L : Logic5 Fm Qm} {p : Nat} {σ : State Fm Qm} {ops : List (MetaOp Fm Qm)}
    {ws : WS Fm Qm} (h : applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 = .ok ws) :
    guardIdx (installFails L p ws) 0 ops ≠ [] ↔ installFails L p ws ≠ [] := by
  have hng := applyOps_newGuards h
  simp only [List.nil_append] at hng
  rw [Ne, Ne, guardIdx_nil_iff]
  constructor
  · intro h1 h2; apply h1; intro e _ he; rw [h2] at he; cases he
  · intro h1 h2; apply h1
    match hC : installFails L p ws with
    | [] => rfl
    | c :: _ =>
      have hc : c ∈ installFails L p ws := by rw [hC]; exact List.mem_cons_self
      obtain ⟨e, he, rfl, _, _⟩ := mem_installFails.1 hc
      rw [hng] at he
      exact absurd hc (h2 e he)

/-- The pre-repair (C-4.4-labelled) meta-commit, kept only to state the relation. -/
def metaCommitC (L : Logic5 Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    MRes Fm Qm :=
  if !admissibleM σ.alloc ops then .inadmissible else
  match applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
  | .error i => .unauthorized i
  | .ok ws =>
    if installFails L p ws ≠ [] then .install (installFails L p ws)
    else .ok ⟨ws.F, ws.alloc⟩ (ops.flatMap MetaOp.mints)

/-- Relabel `install(C′)` as `install(I)`. -/
def liftIdx (ops : List (MetaOp Fm Qm)) : MRes Fm Qm → MRes Fm Qm
  | .install C => .install (guardIdx C 0 ops)
  | r => r

/-- **`metaCommit_eq_liftIdx`**: the repaired meta-commit is the pre-repair one with the
install label relabelled; admission, post-states, mint lists and `unauthorized(i)` are unchanged. -/
theorem metaCommit_eq_liftIdx (L : Logic5 Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    metaCommit L σ p ops = liftIdx ops (metaCommitC L σ p ops) := by
  unfold metaCommit metaCommitC
  by_cases hadm : admissibleM σ.alloc ops = true
  · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
    | error i => rfl
    | ok ws =>
      simp only
      have hiff := installIdx_ne_nil_iff h
      by_cases hC : installFails L p ws ≠ []
      · simp only [hiff.2 hC, hC, ne_eq, not_false_eq_true, ↓reduceIte, liftIdx]
      · have hI : ¬ guardIdx (installFails L p ws) 0 ops ≠ [] := fun h' => hC (hiff.1 h')
        simp only [hI, hC, ↓reduceIte, liftIdx]
  · simp [hadm, liftIdx]

theorem liftIdx_ok {ops : List (MetaOp Fm Qm)} {r : MRes Fm Qm} {σ' : State Fm Qm} {M : List Nat} :
    liftIdx ops r = .ok σ' M ↔ r = .ok σ' M := by
  cases r <;> simp [liftIdx]

/-! ## FS-6 placeholders (C43.PH reused) -/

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
  /-- **Phase 9 (spec issue 32).** MO2 with batch placeholders inside the code (C-4.12 FS-6 item 37,
  `C43.P2.MetaOpR.installOpS`): slot `x` of `code` stands for the placeholder `ph`. -/
  | installOpS (code : Code Fm Qm) (sub : List (Nat × PH))
  /-- MO5 with batch placeholders inside the constraint (`C43.P2.MetaOpR.installGuardS`). -/
  | installGuardS (code : Fm) (sub : List (Nat × PH)) (g : PH)
  deriving DecidableEq, Repr

def MetaOpP.nMints : MetaOpP Fm Qm → Nat
  | .register sorts _ => sorts.length
  | .installOp _ => 1
  | .installGuard _ _ => 1
  | .grant .. => 1
  | .installOpS .. => 1
  | .installGuardS .. => 1
  | _ => 0

/-- Substitution of slot names by resolved Idents (identity elsewhere); C-4.12 `C43.P2.substF`. -/
def substF5 (rs : List (Nat × Nat)) : Nat → Nat := fun x =>
  match rs.lookup x with
  | some y => y
  | none => x

/-- Ident substitution in a code: every Ident position of FS-6 item 37 / FS-6 "Placeholders"
(a head of `W` or `Rd`, a key of `Dl` or `In`, every Ident inside a formula or query of the code);
C-4.12 `C43.Code.ren`. -/
def Code.subst (L : Logic5 Fm Qm) (f : Nat → Nat) (c : Code Fm Qm) : Code Fm Qm :=
  ⟨c.Asig, c.W.map f, c.Rd.map f, c.Wsig, c.β, c.G.map (fun g => (g.1, L.renF f g.2)), c.N.map (L.renQ f),
    c.Dl.map (fun d => (f d.1, L.renQ f d.2)), c.In.map (fun d => (f d.1, L.renQ f d.2)), c.Out.map (L.renQ f)⟩

def subKeys5 (sub : List (Nat × PH)) : List Nat := sub.map Prod.fst
def subLits5 (sub : List (Nat × PH)) : List Nat := sub.flatMap (fun e => e.2.lits)

def MetaOpP.litIdents (L : Logic5 Fm Qm) : MetaOpP Fm Qm → List Nat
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
  | .installOpS code sub =>
    (code.idents L).filter (fun x => !decide (x ∈ subKeys5 sub)) ++ subLits5 sub
  | .installGuardS code sub g =>
    (L.idents code).filter (fun x => !decide (x ∈ subKeys5 sub)) ++ subLits5 sub ++ g.lits

/-- Resolution of a substitution's placeholders (C-4.12 `C43.P2.resSub`). -/
def resSub5 (prev : List (List Nat)) (sub : List (Nat × PH)) : Option (List (Nat × Nat)) :=
  sub.mapM (fun e => (e.2.res prev).map (fun y => (e.1, y)))

def litsP (L : Logic5 Fm Qm) (ops : List (MetaOpP Fm Qm)) : List Nat := ops.flatMap (MetaOpP.litIdents L)

def resolveOne (L : Logic5 Fm Qm) (prev : List (List Nat)) (mine : List Nat) : MetaOpP Fm Qm → Option (MetaOp Fm Qm)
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
  | .installOpS code sub => match mine with
    | [o] => (resSub5 prev sub).map fun rs => .installOp o (Code.subst L (substF5 rs) code)
    | _ => none
  | .installGuardS code sub g => match mine with
    | [c] => (resSub5 prev sub).bind fun rs => (g.res prev).map fun g' =>
        .installGuard c (L.renF (substF5 rs) code) g'
    | _ => none

def resolveGo (L : Logic5 Fm Qm) (prev : List (List Nat)) : Nat → List (MetaOpP Fm Qm) → List Nat →
    Except Nat (List (MetaOp Fm Qm))
  | _, [], _ => .ok []
  | i, op :: ops, M => match resolveOne L prev (M.take op.nMints) op with
    | none => .error i
    | some op' => match resolveGo L (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) with
      | .ok l => .ok (op' :: l)
      | .error k => .error k

def resolveP (L : Logic5 Fm Qm) (ops : List (MetaOpP Fm Qm)) (M : List Nat) : Except Nat (List (MetaOp Fm Qm)) :=
  resolveGo L [] 0 ops M

def admissibleMP (L : Logic5 Fm Qm) (σ : State Fm Qm) (ops : List (MetaOpP Fm Qm)) (M : List Nat) : Bool :=
  admissible L σ (litsP L ops) M && decide (M.length = (ops.map MetaOpP.nMints).sum)

def metaCommitP (L : Logic5 Fm Qm) (σ : State Fm Qm) (p : Nat) (ops : List (MetaOpP Fm Qm))
    (M : List Nat) : MRes Fm Qm :=
  if !admissibleMP L σ ops M then .inadmissible else
  match resolveP L ops M with
  | .error i => .unauthorized i
  | .ok ops' => metaCommit L σ p ops'

/-! ## FS-7 invocation with `Rel` arguments -/

inductive Res (Fm Qm : Type) where
  | ok (σ' : State Fm Qm) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
  | unknown
  | malformed
  | tooLarge
  | forged
  | fail (label : Str)
  | inadmissible
  | sealed (H : List Nat)
  | dead (I : List Nat)
  | veto (B V : List Nat)
  deriving DecidableEq, Repr

def applyΔ (F del ins : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  F.filter (fun f => decide (f ∉ del) || decide (f ∈ ins)) ++ dedup (ins.filter (fun f => decide (f ∉ F)))

def sortsMatch (ss : List Srt) (vs : List Val) : Bool :=
  decide (vs.map Val.srt? = ss.map some)

/-- **FS-7 step 2** (Δ4): `args` matches `Asig` in length and sorts (a `Rel` argument: every
tuple matches `s̄`), and every witness tuple matches `Wsig[j]`. Shape and domain are **not**
checked [Fix 47]. -/
def wellShaped (code : Code Fm Qm) (args : List AVal) (w : List (Nat × List Val)) : Bool :=
  decide (args.length = code.Asig.length) &&
  (code.Asig.zip args).all (fun e => e.2.matches e.1) &&
  w.all (fun e => match code.Wsig[e.1]? with | some ss => sortsMatch ss e.2 | none => false)

/-- Idents in an argument value, including every Ident in a tuple of a `Rel` argument. -/
def AVal.idents : AVal → List Nat
  | .atom v => (Val.ident? v).toList
  | .rel R => R.flatten.filterMap Val.ident?

def argIdents (args : List AVal) (w : List (Nat × List Val)) : List Nat :=
  args.flatMap AVal.idents ++ (w.flatMap Prod.snd).filterMap Val.ident?

/-- FS-0 `lits(κ)` of an invocation (Δ0). -/
def litsI (o : Nat) (args : List AVal) (w : List (Nat × List Val)) : List Nat :=
  o :: argIdents args w

/-- FS-1.4 (Δ1): `cells_u(R) = 1 + Σ_{t̄ ∈ R} cells_u(t̄)`, `R` read as a set. -/
def cellsA (u : Nat) : AVal → Nat
  | .atom v => cellsV u v
  | .rel R => 1 + ((dedup R).map (cellsT u)).sum

/-- `‖args‖ := cells₆₄(args)` as one tuple (Δ1). -/
def argCells (args : List AVal) : Nat := 1 + (args.map (cellsA 64)).sum

def wCells (w : List (Nat × List Val)) : Nat := ((dedup w).map (fun e => cellsT 64 e.2)).sum

def rdCells (F : List (Fact Fm Qm)) (Rd : List Nat) : Nat :=
  ((dedup (F.filter (fun f => f.isUser && decide (f.head ∈ Rd)))).map (fun f => match f with
    | .user _ vs => cellsT 64 vs | _ => 0)).sum

def tooBig (code : Code Fm Qm) (F : List (Fact Fm Qm)) (args : List AVal)
    (w : List (Nat × List Val)) : Bool :=
  decide (code.β.1 + code.β.2.1 * argCells args + code.β.2.2 * rdCells F code.Rd < wCells w)

def firstFail (L : Logic5 Fm Qm) (G : List (Str × Fm)) (S : Struct) (P : Params) : Option Str :=
  G.findSome? fun e => if L.eval e.2 S P then none else some e.1

def mintReqs (L : Logic5 Fm Qm) (N : List Qm) (S : Struct) (P : Params) : List (Nat × List Val) :=
  dedup (N.zipIdx.map fun e => (L.evalQ e.1 S P).map fun t => (e.2, t)).flatten

def deltaFacts (L : Logic5 Fm Qm) (code : Code Fm Qm) (E : List (Nat × Qm)) (S : Struct) (P : Params) :
    List (Fact Fm Qm) :=
  (E.filter (fun e => decide (e.1 ∈ code.W) && decide (e.1 ∈ code.Rd))).flatMap
    fun e => (L.evalQ e.2 S P).map (Fact.user e.1)

def touches (sc : List Nat) (Δ : List (Fact Fm Qm)) : Bool := Δ.any fun f => decide (f.head ∈ sc)

/-- Step 9 parameters `π̄_c := ([], (), ∅, p, o)`: constraints never see arguments. -/
def conParams (p o : Nat) : Params := ⟨[], [], [], .prin p, some o⟩

def deltaC (sc : List Nat) (dm dp : List (Fact Fm Qm)) : Nat :=
  (dedup ((dm ++ dp).filter (fun f => decide (f.head ∈ sc)))).length

def budgetHit (L : Logic5 Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm) : Bool :=
  decide (g ≠ SELF) &&
    decide (fuel F g (deltaC (scope L κ) dm dp) < L.cost κ (conS F F' dm dp) (conParams p o))

def violHit (L : Logic5 Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm) : Bool :=
  !budgetHit L F F' dm dp p o g κ && !L.eval κ (conS F F' dm dp) (conParams p o)

def trig (L : Logic5 Fm Qm) (F dm dp : List (Fact Fm Qm)) : List (Nat × Nat × Fm) :=
  F.filterMap fun f => match f with
    | .guard c _ g κ => if touches (scope L κ) (dm ++ dp) then some (c, g, κ) else none
    | _ => none

def vetoB (L : Logic5 Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) : List Nat :=
  dedup (((trig L F dm dp).filter (fun e => budgetHit L F F' dm dp p o e.2.1 e.2.2)).map Prod.fst)

def vetoV (L : Logic5 Fm Qm) [DecidableEq Fm] [DecidableEq Qm]
    (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) : List Nat :=
  dedup (((trig L F dm dp).filter (fun e => violHit L F F' dm dp p o e.2.1 e.2.2)).map Prod.fst)

/-- **FS-7 `invoke(p, o, args, w)`** with `Rel` arguments and allocator choice `zf`. -/
def invoke (L : Logic5 Fm Qm) (σ : State Fm Qm) (p o : Nat) (args : List AVal)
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

/-- **Observer call** (M-obs, Δ5): `Q_q` evaluated on the current state with
`π̄ := (in(arg), ∅, ∅, p₀, ⊥)`. -/
def observe (L : Logic5 Fm Qm) (σ : State Fm Qm) (Rd : List Nat) (q : Qm) (args : List AVal) :
    List (List Val) :=
  L.evalQ q (progS σ.F Rd) ⟨args, [], [], .prin 0, none⟩

inductive Step (L : Logic5 Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | inv {σ σ'} (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
      (h : invoke L σ p o args w zf = .ok σ' Z outs) : Step L σ σ'
  | mc {σ σ'} (p : Nat) (ops : List (MetaOpP Fm Qm)) (M : List Nat)
      (h : metaCommitP L σ p ops M = .ok σ' M) : Step L σ σ'

inductive Steps (L : Logic5 Fm Qm) : State Fm Qm → State Fm Qm → Prop where
  | refl (σ) : Steps L σ σ
  | tail {σ σ' σ''} : Steps L σ σ' → Step L σ' σ'' → Steps L σ σ''

def Reachable (L : Logic5 Fm Qm) (σ : State Fm Qm) : Prop := Steps L genesis σ

end Ops

/-! ## The L₅(H) instance -/

def Formula.idents (φ : Formula) : List Nat :=
  φ.refs.map Ref.head ++ φ.consts.filterMap Val.ident?

def Query.idents (q : Query) : List Nat :=
  q.φ.refs.map Ref.head ++ (q.φ.consts ++ Terms.consts q.out).filterMap Val.ident?

def isPost : Ref → Bool
  | .post _ => true
  | _ => false

def Formula.stateC (φ : Formula) : Bool :=
  φ.refs.all isPost && !φ.usesPrin && !φ.usesInvk

/-- `(i, |t̄|)` for every atom `ARG_i(t̄)` (𝓛0 signature test). -/
def Formula.argRelAr : Formula → List (Nat × Nat)
  | .argRel i ts => [(i, ts.length)]
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .tc _ _ φ _ _ | .count _ _ φ
  | .sum _ _ _ φ => φ.argRelAr
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.argRelAr ++ ψ.argRelAr
  | _ => []

/-- The let variables of a formula's let prefix, with their static sorts (Δ9). -/
def Formula.letSorts : Formula → List (Nat × Srt)
  | .letSum y _ _ _ ψ => (y, .int) :: ψ.letSorts
  | .letCat y _ _ _ _ ψ => (y, .str) :: ψ.letSorts
  | _ => []

/-- 𝓛0's signature test (Δ2): every `$i` has `Asig[i]` storable; every `ARG_i(t̄)` has
`Asig[i] = Rel(s̄)` with `|t̄| = |s̄|`. -/
def sigOK (asig : List ASrt) (as : List Nat) (ars : List (Nat × Nat)) : Bool :=
  as.all (fun i => match asig[i]? with | some (.atom _) => true | _ => false) &&
  ars.all (fun e => match asig[e.1]? with | some (.rel ss) => decide (ss.length = e.2) | _ => false)

def Term.sortOf (xs : List (Nat × Srt)) (asig : List ASrt) : Term → Option Srt
  | .var x => (xs.reverse.find? (fun e => decide (e.1 = x))).map Prod.snd
  | .const v => v.srt?
  | .arg i => match asig[i]? with | some (.atom s) => some s | _ => none
  | .mint _ _ => some .ident
  | .principal => some .prin
  | .add _ _ | .sub _ _ | .len _ | .mul _ _ => some .int
  | .cat _ _ | .ser _ | .hash _ => some .str

/-- FS-5.2(5) output sorts; output terms may mention the let-prefix variables (Δ9). -/
def Query.outSorts (asig : List ASrt) (q : Query) : Option (List Srt) :=
  if (q.xs.map Prod.fst).Nodup then q.out.mapM (Term.sortOf (q.xs ++ q.φ.letSorts) asig) else none

/-- Every ordinary variable bound anywhere inside a formula: quantifier variables, IFP and TC
variables, the bound variables of `#`/`Σ` aggregates and of aggregate lets, and let variables.
(Relation variables `X` of IFP are a separate name space and are not included.) -/
def Formula.binders : Formula → List Nat
  | .ex x _ φ | .all x _ φ => x :: φ.binders
  | .ifp _ xs φ _ | .count _ xs φ | .sum _ xs _ φ => xs.map Prod.fst ++ φ.binders
  | .tc xs ys φ _ _ => xs.map Prod.fst ++ ys.map Prod.fst ++ φ.binders
  | .neg φ => φ.binders
  | .conj φ ψ | .disj φ ψ => φ.binders ++ ψ.binders
  | .letSum y xs _ φ ψ | .letCat y xs _ _ φ ψ => y :: (xs.map Prod.fst ++ φ.binders ++ ψ.binders)
  | _ => []

/-- **C-5.4 Δ9 / Lean issue 2 / NO-14 (M-1): the let-variable test of 𝓛0.** `sc` is the list of
variables bound in enclosing scopes. In `[y := A] ψ`, `y` is distinct from every enclosing bound
variable and from the let's own `x̄` (C-5.3's rule), and no binder inside `φ`, `u`, `k` or `ψ`
binds `y` (C-5.4's prohibition; terms bind nothing). -/
def Formula.letOK : List Nat → Formula → Bool
  | sc, .ex x _ φ | sc, .all x _ φ => φ.letOK (x :: sc)
  | sc, .ifp _ xs φ _ | sc, .count _ xs φ | sc, .sum _ xs _ φ => φ.letOK (xs.map Prod.fst ++ sc)
  | sc, .tc xs ys φ _ _ => φ.letOK (xs.map Prod.fst ++ ys.map Prod.fst ++ sc)
  | sc, .neg φ => φ.letOK sc
  | sc, .conj φ ψ | sc, .disj φ ψ => φ.letOK sc && ψ.letOK sc
  | sc, .letSum y xs _ φ ψ | sc, .letCat y xs _ _ φ ψ =>
    !decide (y ∈ sc) && !decide (y ∈ xs.map Prod.fst) && !decide (y ∈ φ.binders) &&
      !decide (y ∈ ψ.binders) && φ.letOK (xs.map Prod.fst ++ sc) && ψ.letOK (y :: sc)
  | _, _ => true

/-- 𝓛0 well-formedness of a program sentence; C-5.4 adds the let-variable test (`letOK []`). -/
def Formula.progOK (asig : List ASrt) (nW : Nat) (mintArs : List Nat) (mintOK : Bool) (φ : Formula) : Bool :=
  sigOK asig φ.args φ.argRelAr && φ.wits.all (· < nW) && !φ.usesInvk &&
    (if mintOK then φ.mintAr.all (fun e => decide (mintArs[e.1]? = some e.2)) else φ.mintAr.isEmpty) &&
    φ.letOK []

/-- 𝓛0 well-formedness of a program query; C-5.4 adds the let-variable test with the output
variables `x̄` as the enclosing scope, so the let prefix's variables are pairwise distinct and
distinct from `x̄` (`WF.letOK_prefix`). -/
def Query.progOK (asig : List ASrt) (nW : Nat) (mintArs : List Nat) (mintOK : Bool) (q : Query) : Bool :=
  q.φ.progOK asig nW mintArs mintOK && q.φ.letOK (q.xs.map Prod.fst) && sigOK asig (Terms.args q.out) [] &&
    (if mintOK then (Terms.mintAr q.out).all (fun e => decide (mintArs[e.1]? = some e.2))
     else (Terms.mintAr q.out).isEmpty)

/-- **L₅(H)** as a core logic. `cost` is supplied by the caller: E₅ (Δ10) is not ported in
phase 1. Constraint vocabulary (Δ2): no `$i`, `ARG_i`, `WIT_j`, `z_j`. [C-5.6: V17-2, Δ15, M-17]
MO5's constraint-sentence test also includes Δ9's let-variable test with empty scope
(`letOK []`); `guardAuth` reads `cvocab` on the installed (placeholder-resolved) constraint, so
every MO5 path, `installGuardS` included, applies it. -/
def L5 (H : Str → Str) (cost : Formula → Struct → Params → Nat) : Logic5 Formula Query where
  eval := eval H
  cost := cost
  evalQ := evalQ H
  refs := Formula.refs
  refsQ := fun q => q.φ.refs
  idents := Formula.idents
  identsQ := Query.idents
  outSorts := Query.outSorts
  arity := fun q => q.out.length
  progOK := Formula.progOK
  progOKQ := Query.progOK
  cvocab := fun φ => φ.args.isEmpty && φ.argRels.isEmpty && φ.mints.isEmpty && φ.wits.isEmpty &&
    φ.letOK []
  stateC := Formula.stateC
  renF := Formula.ren
  renQ := Query.ren

end Quintessence.C5
