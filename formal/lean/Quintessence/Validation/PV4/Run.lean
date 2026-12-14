import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D round 2, blind invention B2-4 (LCA-closed retention): template `K_ret` on L0E

Status: **concrete runs on L0E** for the invention's small model, its pinned variant and a
criss-cross history with two LCAs. Every run and observer check is kernel-checked
(`decide +kernel`); nothing is `#guard`-only (`validation/results/round2/PB2-4.md` §6). No `sorry`, `admit`,
`axiom` or `native_decide`.

Fragment: `commit` takes one or two parents (`commit1`, `commit2`) and one new heap node (a label and
one existing node to share as its tail). `agrees` compares, after every operation, the template's facts
with a reference model of the invention's state (versions, parents, retained set, heads, pins, roots,
allocated heap nodes and child pointers) and the failure labels with the model's failures.

Template (τ = frozen, κ = opaque, ν = strict), heads (slot `3000 + i`, real Ident `7 + i`):
* 0 `VER(v)`; 1 `PAR(v, p)`; 2 `RET(v)` (the retained set `R`); 3 `HEAD(v)`; 4 `PIN(v, n)` (`n > 0`);
* 5 `ROOT(v, z)` (for `v ∈ R`); 6 `NODE(z, x, d)` (label `x`, depth `d` above the base node);
* 7 `CHILD(z, m)`.
Programs: `init` 15 (script only), `commit1` 16, `commit2` 17, `branch` 18, `drop_head` 19, `pin` 20,
`unpin` 21, `reclaim` 22. Versions and nodes are minted Idents. Ancestry is `TC` over `PAR`; `LCA` is an
L₀ formula; the sweep is a `Dl` query (`TC` over `CHILD`).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

namespace Quintessence.Validation.PV4

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

/-! ## Reference model of the invention's state -/

structure MSt where
  par : List (List Nat)
  root : List Nat
  nodes : List (String × Nat × Option Nat)
  alive : List Nat
  R : List Nat
  Hd : List Nat
  pins : List (Nat × Nat)

def nodeAt (st : MSt) (j : Nat) : String × Nat × Option Nat := st.nodes.getD j ("", 0, none)
def parOf (st : MSt) (i : Nat) : List Nat := st.par.getD i []
def rootOf (st : MSt) (i : Nat) : Nat := st.root.getD i 0
def pinOf (st : MSt) (v : Nat) : Nat := ((st.pins.find? (·.1 == v)).map (·.2)).getD 0

def ancM (st : MSt) : Nat → Nat → Nat → Bool
  | 0, u, w => u == w
  | f + 1, u, w => u == w || (parOf st w).any (fun p => ancM st f u p)
def anc (st : MSt) (u w : Nat) : Bool := ancM st (w + 1) u w

/-- `v ∈ LCA(a, b)` (versions are numbered in creation order). -/
def lca (st : MSt) (a b v : Nat) : Bool :=
  anc st v a && anc st v b &&
    (List.range st.par.length).all (fun w => !(anc st w a && anc st w b && anc st v w) || w == v)

def reachM (st : MSt) : Nat → Nat → Nat → Bool
  | 0, r, z => r == z
  | f + 1, r, z => r == z || (match (nodeAt st r).2.2 with | some c => reachM st f c z | none => false)
def reach (st : MSt) (r z : Nat) : Bool := reachM st (st.nodes.length + 1) r z

def reclaimable (st : MSt) (v : Nat) : Bool :=
  decide (v ∈ st.R) && decide (v ∉ st.Hd) && pinOf st v == 0 &&
    st.R.all (fun a => st.R.all (fun b => a == v || b == v || !lca st a b v))

inductive Op where
  | commit (ps : List Nat) (x : String) (t : Nat)
  | branch (v : Nat)
  | drop (v : Nat)
  | pin (v : Nat)
  | unpin (v : Nat)
  | reclaim (v : Nat)

def setPin (pins : List (Nat × Nat)) (v n : Nat) : List (Nat × Nat) :=
  let rest := pins.filter (·.1 != v)
  if n = 0 then rest else (v, n) :: rest

def exec (st : MSt) : Op → Option MSt
  | .commit ps x t =>
    if ps.all (· ∈ st.R) ∧ t ∈ st.alive then
      let n := st.par.length
      let k := st.nodes.length
      some ⟨st.par ++ [ps], st.root ++ [k], st.nodes ++ [(x, (nodeAt st t).2.1 + 1, some t)],
        st.alive ++ [k], st.R ++ [n], n :: st.Hd.filter (· ∉ ps), st.pins⟩
    else none
  | .branch w => if w ∈ st.R then
      some ⟨st.par, st.root, st.nodes, st.alive, st.R, (if w ∈ st.Hd then st.Hd else w :: st.Hd), st.pins⟩
    else none
  | .drop w => some ⟨st.par, st.root, st.nodes, st.alive, st.R, st.Hd.filter (· != w), st.pins⟩
  | .pin w => if w ∈ st.R then
      some ⟨st.par, st.root, st.nodes, st.alive, st.R, st.Hd, setPin st.pins w (pinOf st w + 1)⟩
    else none
  | .unpin w => some ⟨st.par, st.root, st.nodes, st.alive, st.R, st.Hd, setPin st.pins w (pinOf st w - 1)⟩
  | .reclaim w =>
    if reclaimable st w then
      let R' := st.R.filter (· != w)
      some ⟨st.par, st.root, st.nodes, st.alive.filter (fun j => R'.any (fun u => reach st (rootOf st u) j)),
        R', st.Hd, st.pins⟩
    else none

def specLabel (st : MSt) : Op → String
  | .commit ps _ _ => if ps.all (· ∈ st.R) then "BadNode" else "Reclaimed"
  | .reclaim _ => "Required"
  | _ => "Reclaimed"

/-- `init`: the root version `o = 0`, whose root is the base node `0` (label `""`, depth 0). -/
def minit : MSt := ⟨[[]], [0], [("", 0, none)], [0], [0], [0], []⟩

/-! ## Run helpers (as in `PV2/Run.lean`) -/

def resSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def isOk : Res Formula Query → Bool
  | .ok .. => true
  | _ => false
def mSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
def isOkM (r : MRes Formula Query) (M : List Nat) : Bool :=
  match r with
  | .ok _ M' => decide (M' = M)
  | _ => false

theorem ok_eta {r : Res Formula Query} (h : isOk r = true) : ∃ Z o, r = .ok (resSt r) Z o := by
  cases r <;> simp_all [isOk, resSt]

theorem reach_inv {σ : St} (hR : ReachableL L0E σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (h : isOk (invoke L0E σ p o args w zf) = true) :
    ReachableL L0E (resSt (invoke L0E σ p o args w zf)) := by
  obtain ⟨Z, outs, he⟩ := ok_eta h
  exact StepsL.tail hR (StepL.inv p o args w zf Z outs he)

theorem reach_mc {σ : St} (hR : ReachableL L0E σ) {p : Nat} {ops : List MetaOpR} {M : List Nat}
    (h : isOkM (metaCommitRL L0E σ p ops M) M = true) :
    ReachableL L0E (mSt (metaCommitRL L0E σ p ops M)) := by
  have he : metaCommitRL L0E σ p ops M = .ok (mSt (metaCommitRL L0E σ p ops M)) M := by
    revert h
    cases metaCommitRL L0E σ p ops M <;> simp [isOkM, mSt]
  exact StepsL.tail hR (StepL.mc p ops M he)

/-! ## Syntax helpers -/

def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)
def cI (z : Int) : Term := .const (.int z)
def tt : Formula := .eq (cI 0) (cI 0)
def ands : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: ψs => .conj φ (ands ψs)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def a0 : Term := .arg 0
def a1 : Term := .arg 1
def a2 : Term := .arg 2
def a3 : Term := .arg 3

def Hh (rl : Bool) (i : Nat) : Nat := if rl then 7 + i else 3000 + i
def iVER := 0
def iPAR := 1
def iRET := 2
def iHEAD := 3
def iPIN := 4
def iROOT := 5
def iNODE := 6
def iCHILD := 7

section Lib
variable (rl : Bool)

/-- `u ∈ anc*(w)`: `u = w` or a `PAR` path from `w` up to `u`. Uses `y, y+1`. -/
def ancF (u w : Term) (y : Nat) : Formula :=
  .disj (.eq u w) (.tc [(y, .ident)] [(y+1, .ident)] (R (Hh rl iPAR) [v y, v (y+1)]) [w] [u])

/-- `x ∈ LCA(a, b)`. Uses `y..y+4`. -/
def lcaF (a b x : Term) (y : Nat) : Formula :=
  ands [ancF rl x a y, ancF rl x b y,
    .neg (.ex (y+2) .ident (ands [.neg (.eq (v (y+2)) x), ancF rl x (v (y+2)) (y+3),
      ancF rl (v (y+2)) a (y+3), ancF rl (v (y+2)) b (y+3)]))]

/-- Node `z` is reachable from node `r` (`CHILD` path). Uses `y, y+1`. -/
def reachF (r z : Term) (y : Nat) : Formula :=
  .disj (.eq r z) (.tc [(y, .ident)] [(y+1, .ident)] (R (Hh rl iCHILD) [v y, v (y+1)]) [r] [z])

end Lib

/-! ## Codes (slot heads) -/

def sl (i : Nat) : Nat := Hh false i
def allH : List Nat := (List.range 8).map sl
def z0t : Term := .mint 0 []
def z1t : Term := .mint 1 []
def two : List Query := [⟨[], [], tt⟩, ⟨[], [], tt⟩]

def gNode (t : Term) : Str × Formula :=
  (lbl "BadNode", .ex 0 .str (.ex 1 .int (R (sl iNODE) [t, v 0, v 1])))

/-- The effects shared by both commits: the new version `z0` with root node `z1 = (x, d + 1) → t`. -/
def commitIn (pars : Formula) (x t : Term) : List (Nat × Query) :=
  [(sl iVER, ⟨[], [z0t], tt⟩), (sl iRET, ⟨[], [z0t], tt⟩), (sl iHEAD, ⟨[], [z0t], tt⟩),
   (sl iPAR, ⟨[(0, .ident)], [z0t, v 0], .conj (R (sl iRET) [v 0]) pars⟩),
   (sl iROOT, ⟨[], [z0t, z1t], tt⟩),
   (sl iNODE, ⟨[(0, .str), (1, .int)], [z1t, x, .add (v 1) (cI 1)], R (sl iNODE) [t, v 0, v 1]⟩),
   (sl iCHILD, ⟨[], [z1t, t], tt⟩)]

def codeCommit1 : Code Formula Query :=
  { Asig := [.ident, .str, .ident], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "Reclaimed", R (sl iRET) [a0]), gNode a2], N := two,
    Dl := [(sl iHEAD, ⟨[], [a0], R (sl iHEAD) [a0]⟩)],
    In := commitIn (.eq (v 0) a0) a1 a2, Out := [⟨[], [z0t], tt⟩] }

def codeCommit2 : Code Formula Query :=
  { Asig := [.ident, .ident, .str, .ident], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "Reclaimed", .conj (R (sl iRET) [a0]) (R (sl iRET) [a1])), gNode a3], N := two,
    Dl := [(sl iHEAD, ⟨[(0, .ident)], [v 0], .conj (R (sl iHEAD) [v 0]) (.disj (.eq (v 0) a0) (.eq (v 0) a1))⟩)],
    In := commitIn (.disj (.eq (v 0) a0) (.eq (v 0) a1)) a2 a3, Out := [⟨[], [z0t], tt⟩] }

def gRet : Str × Formula := (lbl "Reclaimed", R (sl iRET) [a0])

def codeBranch : Code Formula Query :=
  { Asig := [.ident], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0), G := [gRet], N := [],
    Dl := [], In := [(sl iHEAD, ⟨[], [a0], tt⟩)], Out := [] }

def codeDrop : Code Formula Query :=
  { Asig := [.ident], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(sl iHEAD, ⟨[], [a0], R (sl iHEAD) [a0]⟩)], In := [], Out := [] }

def delPin : Nat × Query := (sl iPIN, ⟨[(0, .int)], [a0, v 0], R (sl iPIN) [a0, v 0]⟩)

def codePin : Code Formula Query :=
  { Asig := [.ident], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0), G := [gRet], N := [],
    Dl := [delPin],
    In := [(sl iPIN, ⟨[(1, .int)], [a0, .add (v 1) (cI 1)],
      .disj (R (sl iPIN) [a0, v 1]) (.conj (.neg (.ex 2 .int (R (sl iPIN) [a0, v 2]))) (.eq (v 1) (cI 0)))⟩)],
    Out := [] }

def codeUnpin : Code Formula Query :=
  { Asig := [.ident], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [delPin],
    In := [(sl iPIN, ⟨[(1, .int)], [a0, .sub (v 1) (cI 1)], .conj (R (sl iPIN) [a0, v 1]) (.lt (cI 1) (v 1))⟩)],
    Out := [] }

/-- `z` stays allocated: reachable from the root of some retained `u ≠ $0`. Uses `y..y+3`. -/
def liveF (z : Term) (y : Nat) : Formula :=
  .ex y .ident (.ex (y+1) .ident (ands [R (sl iRET) [v y], .neg (.eq (v y) a0),
    R (sl iROOT) [v y, v (y+1)], reachF false (v (y+1)) z (y+2)]))

/-- `reclaim(v)`: precondition `v ∈ R − (Hd ∪ P)` and `v ∉ LCA(a, b)` for `a, b ∈ R − {v}`; effect
`R := R − {v}`, drop `root(v)`, and sweep every node unreachable from the remaining roots. -/
def codeReclaim : Code Formula Query :=
  { Asig := [.ident], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "Required", ands [R (sl iRET) [a0], .neg (R (sl iHEAD) [a0]), .neg (.ex 0 .int (R (sl iPIN) [a0, v 0])),
      .neg (.ex 1 .ident (.ex 2 .ident (ands [R (sl iRET) [v 1], R (sl iRET) [v 2], .neg (.eq (v 1) a0),
        .neg (.eq (v 2) a0), lcaF false (v 1) (v 2) a0 3])))])],
    N := [],
    Dl := [(sl iRET, ⟨[], [a0], tt⟩),
      (sl iROOT, ⟨[(0, .ident)], [a0, v 0], R (sl iROOT) [a0, v 0]⟩),
      (sl iNODE, ⟨[(0, .ident), (1, .str), (2, .int)], [v 0, v 1, v 2],
        .conj (R (sl iNODE) [v 0, v 1, v 2]) (.neg (liveF (v 0) 3))⟩),
      (sl iCHILD, ⟨[(0, .ident), (1, .ident)], [v 0, v 1], .conj (R (sl iCHILD) [v 0, v 1]) (.neg (liveF (v 0) 3))⟩)],
    In := [], Out := [] }

def codeInit : Code Formula Query :=
  { Asig := [], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "Installed", .neg (.ex 0 .ident (R (sl iVER) [v 0])))], N := two, Dl := [],
    In := [(sl iVER, ⟨[], [z0t], tt⟩), (sl iRET, ⟨[], [z0t], tt⟩), (sl iHEAD, ⟨[], [z0t], tt⟩),
      (sl iROOT, ⟨[], [z0t, z1t], tt⟩), (sl iNODE, ⟨[], [z1t, cS "", cI 0], tt⟩)],
    Out := [] }

/-! ## Installation script: one meta-commit, then `init` -/

def slots : List (Nat × PH) := (List.range 8).map fun i => (sl i, .ph 0 i)
def sealAll (o : Nat) : List MetaOpR := (List.range 8).map fun i => .base (.seal (.ph 0 i) (.ph o 0))

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.ident], [.ident, .ident], [.ident], [.ident], [.ident, .int], [.ident, .ident],
      [.ident, .str, .int], [.ident, .ident]] .frozen),
   .installOpS codeInit slots, .installOpS codeCommit1 slots, .installOpS codeCommit2 slots,
   .installOpS codeBranch slots, .installOpS codeDrop slots, .installOpS codePin slots,
   .installOpS codeUnpin slots, .installOpS codeReclaim slots]
  ++ sealAll 1 ++ sealAll 2 ++ sealAll 3 ++ sealAll 4 ++ sealAll 5 ++ sealAll 6 ++ sealAll 7 ++ sealAll 8

/-- Heads 7..14; programs `init` 15, `commit1` 16, `commit2` 17, `branch` 18, `drop_head` 19,
`pin` 20, `unpin` 21, `reclaim` 22. -/
def M0 : List Nat := (List.range 16).map (· + 7)

def mc0 : MRes Formula Query := metaCommitRL L0E genesis pK script M0
def σm : St := mSt mc0

/-- Version `i` of the model is the Ident `100 + i`; heap node `j` is the Ident `500 + j`. -/
def vid (i : Nat) : Nat := 100 + i
def nid (j : Nat) : Nat := 500 + j
def zfor (st : MSt) : Nat × List Val → Nat := fun e => if e.1 = 0 then vid st.par.length else nid st.nodes.length

def σ0 : St := resSt (invoke L0E σm pK 15 [] [] (fun e => if e.1 = 0 then vid 0 else nid 0))

theorem install_ok : isOkM mc0 M0 = true := by decide
theorem init_ok : isOk (invoke L0E σm pK 15 [] [] (fun e => if e.1 = 0 then vid 0 else nid 0)) = true := by
  decide +kernel
theorem σ0_reachable : ReachableL L0E σ0 := reach_inv (reach_mc (StepsL.refl _) install_ok) init_ok

/-! ## Operations on the template -/

def opInv : Op → Nat × List Val
  | .commit [p] x t => (16, [.id (vid p), sv x, .id (nid t)])
  | .commit [p, q] x t => (17, [.id (vid p), .id (vid q), sv x, .id (nid t)])
  | .commit _ _ _ => (0, [])
  | .branch w => (18, [.id (vid w)])
  | .drop w => (19, [.id (vid w)])
  | .pin w => (20, [.id (vid w)])
  | .unpin w => (21, [.id (vid w)])
  | .reclaim w => (22, [.id (vid w)])

/-- Client principal 2 invokes; new versions and nodes get the model's numbers. -/
def step (st : MSt) (σ : St) (op : Op) : Res Formula Query :=
  invoke L0E σ 2 (opInv op).1 (opInv op).2 [] (zfor st)

/-! ## α against the model -/

def rowsOf (σ : St) (i : Nat) : List (List Val) := rows σ.F (7 + i)

def modelRows (st : MSt) (i : Nat) : List (List Val) :=
  let idx := List.range st.par.length
  match i with
  | 0 => idx.map fun j => [.id (vid j)]
  | 1 => idx.flatMap fun j => (parOf st j).map fun p => [.id (vid j), .id (vid p)]
  | 2 => st.R.map fun j => [.id (vid j)]
  | 3 => st.Hd.map fun j => [.id (vid j)]
  | 4 => st.pins.map fun e => [.id (vid e.1), .int e.2]
  | 5 => st.R.map fun j => [.id (vid j), .id (nid (rootOf st j))]
  | 6 => st.alive.map fun k => [.id (nid k), sv (nodeAt st k).1, .int (nodeAt st k).2.1]
  | 7 => st.alive.filterMap fun k => (nodeAt st k).2.2.map fun c => [.id (nid k), .id (nid c)]
  | _ => []

def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

def stEq (σ : St) (st : MSt) : Bool := (List.range 8).all fun i => setEq (rowsOf σ i) (modelRows st i)

def tmplLbl (r : Res Formula Query) : Option String :=
  match r with
  | .fail l => some (String.ofList (l.map fun b => Char.ofNat b.toNat))
  | _ => none

/-- After every step: the template's facts equal the model's state; a failure has the model's
label and leaves both unchanged. -/
def agrees (σ : St) (st : MSt) : List Op → Bool
  | [] => stEq σ st
  | op :: ops =>
    stEq σ st &&
    match exec st op, step st σ op with
    | none, r => decide (tmplLbl r = some (specLabel st op)) && agrees σ st ops
    | some st', .ok σ' _ _ => agrees σ' st' ops
    | _, _ => false

def mrun (st : MSt) : List Op → MSt
  | [] => st
  | op :: ops => match exec st op with
    | some st' => mrun st' ops
    | none => mrun st ops

def trun (σ : St) (st : MSt) : List Op → St
  | [] => σ
  | op :: ops => match exec st op, step st σ op with
    | some st', .ok σ' _ _ => trun σ' st' ops
    | _, _ => trun σ st ops

/-! ## The invention's small model -/

/-- `a = commit({o})`, `b = commit({o})`: `Hd = {a, b}`, `R = {o, a, b}`. Kernel-checked. -/
def pre : List Op := [.commit [0] "a" 0, .commit [0] "b" 0]
theorem pre_agrees : agrees σ0 minit pre = true := by decide +kernel

def σpre : St := trun σ0 minit pre
def stpre : MSt := mrun minit pre

/-- `m = commit({a, b})` sharing `a`'s content as its tail; `drop_head` of a non-head and `unpin` of an
unpinned version (both change nothing); then `m` is pinned twice and unpinned once. Kernel-checked.
(Unknown Idents are not tested: the core answers `forged`, outside FS-14 A3.) -/
def mid : List Op := [.commit [1, 2] "m" 1, .drop 0, .unpin 3, .pin 3, .pin 3, .unpin 3]
theorem mid_agrees : agrees σpre stpre mid = true := by decide +kernel

def σmid : St := trun σpre stpre mid
def stmid : MSt := mrun stpre mid

/-- From `R = {o, a, b, m}`, `Hd = {m}`, `m` pinned once: `reclaim(o)` fails (`o ∈ LCA(a, b)`);
`reclaim(m)` fails (head, pinned); `reclaim(a)` keeps node 1 (shared by `m`); `reclaim(o)` then
succeeds (`LCA(b, m) = {b}`) and keeps the base node (reachable from `m`); `reclaim(b)` frees node 2;
a second `reclaim(o)` fails; then `R = {m} = cl(Hd ∪ P)`. Afterwards `commit` on the reclaimed `a`
fails `Reclaimed`, a commit sharing the freed node 2 fails `BadNode`, and `branch(a)`, `pin(b)` fail
`Reclaimed`. Kernel-checked. -/
def post : List Op := [.reclaim 0, .reclaim 3, .reclaim 1, .reclaim 0, .reclaim 2, .reclaim 0,
  .commit [1] "x" 0, .commit [3] "x" 2, .branch 1, .pin 2]
theorem post_agrees : agrees σmid stmid post = true := by decide +kernel
theorem post_min : (mrun stmid post).R = [3] := by decide +kernel

/-- The pinned variant: `P = {a}`, `Hd = {b}`. `o` is required although no one pins it; after
`unpin(a)`, `a` and then `o` are reclaimable. Kernel-checked. -/
def pinned : List Op := [.pin 1, .drop 1, .reclaim 0, .reclaim 1, .unpin 1, .reclaim 0, .reclaim 1, .reclaim 0]
theorem pinned_agrees : agrees σpre stpre pinned = true := by decide +kernel
theorem pinned_min : (mrun stpre pinned).R = [2] := by decide +kernel

/-- Criss-cross: `c = commit({a, b})`, `d = commit({a, b})`; `LCA(c, d) = {a, b}`. Neither `a`, `b`
nor `o` is reclaimable. Kernel-checked. -/
def cc : List Op := [.commit [1, 2] "c" 1, .commit [1, 2] "d" 2]
theorem cc_agrees : agrees σpre stpre cc = true := by decide +kernel

def σcc : St := trun σpre stpre cc
def stcc : MSt := mrun stpre cc
theorem cc_required : agrees σcc stcc [.reclaim 1, .reclaim 2, .reclaim 0] = true := by decide +kernel
theorem cc_lca : (lca stcc 3 4 1 && lca stcc 3 4 2 && !lca stcc 3 4 0) = true := by decide +kernel

/-! ## Observers: `merge_base(a, b)`, `retained()`, `heads()` -/

def VK : List Nat := (List.range 8).map (· + 7)
def obsQ (σ : St) (q : Query) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

def Hr (i : Nat) : Nat := Hh true i

/-- `merge_base(a, b)`: rows `(v, d, x)` for every `v ∈ LCA(a, b)` and every node of `v`'s content
(depth `d`, label `x`); empty unless `a, b ∈ R`. Decoded by `nest_map(v)`. -/
def qMB : Query :=
  ⟨[(0, .ident), (1, .int), (2, .str)], [v 0, v 1, v 2],
    ands [.rel (.pre (Hr iRET)) [a0], .rel (.pre (Hr iRET)) [a1], lcaF true a0 a1 (v 0) 5,
      .ex 3 .ident (.ex 4 .ident (ands [.rel (.pre (Hr iROOT)) [v 0, v 3], reachF true (v 3) (v 4) 10,
        .rel (.pre (Hr iNODE)) [v 4, v 2, v 1]]))]⟩
def qRet : Query := ⟨[(0, .ident)], [v 0], .rel (.pre (Hr iRET)) [v 0]⟩
def qHeads : Query := ⟨[(0, .ident)], [v 0], .rel (.pre (Hr iHEAD)) [v 0]⟩

def contentRows (st : MSt) (u : Nat) : List (List Val) :=
  st.alive.filterMap fun k => if reach st (rootOf st u) k then
    some [.id (vid u), .int (nodeAt st k).2.1, sv (nodeAt st k).1] else none

def mbSpec (st : MSt) (a b : Nat) : List (List Val) :=
  if a ∈ st.R ∧ b ∈ st.R then
    ((List.range st.par.length).filter (lca st a b)).flatMap (contentRows st)
  else []

def obsOk (σ : St) (st : MSt) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all (fun e => setEq (obsQ σ qMB [.id (vid e.1), .id (vid e.2)]) (mbSpec st e.1 e.2)) &&
  setEq (obsQ σ qRet []) (st.R.map fun j => [.id (vid j)]) &&
  setEq (obsQ σ qHeads []) (st.Hd.map fun j => [.id (vid j)])

/- `merge_base` on the criss-cross: on `(c, d)` two LCAs `a`, `b` with their contents; on `(a, b)`: `{o}`
with the base content; on `(c, a)`: `{a}`. After `post` (`R = {m}`): `merge_base(m, m)` is `m`'s shared
content, and `merge_base(m, o)` is empty (`o` reclaimed). One theorem per pair (memory). Kernel-checked. -/
theorem obs_cc_34 : obsOk σcc stcc [(3, 4)] = true := by decide +kernel
theorem obs_cc_12 : obsOk σcc stcc [(1, 2)] = true := by decide +kernel
theorem obs_cc_31 : obsOk σcc stcc [(3, 1)] = true := by decide +kernel
theorem mb_cc_len : (mbSpec stcc 3 4).length = 4 := by decide +kernel
theorem obs_post_30 : obsOk (trun σmid stmid post) (mrun stmid post) [(3, 0)] = true := by decide +kernel
theorem obs_post_33 : obsOk (trun σmid stmid post) (mrun stmid post) [(3, 3)] = true := by decide +kernel

#print axioms install_ok
#print axioms σ0_reachable
#print axioms pre_agrees
#print axioms mid_agrees
#print axioms cc_agrees
#print axioms post_agrees
#print axioms pinned_agrees
#print axioms cc_required
#print axioms obs_cc_34
#print axioms obs_cc_12
#print axioms obs_cc_31
#print axioms obs_post_30
#print axioms obs_post_33

end Quintessence.Validation.PV4
