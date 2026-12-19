import Quintessence.Checker.Template

/-!
# A0–A6 checker (3/4): V4-C11 (rename + directory fsync), namespace fragment, as a `Template6`

Definitions only.

**The specification** (`sys N`, names `0..N−1`) is the namespace part of
`Validation/V4/C11/Rename.lean`: `create` (exclusive), `rename`, `renameNoReplace`, `link`,
`unlink`, `fsyncDir`, with the same results (`ok`, `ENOENT`, `EEXIST`), the same hard-link no-op
in `rename`, the same pending-operation list, and crash rule (b): the durable namespace after a
crash with prefix `j` is the namespace at the last `fsyncDir` with the first `j` pending
operations applied. Not in the fragment [Eng]: file data, `write`, `fsync`, open file
descriptors, crash rules (a) and (c). The directory is a per-name list (so that S-states compare
by value), and each pending operation's effects are sorted by name (`normOp`; the names of one
operation are distinct, so the order does not change its effect). Inodes are numbers from a
counter (`next`, from 1), as in `Rename.lean`.

**The template** [Eng], Core6 programs:
* heads `41 Ent(n, i)`, `42 DEnt(n, i)` (durable), `43 PO(j, n, x)` (pending op `j` sets `n` to
  inode `x`; `x = 0` removes `n`), `44 Cnt(c)` (number of pending ops; absent = 0),
  `45 Nxt(i)` (next inode; absent = 1). Names are one-byte strings, inodes and indices integers
  (so the fragment has no entities, and A5 is trivial here);
* programs `51..56`: `create`, `rename`, `renameNoReplace`, `link`, `unlink`, `fsyncDir`;
* observers `look(n)` (`Ent`) and `crash(j, n)`: the durable entry of `n` after a crash keeping
  the first `j` pending ops — the "last pending op with index < j, else `DEnt`" query of
  V4-C11 §2 (`Bench/C11Defs.durQ`'s shape, per name, with `j` an argument).
-/

namespace Quintessence.Checker.C11

open Quintessence.C43 (Val Srt Str Mode)
open Quintessence.C5 (AVal ASrt Code Fact State rows)
open Quintessence.C6

/-! ## The specification -/

abbrev NsOp := List (Nat × Option Nat)

structure FS where
  dir : List (Option Nat)
  ddir : List (Option Nat)
  pend : List NsOp
  next : Nat
  deriving DecidableEq, Repr

def FS.init (N : Nat) : FS := ⟨List.replicate N none, List.replicate N none, [], 1⟩

inductive Op where
  | create (n : Nat) | rename (a b : Nat) | renameNR (a b : Nat) | link (a b : Nat) | unlink (a : Nat)
  | fsyncDir
  deriving DecidableEq, Repr

inductive R where
  | enoent | eexist
  deriving DecidableEq, Repr

inductive Ob where
  | look (n : Nat)
  | crash (j n : Nat)
  deriving DecidableEq, Repr

def insS (e : Nat × Option Nat) : NsOp → NsOp
  | [] => [e]
  | x :: xs => if e.1 ≤ x.1 then e :: x :: xs else x :: insS e xs

def normOp (o : NsOp) : NsOp := o.foldr insS []

def lookN (d : List (Option Nat)) (n : Nat) : Option Nat := d.getD n none
def applyNs (d : List (Option Nat)) (o : NsOp) : List (Option Nat) := o.foldl (fun d e => d.set e.1 e.2) d

def ns (s : FS) (o : NsOp) : FS := { s with dir := applyNs s.dir o, pend := s.pend ++ [normOp o] }

def sstep (s : FS) : Op → List (SRes FS Unit R)
  | .create n => match lookN s.dir n with
    | some _ => [.fail .eexist]
    | none => [.ok { ns s [(n, some s.next)] with next := s.next + 1 } ()]
  | .rename a b => match lookN s.dir a with
    | none => [.fail .enoent]
    | some i => if lookN s.dir b = some i then [.ok s ()] else [.ok (ns s [(a, none), (b, some i)]) ()]
  | .renameNR a b => match lookN s.dir a, lookN s.dir b with
    | none, _ => [.fail .enoent]
    | some _, some _ => [.fail .eexist]
    | some i, none => [.ok (ns s [(a, none), (b, some i)]) ()]
  | .link a b => match lookN s.dir a, lookN s.dir b with
    | none, _ => [.fail .enoent]
    | some _, some _ => [.fail .eexist]
    | some i, none => [.ok (ns s [(b, some i)]) ()]
  | .unlink a => match lookN s.dir a with
    | none => [.fail .enoent]
    | some _ => [.ok (ns s [(a, none)]) ()]
  | .fsyncDir => [.ok { s with ddir := s.dir, pend := [] } ()]

/-- Crash rule (b): the durable entry of `n` after a crash keeping the first `j` pending ops. -/
def crashLook (s : FS) (j n : Nat) : Option Nat := lookN ((s.pend.take j).foldl applyNs s.ddir) n

def sobs (s : FS) : Ob → Option Nat
  | .look n => lookN s.dir n
  | .crash j n => crashLook s j n

def sys (N : Nat) : TSys where
  St := FS
  Op := Op
  Ob := Ob
  Ret := Unit
  Ans := Option Nat
  Lab := R
  decSt := inferInstance
  decRet := inferInstance
  decAns := inferInstance
  step := sstep
  obs := sobs
  ents := fun _ => []
  init := FS.init N

/-! ## The template -/

def hE : Nat := 41
def hD : Nat := 42
def hP : Nat := 43
def hC : Nat := 44
def hN : Nat := 45
def heads : List Nat := [hE, hD, hP, hC, hN]

def I (n : Int) : Term6 := .const (.int n)
def V (n : Nat) : Term6 := .var n
def A0 : Term6 := .arg 0
def A1 : Term6 := .arg 1
def tt : Formula6 := .eq (I 0) (I 0)
def ent (n i : Term6) : Formula6 := .rel (.pre hE) [n, i]
def andL : List Formula6 → Formula6
  | [] => tt
  | [φ] => φ
  | φ :: φs => .conj φ (andL φs)

/-- `Cnt = t` (absent = 0) and `Nxt = t` (absent = 1). -/
def cntIs (t : Term6) : Formula6 :=
  .disj (.rel (.pre hC) [t]) (.conj (.eq t (I 0)) (.neg (.ex 8 .int (.rel (.pre hC) [V 8]))))
def nxtIs (t : Term6) : Formula6 :=
  .disj (.rel (.pre hN) [t]) (.conj (.eq t (I 1)) (.neg (.ex 8 .int (.rel (.pre hN) [V 8]))))
def exE (n : Term6) : Formula6 := .ex 9 .int (ent n (V 9))
/-- "not the hard-link case": `a` and `b` do not name the same inode. -/
def nl : Formula6 := .neg (.ex 9 .int (.conj (ent A0 (V 9)) (ent A1 (V 9))))

def qCntDel (c : Formula6) : Query6 := ⟨[(5, .int)], [V 5], .conj (.rel (.pre hC) [V 5]) c⟩
def qCntInc (c : Formula6) : Query6 := ⟨[(5, .int)], [.add (V 5) (I 1)], .conj (cntIs (V 5)) c⟩

def lENOENT : Str := [69, 78]
def lEEXIST : Str := [69, 69]

def aS : ASrt := .atom .str
def aI : ASrt := .atom .int

def mk (asig : List ASrt) (G : List (Str × Formula6)) (Dl In : List (Nat × Query6)) :
    Code Formula6 Query6 :=
  ⟨asig, heads, heads, [], (0, 0, 0), G, [], Dl, In, []⟩

def cCreate : Code Formula6 Query6 :=
  mk [aS] [(lEEXIST, .neg (exE A0))]
    [(hC, qCntDel tt), (hN, ⟨[(1, .int)], [V 1], .rel (.pre hN) [V 1]⟩)]
    [(hE, ⟨[(1, .int)], [A0, V 1], nxtIs (V 1)⟩),
     (hP, ⟨[(5, .int), (1, .int)], [V 5, A0, V 1], .conj (cntIs (V 5)) (nxtIs (V 1))⟩),
     (hC, qCntInc tt), (hN, ⟨[(1, .int)], [.add (V 1) (I 1)], nxtIs (V 1)⟩)]

/-- `PO` rows of a two-name operation: `(c, a, 0)` and `(c, b, i_a)`, as one query (`Dl`/`In`
keys are distinct, FS-5.2). -/
def poAB (c : Formula6) : Query6 :=
  ⟨[(5, .int), (0, .str), (1, .int)], [V 5, V 0, V 1],
    andL [cntIs (V 5), c, .disj (.conj (.eq (V 0) A0) (.eq (V 1) (I 0))) (.conj (.eq (V 0) A1) (ent A0 (V 1)))]⟩

def cRename : Code Formula6 Query6 :=
  mk [aS, aS] [(lENOENT, exE A0)]
    [(hE, ⟨[(0, .str), (1, .int)], [V 0, V 1],
        andL [.disj (.eq (V 0) A0) (.eq (V 0) A1), ent (V 0) (V 1), nl]⟩), (hC, qCntDel nl)]
    [(hE, ⟨[(1, .int)], [A1, V 1], .conj (ent A0 (V 1)) nl⟩), (hP, poAB nl), (hC, qCntInc nl)]

def cRenameNR : Code Formula6 Query6 :=
  mk [aS, aS] [(lENOENT, exE A0), (lEEXIST, .neg (exE A1))]
    [(hE, ⟨[(1, .int)], [A0, V 1], ent A0 (V 1)⟩), (hC, qCntDel tt)]
    [(hE, ⟨[(1, .int)], [A1, V 1], ent A0 (V 1)⟩), (hP, poAB tt), (hC, qCntInc tt)]

def cLink : Code Formula6 Query6 :=
  mk [aS, aS] [(lENOENT, exE A0), (lEEXIST, .neg (exE A1))]
    [(hC, qCntDel tt)]
    [(hE, ⟨[(1, .int)], [A1, V 1], ent A0 (V 1)⟩),
     (hP, ⟨[(5, .int), (1, .int)], [V 5, A1, V 1], .conj (cntIs (V 5)) (ent A0 (V 1))⟩),
     (hC, qCntInc tt)]

def cUnlink : Code Formula6 Query6 :=
  mk [aS] [(lENOENT, exE A0)]
    [(hE, ⟨[(1, .int)], [A0, V 1], ent A0 (V 1)⟩), (hC, qCntDel tt)]
    [(hP, ⟨[(5, .int)], [V 5, A0, I 0], cntIs (V 5)⟩), (hC, qCntInc tt)]

def cFsyncDir : Code Formula6 Query6 :=
  mk [] []
    [(hD, ⟨[(0, .str), (1, .int)], [V 0, V 1], .rel (.pre hD) [V 0, V 1]⟩),
     (hP, ⟨[(5, .int), (0, .str), (1, .int)], [V 5, V 0, V 1], .rel (.pre hP) [V 5, V 0, V 1]⟩),
     (hC, qCntDel tt)]
    [(hD, ⟨[(0, .str), (1, .int)], [V 0, V 1], ent (V 0) (V 1)⟩)]

def nm (n : Nat) : Val := .str [n.toUInt8]

def tauOp : Op → Nat
  | .create .. => 51 | .rename .. => 52 | .renameNR .. => 53 | .link .. => 54 | .unlink .. => 55
  | .fsyncDir => 56

def inpOp : Op → List AVal
  | .create n => [.atom (nm n)]
  | .rename a b | .renameNR a b | .link a b => [.atom (nm a), .atom (nm b)]
  | .unlink a => [.atom (nm a)]
  | .fsyncDir => []

def pK : Nat := 100

def progs : List (Nat × Code Formula6 Query6 × List Nat) :=
  [(51, cCreate, [hE, hP, hC, hN]), (52, cRename, [hE, hP, hC]), (53, cRenameNR, [hE, hP, hC]),
   (54, cLink, [hE, hP, hC]), (55, cUnlink, [hE, hP, hC]), (56, cFsyncDir, [hD, hP, hC])]

def headSorts : List (Nat × List Srt) :=
  [(hE, [.str, .int]), (hD, [.str, .int]), (hP, [.int, .str, .int]), (hC, [.int]), (hN, [.int])]

def σ₀ : State Formula6 Query6 :=
  ⟨headSorts.map (fun e => Fact.rel e.1 pK .frozen e.2) ++
    progs.map (fun e => Fact.op e.1 pK e.2.1) ++
    progs.flatMap (fun e => e.2.2.map (fun h => Fact.seal h e.1)),
   Quintessence.C43.genesisIds ++ heads ++ progs.map Prod.fst⟩

def labOf : R → Str
  | .enoent => lENOENT
  | .eexist => lEEXIST

/-! ## Abstraction and decoders -/

def nameOf (N : Nat) : Val → Option Nat
  | .str [b] => if b.toNat < N then some b.toNat else none
  | _ => none

def posI : Val → Option Nat
  | .int z => if 1 ≤ z then some z.toNat else none
  | _ => none

def pEnt (N : Nat) : List Val → Option (Nat × Nat)
  | [n, i] => do let n ← nameOf N n; let i ← posI i; some (n, i)
  | _ => none

def pPO (N : Nat) : List Val → Option (Nat × Nat × Option Nat)
  | [.int j, n, .int x] => do
      let n ← nameOf N n
      if 0 ≤ j ∧ 0 ≤ x then some (j.toNat, n, if x = 0 then none else some x.toNat) else none
  | _ => none

def pCnt : List Val → Option Nat
  | [.int c] => if 0 ≤ c then some c.toNat else none
  | _ => none

def look {β} (l : List (Nat × β)) (k : Nat) : Option β := (l.find? (fun e => e.1 = k)).map Prod.snd

def alpha (N : Nat) (σ : State Formula6 Query6) : Option FS := do
  let e ← (rows σ.F hE).mapM (pEnt N)
  let d ← (rows σ.F hD).mapM (pEnt N)
  let po ← (rows σ.F hP).mapM (pPO N)
  let c ← (rows σ.F hC).mapM pCnt
  let nx ← (rows σ.F hN).mapM pCnt
  let cnt := c.headD 0
  let pend := (List.range cnt).map fun j =>
    normOp ((po.filter (fun r => r.1 = j)).map (fun r => r.2))
  if (e.map Prod.fst).Nodup ∧ (d.map Prod.fst).Nodup ∧ c.length ≤ 1 ∧ nx.length ≤ 1 ∧
      (c.headD 0 = 0 → c = []) ∧ po.all (fun r => decide (r.1 < cnt)) ∧
      pend.all (fun o => !o.isEmpty) ∧ po.Nodup then
    some ⟨(List.range N).map (look e), (List.range N).map (look d), pend, nx.headD 1⟩
  else none

def lookQ : Query6 := ⟨[(1, .int)], [V 1], ent A0 (V 1)⟩

/-- `crash(j, n)`: args `0 j`, `1 n`. Output 2 = inode; bound 3 `k`, 5 `k′`, 6 `x′`. -/
def crashQ : Query6 :=
  ⟨[(2, .int)], [V 2],
    .disj
      (.ex 3 .int (andL [.rel (.pre hP) [V 3, A1, V 2], .lt (V 3) A0, .neg (.eq (V 2) (I 0)),
        .neg (.ex 5 .int (.ex 6 .int (andL [.rel (.pre hP) [V 5, A1, V 6], .lt (V 3) (V 5), .lt (V 5) A0])))]))
      (.conj (.rel (.pre hD) [A1, V 2])
        (.neg (.ex 3 .int (.ex 6 .int (.conj (.rel (.pre hP) [V 3, A1, V 6]) (.lt (V 3) A0))))))⟩

def decI : List (List Val) → Option (Option Nat)
  | [] => some none
  | [[.int i]] => if 1 ≤ i then some (some i.toNat) else none
  | _ => none

def opsN (N : Nat) : List Op :=
  let ns := List.range N
  ns.flatMap (fun n => [Op.create n, .unlink n]) ++
  ns.flatMap (fun a => ns.flatMap fun b => [Op.rename a b, .renameNR a b, .link a b]) ++ [.fsyncDir]

/-- **The V4-C11 namespace template.** -/
def tmpl (N : Nat) : Template6 (sys N) where
  σ₀ := σ₀
  p := pK
  VK := heads
  tau := tauOp
  inp := inpOp
  WK := fun _ _ => []
  zf := fun _ _ _ => 0
  qry := fun q => match q with | .look _ => lookQ | .crash .. => crashQ
  inpQ := fun q => match q with
    | .look n => [.atom (nm n)]
    | .crash j n => [.atom (.int j), .atom (nm n)]
  decQ := fun _ => decI
  decO := fun _ outs => if outs = [] then some () else none
  lam := fun _ ℓ r => decide (r = .fail (labOf ℓ))
  alpha := alpha N
  dom := fun _ => opsN N
  obsDom := fun s => (List.range N).map Ob.look ++
    (List.range ((FS.pend s).length + 1)).flatMap (fun j => (List.range N).map (Ob.crash j))

end Quintessence.Checker.C11
