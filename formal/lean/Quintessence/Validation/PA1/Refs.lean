import Quintessence.C413.PersistE

/-!
# Stage D round 2, challenge A1 (commit DAG, refs, CAS, GC): fragment `K_git` on L0E

Status: **NOT CHECKED.** Written; Lean work was stopped before it could be checked (watchdog
`lowfree` kill on `PA3/Log.lean`; see P-A1.md §6). No `sorry`, `admit`, `axiom` or `native_decide`.
Treat every theorem here as unverified until a watchdog check passes.
Validation evidence for C-4.12 v1; adds nothing to the frozen core.
Result file: `validation/results/round2/P-A1.md`. Not a theorem over all reachable states.

**Fragment only.** A1's `put(Tree(entries))` takes an unbounded finite map and `commit` an
unbounded parent list; FS-13 cannot pass either (L-70; round-1 recurring limit 1). Encoded here:
trees with exactly one or two entries, commits with at most two parents. Object ids are minted
Idents chosen on first insertion (hash-consing), not `H(enc(o))`: Β₀ has no hash (L-12). The
recorded outcome for A1 does not rest on this file.

Heads (frozen): `Blob(x, b:Str)` 7, `Tree(t)` 8, `Ent(t, name:Str, kind:Str, child)` 9,
`Cmt(c, tree, meta:Str, np:Int)` 10, `Par(c, pos:Int, p)` 11, `Ref(name:Str, c)` 12,
`Log(ev, name:Str, old)` 13 (reflog: policy "keep every previous value"), `Pin(x, sess:Str)` 14.
Programs: `put_blob` 15, `put_tree1` 16, `put_tree2` 17, `commit` 18, `update_ref` 19, `gc` 20,
`unpin` 21.
-/

namespace Quintessence.Validation.PA1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Quintessence.C43
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C412 (L0E)

def BLOB : Nat := 3101
def TREE : Nat := 3102
def ENT : Nat := 3103
def CMT : Nat := 3104
def PAR : Nat := 3105
def REF : Nat := 3106
def LOG : Nat := 3107
def PIN : Nat := 3108

def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def cI (z : Int) : Term := .const (.int z)
def cB (b : Bool) : Term := .const (.bool b)
def ar (i : Nat) : Term := .arg i
def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)
def z : Term := .mint 0 []
def le (a b : Term) : Formula := .neg (.lt b a)
def bigOr : List Formula → Formula
  | [] => .neg tt
  | [φ] => φ
  | φ :: φs => .disj φ (bigOr φs)

def lMissing : Str := lbl "Missing"
def lUnsorted : Str := lbl "Unsorted"
def lNotCommit : Str := lbl "NotCommit"

/-- `x` is an object of kind `k` (`"blob"` or `"tree"`); uses variable `y`. -/
def isKind (x k : Term) (y : Nat) : Formula :=
  .disj (.conj (.eq k (cS "blob")) (.ex y .str (R BLOB [x, v y])))
        (.conj (.eq k (cS "tree")) (R TREE [x]))

/-- pin every result `x` of `φ(x)` (variable 0) under session `$s` -/
def pinQ (φ : Formula) (s : Nat) : Nat × Query := (PIN, ⟨[(0, .ident)], [v 0, ar s], φ⟩)

def codePutBlob : Code Formula Query :=
  { Asig := [.str, .str], W := [BLOB, PIN], Rd := [BLOB, PIN], Wsig := [], β := (0, 0, 0), G := [],
    N := [⟨[], [], .neg (.ex 0 .ident (R BLOB [v 0, ar 0]))⟩], Dl := [],
    In := [(BLOB, ⟨[], [z, ar 0], tt⟩), pinQ (.disj (R BLOB [v 0, ar 0]) (.eq (v 0) z)) 1],
    Out := [⟨[(0, .ident)], [v 0], R BLOB [v 0, ar 0]⟩] }

/-- `t` has exactly the entry `(n, k, c)` (uses variables `y .. y+2`) -/
def single1 (t n k c : Term) (y : Nat) : Formula :=
  .conj (R TREE [t]) (.conj (R ENT [t, n, k, c])
    (.neg (.ex y .str (.ex (y+1) .str (.ex (y+2) .ident
      (.conj (R ENT [t, v y, v (y+1), v (y+2)]) (.neg (.eq (v y) n))))))))

/-- `put_tree1(name, kind, child, sess)` -/
def codePutTree1 : Code Formula Query :=
  { Asig := [.str, .str, .ident, .str], W := [TREE, ENT, PIN], Rd := [BLOB, TREE, ENT, PIN], Wsig := [],
    β := (0, 0, 0), G := [(lMissing, isKind (ar 2) (ar 1) 0)],
    N := [⟨[], [], .neg (.ex 0 .ident (single1 (v 0) (ar 0) (ar 1) (ar 2) 1))⟩], Dl := [],
    In := [(TREE, ⟨[], [z], tt⟩), (ENT, ⟨[], [z, ar 0, ar 1, ar 2], tt⟩),
           pinQ (.disj (single1 (v 0) (ar 0) (ar 1) (ar 2) 1) (.eq (v 0) z)) 3],
    Out := [⟨[(0, .ident)], [v 0], single1 (v 0) (ar 0) (ar 1) (ar 2) 1⟩] }

/-- `t` has exactly the entries `(n1, k1, c1)`, `(n2, k2, c2)` (`n1 < n2`); variables `y .. y+2` -/
def single2 (t : Term) (y : Nat) : Formula :=
  .conj (R TREE [t]) (.conj (R ENT [t, ar 0, ar 1, ar 2]) (.conj (R ENT [t, ar 3, ar 4, ar 5])
    (.neg (.ex y .str (.ex (y+1) .str (.ex (y+2) .ident
      (.conj (R ENT [t, v y, v (y+1), v (y+2)]) (.conj (.neg (.eq (v y) (ar 0))) (.neg (.eq (v y) (ar 3)))))))))))

/-- `put_tree2(n1, k1, c1, n2, k2, c2, sess)`, entries sorted by name (canonical encoding) -/
def codePutTree2 : Code Formula Query :=
  { Asig := [.str, .str, .ident, .str, .str, .ident, .str], W := [TREE, ENT, PIN], Rd := [BLOB, TREE, ENT, PIN],
    Wsig := [], β := (0, 0, 0),
    G := [(lUnsorted, .lt (ar 0) (ar 3)), (lMissing, .conj (isKind (ar 2) (ar 1) 0) (isKind (ar 5) (ar 4) 0))],
    N := [⟨[], [], .neg (.ex 0 .ident (single2 (v 0) 1))⟩], Dl := [],
    In := [(TREE, ⟨[], [z], tt⟩),
           (ENT, ⟨[(0, .str), (1, .str), (2, .ident)], [z, v 0, v 1, v 2],
              .disj (.conj (.eq (v 0) (ar 0)) (.conj (.eq (v 1) (ar 1)) (.eq (v 2) (ar 2))))
                    (.conj (.eq (v 0) (ar 3)) (.conj (.eq (v 1) (ar 4)) (.eq (v 2) (ar 5))))⟩),
           pinQ (.disj (single2 (v 0) 1) (.eq (v 0) z)) 6],
    Out := [⟨[(0, .ident)], [v 0], single2 (v 0) 1⟩] }

/-- commit `c` has tree `$0`, meta `$4`, `np = $1` and parents `[$2, $3]` truncated to `np` -/
def sameCommit (c : Term) : Formula :=
  .conj (R CMT [c, ar 0, ar 4, ar 1])
    (.conj (.disj (.lt (ar 1) (cI 1)) (R PAR [c, cI 0, ar 2]))
           (.disj (.lt (ar 1) (cI 2)) (R PAR [c, cI 1, ar 3])))

def bigAnd3 (a b c : Formula) : Formula := .conj a (.conj b c)

/-- `commit(tree, np, p1, p2, meta, sess)` with `0 ≤ np ≤ 2` -/
def codeCommit : Code Formula Query :=
  { Asig := [.ident, .int, .ident, .ident, .str, .str], W := [CMT, PAR, PIN], Rd := [TREE, CMT, PAR, PIN],
    Wsig := [], β := (0, 0, 0),
    G := [(lMissing, bigAnd3 (R TREE [ar 0])
                       (.conj (le (cI 0) (ar 1)) (le (ar 1) (cI 2)))
                       (.conj (.disj (.lt (ar 1) (cI 1)) (.ex 0 .ident (.ex 1 .str (.ex 2 .int (R CMT [ar 2, v 0, v 1, v 2])))))
                              (.disj (.lt (ar 1) (cI 2)) (.ex 0 .ident (.ex 1 .str (.ex 2 .int (R CMT [ar 3, v 0, v 1, v 2])))))))],
    N := [⟨[], [], .neg (.ex 0 .ident (sameCommit (v 0)))⟩], Dl := [],
    In := [(CMT, ⟨[], [z, ar 0, ar 4, ar 1], tt⟩),
           (PAR, ⟨[(0, .int), (1, .ident)], [z, v 0, v 1],
              .disj (.conj (.eq (v 0) (cI 0)) (.conj (le (cI 1) (ar 1)) (.eq (v 1) (ar 2))))
                    (.conj (.eq (v 0) (cI 1)) (.conj (le (cI 2) (ar 1)) (.eq (v 1) (ar 3))))⟩),
           pinQ (.disj (sameCommit (v 0)) (.eq (v 0) z)) 5],
    Out := [⟨[(0, .ident)], [v 0], sameCommit (v 0)⟩] }

/-- CAS success condition for `update_ref(name, absent, expected, new)` -/
def casOk : Formula :=
  .disj (.conj (.eq (ar 1) (cB true)) (.neg (.ex 0 .ident (R REF [ar 0, v 0]))))
        (.conj (.eq (ar 1) (cB false)) (R REF [ar 0, ar 2]))

/-- `update_ref(name, absent, expected, new)`: atomic compare-and-swap. On success a reflog event
`z` is minted and `Log(z, name, old)` recorded (when there was an old value); on conflict nothing
changes. Returns `[{z}, {R(name)}]`: decoded `ok` if the first set is non-empty, else
`Conflict(R(name))` (FS-7 step 10 reads `Out` on the post-state, so the success bit is carried by
the minted event Ident; round-1 recurring limit 5). -/
def codeUpdateRef : Code Formula Query :=
  { Asig := [.str, .bool, .ident, .ident], W := [REF, LOG], Rd := [CMT, REF, LOG], Wsig := [], β := (0, 0, 0),
    G := [(lNotCommit, .ex 0 .ident (.ex 1 .str (.ex 2 .int (R CMT [ar 3, v 0, v 1, v 2]))))],
    N := [⟨[], [], casOk⟩],
    Dl := [(REF, ⟨[(0, .ident)], [ar 0, v 0], .conj (R REF [ar 0, v 0]) casOk⟩)],
    In := [(REF, ⟨[], [ar 0, ar 3], casOk⟩),
           (LOG, ⟨[], [z, ar 0, ar 2], .conj (.eq (ar 1) (cB false)) casOk⟩)],
    Out := [⟨[], [z], tt⟩, ⟨[(0, .ident)], [v 0], R REF [ar 0, v 0]⟩] }

/-- one edge of the object graph (tree → child, commit → tree, commit → parent) -/
def edge (a b : Term) (y : Nat) : Formula :=
  bigOr [.ex y .str (.ex (y+1) .str (R ENT [a, v y, v (y+1), b])),
         .ex y .str (.ex (y+2) .int (R CMT [a, b, v y, v (y+2)])),
         .ex (y+2) .int (R PAR [a, v (y+2), b])]
/-- GC roots: `ran(R) ∪ L ∪ P` -/
def root (x : Term) (y : Nat) : Formula :=
  bigOr [.ex y .str (R REF [v y, x]), .ex (y+1) .ident (.ex y .str (R LOG [v (y+1), v y, x])),
         .ex y .str (R PIN [x, v y])]
/-- `x` is reachable from a root (variables `y .. y+5`) -/
def reach (x : Term) (y : Nat) : Formula :=
  .disj (root x y)
    (.ex (y+2) .ident (.conj (root (v (y+2)) y)
      (.tc [(y+3, .ident)] [(y+4, .ident)] (edge (v (y+3)) (v (y+4)) (y+5)) [v (y+2)] [x])))

/-- `gc()`: removes every object not reachable from `ran(R) ∪ L ∪ P`. -/
def codeGc : Code Formula Query :=
  { Asig := [], W := [BLOB, TREE, ENT, CMT, PAR], Rd := [BLOB, TREE, ENT, CMT, PAR, REF, LOG, PIN], Wsig := [],
    β := (0, 0, 0), G := [], N := [],
    Dl := [(BLOB, ⟨[(0, .ident), (1, .str)], [v 0, v 1], .conj (R BLOB [v 0, v 1]) (.neg (reach (v 0) 10))⟩),
           (TREE, ⟨[(0, .ident)], [v 0], .conj (R TREE [v 0]) (.neg (reach (v 0) 10))⟩),
           (ENT, ⟨[(0, .ident), (1, .str), (2, .str), (3, .ident)], [v 0, v 1, v 2, v 3],
              .conj (R ENT [v 0, v 1, v 2, v 3]) (.neg (reach (v 0) 10))⟩),
           (CMT, ⟨[(0, .ident), (1, .ident), (2, .str), (3, .int)], [v 0, v 1, v 2, v 3],
              .conj (R CMT [v 0, v 1, v 2, v 3]) (.neg (reach (v 0) 10))⟩),
           (PAR, ⟨[(0, .ident), (1, .int), (2, .ident)], [v 0, v 1, v 2],
              .conj (R PAR [v 0, v 1, v 2]) (.neg (reach (v 0) 10))⟩)],
    In := [], Out := [] }

/-- `unpin(sess)`: the session's in-progress objects are no longer pinned. -/
def codeUnpin : Code Formula Query :=
  { Asig := [.str], W := [PIN], Rd := [PIN], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(PIN, ⟨[(0, .ident)], [v 0, ar 0], R PIN [v 0, ar 0]⟩)], In := [], Out := [] }

def slots : List (Nat × PH) :=
  [(BLOB, .ph 0 0), (TREE, .ph 0 1), (ENT, .ph 0 2), (CMT, .ph 0 3), (PAR, .ph 0 4), (REF, .ph 0 5),
   (LOG, .ph 0 6), (PIN, .ph 0 7)]
def sealOn (o : Nat) (hs : List Nat) : List MetaOpR := hs.map fun i => .base (.seal (.ph 0 i) (.ph o 0))

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.ident, .str], [.ident], [.ident, .str, .str, .ident], [.ident, .ident, .str, .int],
      [.ident, .int, .ident], [.str, .ident], [.ident, .str, .ident], [.ident, .str]] .frozen),
   .installOpS codePutBlob slots, .installOpS codePutTree1 slots, .installOpS codePutTree2 slots,
   .installOpS codeCommit slots, .installOpS codeUpdateRef slots, .installOpS codeGc slots,
   .installOpS codeUnpin slots]
  ++ sealOn 1 [0, 7] ++ sealOn 2 [1, 2, 7] ++ sealOn 3 [1, 2, 7] ++ sealOn 4 [3, 4, 7] ++ sealOn 5 [5, 6]
  ++ sealOn 6 [0, 1, 2, 3, 4] ++ sealOn 7 [7]
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]

def stR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def outR : Res Formula Query → Option (List (List (List Val)))
  | .ok _ _ o => some o
  | _ => none
def failR : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none
def mstR : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
theorem ok_eta {r : Res Formula Query} (h : (outR r).isSome = true) :
    ∃ Z, r = .ok (stR r) Z ((outR r).getD []) := by
  cases r <;> simp_all [outR, stR]

def zc (n : Nat) : Nat × List Val → Nat := fun _ => n
def mc0 : MRes Formula Query := Quintessence.C49.metaCommitRL L0E genesis pK script M0
def σ0 : St := mstR mc0
theorem install_ok : mc0 = .ok σ0 M0 := rfl

/-! ## Observers (`V_K = {7..14}`) -/

def VK : List Nat := [7, 8, 9, 10, 11, 12, 13, 14]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩
def Ro (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
/-- equality of observer answers as sets (`evalQ`'s list order is not part of the answer) -/
def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

def Qref : Query := ⟨[(0, .ident)], [v 0], Ro 12 [ar 0, v 0]⟩
def Qlog : Query := ⟨[(0, .str), (1, .ident)], [v 0, v 1], .ex 2 .ident (Ro 13 [v 2, v 0, v 1])⟩
/-- the stored objects `dom(O)` -/
def Qobjs : Query :=
  ⟨[(0, .ident)], [v 0], .disj (.ex 1 .str (Ro 7 [v 0, v 1]))
    (.disj (Ro 8 [v 0]) (.ex 1 .ident (.ex 2 .str (.ex 3 .int (Ro 10 [v 0, v 1, v 2, v 3])))))⟩
/-- `a` is an ancestor of `c` (reflexive-transitive over `Par`); variables `y .. y+3` -/
def anc (c a : Term) (y : Nat) : Formula :=
  .disj (.conj (.eq c a) (.ex y .ident (.ex (y+1) .str (.ex (y+2) .int (Ro 10 [c, v y, v (y+1), v (y+2)])))))
    (.tc [(y, .ident)] [(y+1, .ident)] (.ex (y+2) .int (Ro 11 [v y, v (y+2), v (y+1)])) [c] [a])
/-- `merge_bases(c1, c2)`: maximal elements of `ancestors(c1) ∩ ancestors(c2)` -/
def Qbases : Query :=
  ⟨[(0, .ident)], [v 0],
    .conj (anc (ar 0) (v 0) 10) (.conj (anc (ar 1) (v 0) 10)
      (.neg (.ex 1 .ident (.conj (anc (ar 0) (v 1) 20) (.conj (anc (ar 1) (v 1) 20)
        (.conj (.neg (.eq (v 1) (v 0))) (anc (v 1) (v 0) 30)))))))⟩

/-! ## Run -/

def pC : Nat := 2
def S : Val := sv "s"
def blob (b : String) : List Val := [sv b, S]
def kB : Val := sv "blob"
def kT : Val := sv "tree"

def r1 := invoke L0E σ0 pC 15 (blob "A") [] (zc 40)
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 15 (blob "A") [] (zc 41)          -- same content: same object, no mint
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 15 (blob "B") [] (zc 41)
def σ3 := stR r3
def r4 := invoke L0E σ3 pC 16 [sv "f", kB, .id 40, S] [] (zc 42)                  -- d = {f: A}
def σ4 := stR r4
def r5 := invoke L0E σ4 pC 17 [sv "a", kB, .id 41, sv "d", kT, .id 42, S] [] (zc 43)  -- root
def σ5 := stR r5
def r6 := invoke L0E σ5 pC 18 [.id 43, .int 0, .id 43, .id 43, sv "m0", S] [] (zc 44)
def σ6 := stR r6
def r7 := invoke L0E σ6 pC 19 [sv "main", .bool true, .id 44, .id 44] [] (zc 45)   -- create ref
def σ7 := stR r7
-- change the blob at path d/f (depth d = 2): exactly d + 2 = 4 new objects (46, 47, 48, 49)
def r8 := invoke L0E σ7 pC 15 (blob "C") [] (zc 46)
def σ8 := stR r8
def r9 := invoke L0E σ8 pC 16 [sv "f", kB, .id 46, S] [] (zc 47)
def σ9 := stR r9
def r10 := invoke L0E σ9 pC 17 [sv "a", kB, .id 41, sv "d", kT, .id 47, S] [] (zc 48)
def σ10 := stR r10
def r11 := invoke L0E σ10 pC 18 [.id 48, .int 1, .id 44, .id 44, sv "m1", S] [] (zc 49)
def σ11 := stR r11

theorem puts_out :
    outR r1 = some [[[.id 40]]] ∧ outR r2 = some [[[.id 40]]] ∧ outR r3 = some [[[.id 41]]] ∧
    outR r4 = some [[[.id 42]]] ∧ outR r5 = some [[[.id 43]]] ∧ outR r6 = some [[[.id 44]]] ∧
    outR r7 = some [[[.id 45]], [[.id 44]]] ∧
    outR r8 = some [[[.id 46]]] ∧ outR r9 = some [[[.id 47]]] ∧ outR r10 = some [[[.id 48]]] ∧
    outR r11 = some [[[.id 49]]] := by
  decide +kernel

/-- **Identity is content; no copies.** The second `put("A")` returns the same object and mints
nothing; the store holds one blob `"A"`. **Structural sharing**: the commit changing one path of
depth 2 added exactly 4 = d + 2 objects; the unchanged blob `B` (41) is shared. -/
theorem sharing :
    σ2.alloc = σ1.alloc ∧
    setEq (obs Qobjs σ7 []) [[.id 40], [.id 41], [.id 42], [.id 43], [.id 44]] = true ∧
    setEq (obs Qobjs σ11 []) [[.id 40], [.id 41], [.id 42], [.id 43], [.id 44], [.id 46], [.id 47], [.id 48], [.id 49]] = true ∧
    (obs Qobjs σ11 []).length = 9 := by
  decide +kernel

-- CAS: two updates with the same expected value; exactly one succeeds
def r12 := invoke L0E σ11 pC 19 [sv "main", .bool false, .id 44, .id 49] [] (zc 50)
def σ12 := stR r12
def r13 := invoke L0E σ12 pC 19 [sv "main", .bool false, .id 44, .id 49] [] (zc 51)
def σ13 := stR r13

/-- `update_ref` CAS: the first succeeds (event 50, reflog keeps 44); the second, with the same
`expected`, returns `Conflict(49)` and changes nothing; creating an existing ref conflicts too. -/
theorem cas :
    outR r12 = some [[[.id 50]], [[.id 49]]] ∧ outR r13 = some [[], [[.id 49]]] ∧
    σ13.F = σ12.F ∧ obs Qlog σ12 [] = [[sv "main", .id 44]] ∧
    outR (invoke L0E σ12 pC 19 [sv "main", .bool true, .id 44, .id 44] [] (zc 51)) = some [[], [[.id 49]]] ∧
    failR (invoke L0E σ12 pC 19 [sv "main", .bool false, .id 49, .id 41] [] (zc 51)) = some lNotCommit := by
  decide +kernel

-- criss-cross history: two bases
def r14 := invoke L0E σ13 pC 18 [.id 43, .int 1, .id 44, .id 44, sv "x", S] [] (zc 51)
def σ14 := stR r14
def r15 := invoke L0E σ14 pC 18 [.id 43, .int 1, .id 44, .id 44, sv "y", S] [] (zc 52)
def σ15 := stR r15
def r16 := invoke L0E σ15 pC 18 [.id 43, .int 2, .id 51, .id 52, sv "m", S] [] (zc 53)
def σ16 := stR r16
def r17 := invoke L0E σ16 pC 18 [.id 43, .int 2, .id 52, .id 51, sv "m", S] [] (zc 54)
def σ17 := stR r17

/-- `merge_bases` (L₀ with TC): one base for `51, 52`; **two** for the criss-cross merges `53, 54`
(the declared merge policy (i) then answers `AmbiguousBase`); a commit's identity includes its
parent order (`53 ≠ 54`). -/
theorem bases :
    outR r16 = some [[[.id 53]]] ∧ outR r17 = some [[[.id 54]]] ∧
    obs Qbases σ17 [.id 51, .id 52] = [[.id 44]] ∧
    setEq (obs Qbases σ17 [.id 53, .id 54]) [[.id 51], [.id 52]] = true ∧
    obs Qbases σ17 [.id 49, .id 53] = [[.id 44]] := by
  decide +kernel

-- GC: pinned in-progress objects survive; after `unpin` the unreachable ones go
def r18 := invoke L0E σ17 pC 20 [] [] (zc 99)
def σ18 := stR r18
def r19 := invoke L0E σ18 pC 21 [S] [] (zc 99)
def σ19 := stR r19
def r20 := invoke L0E σ19 pC 20 [] [] (zc 99)
def σ20 := stR r20

/-- **GC with pins.** While session `s` is open, `gc` removes nothing (`P` covers the in-progress
commits 51–54). After `unpin(s)`, `gc` removes exactly the objects unreachable from
`ran(R) ∪ L = {49} ∪ {44}`: the side commits 51–54. Everything reachable from the refs and the
reflog survives (`O' ⊇ closure(ran(R') ∪ L')`). -/
theorem gc_run :
    setEq (obs Qobjs σ18 []) (obs Qobjs σ17 []) = true ∧ (obs Qobjs σ17 []).length = 13 ∧
    setEq (obs Qobjs σ20 []) [[.id 40], [.id 41], [.id 42], [.id 43], [.id 44], [.id 46], [.id 47], [.id 48], [.id 49]] = true ∧
    obs Qref σ20 [sv "main"] = [[.id 49]] := by
  decide +kernel

/-- **Identity divergence (negative, A1 identity semantics).** Re-putting the content of a
collected commit yields a **new** Ident (55), not the old one (51): ids are store-local names,
not `H(enc(o))`, and Inv-NORES forbids reviving 51. A1 requires the same id. -/
theorem reput_new_id :
    outR (invoke L0E σ20 pC 18 [.id 43, .int 1, .id 44, .id 44, sv "x", S] [] (zc 55)) = some [[[.id 55]]] := by
  decide +kernel

/-! ## Reachability -/

open Quintessence.C49 (StepL StepsL ReachableL)

theorem okOf {r : Res Formula Query} (h : (outR r).isSome = true) {p o args w zf σ}
    (he : r = invoke L0E σ p o args w zf) : StepL L0E σ (stR r) := by
  obtain ⟨Z, hZ⟩ := ok_eta h
  subst he
  exact .inv p o args w zf Z _ hZ

theorem allOk :
    (outR r1).isSome ∧ (outR r2).isSome ∧ (outR r3).isSome ∧ (outR r4).isSome ∧ (outR r5).isSome ∧
    (outR r6).isSome ∧ (outR r7).isSome ∧ (outR r8).isSome ∧ (outR r9).isSome ∧ (outR r10).isSome ∧
    (outR r11).isSome ∧ (outR r12).isSome := by
  decide +kernel

theorem git_reachable12 : ReachableL L0E σ12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := allOk
  have s0 : StepL L0E genesis σ0 := .mc pK script M0 install_ok
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) s0)
    (okOf h1 rfl)) (okOf h2 rfl)) (okOf h3 rfl)) (okOf h4 rfl)) (okOf h5 rfl)) (okOf h6 rfl))
    (okOf h7 rfl)) (okOf h8 rfl)) (okOf h9 rfl)) (okOf h10 rfl)) (okOf h11 rfl)) (okOf h12 rfl)

/-! ## Crash during `update_ref` (every backend, every fault schedule of its failure model) -/

open Quintessence.Persistence

/-- **A1 failure semantics for one `update_ref`.** For every `Correct fm M` backend (FS-16.4;
`cowSt`/`redoSt` under FA-1 + FA-2 = model D at block granularity, `PA1.D_iff_crashSubset`), a
crash at any point of `update_ref(main, 44 → 49)` followed by any interrupted recoveries and a
complete recovery resumes at the state before (`R(main) = 44`) or after (`R(main) = 49`), and after
if the crash came at or after the acknowledgement. Both states keep `closure(ran R ∪ L)` in `O`. -/
theorem update_ref_crash_all {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d img e : Img V} {k : Nat} {dev : Dev V}
    (hcl : M.clean d) (hd : M.recover d = some σ11)
    (hcr : CrashAfter fm d (M.prog d σ12) k img) (hi : Interrupted fm M img e)
    (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    ∃ r, M.recover dev.dur = some r ∧
      ((r = σ11 ∧ obs Qref r [sv "main"] = [[.id 44]]) ∨ (r = σ12 ∧ obs Qref r [sv "main"] = [[.id 49]])) ∧
      (M.ackAt d σ12 ≤ k → r = σ12) := by
  have c1 : obs Qref σ11 [sv "main"] = [[.id 44]] := by decide +kernel
  have c2 : obs Qref σ12 [sv "main"] = [[.id 49]] := by decide +kernel
  obtain ⟨_, hor, hack⟩ := crash_event hC hcl hd hcr hi hx
  rcases hor with h | h
  · exact ⟨σ11, h, Or.inl ⟨rfl, c1⟩, fun hk => Option.some.inj (h.symm.trans (hack hk))⟩
  · exact ⟨σ12, h, Or.inr ⟨rfl, c2⟩, fun _ => rfl⟩

end Quintessence.Validation.PA1
