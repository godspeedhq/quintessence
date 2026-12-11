import Quintessence.Validation.C2.Common

/-!
# Stage D, challenge C2 (RGA sequence CRDT): the template `K_RGA`

Status: **Definitions only.** The installation script, program codes and observer queries of
`validation/results/round1/C2.md` §2, as ordinary FS-4.2/FS-5.1 objects of `Quintessence.C43`.

Element ids are the challenge's `Id = (counter, replica)`, stored as two `Int` columns (values,
not Idents: Idents have no order, FS-1.1, and the challenge's ids are ordered data). The root
sentinel is `(0, 0)`. Slot heads:

| slot | head | columns |
|---|---|---|
| 2000 | `CTR` | `g : Int` — the largest counter generated so far (store-wide) |
| 2001 | `REP` | `r : Int` — replicas |
| 2002 | `LOGV` | `c, q : Int; v : Str; oc, oq : Int` — insert messages (id ↦ value, origin) |
| 2003 | `LOGD` | `c, q : Int` — delete messages (by target) |
| 2004 | `HAS` | `r, c, q : Int` — element `(c, q)` is in replica `r`'s element set |
| 2005 | `TOMB` | `r, c, q : Int` — tombstone flag of `(c, q)` in replica `r` |
| 2006 | `BUF` | `r : Int; k : Bool; c, q : Int` — buffered (not yet causally ready) messages |
| 2007 | `GRANK` | `c, q, k : Int` — rank of `(c, q)` in the DFS order of the global element tree |
-/

namespace Quintessence.Validation.C2

open Quintessence.C43 Quintessence.C43.P2

def CTR : Nat := 2000
def REP : Nat := 2001
def LOGV : Nat := 2002
def LOGD : Nat := 2003
def HAS : Nat := 2004
def TOMB : Nat := 2005
def BUF : Nat := 2006
def GRANK : Nat := 2007

def existsL : Str := [101, 120, 105, 115, 116, 115]                       -- "exists"
def noReplicaL : Str := [110, 111, 82, 101, 112, 108, 105, 99, 97]       -- "noReplica"
def unknownOriginL : Str := [117, 110, 107, 110, 111, 119, 110, 79, 114, 105, 103, 105, 110] -- "unknownOrigin"
def unknownL : Str := [117, 110, 107, 110, 111, 119, 110]                -- "unknown"
def unknownMsgL : Str := [117, 110, 107, 110, 111, 119, 110, 77, 115, 103] -- "unknownMsg"

/-- `(x, y)` is the root sentinel `(0, 0)`. -/
def isRoot (x y : Term) : Formula := .conj (.eq x (cI 0)) (.eq y (cI 0))

/-! ## `addReplica(r)` -/

def codeAddRep : Code Formula Query :=
  { Asig := [.int], W := [REP, CTR], Rd := [REP, CTR], Wsig := [], β := (0, 0, 0),
    G := [(existsL, .neg (.rel (.pre REP) [a 0]))], N := [], Dl := [],
    In := [(REP, ⟨[], [a 0], tt⟩), (CTR, ⟨[], [cI 0], .neg (.ex 1 .int (.rel (.pre CTR) [v 1]))⟩)],
    Out := [] }

/-! ## `insertAfter(r, p, value)`: fresh id `(G+1, r)`; DFS rank right after `p` -/

/-- `kp` is the rank of the origin `p = ($2, $3)` (the root has rank 0). -/
def parentRank (kp : Term) : Formula :=
  .disj (.conj (isRoot (a 1) (a 2)) (.eq kp (cI 0))) (.rel (.pre GRANK) [a 1, a 2, kp])

/-- Ranks strictly after `p` move up by one. -/
def afterP (k : Term) : Formula := .ex 5 .int (.conj (parentRank (v 5)) (.lt (v 5) k))

def codeIns : Code Formula Query :=
  { Asig := [.int, .int, .int, .str], W := [CTR, LOGV, HAS, GRANK], Rd := [REP, CTR, LOGV, HAS, GRANK],
    Wsig := [], β := (0, 0, 0),
    G := [(noReplicaL, .rel (.pre REP) [a 0]),
          (unknownOriginL, .disj (isRoot (a 1) (a 2)) (.rel (.pre HAS) [a 0, a 1, a 2]))],
    N := [],
    Dl := [(CTR, ⟨[(1, .int)], [v 1], .rel (.pre CTR) [v 1]⟩),
           (GRANK, ⟨[(1, .int), (2, .int), (3, .int)], [v 1, v 2, v 3],
              .conj (.rel (.pre GRANK) [v 1, v 2, v 3]) (afterP (v 3))⟩)],
    In := [(CTR, ⟨[(1, .int)], [.add (v 1) (cI 1)], .rel (.pre CTR) [v 1]⟩),
           (LOGV, ⟨[(1, .int)], [.add (v 1) (cI 1), a 0, a 3, a 1, a 2], .rel (.pre CTR) [v 1]⟩),
           (HAS, ⟨[(1, .int)], [a 0, .add (v 1) (cI 1), a 0], .rel (.pre CTR) [v 1]⟩),
           -- shifted elements (δ = 0) and the new element (δ = 1, `c = G`, rank `kp + 1`)
           (GRANK, ⟨[(1, .int), (2, .int), (3, .int), (4, .int)], [.add (v 1) (v 4), v 2, .add (v 3) (cI 1)],
              .disj (conjL [.eq (v 4) (cI 0), .rel (.pre GRANK) [v 1, v 2, v 3], afterP (v 3)])
                    (conjL [.eq (v 4) (cI 1), .rel (.pre CTR) [v 1], .eq (v 2) (a 0), parentRank (v 3)])⟩)],
    -- `Out` is evaluated on the post-state (FS-7 step 10), where `CTR` already holds `G+1`.
    Out := [⟨[(1, .int)], [v 1, a 0], .rel (.pre CTR) [v 1]⟩] }

/-! ## `delete(r, id)` -/

def codeDel : Code Formula Query :=
  { Asig := [.int, .int, .int], W := [TOMB, LOGD], Rd := [REP, HAS, TOMB, LOGD], Wsig := [], β := (0, 0, 0),
    G := [(noReplicaL, .rel (.pre REP) [a 0]), (unknownL, .rel (.pre HAS) [a 0, a 1, a 2])],
    N := [], Dl := [],
    In := [(TOMB, ⟨[], [a 0, a 1, a 2], tt⟩), (LOGD, ⟨[], [a 1, a 2], tt⟩)],
    Out := [] }

/-! ## Causal readiness (shared by `deliver` and `merge`)

`readyIns(c, q)`: the pending insert message `(c, q)` becomes applicable, possibly through a
chain of pending inserts: the least `X` with `X(c,q) ← pend(c,q) ∧ origin(c,q) ∈ base ∪ root ∪ X`. -/
def readyIns (pend base : Term → Term → Formula) (c q : Term) : Formula :=
  .ifp 0 [(21, .int), (22, .int)]
    (.conj (pend (v 21) (v 22))
      (exs [(23, .str), (24, .int), (25, .int)]
        (.conj (.rel (.pre LOGV) [v 21, v 22, v 23, v 24, v 25])
          (disjL [isRoot (v 24) (v 25), base (v 24) (v 25), .xrel 0 [v 24, v 25]]))))
    [c, q]

def readyDel (pendI pendD base : Term → Term → Formula) (c q : Term) : Formula :=
  .conj (pendD c q) (.disj (base c q) (readyIns pendI base c q))

/-! ## `deliver(r, kind, id)`: apply the logged message, or buffer it; then drain the buffer -/

def dPendI (x y : Term) : Formula :=
  .disj (.rel (.pre BUF) [a 0, cB true, x, y]) (conjL [.eq (a 1) (cB true), .eq x (a 2), .eq y (a 3)])
def dPendD (x y : Term) : Formula :=
  .disj (.rel (.pre BUF) [a 0, cB false, x, y]) (conjL [.eq (a 1) (cB false), .eq x (a 2), .eq y (a 3)])
def dBase (x y : Term) : Formula := .rel (.pre HAS) [a 0, x, y]

/-- A message `(kd, c, q)` is consumed (applied now, or already reflected). -/
def dDone (kd c q : Term) : Formula :=
  .disj (conjL [.eq kd (cB true), .disj (readyIns dPendI dBase c q) (dBase c q)])
        (conjL [.eq kd (cB false), readyDel dPendI dPendD dBase c q])

def codeDeliver : Code Formula Query :=
  { Asig := [.int, .bool, .int, .int], W := [HAS, TOMB, BUF], Rd := [REP, LOGV, LOGD, HAS, TOMB, BUF],
    Wsig := [], β := (0, 0, 0),
    G := [(noReplicaL, .rel (.pre REP) [a 0]),
          (unknownMsgL, .disj
            (.conj (.eq (a 1) (cB true)) (exs [(1, .str), (2, .int), (3, .int)] (.rel (.pre LOGV) [a 2, a 3, v 1, v 2, v 3])))
            (.conj (.eq (a 1) (cB false)) (.rel (.pre LOGD) [a 2, a 3])))],
    N := [],
    Dl := [(BUF, ⟨[(1, .bool), (2, .int), (3, .int)], [a 0, v 1, v 2, v 3],
              .conj (.rel (.pre BUF) [a 0, v 1, v 2, v 3]) (dDone (v 1) (v 2) (v 3))⟩)],
    In := [(HAS, ⟨[(1, .int), (2, .int)], [a 0, v 1, v 2], readyIns dPendI dBase (v 1) (v 2)⟩),
           (TOMB, ⟨[(1, .int), (2, .int)], [a 0, v 1, v 2], readyDel dPendI dPendD dBase (v 1) (v 2)⟩),
           (BUF, ⟨[], [a 0, a 1, a 2, a 3], .neg (dDone (a 1) (a 2) (a 3))⟩)],
    Out := [] }

/-! ## `merge(dst, src)`: state-based join into `dst`, then drain `dst`'s buffer -/

def mPendI (x y : Term) : Formula := .rel (.pre BUF) [a 0, cB true, x, y]
def mPendD (x y : Term) : Formula := .rel (.pre BUF) [a 0, cB false, x, y]
def mBase (x y : Term) : Formula := .disj (.rel (.pre HAS) [a 0, x, y]) (.rel (.pre HAS) [a 1, x, y])

def codeMerge : Code Formula Query :=
  { Asig := [.int, .int], W := [HAS, TOMB, BUF], Rd := [REP, LOGV, HAS, TOMB, BUF],
    Wsig := [], β := (0, 0, 0),
    G := [(noReplicaL, .conj (.rel (.pre REP) [a 0]) (.rel (.pre REP) [a 1]))],
    N := [],
    Dl := [(BUF, ⟨[(1, .bool), (2, .int), (3, .int)], [a 0, v 1, v 2, v 3],
              .conj (.rel (.pre BUF) [a 0, v 1, v 2, v 3])
                (.disj (conjL [.eq (v 1) (cB true), .disj (readyIns mPendI mBase (v 2) (v 3)) (mBase (v 2) (v 3))])
                       (conjL [.eq (v 1) (cB false), readyDel mPendI mPendD mBase (v 2) (v 3)]))⟩)],
    In := [(HAS, ⟨[(1, .int), (2, .int)], [a 0, v 1, v 2],
              .disj (.rel (.pre HAS) [a 1, v 1, v 2]) (readyIns mPendI mBase (v 1) (v 2))⟩),
           (TOMB, ⟨[(1, .int), (2, .int)], [a 0, v 1, v 2],
              .disj (.rel (.pre TOMB) [a 1, v 1, v 2]) (readyDel mPendI mPendD mBase (v 1) (v 2))⟩)],
    Out := [] }

/-! ## Installation script -/

def sub : List (Nat × PH) :=
  [(CTR, .ph 0 0), (REP, .ph 0 1), (LOGV, .ph 0 2), (LOGD, .ph 0 3), (HAS, .ph 0 4), (TOMB, .ph 0 5),
   (BUF, .ph 0 6), (GRANK, .ph 0 7)]

/-- Mint list `[CTR, REP, LOGV, LOGD, HAS, TOMB, BUF, GRANK, addReplica, insertAfter, delete, deliver, merge]`. -/
def script : List MetaOpR :=
  [.base (.register [[.int], [.int], [.int, .int, .str, .int, .int], [.int, .int], [.int, .int, .int],
      [.int, .int, .int], [.int, .bool, .int, .int], [.int, .int, .int]] .frozen),
   .installOpS codeAddRep sub, .installOpS codeIns sub, .installOpS codeDel sub,
   .installOpS codeDeliver sub, .installOpS codeMerge sub] ++
  -- seals: addReplica → REP, CTR; insertAfter → CTR, LOGV, HAS, GRANK; delete → TOMB, LOGD;
  -- deliver → HAS, TOMB, BUF; merge → HAS, TOMB, BUF
  ([(1, 1), (0, 1), (0, 2), (2, 2), (4, 2), (7, 2), (5, 3), (3, 3), (4, 4), (5, 4), (6, 4),
    (4, 5), (5, 5), (6, 5)].map fun e => .base (.seal (.ph 0 e.1) (.ph e.2 0)))

/-! ## Observer queries -/

/-- `read(r)`: `{(k, v) : ∃c q. HAS(r,c,q) ∧ ¬TOMB(r,c,q) ∧ GRANK(c,q,k) ∧ ∃oc oq. LOGV(c,q,v,oc,oq)}`,
decoded by `seq(1)` (order by the rank column, then drop it). -/
def qRead : Query :=
  ⟨[(1, .int), (2, .str)], [v 1, v 2],
    exs [(3, .int), (4, .int)] (conjL [.rel (.pre HAS) [a 0, v 3, v 4], .neg (.rel (.pre TOMB) [a 0, v 3, v 4]),
      .rel (.pre GRANK) [v 3, v 4, v 1], exs [(5, .int), (6, .int)] (.rel (.pre LOGV) [v 3, v 4, v 2, v 5, v 6])])⟩

/-- `elems(r)`: the replica's element set with tombstones, in traversal order:
`{(k, c, q, v, d)}`, decoded by `seq(1)`. -/
def qElems : Query :=
  ⟨[(1, .int), (2, .int), (3, .int), (4, .str), (5, .bool)], [v 1, v 2, v 3, v 4, v 5],
    conjL [.rel (.pre HAS) [a 0, v 2, v 3], .rel (.pre GRANK) [v 2, v 3, v 1],
      exs [(6, .int), (7, .int)] (.rel (.pre LOGV) [v 2, v 3, v 4, v 6, v 7]),
      .disj (.conj (.eq (v 5) (cB true)) (.rel (.pre TOMB) [a 0, v 2, v 3]))
            (.conj (.eq (v 5) (cB false)) (.neg (.rel (.pre TOMB) [a 0, v 2, v 3])))]⟩

/-- `buffered(r)`: `{(k, c, q) : BUF(r, k, c, q)}`, decoded by `set`. -/
def qBuf : Query := ⟨[(1, .bool), (2, .int), (3, .int)], [v 1, v 2, v 3], .rel (.pre BUF) [a 0, v 1, v 2, v 3]⟩

end Quintessence.Validation.C2
