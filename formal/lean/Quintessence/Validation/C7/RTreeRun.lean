import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D, challenge C7 (R-tree over axis-aligned rectangles): a slice of `K_rt` on the L0E machine

Status: **concrete run, partly machine-checked.** Kernel-checked (`decide +kernel`/`rfl`):
installation, `mkroot`, the three inserts (with the duplicate), `insert_bad_rect`, `sqOK_13` and
reachability (`c7_run`). The `search_intersects` and `nearest` facts are **`#guard`-evaluated only**
(compiled evaluation): as kernel theorems they exceeded this round's 6 GB memory budget. No `sorry`,
`admit`, `axiom` or `native_decide`. Validation evidence for C-4.12 v1; adds nothing to the frozen core.

Dimension `k = 2`, node capacity `M = 4`. This is a **slice** of the template of
`validation/results/round1/C7.md`: `insert` without node split (an insertion into a full leaf
fails `full` here; the split/condense plans of the full template are not encoded), the observer
`search_intersects`, and `nearest(p, j)` as a **state-preserving operation** whose answer is a
client certificate verified by the guards. The point of the slice is the two mechanisms on which
the C7 result turns:

1. `search_intersects` descends from the root by a **TC atom whose edge relation tests the child's
   MBR** (pruning soundness: a subtree whose MBR misses `q` is never entered by FS-12.7's TC row);
2. Euclidean distance needs **squares**, and Β₀ has no multiplication (L-12). `nearest` verifies
   squares with an **addition-only certificate**: a chain `(i, m, s)` with `(0,1,1)` and
   `m = 2m′ (+1)`, `s = 4s′ (+4m′+1)`, so every tuple has `s = m²` (`sqOK`), of length
   `⌊log₂ m⌋ + 1`.

Heads (frozen): `Nd(n, lvl)` = 7, `Rt(n)` = 8, `Mbr(n, d, l, u)` = 9, `Pc(par, c)` = 10,
`En(o, n, c)` = 11 (occurrence `o` of entry class `c` in leaf `n`), `Cls(c, pay, m)` = 12 (entry
class with payload and **multiplicity**), `CB(c, d, l, u)` = 13 (the class's rectangle). Programs:
`mkroot` = 14 (run once by the installation script), `insert` = 15, `nearest` = 16.

Run (kernel or `#guard`, as above): install + `mkroot`; `insert` A = [0,1]×[0,1] "a", B = [2,3]×[2,3] "b",
and B again (**multiplicity 2**, one class, two occurrences); `search_intersects([1,2]×[1,2])`
returns both with their multiplicities and `search_intersects([3,3]×[0,0])` returns nothing;
`nearest((4,4), 1)` with a certificate returns `{B, m = 2}`; a certificate with a wrong square or a
wrong threshold is rejected; a malformed rectangle is rejected; a concrete `sqOK` instance
(`13² = 169`) holds and a forged one (`170`) fails. Every state is L0E-reachable.
-/

namespace Quintessence.Validation.C7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Quintessence.C43
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C412 (L0E)

def NDs : Nat := 4001
def RTs : Nat := 4002
def MBs : Nat := 4003
def PCs : Nat := 4004
def ENs : Nat := 4005
def CLs : Nat := 4006
def CBs : Nat := 4007

def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def imp (a b : Formula) : Formula := .disj (.neg a) b
def cI (z : Int) : Term := .const (.int z)
def le (a b : Term) : Formula := .neg (.lt b a)
def a (i : Nat) : Term := .arg i

def sA : Str := [97]
def sB : Str := [98]
def lExists : Str := [101, 120, 105, 115, 116, 115]  -- "exists"
def lRect : Str := [114, 101, 99, 116]               -- "rect"
def lLeaf : Str := [108, 101, 97, 102]               -- "leaf"
def lFull : Str := [102, 117, 108, 108]              -- "full"
def lBadJ : Str := [98, 97, 100, 74]                 -- "badJ"
def lCert : Str := [99, 101, 114, 116]               -- "cert"

/-! ## `mkroot` (installation-time only: guarded by "no root yet") -/

def codeMkroot : Code Formula Query :=
  { Asig := [], W := [NDs, RTs], Rd := [NDs, RTs], Wsig := [], β := (0, 0, 0),
    G := [(lExists, .neg (.ex 0 .ident (R RTs [v 0])))], N := [⟨[], [], tt⟩], Dl := [],
    In := [(NDs, ⟨[], [.mint 0 [], cI 0], tt⟩), (RTs, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

/-! ## `insert(l₁, u₁, l₂, u₂, pay)` into the leaf named by the witness (no split in this slice) -/

/-- class `c` holds exactly the argument entry (variable `x`) -/
def isCls (c : Term) (x : Nat) : Formula :=
  .conj (.ex x .int (R CLs [c, a 4, v x])) (.conj (R CBs [c, cI 1, a 0, a 1]) (R CBs [c, cI 2, a 2, a 3]))
def clsEx : Formula := .ex 30 .ident (isCls (v 30) 31)

/-- `x` is the target leaf or one of its ancestors -/
def onPath (x : Term) : Formula :=
  .ex 32 .ident (.conj (.wit 0 [v 32])
    (.disj (.eq x (v 32)) (.tc [(33, .ident)] [(34, .ident)] (R PCs [v 34, v 33]) [v 32] [x])))

/-- new MBR side for dimension `d` of node `x`: `[min(l, lo), max(u, hi)]`, or `[lo, hi]` if none -/
def box (x : Term) (d : Int) (lo hi L U : Term) : Formula :=
  .disj
    (.ex 35 .int (.ex 36 .int (.conj (R MBs [x, cI d, v 35, v 36])
      (.conj (.disj (.conj (le (v 35) lo) (.eq L (v 35))) (.conj (.lt lo (v 35)) (.eq L lo)))
             (.disj (.conj (le hi (v 36)) (.eq U (v 36))) (.conj (.lt (v 36) hi) (.eq U hi)))))))
    (.conj (.neg (.ex 35 .int (.ex 36 .int (R MBs [x, cI d, v 35, v 36])))) (.conj (.eq L lo) (.eq U hi)))

def codeInsert : Code Formula Query :=
  { Asig := [.int, .int, .int, .int, .str], W := [MBs, ENs, CLs, CBs],
    Rd := [NDs, RTs, MBs, PCs, ENs, CLs, CBs], Wsig := [[.ident]], β := (4, 0, 0),
    G := [(lRect, .conj (le (a 0) (a 1)) (le (a 2) (a 3))),
          (lLeaf, .ex 0 .ident (.conj (.wit 0 [v 0]) (.conj (R NDs [v 0, cI 0])
                    (.all 1 .ident (imp (.wit 0 [v 1]) (.eq (v 1) (v 0))))))),
          (lFull, .all 0 .ident (imp (.wit 0 [v 0])
                    (.ex 1 .num (.conj (.count (v 1) [(2, .ident), (3, .ident)] (R ENs [v 2, v 0, v 3]))
                                       (.lt (v 1) (.const (.num 4)))))))],
    N := [⟨[], [], .neg clsEx⟩, ⟨[], [], tt⟩],
    Dl := [(CLs, ⟨[(0, .ident), (1, .int)], [v 0, a 4, v 1],
              .conj (R CLs [v 0, a 4, v 1]) (.conj (R CBs [v 0, cI 1, a 0, a 1]) (R CBs [v 0, cI 2, a 2, a 3]))⟩),
           (MBs, ⟨[(0, .ident), (1, .int), (2, .int), (3, .int)], [v 0, v 1, v 2, v 3],
              .conj (R MBs [v 0, v 1, v 2, v 3]) (onPath (v 0))⟩)],
    In := [(CLs, ⟨[(0, .ident), (1, .int)], [v 0, a 4, .add (v 1) (cI 1)],
              .disj (.conj (R CLs [v 0, a 4, v 1]) (.conj (R CBs [v 0, cI 1, a 0, a 1]) (R CBs [v 0, cI 2, a 2, a 3])))
                    (.conj (.neg clsEx) (.conj (.eq (v 0) (.mint 0 [])) (.eq (v 1) (cI 0))))⟩),
           (CBs, ⟨[(0, .int), (1, .int), (2, .int)], [.mint 0 [], v 0, v 1, v 2],
              .disj (.conj (.eq (v 0) (cI 1)) (.conj (.eq (v 1) (a 0)) (.eq (v 2) (a 1))))
                    (.conj (.eq (v 0) (cI 2)) (.conj (.eq (v 1) (a 2)) (.eq (v 2) (a 3))))⟩),
           (ENs, ⟨[(0, .ident), (1, .ident)], [.mint 1 [], v 0, v 1],
              .conj (.wit 0 [v 0]) (.disj (isCls (v 1) 2) (.conj (.neg clsEx) (.eq (v 1) (.mint 0 []))))⟩),
           (MBs, ⟨[(0, .ident), (1, .int), (2, .int), (3, .int)], [v 0, v 1, v 2, v 3],
              .conj (onPath (v 0))
                (.disj (.conj (.eq (v 1) (cI 1)) (box (v 0) 1 (a 0) (a 1) (v 2) (v 3)))
                       (.conj (.eq (v 1) (cI 2)) (box (v 0) 2 (a 2) (a 3) (v 2) (v 3))))⟩)],
    Out := [] }

/-! ## `nearest(p₁, p₂, j)` as a certified, state-preserving operation

Witness: `WIT_0(i, m, s)` square chains; `WIT_1(x, D)` claimed squared distance of a pruned node
or an entry class `x`; `WIT_2(x)` pruned nodes; `WIT_3(T)` the threshold (the j-th smallest
squared distance, all ties returned); `WIT_4(lt, le)` the multiplicity sums below and up to `T`. -/

/-- **`sqOK`**: every chain tuple satisfies `s = m²` (by induction on `i`). -/
def sqOK : Formula :=
  .all 0 .int (.all 1 .int (.all 2 .int (imp (.wit 0 [v 0, v 1, v 2])
    (.disj (.conj (.eq (v 0) (cI 0)) (.conj (.eq (v 1) (cI 1)) (.eq (v 2) (cI 1))))
      (.conj (.lt (cI 0) (v 0)) (.ex 3 .int (.ex 4 .int (.conj (.wit 0 [.sub (v 0) (cI 1), v 3, v 4])
        (.disj (.conj (.eq (v 1) (.add (v 3) (v 3))) (.eq (v 2) (.add (.add (v 4) (v 4)) (.add (v 4) (v 4)))))
               (.conj (.eq (v 1) (.add (.add (v 3) (v 3)) (cI 1)))
                      (.eq (v 2) (.add (.add (.add (v 4) (v 4)) (.add (v 4) (v 4)))
                                       (.add (.add (.add (v 3) (v 3)) (.add (v 3) (v 3))) (cI 1))))))))))))))

/-- `s = δ²` by a verified chain (or `δ = s = 0`) -/
def sq (δ s : Term) (x : Nat) : Formula :=
  .disj (.conj (.eq δ (cI 0)) (.eq s (cI 0))) (.ex x .int (.wit 0 [v x, δ, s]))

/-- `δ` = distance of coordinate `p` from `[l, u]` -/
def dl (l u p δ : Term) : Formula :=
  .disj (.conj (le l p) (.conj (le p u) (.eq δ (cI 0))))
    (.disj (.conj (.lt p l) (.eq δ (.sub l p))) (.conj (.lt u p) (.eq δ (.sub p u))))

/-- `D` = squared Euclidean distance from `($1, $2)` to the box of `x` in head `B`
(variables `x0 .. x0+8`, nested so that each conjunct prunes the next quantifier) -/
def bdist (B : Nat) (x D : Term) (x0 : Nat) : Formula :=
  .ex x0 .int (.ex (x0+1) .int (.conj (R B [x, cI 1, v x0, v (x0+1)])
  (.ex (x0+2) .int (.ex (x0+3) .int (.conj (R B [x, cI 2, v (x0+2), v (x0+3)])
  (.ex (x0+4) .int (.conj (dl (v x0) (v (x0+1)) (a 0) (v (x0+4)))
  (.ex (x0+5) .int (.conj (dl (v (x0+2)) (v (x0+3)) (a 1) (v (x0+5)))
  (.ex (x0+6) .int (.conj (sq (v (x0+4)) (v (x0+6)) (x0+8))
  (.ex (x0+7) .int (.conj (sq (v (x0+5)) (v (x0+7)) (x0+8))
    (.eq D (.add (v (x0+6)) (v (x0+7)))))))))))))))))

/-- `n` is explored: reached from the root through non-pruned children -/
def explored (n : Term) : Formula :=
  .conj (.neg (.wit 2 [n])) (.ex 40 .ident (.conj (R RTs [v 40])
    (.disj (.eq n (v 40))
      (.tc [(41, .ident)] [(42, .ident)] (.conj (R PCs [v 41, v 42]) (.neg (.wit 2 [v 42]))) [v 40] [n]))))

/-- class `c` occurs in an explored leaf -/
def considered (c : Term) : Formula :=
  .ex 43 .ident (.ex 44 .ident (.conj (R ENs [v 43, v 44, c]) (.conj (R NDs [v 44, cI 0]) (explored (v 44)))))

/-- verified distance claim -/
def dist (x D : Term) (B : Nat) (x0 : Nat) : Formula := .conj (.wit 1 [x, D]) (bdist B x D x0)

def thr (T : Nat) (φ : Formula) : Formula := .ex T .int (.conj (.wit 3 [v T]) φ)

def gStar : Formula := .ex 0 .int (.conj (.wit 3 [v 0]) (.all 1 .int (imp (.wit 3 [v 1]) (.eq (v 1) (v 0)))))
def gPruned : Formula :=
  .all 0 .ident (imp (.wit 2 [v 0])
    (.conj (.ex 1 .ident (.conj (R PCs [v 1, v 0]) (explored (v 1))))
      (.ex 2 .int (.conj (dist (v 0) (v 2) MBs 50) (thr 3 (.lt (v 3) (v 2)))))))
def gEntries : Formula :=
  .all 0 .ident (imp (considered (v 0)) (.ex 2 .int (dist (v 0) (v 2) CBs 50)))
/-- multiplicity of class `c` summed over verified distances `D` with `cmp D T` -/
def msum (t : Term) (cmp : Term → Formula) : Formula :=
  .sum t [(3, .ident), (4, .int)] (v 4)
    (.ex 9 .str (.conj (R CLs [v 3, v 9, v 4]) (.conj (considered (v 3))
      (.ex 5 .int (.conj (dist (v 3) (v 5) CBs 50) (cmp (v 5)))))))

/-- `WIT_4(lt, le)`: `lt = Σ{m : d(c) < T}`, `le = Σ{m : d(c) ≤ T}`, and `lt < j ≤ le`; or
`lt < j`, nothing pruned and every considered class within `T` (fewer than `j` entries: all) -/
def gCount : Formula :=
  thr 0 (.ex 1 .int (.ex 2 .int (.conj (.wit 4 [v 1, v 2])
    (.conj (msum (v 1) (fun D => .lt D (v 0)))
      (.conj (msum (v 2) (fun D => le D (v 0)))
        (.conj (.lt (v 1) (a 2))
          (.disj (le (a 2) (v 2))
            (.conj (.neg (.ex 6 .ident (.wit 2 [v 6])))
              (.all 6 .ident (imp (considered (v 6)) (.ex 7 .int (.conj (dist (v 6) (v 7) CBs 60) (le (v 7) (v 0))))))))))))))

def codeNearest : Code Formula Query :=
  { Asig := [.int, .int, .int], W := [NDs], Rd := [NDs, RTs, MBs, PCs, ENs, CLs, CBs],
    Wsig := [[.int, .int, .int], [.ident, .int], [.ident], [.int], [.int, .int]], β := (0, 0, 2),
    G := [(lBadJ, .lt (cI 0) (a 2)),
          (lCert, .conj sqOK (.conj gStar (.conj gPruned (.conj gEntries gCount))))],
    N := [], Dl := [], In := [],
    Out := [⟨[(0, .int), (1, .int), (2, .int), (3, .int), (4, .str), (5, .int)], [v 0, v 1, v 2, v 3, v 4, v 5],
      .ex 6 .ident (.conj (R CLs [v 6, v 4, v 5]) (.conj (R CBs [v 6, cI 1, v 0, v 1]) (.conj (R CBs [v 6, cI 2, v 2, v 3])
        (.conj (considered (v 6)) (.ex 7 .int (.conj (dist (v 6) (v 7) CBs 50) (thr 8 (le (v 7) (v 8)))))))))⟩] }

/-! ## Installation script: one meta-commit, then `mkroot` (both by `pK`) -/

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.ident, .int], [.ident], [.ident, .int, .int, .int], [.ident, .ident],
                     [.ident, .ident, .ident], [.ident, .str, .int], [.ident, .int, .int, .int]] .frozen),
   .installOpS codeMkroot [(NDs, .ph 0 0), (RTs, .ph 0 1)],
   .installOpS codeInsert [(NDs, .ph 0 0), (RTs, .ph 0 1), (MBs, .ph 0 2), (PCs, .ph 0 3), (ENs, .ph 0 4),
                           (CLs, .ph 0 5), (CBs, .ph 0 6)],
   .installOpS codeNearest [(NDs, .ph 0 0), (RTs, .ph 0 1), (MBs, .ph 0 2), (PCs, .ph 0 3), (ENs, .ph 0 4),
                            (CLs, .ph 0 5), (CBs, .ph 0 6)],
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0)),
   .base (.seal (.ph 0 2) (.ph 2 0)), .base (.seal (.ph 0 4) (.ph 2 0)),
   .base (.seal (.ph 0 5) (.ph 2 0)), .base (.seal (.ph 0 6) (.ph 2 0)),
   .base (.seal (.ph 0 0) (.ph 3 0))]
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def stR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def zR : Res Formula Query → List (Nat × List Val × Nat)
  | .ok _ Z _ => Z
  | _ => []
def outR : Res Formula Query → Option (List (List (List Val)))
  | .ok _ _ o => some o
  | _ => none
def failR : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none
def mstR : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis

theorem ok_eta {r : Res Formula Query} (h : (outR r).isSome = true) : r = .ok (stR r) (zR r) ((outR r).getD []) := by
  cases r <;> simp_all [outR, stR, zR]

/-- the allocator's choice: class mint `c`, occurrence mint `o` -/
def zc2 (c o : Nat) : Nat × List Val → Nat := fun e => if e.1 = 0 then c else o

def mc0 : MRes Formula Query := Quintessence.C49.metaCommitRL L0E genesis pK script M0
def σm : St := mstR mc0
theorem install_ok : mc0 = .ok σm M0 := rfl
def r0 := invoke L0E σm pK 14 [] [] (zc2 20 20)                                   -- mkroot (script)
def σ0 := stR r0
theorem r0_out : outR r0 = some [] := by decide +kernel

def pC : Nat := 2
def wLeaf : List (Nat × List Val) := [(0, [.id 20])]
def rectA : List Val := [.int 0, .int 1, .int 0, .int 1, .str sA]
def rectB : List Val := [.int 2, .int 3, .int 2, .int 3, .str sB]
def r1 := invoke L0E σ0 pC 15 rectA wLeaf (zc2 21 22)       -- insert A
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 15 rectB wLeaf (zc2 23 24)       -- insert B
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 15 rectB wLeaf (zc2 99 25)       -- insert B again (duplicate)
def σ3 := stR r3

theorem r1_out : outR r1 = some [] ∧ zR r1 = [(0, [], 21), (1, [], 22)] := by decide +kernel
theorem r2_out : outR r2 = some [] := by decide +kernel
/-- the duplicate mints only an occurrence; the class's multiplicity becomes 2 -/
theorem r3_dup : outR r3 = some [] ∧ zR r3 = [(1, [], 25)] ∧
    Fact.user 12 [.id 23, .str sB, .int 2] ∈ σ3.F ∧ Fact.user 9 [.id 20, .int 1, .int 0, .int 3] ∈ σ3.F := by
  decide +kernel

/-! ## Observer `search_intersects(q)` (descends by TC, entering only children whose MBR meets `q`) -/

def VK : List Nat := [7, 8, 9, 10, 11, 12, 13]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

/-- node `x`'s MBR meets `q = [$1,$2]×[$3,$4]` -/
def meets (x : Term) (y : Nat) : Formula :=
  .conj (.ex y .int (.ex (y+1) .int (.conj (R 9 [x, cI 1, v y, v (y+1)]) (.conj (le (v y) (a 1)) (le (a 0) (v (y+1)))))))
        (.ex y .int (.ex (y+1) .int (.conj (R 9 [x, cI 2, v y, v (y+1)]) (.conj (le (v y) (a 3)) (le (a 2) (v (y+1)))))))

def Qint : Query :=
  ⟨[(0, .int), (1, .int), (2, .int), (3, .int), (4, .str), (5, .int)], [v 0, v 1, v 2, v 3, v 4, v 5],
   .ex 10 .ident (.conj (R 8 [v 10]) (.ex 11 .ident (.conj
     (.disj (.eq (v 11) (v 10))
            (.tc [(20, .ident)] [(21, .ident)] (.conj (R 10 [v 20, v 21]) (meets (v 21) 22)) [v 10] [v 11]))
     (.conj (R 7 [v 11, cI 0]) (.conj (meets (v 11) 24)
       (.ex 12 .ident (.ex 13 .ident (.conj (R 11 [v 12, v 11, v 13])
         (.conj (R 12 [v 13, v 4, v 5]) (.conj (R 13 [v 13, cI 1, v 0, v 1]) (.conj (R 13 [v 13, cI 2, v 2, v 3])
           (.conj (.conj (le (v 0) (a 1)) (le (a 0) (v 1))) (.conj (le (v 2) (a 3)) (le (a 2) (v 3)))))))))))))))⟩

/- `#guard` (compiled evaluation), **not** kernel theorems: with these query-evaluation facts as
`decide +kernel` theorems, checking this file exceeded the 6 GB memory budget of this validation
round (the check was stopped at 12 GB), so they are recorded as `#guard`-evaluated only. -/
#guard obs Qint σ3 [.int 1, .int 2, .int 1, .int 2] ==
      [[.int 0, .int 1, .int 0, .int 1, .str sA, .int 1], [.int 2, .int 3, .int 2, .int 3, .str sB, .int 2]]
#guard obs Qint σ3 [.int 3, .int 3, .int 0, .int 0] == []

/-! ## `nearest((4, 4), 1)`: B at squared distance 1+1 = 2 (multiplicity 2), A at 9+9 = 18 -/

def wNear (dB T lt le' : Int) (chain : List (Nat × List Val)) : List (Nat × List Val) :=
  chain ++ [(1, [.id 21, .int 18]), (1, [.id 23, .int dB]), (3, [.int T]), (4, [.int lt, .int le'])]
def chainOK : List (Nat × List Val) := [(0, [.int 0, .int 1, .int 1]), (0, [.int 1, .int 3, .int 9])]

def r4 := invoke L0E σ3 pC 16 [.int 4, .int 4, .int 1] (wNear 2 2 0 2 chainOK) (zc2 99 99)
/- `#guard` only (see the note above): `nearest((4,4),1) = {B, mult 2}`, state unchanged -/
#guard outR r4 == some [[[.int 2, .int 3, .int 2, .int 3, .str sB, .int 2]]]
#guard decide (stR r4 = σ3)

/- a forged square (`3² = 10`) is rejected -/
#guard
    failR (invoke L0E σ3 pC 16 [.int 4, .int 4, .int 1]
      ([(0, [.int 0, .int 1, .int 1]), (0, [.int 1, .int 3, .int 10])] ++ [(1, [.id 21, .int 20]), (1, [.id 23, .int 2]), (3, [.int 2]), (4, [.int 0, .int 2])])
      (zc2 99 99)) == some lCert
/- a wrong threshold (claiming A, at 18, is the nearest) is rejected -/
#guard failR (invoke L0E σ3 pC 16 [.int 4, .int 4, .int 1] (wNear 2 18 2 3 chainOK) (zc2 99 99)) == some lCert
/-- a malformed rectangle is rejected -/
theorem insert_bad_rect :
    failR (invoke L0E σ3 pC 15 [.int 3, .int 2, .int 0, .int 1, .str sA] wLeaf (zc2 99 99)) = some lRect := by
  decide +kernel

/-! ## The square certificate as an L₀ sentence: `13² = 169` holds, `170` does not -/

def sqParams (w : List (Nat × List Val)) : Params := ⟨[], w, [], .prin 0, none⟩
def chain13 (s : Int) : List (Nat × List Val) :=
  [(0, [.int 0, .int 1, .int 1]), (0, [.int 1, .int 3, .int 9]), (0, [.int 2, .int 6, .int 36]),
   (0, [.int 3, .int 13, .int s])]
theorem sqOK_13 : L0E.eval sqOK (fun _ => []) (sqParams (chain13 169)) = true ∧
    L0E.eval sqOK (fun _ => []) (sqParams (chain13 170)) = false := by decide +kernel

/-! ## Reachability -/

open Quintessence.C49 (StepL StepsL ReachableL)

theorem c7_reachable : ReachableL L0E σ3 := by
  have h0 : StepL L0E genesis σm := .mc pK script M0 install_ok
  have h1 : StepL L0E σm σ0 := .inv pK 14 _ _ _ _ _ (ok_eta (r := r0) (by rw [r0_out]; rfl))
  have h2 : StepL L0E σ0 σ1 := .inv pC 15 _ _ _ _ _ (ok_eta (r := r1) (by rw [r1_out.1]; rfl))
  have h3 : StepL L0E σ1 σ2 := .inv pC 15 _ _ _ _ _ (ok_eta (r := r2) (by rw [r2_out]; rfl))
  have h4 : StepL L0E σ2 σ3 := .inv pC 15 _ _ _ _ _ (ok_eta (r := r3) (by rw [r3_dup.1]; rfl))
  exact .tail (.tail (.tail (.tail (.tail (.refl _) h0) h1) h2) h3) h4

/-- **The C7 run, collected** (kernel-checked part: installation, the three inserts including
the duplicate, and reachability; the observer and `nearest` facts above are `#guard`-evaluated). -/
theorem c7_run :
    ReachableL L0E σ3 ∧ outR r3 = some [] ∧ Fact.user 12 [.id 23, .str sB, .int 2] ∈ σ3.F :=
  ⟨c7_reachable, r3_dup.1, r3_dup.2.2.1⟩

end Quintessence.Validation.C7
