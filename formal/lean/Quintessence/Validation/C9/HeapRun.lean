import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D, challenge C9 (mergeable priority queue): `K_ph` (pairing heap) on the L0E machine

Status: **Machine-checked concrete run** (closed terms, kernel `decide`/`rfl`; no `sorry`, `admit`,
`axiom` or `native_decide`). Validation evidence for C-4.12 v1; adds nothing to the frozen core.

The template slice is the one of `validation/results/round1/C9.md` for the operations `empty`,
`insert`, `extract_min`, `meld` and the observers `find_min`, `size` (`decrease_key` and `delete`
are specified there but not encoded here).

Heads (one MO1, frozen): `Qu(q: Ident, n: Int)` = 7 (queue and its size), `Nd(h: Ident, p: Int,
v: Str)` = 8 (an occurrence: handle, priority, value), `Rt(q: Ident, h: Ident)` = 9 (the root of
`q`), `Ch(par: Ident, pos: Int, h: Ident)` = 10 (heap-ordered child list, leftmost = least `pos`).
Programs: `empty` = 11, `insert` = 12, `extract_min` = 13, `meld` = 14.

Keys are `(p, v)` ordered lexicographically (`Int` then bytewise `Str`); a link makes the root with
the **strictly** smaller key the winner, the incumbent winning ties, so `insert`, `meld` are
computed by L₀ alone. `extract_min`'s re-pairing of the root's children is a client **plan**
(witness: new edges with link times, new root, returned entry) that the guards **verify**
(children only, heap order, one parent each, acyclic by link times, fresh leftmost positions).

Checked (`c9_run`): install; `empty` = 20; three inserts, the last two a **duplicate** `(3,"b")`;
`size = 3`, `find_min = {(3,"b")}`; `extract_min` removes **one** occurrence (handle 22) and the
other copy is still the minimum, `size = 2` (C9 obligation 4); `meld` with a second queue makes
`(1,"c")` the minimum, `size = 3`, and the consumed queue is gone (`size = ∅`, `insert` fails
`absent`); `extract_min` on an empty queue fails `empty` (never a default); a plan violating heap
order is rejected (`plan`); every state is L0E-reachable.
-/

namespace Quintessence.Validation.C9

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Quintessence.C43
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C412 (L0E)

def QS : Nat := 3001
def NS : Nat := 3002
def RS : Nat := 3003
def CS : Nat := 3004

def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def imp (a b : Formula) : Formula := .disj (.neg a) b
def cI (z : Int) : Term := .const (.int z)

def sA : Str := [97]   -- "a"
def sB : Str := [98]   -- "b"
def sC : Str := [99]   -- "c"
def lAbsent : Str := [97, 98, 115, 101, 110, 116]   -- "absent"
def lEmpty : Str := [101, 109, 112, 116, 121]        -- "empty"
def lSame : Str := [115, 97, 109, 101]               -- "same"
def lPlan : Str := [112, 108, 97, 110]               -- "plan"
def lRet : Str := [114, 101, 116]                    -- "ret"

/-- `(p1, v1) < (p2, v2)` lexicographically -/
def lessK (p1 v1 p2 v2 : Term) : Formula := .disj (.lt p1 p2) (.conj (.eq p1 p2) (.lt v1 v2))

/-- key of node `a` (variables `x`, `x+1`) is strictly below key `(p, w)` -/
def nodeLess (a p w : Term) (x : Nat) : Formula :=
  .ex x .int (.ex (x+1) .str (.conj (R NS [a, v x, v (x+1)]) (lessK (v x) (v (x+1)) p w)))
/-- key `(p, w)` is strictly below the key of node `a` -/
def lessNode (p w a : Term) (x : Nat) : Formula :=
  .ex x .int (.ex (x+1) .str (.conj (R NS [a, v x, v (x+1)]) (lessK p w (v x) (v (x+1)))))
/-- key of node `a` strictly below key of node `b` (variables `x .. x+3`) -/
def nn (a b : Term) (x : Nat) : Formula :=
  .ex x .int (.ex (x+1) .str (.conj (R NS [a, v x, v (x+1)]) (lessNode (v x) (v (x+1)) b (x+2))))

/-- `m` is the position for a new leftmost child of `w`, plus one (`1` if `w` has no children);
variables `x .. x+3` -/
def leftp1 (w m : Term) (x : Nat) : Formula :=
  .disj (.conj (.neg (.ex x .int (.ex (x+1) .ident (R CS [w, v x, v (x+1)])))) (.eq m (cI 1)))
    (.conj (.ex x .ident (R CS [w, m, v x]))
      (.all (x+1) .int (.all (x+2) .ident (imp (R CS [w, v (x+1), v (x+2)]) (.neg (.lt (v (x+1)) m))))))

def qExists (q : Term) (x : Nat) : Formula := .ex x .int (R QS [q, v x])

/-! ## Codes -/

def codeEmpty : Code Formula Query :=
  { Asig := [], W := [QS], Rd := [QS], Wsig := [], β := (0, 0, 0), G := [],
    N := [⟨[], [], tt⟩], Dl := [], In := [(QS, ⟨[], [.mint 0 [], cI 0], tt⟩)],
    Out := [⟨[], [.mint 0 []], tt⟩] }

/-- `insert(q, p, v)`: a fresh occurrence, linked with the root. -/
def codeInsert : Code Formula Query :=
  { Asig := [.ident, .int, .str], W := [QS, NS, RS, CS], Rd := [QS, NS, RS, CS], Wsig := [],
    β := (0, 0, 0), G := [(lAbsent, qExists (.arg 0) 0)],
    N := [⟨[], [], tt⟩],
    Dl := [(QS, ⟨[(0, .int)], [.arg 0, v 0], R QS [.arg 0, v 0]⟩),
           (RS, ⟨[(0, .ident)], [.arg 0, v 0], .conj (R RS [.arg 0, v 0]) (lessNode (.arg 1) (.arg 2) (v 0) 1)⟩)],
    In := [(QS, ⟨[(0, .int)], [.arg 0, .add (v 0) (cI 1)], R QS [.arg 0, v 0]⟩),
           (NS, ⟨[], [.mint 0 [], .arg 1, .arg 2], tt⟩),
           (RS, ⟨[], [.arg 0, .mint 0 []],
              .disj (.neg (.ex 0 .ident (R RS [.arg 0, v 0])))
                    (.ex 0 .ident (.conj (R RS [.arg 0, v 0]) (lessNode (.arg 1) (.arg 2) (v 0) 1)))⟩),
           -- new root `z` over the old root `r` (pos 0), or `z` as the old root's new leftmost child
           (CS, ⟨[(0, .ident), (1, .int), (2, .ident)], [v 0, .sub (v 1) (cI 1), v 2],
              .disj
                (.ex 3 .ident (.conj (R RS [.arg 0, v 3]) (.conj (lessNode (.arg 1) (.arg 2) (v 3) 4)
                  (.conj (.eq (v 0) (.mint 0 [])) (.conj (.eq (v 2) (v 3)) (.eq (v 1) (cI 1)))))))
                (.conj (R RS [.arg 0, v 0]) (.conj (.neg (lessNode (.arg 1) (.arg 2) (v 0) 4))
                  (.conj (.eq (v 2) (.mint 0 [])) (leftp1 (v 0) (v 1) 6))))⟩)],
    Out := [⟨[], [.mint 0 []], tt⟩] }

/-! `extract_min(q)`: witness `WIT_0(par, pos, c, t)` (new edges, `t` = link time of `c`),
`WIT_1(r′)` (new root), `WIT_2(r, p, v)` (the returned entry). -/

/-- `c` is a child of the root of `$1` (variables `x, x+1`) -/
def isC (c : Term) (x : Nat) : Formula :=
  .ex x .ident (.conj (R RS [.arg 0, v x]) (.ex (x+1) .int (R CS [v x, v (x+1), c])))

def gExEmpty : Formula := .ex 0 .ident (R RS [.arg 0, v 0])
def gRet : Formula :=
  .ex 0 .ident (.ex 1 .int (.ex 2 .str (.conj (.wit 2 [v 0, v 1, v 2])
    (.conj (R RS [.arg 0, v 0]) (.conj (R NS [v 0, v 1, v 2])
      (.all 3 .ident (.all 4 .int (.all 5 .str (imp (.wit 2 [v 3, v 4, v 5])
        (.conj (.eq (v 3) (v 0)) (.conj (.eq (v 4) (v 1)) (.eq (v 5) (v 2)))))))))))))
def gRoot : Formula :=
  .disj (.conj (.neg (.ex 0 .ident (isC (v 0) 1))) (.neg (.ex 0 .ident (.wit 1 [v 0]))))
        (.ex 0 .ident (.conj (.wit 1 [v 0]) (.conj (isC (v 0) 1)
          (.all 3 .ident (imp (.wit 1 [v 3]) (.eq (v 3) (v 0)))))))
def gEdges : Formula :=
  .all 0 .ident (.all 1 .int (.all 2 .ident (.all 3 .int (imp (.wit 0 [v 0, v 1, v 2, v 3])
    (.conj (isC (v 0) 10) (.conj (isC (v 2) 12) (.conj (.neg (.eq (v 0) (v 2)))
      (.conj (.neg (nn (v 2) (v 0) 14))
        (.conj (.all 20 .int (.all 21 .ident (imp (R CS [v 0, v 20, v 21]) (.lt (v 1) (v 20)))))
          (imp (.neg (.wit 1 [v 0]))
            (.ex 22 .ident (.ex 23 .int (.ex 24 .int (.conj (.wit 0 [v 22, v 23, v 0, v 24]) (.lt (v 3) (v 24))))))))))))))))
def gOnePar : Formula :=
  .all 0 .ident (imp (isC (v 0) 1)
    (.disj (.conj (.wit 1 [v 0]) (.neg (.ex 3 .ident (.ex 4 .int (.ex 5 .int (.wit 0 [v 3, v 4, v 0, v 5]))))))
      (.conj (.neg (.wit 1 [v 0]))
        (.ex 3 .ident (.ex 4 .int (.ex 5 .int (.conj (.wit 0 [v 3, v 4, v 0, v 5])
          (.all 6 .ident (.all 7 .int (.all 8 .int (imp (.wit 0 [v 6, v 7, v 0, v 8])
            (.conj (.eq (v 6) (v 3)) (.conj (.eq (v 7) (v 4)) (.eq (v 8) (v 5)))))))))))))))
def gPos : Formula :=
  .all 0 .ident (.all 1 .int (.all 2 .ident (.all 3 .int (.all 4 .ident (.all 5 .int
    (imp (.conj (.wit 0 [v 0, v 1, v 2, v 3]) (.wit 0 [v 0, v 1, v 4, v 5])) (.eq (v 2) (v 4))))))))

def codeExtract : Code Formula Query :=
  { Asig := [.ident], W := [QS, NS, RS, CS], Rd := [QS, NS, RS, CS],
    Wsig := [[.ident, .int, .ident, .int], [.ident], [.ident, .int, .str]], β := (0, 0, 1),
    G := [(lAbsent, qExists (.arg 0) 0), (lEmpty, gExEmpty), (lRet, gRet),
          (lPlan, .conj gRoot (.conj gEdges (.conj gOnePar gPos)))],
    N := [],
    Dl := [(QS, ⟨[(0, .int)], [.arg 0, v 0], R QS [.arg 0, v 0]⟩),
           (NS, ⟨[(0, .ident), (1, .int), (2, .str)], [v 0, v 1, v 2],
              .conj (R RS [.arg 0, v 0]) (R NS [v 0, v 1, v 2])⟩),
           (RS, ⟨[(0, .ident)], [.arg 0, v 0], R RS [.arg 0, v 0]⟩),
           (CS, ⟨[(0, .ident), (1, .int), (2, .ident)], [v 0, v 1, v 2],
              .conj (R RS [.arg 0, v 0]) (R CS [v 0, v 1, v 2])⟩)],
    In := [(QS, ⟨[(0, .int)], [.arg 0, .sub (v 0) (cI 1)], R QS [.arg 0, v 0]⟩),
           (RS, ⟨[(0, .ident)], [.arg 0, v 0], .wit 1 [v 0]⟩),
           (CS, ⟨[(0, .ident), (1, .int), (2, .ident)], [v 0, v 1, v 2],
              .ex 3 .int (.wit 0 [v 0, v 1, v 2, v 3])⟩)],
    Out := [⟨[(0, .ident), (1, .int), (2, .str)], [v 0, v 1, v 2], .wit 2 [v 0, v 1, v 2]⟩] }

/-- `meld(q1, q2)`: `q2`'s occurrences move into `q1`; `q2` is consumed. -/
def codeMeld : Code Formula Query :=
  { Asig := [.ident, .ident], W := [QS, RS, CS], Rd := [QS, NS, RS, CS], Wsig := [], β := (0, 0, 0),
    G := [(lAbsent, .conj (qExists (.arg 0) 0) (qExists (.arg 1) 0)), (lSame, .neg (.eq (.arg 0) (.arg 1)))],
    N := [],
    Dl := [(QS, ⟨[(0, .ident), (1, .int)], [v 0, v 1],
              .conj (.disj (.eq (v 0) (.arg 0)) (.eq (v 0) (.arg 1))) (R QS [v 0, v 1])⟩),
           (RS, ⟨[(0, .ident), (1, .ident)], [v 0, v 1],
              .conj (.disj (.eq (v 0) (.arg 0)) (.eq (v 0) (.arg 1))) (R RS [v 0, v 1])⟩)],
    In := [(QS, ⟨[(0, .int), (1, .int)], [.arg 0, .add (v 0) (v 1)],
              .conj (R QS [.arg 0, v 0]) (R QS [.arg 1, v 1])⟩),
           (RS, ⟨[(0, .ident)], [.arg 0, v 0],
              .disj (.conj (R RS [.arg 0, v 0]) (.neg (.ex 1 .ident (.conj (R RS [.arg 1, v 1]) (nn (v 1) (v 0) 2)))))
                    (.conj (R RS [.arg 1, v 0]) (.neg (.ex 1 .ident (.conj (R RS [.arg 0, v 1]) (.neg (nn (v 0) (v 1) 2))))))⟩),
           (CS, ⟨[(0, .ident), (1, .int), (2, .ident)], [v 0, .sub (v 1) (cI 1), v 2],
              .conj (.disj (.conj (R RS [.arg 0, v 0]) (.conj (R RS [.arg 1, v 2]) (.neg (nn (v 2) (v 0) 3))))
                           (.conj (R RS [.arg 1, v 0]) (.conj (R RS [.arg 0, v 2]) (nn (v 0) (v 2) 3))))
                    (leftp1 (v 0) (v 1) 8)⟩)],
    Out := [] }

/-! ## Installation and run -/

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.ident, .int], [.ident, .int, .str], [.ident, .ident], [.ident, .int, .ident]] .frozen),
   .installOpS codeEmpty [(QS, .ph 0 0)],
   .installOpS codeInsert [(QS, .ph 0 0), (NS, .ph 0 1), (RS, .ph 0 2), (CS, .ph 0 3)],
   .installOpS codeExtract [(QS, .ph 0 0), (NS, .ph 0 1), (RS, .ph 0 2), (CS, .ph 0 3)],
   .installOpS codeMeld [(QS, .ph 0 0), (NS, .ph 0 1), (RS, .ph 0 2), (CS, .ph 0 3)],
   .base (.seal (.ph 0 0) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)), .base (.seal (.ph 0 1) (.ph 2 0)),
   .base (.seal (.ph 0 2) (.ph 2 0)), .base (.seal (.ph 0 3) (.ph 2 0)),
   .base (.seal (.ph 0 0) (.ph 3 0)), .base (.seal (.ph 0 1) (.ph 3 0)),
   .base (.seal (.ph 0 2) (.ph 3 0)), .base (.seal (.ph 0 3) (.ph 3 0)),
   .base (.seal (.ph 0 0) (.ph 4 0)), .base (.seal (.ph 0 2) (.ph 4 0)), .base (.seal (.ph 0 3) (.ph 4 0))]
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14]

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

def zc (z : Nat) : Nat × List Val → Nat := fun _ => z

def mc0 : MRes Formula Query := Quintessence.C49.metaCommitRL L0E genesis pK script M0
def σ0 : St := mstR mc0
theorem install_ok : mc0 = .ok σ0 M0 := rfl

def pC : Nat := 2

def r1 := invoke L0E σ0 pC 11 [] [] (zc 20)                                  -- Q := empty()
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 12 [.id 20, .int 5, .str sA] [] (zc 21)          -- insert(Q, 5, "a")
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 12 [.id 20, .int 3, .str sB] [] (zc 22)          -- insert(Q, 3, "b")
def σ3 := stR r3
def r4 := invoke L0E σ3 pC 12 [.id 20, .int 3, .str sB] [] (zc 23)          -- insert(Q, 3, "b") again
def σ4 := stR r4
/-- two-pass pairing of the root's children `[23 (pos -1), 21 (pos 0)]`: 21 under 23 -/
def wEx : List (Nat × List Val) :=
  [(0, [.id 23, .int (-1), .id 21, .int 0]), (1, [.id 23]), (2, [.id 22, .int 3, .str sB])]
def r5 := invoke L0E σ4 pC 13 [.id 20] wEx (zc 99)                          -- extract_min(Q)
def σ5 := stR r5
def r6 := invoke L0E σ5 pC 11 [] [] (zc 24)                                  -- Q2 := empty()
def σ6 := stR r6
def r7 := invoke L0E σ6 pC 12 [.id 24, .int 1, .str sC] [] (zc 25)          -- insert(Q2, 1, "c")
def σ7 := stR r7
def r8 := invoke L0E σ7 pC 14 [.id 20, .id 24] [] (zc 99)                    -- meld(Q, Q2)
def σ8 := stR r8

theorem r1_out : outR r1 = some [[[.id 20]]] := by decide +kernel
theorem r2_out : outR r2 = some [[[.id 21]]] := by decide +kernel
theorem r3_out : outR r3 = some [[[.id 22]]] := by decide +kernel
theorem r4_out : outR r4 = some [[[.id 23]]] := by decide +kernel
theorem r5_out : outR r5 = some [[[.id 22, .int 3, .str sB]]] := by decide +kernel
theorem r6_out : outR r6 = some [[[.id 24]]] := by decide +kernel
theorem r7_out : outR r7 = some [[[.id 25]]] := by decide +kernel
theorem r8_out : outR r8 = some [] := by decide +kernel

/-! ## Observers (`F|V_K`, `V_K = {7, 8, 9, 10}`) -/

def VK : List Nat := [7, 8, 9, 10]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

/-- `find_min(q)`: the key of the root (`∅` if empty or absent) -/
def QfindMin : Query := ⟨[(0, .int), (1, .str)], [v 0, v 1], .ex 2 .ident (.conj (R 9 [.arg 0, v 2]) (R 8 [v 2, v 0, v 1]))⟩
/-- `size(q)` (`∅` if absent) -/
def Qsize : Query := ⟨[(0, .int)], [v 0], R 7 [.arg 0, v 0]⟩

theorem obs_dup :
    obs Qsize σ4 [.id 20] = [[.int 3]] ∧ obs QfindMin σ4 [.id 20] = [[.int 3, .str sB]] := by decide +kernel

/-- **C9 obligation 4 (multiplicity).** After one `extract_min`, the second copy of `(3, "b")`
is still the minimum and the size dropped by exactly one. -/
theorem obs_after_extract :
    obs Qsize σ5 [.id 20] = [[.int 2]] ∧ obs QfindMin σ5 [.id 20] = [[.int 3, .str sB]] := by decide +kernel

/-- `meld` is multiset union; the consumed queue is gone. -/
theorem obs_after_meld :
    obs Qsize σ8 [.id 20] = [[.int 3]] ∧ obs QfindMin σ8 [.id 20] = [[.int 1, .str sC]] ∧
    obs Qsize σ8 [.id 24] = [] := by decide +kernel

/-! ## Failure semantics -/

/-- using the consumed queue is detected -/
theorem reuse_melded : failR (invoke L0E σ8 pC 12 [.id 24, .int 0, .str sA] [] (zc 99)) = some lAbsent := by
  decide +kernel
/-- `extract_min` on an empty queue is rejected, never a default -/
theorem extract_empty : failR (invoke L0E σ1 pC 13 [.id 20] [] (zc 99)) = some lEmpty := by decide +kernel
/-- a re-pairing plan that violates heap order is rejected -/
theorem extract_bad_plan :
    failR (invoke L0E σ4 pC 13 [.id 20]
      [(0, [.id 21, .int (-1), .id 23, .int 0]), (1, [.id 21]), (2, [.id 22, .int 3, .str sB])] (zc 99)) = some lPlan := by
  decide +kernel
/-- a lying return witness is rejected -/
theorem extract_bad_ret :
    failR (invoke L0E σ4 pC 13 [.id 20]
      [(0, [.id 23, .int (-1), .id 21, .int 0]), (1, [.id 23]), (2, [.id 23, .int 3, .str sB])] (zc 99)) = some lRet := by
  decide +kernel

/-! ## Reachability -/

open Quintessence.C49 (StepL StepsL ReachableL)

theorem c9_reachable : ReachableL L0E σ8 := by
  have h0 : StepL L0E genesis σ0 := .mc pK script M0 install_ok
  have h1 : StepL L0E σ0 σ1 := .inv pC 11 _ _ _ _ _ (ok_eta (r := r1) (by rw [r1_out]; rfl))
  have h2 : StepL L0E σ1 σ2 := .inv pC 12 _ _ _ _ _ (ok_eta (r := r2) (by rw [r2_out]; rfl))
  have h3 : StepL L0E σ2 σ3 := .inv pC 12 _ _ _ _ _ (ok_eta (r := r3) (by rw [r3_out]; rfl))
  have h4 : StepL L0E σ3 σ4 := .inv pC 12 _ _ _ _ _ (ok_eta (r := r4) (by rw [r4_out]; rfl))
  have h5 : StepL L0E σ4 σ5 := .inv pC 13 _ _ _ _ _ (ok_eta (r := r5) (by rw [r5_out]; rfl))
  have h6 : StepL L0E σ5 σ6 := .inv pC 11 _ _ _ _ _ (ok_eta (r := r6) (by rw [r6_out]; rfl))
  have h7 : StepL L0E σ6 σ7 := .inv pC 12 _ _ _ _ _ (ok_eta (r := r7) (by rw [r7_out]; rfl))
  have h8 : StepL L0E σ7 σ8 := .inv pC 14 _ _ _ _ _ (ok_eta (r := r8) (by rw [r8_out]; rfl))
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) h0) h1) h2) h3) h4) h5) h6) h7) h8

/-- **The C9 run, collected.** -/
theorem c9_run :
    ReachableL L0E σ8 ∧ outR r5 = some [[[.id 22, .int 3, .str sB]]] ∧
    obs QfindMin σ5 [.id 20] = [[.int 3, .str sB]] ∧ obs Qsize σ8 [.id 20] = [[.int 3]] :=
  ⟨c9_reachable, r5_out, obs_after_extract.2, obs_after_meld.1⟩

end Quintessence.Validation.C9
