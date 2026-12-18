import Quintessence.C5.L5

/-!
# Regression R2-P-A3 on C-5.6: `append(batch : Seq(Str, Str))` in one invocation

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.eval` / `evalQ` (C5 model;
C-5.6 §1.0F) on a hand-written `V_K` content. Nothing is installed or invoked: this checks
the shape guard, the insertion query, the new `Nxt` value and the output query **as written
in L₅**. It does not check A0–A5, and it is not a cost result.

On C-4.12 `append(batch)` failed on L-70 (a batch of any length). On C-5.6 the batch is a
`Seq(Str, Str)` argument; M-in (Fix 48) passes it as `{(p, k, v)}` with 1-based positions,
read through `ARG_0`. Offsets are `next + p − 1`. Null keys and tombstones (round 2's `hk`,
`del` flags) are omitted: they add columns, not structure.

Heads: `70 = Rec(o:Int, k:Str, v:Str)`, `71 = Nxt(n:Int)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.R2.PA3

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def c (z : Int) : Term := .const (.int z)
def v (n : Nat) : Term := .var n
def tt : Formula := .eq (c 0) (c 0)

def ka : Str := [97]
def kb : Str := [98]
def vx : Str := [120]
def vy : Str := [121]
def vz : Str := [122]

/-- A log with records at offsets 3 and 4 and `next = 5`. -/
def S : Struct
  | .pre 70 => [[.int 3, .str ka, .str vx], [.int 4, .str kb, .str vy]]
  | .pre 71 => [[.int 5]]
  | _ => []

def batch (rows : List (Int × Str × Str)) : Params :=
  ⟨[.rel (rows.map fun (p, k, x) => [.int p, .str k, .str x])], [], [], .prin 0, none⟩

/-- Shape guard `WF_Seq` in `¬∃` form (C-5.6 Δ5): positions start at 1, are contiguous
downwards, and each holds one element. `p = 1, k = 2, x = 3, k′ = 5, x′ = 6`. -/
def wfSeq : Formula :=
  .conj
    (.neg (.ex 1 .int (.ex 2 .str (.ex 3 .str (.conj (.argRel 0 [v 1, v 2, v 3])
      (.neg (.disj (.eq (v 1) (c 1))
        (.conj (.lt (c 1) (v 1))
          (.ex 5 .str (.ex 6 .str (.argRel 0 [.sub (v 1) (c 1), v 5, v 6])))))))))))
    (.neg (.ex 1 .int (.ex 2 .str (.ex 3 .str (.ex 5 .str (.ex 6 .str
      (.conj (.argRel 0 [v 1, v 2, v 3]) (.conj (.argRel 0 [v 1, v 5, v 6])
        (.neg (.conj (.eq (v 2) (v 5)) (.eq (v 3) (v 6))))))))))))

/-- Inserted records: `{(n + p − 1, k, x) : ARG_0(p, k, x) ∧ Nxt(n)}`. -/
def insQ : Query :=
  ⟨[(1, .int), (2, .str), (3, .str), (4, .int)], [.sub (.add (v 4) (v 1)) (c 1), v 2, v 3],
   .conj (.argRel 0 [v 1, v 2, v 3]) (.rel (.pre 71) [v 4])⟩

/-- New `Nxt`: `{(n + m) : [m := Σ_{p,k,x}[1 : ARG_0(p,k,x)]] Nxt(n)}`. -/
def nxtQ : Query :=
  ⟨[(4, .int)], [.add (v 4) (v 20)],
   .letSum 20 [(1, .int), (2, .str), (3, .str)] (c 1) (.argRel 0 [v 1, v 2, v 3]) (.rel (.pre 71) [v 4])⟩

/-- Returned offsets, in position order (`sort(0)` on the position column). -/
def outQ : Query :=
  ⟨[(1, .int), (4, .int)], [v 1, .sub (.add (v 4) (v 1)) (c 1)],
   .conj (.ex 2 .str (.ex 3 .str (.argRel 0 [v 1, v 2, v 3]))) (.rel (.pre 71) [v 4])⟩

def sameSet (A B : List (List Val)) : Bool := A.all (B.contains ·) && B.all (A.contains ·)

def b3 : Params := batch [(1, ka, vz), (2, kb, vx), (3, ka, vy)]

theorem shape_ok : eval id wfSeq S b3 = true := by decide +kernel
theorem shape_gap : eval id wfSeq S (batch [(1, ka, vz), (3, kb, vx)]) = false := by decide +kernel
theorem shape_zero : eval id wfSeq S (batch [(0, ka, vz), (1, kb, vx)]) = false := by decide +kernel
theorem shape_dup : eval id wfSeq S (batch [(1, ka, vz), (1, kb, vx)]) = false := by decide +kernel
theorem shape_empty : eval id wfSeq S (batch []) = true := by decide +kernel

/-- Three records at offsets 5, 6, 7, one invocation, so one commit (atomic batch). -/
theorem ins_b3 :
    sameSet (evalQ id insQ S b3)
      [[.int 5, .str ka, .str vz], [.int 6, .str kb, .str vx], [.int 7, .str ka, .str vy]] = true := by
  decide +kernel
theorem nxt_b3 : evalQ id nxtQ S b3 = [[.int 8]] := by decide +kernel
theorem out_b3 :
    sameSet (evalQ id outQ S b3) [[.int 1, .int 5], [.int 2, .int 6], [.int 3, .int 7]] = true := by
  decide +kernel
/-- The empty batch inserts nothing and leaves `next` at 5. -/
theorem ins_empty : evalQ id insQ S (batch []) = [] := by decide +kernel
theorem nxt_empty : evalQ id nxtQ S (batch []) = [[.int 5]] := by decide +kernel

#print axioms shape_ok
#print axioms shape_gap
#print axioms shape_zero
#print axioms shape_dup
#print axioms shape_empty
#print axioms ins_b3
#print axioms nxt_b3
#print axioms out_b3
#print axioms ins_empty
#print axioms nxt_empty

end Quintessence.Validation.RegC5.R2.PA3
