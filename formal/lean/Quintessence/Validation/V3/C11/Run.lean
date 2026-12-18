import Quintessence.C5.L5

/-!
# V3-C11: the `read` (visible view), `durable` and fsync-report queries, evaluated by the C-5 machine's L₅ evaluator

Status: **Machine-checked** by kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ`
(C5 model; C-5.6 §1.0F) on hand-written structures: the template's `V_K` content at steps 4–7 of
the example run (`validation/results/round3/V3-C11.md` §2). Nothing is installed or invoked; this
checks the observers and the fsync report guard **as written in L₅**. It does not check A0–A5.

Heads (numbers arbitrary): `40 = Disk(p:Int, c:Str)`, `41 = Cache(p:Int, c:Str, dirty:Bool)`,
`42 = Err(e:Int)` (the file's errseq), `43 = Seen(fd:Int, e:Int)`.
Contents: OLD = `[79]`, NEW = `[78]`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.V3.C11.Run

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def OLD : Str := [79]
def NEW : Str := [78]

/-- Step 4, before `fsync(fd1)` reports: NEW cached clean over OLD on disk; errseq 1;
`seen[fd1] = 0`, `seen[fd2] = 1` (P1). -/
def S4 : Struct
  | .pre 40 => [[.int 0, .str OLD]]
  | .pre 41 => [[.int 0, .str NEW, .bool false]]
  | .pre 42 => [[.int 1]]
  | .pre 43 => [[.int 1, .int 0], [.int 2, .int 1]]
  | _ => []

/-- After `fsync(fd1)` → EIO: `seen[fd1] = 1`. -/
def S4b : Struct
  | .pre 43 => [[.int 1, .int 1], [.int 2, .int 1]]
  | r => S4 r

/-- Step 6 (`evict(p)`) and step 7 (`crash()`): no cache fact. -/
def S6 : Struct
  | .pre 41 => []
  | r => S4b r

/-- `read($0)`: the cached content if cached, else the disk content. -/
def readQ : Query :=
  ⟨[(0, .str)], [.var 0],
    .disj (.ex 1 .bool (.rel (.pre 41) [.arg 0, .var 0, .var 1]))
      (.conj (.rel (.pre 40) [.arg 0, .var 0])
        (.neg (.ex 2 .str (.ex 1 .bool (.rel (.pre 41) [.arg 0, .var 2, .var 1])))))⟩

/-- `durable($0)`: the disk content. -/
def durQ : Query := ⟨[(0, .str)], [.var 0], .rel (.pre 40) [.arg 0, .var 0]⟩

/-- fsync's report guard for fd `$0`: `∃e s. Err(e) ∧ Seen($0, s) ∧ s < e` (EIO iff nonempty). -/
def eioQ : Query :=
  ⟨[], [.const (.bool true)],
    .ex 1 .int (.ex 2 .int (.conj (.rel (.pre 42) [.var 1])
      (.conj (.rel (.pre 43) [.arg 0, .var 2]) (.lt (.var 2) (.var 1)))))⟩

def P1 (n : Int) : Params := ⟨[.atom (.int n)], [], [], .prin 0, none⟩

def rd (S : Struct) (p : Int) := evalQ id readQ S (P1 p)
def dur (S : Struct) (p : Int) := evalQ id durQ S (P1 p)
def eio (S : Struct) (fd : Int) := evalQ id eioQ S (P1 fd)

/-- Step 4: `fsync(fd2)` → Ok, `fsync(fd1)` → EIO, then `fsync(fd1)` → Ok. -/
theorem ex_step4 : eio S4 2 = [] ∧ eio S4 1 = [[.bool true]] ∧ eio S4b 1 = [] := by
  decide +kernel

/-- Step 5: `read` → NEW, while the durable view is OLD (both views, obligation 1). -/
theorem ex_step5 : rd S4b 0 = [[.str NEW]] ∧ dur S4b 0 = [[.str OLD]] := by
  decide +kernel

/-- Steps 6–7: after eviction or a crash, `read` → OLD. -/
theorem ex_step67 : rd S6 0 = [[.str OLD]] := by
  decide +kernel

#print axioms ex_step4
#print axioms ex_step5
#print axioms ex_step67

end Quintessence.Validation.V3.C11.Run
