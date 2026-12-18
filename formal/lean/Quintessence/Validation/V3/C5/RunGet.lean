import Quintessence.C5.L5

/-!
# V3-C5: the LSM `get` observer (point reads, current and pinned), evaluated by the C-5 machine's L₅ evaluator

Status: reduced companion of `Run.lean` (whose check, which also evaluates the iterator query,
was stopped by the watchdog for low free RAM and is **not machine-checked**). This file keeps
only point reads. **Machine-checked** by kernel evaluation (`decide`) of `Quintessence.C5.evalQ` (C5
model; C-5.6 §1.0F) on hand-written structures that are the template's `V_K` content after the
steps of the example run (`validation/results/round3/V3-C5.md` §2). Nothing is installed or
invoked; this checks that the read path **written in L₅** (newest base, range tombstones, merge
operands summed by LET-Σ, snapshot cut-off) gives the challenge's answers. It does not check
A0–A5, compaction programs or crash handling.

Heads (numbers arbitrary): `20 = E(k:Str, s:Int, kind:Str, v:Int)` (one fact per entry, any
run: the run/level is a further column of the full template and is ignored by reads) and
`21 = RT(lo:Str, hi:Str, s:Int)` (range tombstone over `[lo, hi)`).

`get(k)` at snapshot `p` (`$0 = k`, `$1 = p`; `p` is the current sequence for a plain `get`, the
pinned one for an iterator). Output variables `sb` (base seq, 0 if none) and `v`:
```
{ v + m : [m := Σ_{s,d}[d : E(k,s,"merge",d) ∧ sb < s ∧ s ≤ p]]
          [n := Σ_{s,d}[1 : E(k,s,"merge",d) ∧ sb < s ∧ s ≤ p]]
          Newest(sb) ∧ (E(k,sb,"put",v) ∨ (¬∃v′. E(k,sb,"put",v′)) ∧ v = 0 ∧ 0 < n) }
```
where `Base(t)` is "a Put or Del of `k` at `t`, or a range tombstone covering `k` at `t`", with
`t ≤ p`, and `Newest(sb)` is "`Base(sb)`, or `sb = 0` and no base exists; and no base is newer".
The empty answer is `⊥`. The merge operator is integer addition (LET-Σ). For a general operator
see V3-C5.md §1 (operator class).
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.V3.C5.RunGet

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def kA : Str := [97]
def kB : Str := [98]
def kC : Str := [99]
def kZ : Str := [122]
def sPut : Str := [112, 117, 116]
def sDel : Str := [100, 101, 108]
def sMrg : Str := [109, 114, 103]

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)
def cS (s : Str) : Term := .const (.str s)
def cI (i : Int) : Term := .const (.int i)

/-- `Base(t)` for key term `k`, at most snapshot `p`. Bound variables 20–24. -/
def base (k p t : Term) : Formula :=
  .conj (le t p)
    (.disj (.ex 20 .str (.ex 21 .int (.conj (.rel (.pre 20) [k, t, .var 20, .var 21])
              (.disj (.eq (.var 20) (cS sPut)) (.eq (.var 20) (cS sDel))))))
           (.ex 22 .str (.ex 23 .str (.conj (.rel (.pre 21) [.var 22, .var 23, t])
              (.conj (le (.var 22) k) (.lt k (.var 23)))))))

/-- `Newest(sb)` with `sb = var 0`. -/
def newest (k p : Term) : Formula :=
  .conj (.disj (base k p (.var 0)) (.conj (.eq (.var 0) (cI 0)) (.neg (.ex 24 .int (base k p (.var 24))))))
    (.neg (.ex 24 .int (.conj (base k p (.var 24)) (.lt (.var 0) (.var 24)))))

/-- Merges of `k` above `sb`, up to `p` (bound variables 2, 3). -/
def above (k p : Term) : Formula :=
  .conj (.rel (.pre 20) [k, .var 2, cS sMrg, .var 3]) (.conj (.lt (.var 0) (.var 2)) (le (.var 2) p))

/-- The value body; output variables `sb = 0`, `v = 1`; lets `m = 10`, `n = 11`. -/
def valBody (k p : Term) : Formula :=
  .letSum 10 [(2, .int), (3, .int)] (.var 3) (above k p)
    (.letSum 11 [(2, .int), (3, .int)] (cI 1) (above k p)
      (.conj (newest k p)
        (.disj (.rel (.pre 20) [k, .var 0, cS sPut, .var 1])
          (.conj (.neg (.ex 25 .int (.rel (.pre 20) [k, .var 0, cS sPut, .var 25])))
            (.conj (.eq (.var 1) (cI 0)) (.lt (cI 0) (.var 11)))))))

/-- `get($0)` at snapshot `$1`. -/
def getQ : Query := ⟨[(0, .int), (1, .int)], [.add (.var 1) (.var 10)], valBody (.arg 0) (.arg 1)⟩

/-! Template contents after the example's steps. -/

def e1 : List Val := [.str kA, .int 1, .str sPut, .int 1]
def e2 : List Val := [.str kA, .int 2, .str sMrg, .int 2]
def e4 : List Val := [.str kB, .int 4, .str sPut, .int 5]
def e5 : List Val := [.str kA, .int 5, .str sMrg, .int 3]
def e6 : List Val := [.str kA, .int 6, .str sPut, .int 100]
def rt3 : List Val := [.str kA, .str kC, .int 3]

def mk (es rts : List (List Val)) : Struct
  | .pre 20 => es
  | .pre 21 => rts
  | _ => []

def st2 := mk [e1, e2] []
def st3 := mk [e1, e2] [rt3]
def st4 := mk [e1, e2, e4] [rt3]
def st5 := mk [e1, e2, e4, e5] [rt3]
def st6 := mk [e1, e2, e4, e5, e6] [rt3]
/-- After step 8 (full compaction with I closed): entries 1, 2, 3, 5 dropped. -/
def st8 := mk [e4, e6] []

def get (S : Struct) (k : Str) (p : Int) : List (List Val) :=
  evalQ id getQ S ⟨[.atom (.str k), .atom (.int p)], [], [], .prin 0, none⟩


/-- Step 1: `get(a) = 3` (put 1, merge +2). -/
theorem ex_step1 : get st2 kA 2 = [[.int 3]] := by decide +kernel
/-- Step 3: after `delete_range(a, c)`, `get(a) = ⊥` (the empty answer). -/
theorem ex_step3 : get st3 kA 3 = [] := by decide +kernel
/-- Step 4: `get(b) = 5`, because seq 4 > 3. -/
theorem ex_step4 : get st4 kB 4 = [[.int 5]] := by decide +kernel
/-- Step 5: `get(a) = 3` (⊥ + 3). -/
theorem ex_step5 : get st5 kA 5 = [[.int 3]] := by decide +kernel
/-- Step 7: after `put(a, 100)`, a read pinned at 5 (iterator I) still gives `a = 3`, `b = 5`;
`get(a) = 100`. -/
theorem ex_step7_pinned : get st6 kA 5 = [[.int 3]] ∧ get st6 kB 5 = [[.int 5]] := by decide +kernel
theorem ex_step7_get : get st6 kA 6 = [[.int 100]] := by decide +kernel
/-- Step 8: after full compaction the reads are unchanged. -/
theorem ex_step8 : get st8 kA 6 = [[.int 100]] ∧ get st8 kB 6 = [[.int 5]] := by decide +kernel

end Quintessence.Validation.V3.C5.RunGet
