import Quintessence.C6.Probe6

/-!
# F-74: a bounded check of `probe6` on the shape behind the V3-C5 figure

Status: **Machine-checked on stated finite instances** (`decide +kernel` on `probeQU6`). Spec: C-6.7
Δ-K8 (Fix 108); C6-G1′ (`research/experiments/C6-G1p/RESULT.md` §5.2: the presented `get`'s
LET-Σ enumerates the free base sequence `sb` over the whole of `D_Int`, and each enumerated value
probes the device head `E` once, charging `max(1, merges(k))`; F1 = `8·|D_Int| + 2`).

The presented `get` itself is not evaluated (the C5 evaluator needed 7.6 GB for it). Instead this
file checks the mechanism on the smallest query with that shape:

  `{sb : Int | [m := Σ_{s:Int} s : E(0, s) ∧ sb < s] (m = m)}`, with `E` a device head (`𝔅 = {1}`).

LET-Σ enumerates `sb` over `D_Int`; for each value it probes `E(0, s)` once (`s` is bare and unbound,
so one probe), matching the 3 tuples with key 0. So `probe_𝔅 = 3·|D_Int|`:
* `probe_q4`: `D_Int = {0, 1, 2, 3}`, probe 12;
* `probe_q5`: one more stored integer (a tuple with key 1, so the matches for key 0 are unchanged),
  `D_Int = {0, 1, 2, 3, 7}`, probe 15: linear growth in `|D_Int|` at a fixed match count, the
  term C6-G1′ found binding;
* `probe_q4_undeclared`: with `E` not declared (`𝔅 = {2}`), probe 0.
-/

namespace Quintessence.C6.ProbeVec

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5 (Params)
open Quintessence.C6

def P0 : Params := ⟨[], [], [], .prin 0, none⟩

/-- `{sb : Int | [m := Σ_{s:Int} s : E(0, s) ∧ sb < s] (m = m)}` with `E = .pre 1`, `sb = 9`, `s = 1`,
`m = 5`. -/
def qGet : Query6 :=
  ⟨[(9, .int)], [.var 9],
    .letSum 5 [(1, .int)] (.var 1)
      (.conj (.rel (.pre 1) [.const (.int 0), .var 1]) (.lt (.var 9) (.var 1)))
      (.eq (.var 5) (.var 5))⟩

def S4 : Struct := fun r => match r with
  | .pre 1 => [[.int 0, .int 1], [.int 0, .int 2], [.int 0, .int 3]]
  | _ => []

def S5 : Struct := fun r => match r with
  | .pre 1 => [[.int 0, .int 1], [.int 0, .int 2], [.int 0, .int 3], [.int 1, .int 7]]
  | _ => []

theorem probe_q4 : probeQU6 [1] 64 id qGet S4 P0 = 12 := by decide +kernel

theorem probe_q5 : probeQU6 [1] 64 id qGet S5 P0 = 15 := by decide +kernel

theorem probe_q4_undeclared : probeQU6 [2] 64 id qGet S4 P0 = 0 := by decide +kernel

end Quintessence.C6.ProbeVec
