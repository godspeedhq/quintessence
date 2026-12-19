import Quintessence.C6.Coop6
import Quintessence.C5.Persist5
import Quintessence.C6.PTr6Inv

/-!
# M6-6 (C6-P(iv), (v)), piece 9: MC-T26(a) on Core6, and the `cow`/`redo` instances

Status: **Machine-checked** (instantiation). Spec: C-6.5 §0.7 C6-P (iv), (v).

The machine is `tsys5 (L6K H)`, which is Core6 with the fuel cost `E₆^{64}` (`Coop6.L6K`). C-5's
`Persist5` is generic in the logic, so:

* **`persist_safe6`** (**MC-T26(a)**, C-4.12 `SysReach`): every state a correct backend recovers is
  reachable in Core6.
* **`persist_cow_instance6`**, **`persist_redo_instance6`** (**C6-P(v)**, durable classes only):
  C-5's copy-on-write and redo-log backends are `Correct` under `fmReorder`, and their reachable
  states are exactly Core6's.
* **`trace_reachable6`** (**MC-T26(a)** on `TraceC6`): for any backend that is `Correct` and meets
  SC-1m, every state on the current lineage of every reachable configuration, including each state
  a recovery resumes at, is reachable in Core6.
-/

set_option linter.unusedVariables false

namespace Quintessence.C6.P

open Quintessence.Persistence
open Quintessence.C5
open Quintessence.C5.Persist5
open Quintessence.C6.Coop

variable (H : Quintessence.C43.Str → Quintessence.C43.Str)

/-- **MC-T26(a)** on Core6 (C-4.12 `SysReach`). -/
theorem persist_safe6 {V : Type} {fm : FailureModel V} {M : Mechanism (State Formula6 Query6) V} {d₀ : Img V}
    (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : State Formula6 Query6} (h : SysReach (tsys5 (L6K H)) fm M d₀ genesis d σ) :
    Reachable (L6K H) σ ∧ M.recover d = some σ ∧ M.clean d :=
  persist_safe5 (L := L6K H) hC h0c h0r h

/-- **C6-P(v)**, copy-on-write, durable classes. -/
theorem persist_cow_instance6 :
    Correct (fmReorder _) (cowSt5 (Fm := Formula6) (Qm := Query6)) ∧
      FlushCanSucceed (fmReorder (CBlk (Blk5 Formula6 Query6))) ∧
      (cowSt5 (Fm := Formula6) (Qm := Query6)).clean cowInit5 ∧
      (cowSt5 (Fm := Formula6) (Qm := Query6)).recover cowInit5 = some genesis ∧
      ∀ σ, (∃ d, SysReach (tsys5 (L6K H)) (fmReorder _) cowSt5 cowInit5 genesis d σ) ↔ Reachable (L6K H) σ :=
  persist_cow_instance5 (L6K H)

/-- **C6-P(v)**, redo log, durable classes. -/
theorem persist_redo_instance6 :
    Correct (fmReorder _) (redoSt5 (Fm := Formula6) (Qm := Query6)) ∧
      FlushCanSucceed (fmReorder (RBlk (Blk5 Formula6 Query6))) ∧
      (redoSt5 (Fm := Formula6) (Qm := Query6)).clean redoInit5 ∧
      (redoSt5 (Fm := Formula6) (Qm := Query6)).recover redoInit5 = some genesis ∧
      ∀ σ, (∃ d, SysReach (tsys5 (L6K H)) (fmReorder _) redoSt5 redoInit5 genesis d σ) ↔ Reachable (L6K H) σ :=
  persist_redo_instance5 (L6K H)

/-- **MC-T26(a) on `TraceC6`.** -/
theorem trace_reachable6 {V : Type} {fm : FailureModel V} {M : DMech (State Formula6 Query6) V}
    {cls : (tsys5 (L6K H)).Tx → CP} (hC : Correct fm M.toMechanism)
    (hP : PrefixAtomic6 fm M (DelOk (T := tsys5 (L6K H)) cls)) (hfull : ∀ d p, fm.crashes d p (applyW d p))
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some (0, genesis))
    {c : Cfg (State Formula6 Query6) V} (hr : Exe (T := tsys5 (L6K H)) fm M cls (cfg0 d₀ genesis) c) :
    ∀ x ∈ c.hist, Reachable (L6K H) x := fun x hx =>
  (committed_iff_reachable5 (L := L6K H) x).1 ((trace_inv6 hC hP hfull h0c h0r hr).comm x hx)

end Quintessence.C6.P
