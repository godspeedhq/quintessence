import Quintessence.C6.PInst6

/-!
# F-87: the `cow` and `redo` instances lifted to `DMech` (indexed states)

Status: **Machine-checked.** Spec: C-6.6 §1.0F6 F-87 and Δ-P7 (v).

`TraceC6` runs over a `DMech`, a backend over **indexed** states `Nat × σ`. The C-5 backends
`cowSt5`/`redoSt5` are over states only. The lift prepends the index as one more block
(`enc6 (i, σ) = inr i :: enc5 σ`) and transports `cow`/`redo` along it with C-4.4's
`correct_comap`. The delayed program is empty: these are durable-class instances.

* `cowD6_correct`, `redoD6_correct`: `Correct fmReorder` and SC-1m for the durable classes
  (`prefixAtomic_none6`), with initial images recovering `(0, genesis)`.
* **`trace_reachable_cow6`**, **`trace_reachable_redo6`**: MC-T26(a) on `TraceC6` for these concrete
  backends on Core6, for every class map whose classes are all `(durable, durable)`.
-/

set_option linter.unusedVariables false

namespace Quintessence.C6.P

open Quintessence.Persistence
open Quintessence.C5
open Quintessence.C5.Persist5
open Quintessence.C6.Coop

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- The indexed encoding. -/
def enc6 (x : Nat × State Fm Qm) : List (Blk5 Fm Qm) := .inr x.1 :: enc5 x.2

/-- Its partial inverse. -/
def dec6 : List (Blk5 Fm Qm) → Option (Nat × State Fm Qm)
  | .inr i :: l => (dec5 l).map (fun σ => (i, σ))
  | _ => none

theorem dec6_enc6 (x : Nat × State Fm Qm) : dec6 (enc6 x) = some x := by
  simp [enc6, dec6, dec5_enc5]

/-- SC-1m holds vacuously for every backend when no step is delayed. -/
theorem prefixAtomic_none6 {S V : Type} {fm : FailureModel V} (hc : CrashSubset fm) (M : DMech S V)
    {Ok : S → S → Prop} (hno : ∀ s s', ¬ Ok s s') : PrefixAtomic6 fm M Ok := by
  have hP := prefixAtomic_durable6 hc M
  have conv : ∀ s ss, SChain Ok s ss → SChain (fun _ _ => False) s ss := by
    intro s ss h; cases ss with
    | nil => trivial
    | cons s' ss => exact absurd h.1 (hno _ _)
  exact ⟨fun d i s ss hcl hr hch => hP.power d i s ss hcl hr (conv _ _ hch),
    fun d i s ss hcl hr hch => hP.flush d i s ss hcl hr (conv _ _ hch),
    fun d i s ss hcl hr hch => hP.proc d i s ss hcl hr (conv _ _ hch)⟩

/-- `cow` over indexed C-5 states, durable classes. -/
def cowD6 : DMech (State Fm Qm) (CBlk (Blk5 Fm Qm)) :=
  { (cow (B := Blk5 Fm Qm)).comap enc6 dec6 with progD := fun _ _ => [] }

/-- `redo` over indexed C-5 states, durable classes. -/
def redoD6 : DMech (State Fm Qm) (RBlk (Blk5 Fm Qm)) :=
  { (redo (B := Blk5 Fm Qm)).comap enc6 dec6 with progD := fun _ _ => [] }

def cowInit6 : Img (CBlk (Blk5 Fm Qm)) :=
  upd (applyW junkC5 (cowPages junkC5 (enc6 ((0, genesis) : Nat × State Fm Qm)))) 0
    (.root (!activeSlot (junkC5 (Fm := Fm) (Qm := Qm))) (enc6 ((0, genesis) : Nat × State Fm Qm)).length)

def redoInit6 : Img (RBlk (Blk5 Fm Qm)) :=
  upd (applyW junkR5 (ckptE (enc6 ((0, genesis) : Nat × State Fm Qm)))) 0 .clear

theorem fullReorder {V : Type} : ∀ (d : Img V) p, (fmReorder V).crashes d p (applyW d p) :=
  fun d p => ⟨p, fun _ h => h, rfl⟩

theorem cowD6_correct :
    Correct (fmReorder _) (cowD6 (Fm := Fm) (Qm := Qm)).toMechanism ∧
      (cowD6 (Fm := Fm) (Qm := Qm)).clean cowInit6 ∧
      (cowD6 (Fm := Fm) (Qm := Qm)).recover cowInit6 = some (0, genesis) :=
  ⟨correct_comap dec6_enc6 (cow_correct (fmReorder_honest _) (fmReorder_subset _)), trivial, by
    show (cowRecover (cowInit6 (Fm := Fm) (Qm := Qm))).bind (dec6 (Fm := Fm) (Qm := Qm)) = some (0, genesis)
    rw [cowInit6, cow_published]; exact dec6_enc6 ((0, genesis) : Nat × State Fm Qm)⟩

theorem redoD6_correct :
    Correct (fmReorder _) (redoD6 (Fm := Fm) (Qm := Qm)).toMechanism ∧
      (redoD6 (Fm := Fm) (Qm := Qm)).clean redoInit6 ∧
      (redoD6 (Fm := Fm) (Qm := Qm)).recover redoInit6 = some (0, genesis) :=
  ⟨correct_comap dec6_enc6 (redo_correct (fmReorder_honest _) (fmReorder_subset _)),
    (redo_home_written junkR5 (enc6 ((0, genesis) : Nat × State Fm Qm))).2, by
    show (redoRecover (redoInit6 (Fm := Fm) (Qm := Qm))).bind (dec6 (Fm := Fm) (Qm := Qm)) = some (0, genesis)
    rw [redoInit6, (redo_home_written junkR5 (enc6 ((0, genesis) : Nat × State Fm Qm))).1]; exact dec6_enc6 ((0, genesis) : Nat × State Fm Qm)⟩

variable (H : Quintessence.C43.Str → Quintessence.C43.Str)

theorem delOk_none {cls : (tsys5 (L6K H)).Tx → CP} (hd : ∀ t, cls t = durCP) :
    ∀ s s', ¬ DelOk (T := tsys5 (L6K H)) cls s s' := fun _ _ ⟨t, _, _, h⟩ => h (hd t)

/-- **MC-T26(a) on `TraceC6`, copy-on-write on Core6** (durable classes). -/
theorem trace_reachable_cow6 {cls : (tsys5 (L6K H)).Tx → CP} (hd : ∀ t, cls t = durCP)
    {c : Cfg (State Formula6 Query6) (CBlk (Blk5 Formula6 Query6))}
    (hr : Exe (T := tsys5 (L6K H)) (fmReorder _) cowD6 cls (cfg0 cowInit6 genesis) c) :
    ∀ x ∈ c.hist, Reachable (L6K H) x :=
  trace_reachable6 H cowD6_correct.1 (prefixAtomic_none6 (fmReorder_subset _) _ (delOk_none H hd))
    fullReorder cowD6_correct.2.1 cowD6_correct.2.2 hr

/-- **MC-T26(a) on `TraceC6`, redo log on Core6** (durable classes). -/
theorem trace_reachable_redo6 {cls : (tsys5 (L6K H)).Tx → CP} (hd : ∀ t, cls t = durCP)
    {c : Cfg (State Formula6 Query6) (RBlk (Blk5 Formula6 Query6))}
    (hr : Exe (T := tsys5 (L6K H)) (fmReorder _) redoD6 cls (cfg0 redoInit6 genesis) c) :
    ∀ x ∈ c.hist, Reachable (L6K H) x :=
  trace_reachable6 H redoD6_correct.1 (prefixAtomic_none6 (fmReorder_subset _) _ (delOk_none H hd))
    fullReorder redoD6_correct.2.1 redoD6_correct.2.2 hr

end Quintessence.C6.P
