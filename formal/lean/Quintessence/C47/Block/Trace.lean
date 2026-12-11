import Quintessence.C45.Persist

/-!
# `trace_sysReach` and `serial_D2_eq` (F-019)

Status: **Machine-checked** (C-4.7 §4.3 item 20′, row C-16.4-TRACE; MC-T26(h′); R7 T2,
R7 §4.3 / Y14).

* **`trace_sysReach`** (blocking, Y14): for every `Correct` backend, every
  configuration `(d, σ_n :: …, a)` of F-014's serial trace model `Trace` projects to the
  `SysReach` configuration `(d, σ_n)`, with the same image and state. So the release
  bullets (proved on `Trace`) and the device bullets (proved on `SysReach`) of FS-16.4
  are about one system. The hypothesis `Correct` is needed for this form: `Trace`
  keeps `σ_n` as the head after a crash whose recovery is not `t`'s post-state, while
  `SysReach` resumes at the recovered state; `Correct` makes the two equal.
  `trace_sysReach_full` packages the projection with `serial_D2`.
* **`TraceE E`**: the serial trace model up to an equivalence `E` (R7 T2 edit (a)).
  A crash extends the ghost sequence iff the recovered state `r` satisfies
  `E r (apply t s)`, and the sequence resumes **at `r`** (the state the
  implementation recovered), so every configuration projects to `SysReach`
  **unconditionally** (`traceE_sysReach`).
* **`serial_D2E`** (generic) and **`serial_D2_eq`** (Model-C4.5, `E = StEq`): for every
  `CorrectEq` backend, every `TraceE StEq` configuration is clean, recovers a state
  set-equal to the head of the ghost sequence, the head is set-equal to a reachable
  state, and the largest released index `a` is at most `n`. Route: `crash_eventE`,
  `tsys5_respects`.
* **`trace_traceE`**: for a `Correct` backend every `Trace` configuration is a
  `TraceE Eq` configuration (the new model generalises F-014's).
* Non-vacuity: `serial_D2_eq_nonvacuous`, a `TraceE StEq` configuration of
  copy-on-write under FM-R with a released `ok` (`a = 1`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C47.Block

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.Persistence
open Quintessence.C45.Persist
open Quintessence.C45 (Step Steps Reachable)

section General
open Classical
variable {T : TSys} {V : Type} {fm : FailureModel V} {M : Mechanism T.State V} {d₀ : Img V} {s₀ : T.State}

/-- **`trace_sysReach`** (C-4.7 Y14, row C-16.4-TRACE): for a `Correct` backend, every
`Trace` configuration projects to a `SysReach` configuration with the same image and
the head of the ghost sequence as its state. -/
theorem trace_sysReach (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀)
    {d : Img V} {hist : List T.State} {a : Nat} (h : Trace fm M d₀ s₀ d hist a) :
    ∃ s rest, hist = s :: rest ∧ SysReach T fm M d₀ s₀ d s := by
  induction h with
  | init => exact ⟨s₀, [], rfl, .init⟩
  | commit rel _ ha hx ih =>
    obtain ⟨s', rest, he, hs⟩ := ih
    cases he
    exact ⟨_, _, rfl, .commit hs ha hx⟩
  | release _ ih => exact ih
  | @crash d s h' a t k img e dev r rel htr ha hrel hcr hi hx hrr ih =>
    obtain ⟨s', rest, he, hs⟩ := ih
    cases he
    have hsys : SysReach T fm M d₀ s₀ dev.dur r := .crash hs ha hcr hi hx hrr
    obtain ⟨s2, rest2, he2, _, hr2, _⟩ :=
      serial_D2 fm M d₀ s₀ hC h0c h0r (Trace.crash rel htr ha hrel hcr hi hx hrr)
    rw [hrr] at hr2
    cases hr2
    exact ⟨_, _, he2, hsys⟩
  | @idleCrash d s h' a k img e dev r htr hcr hi hx hrr ih =>
    obtain ⟨s', rest, he, hs⟩ := ih
    cases he
    have hsys : SysReach T fm M d₀ s₀ dev.dur r := .idleCrash hs hcr hi hx hrr
    obtain ⟨s2, rest2, he2, _, hr2, _⟩ :=
      serial_D2 fm M d₀ s₀ hC h0c h0r (Trace.idleCrash htr hcr hi hx hrr)
    rw [hrr] at hr2
    cases hr2
    exact ⟨_, _, he2, hsys⟩

/-- `trace_sysReach` with `serial_D2`: the projected configuration is the one whose
image recovers exactly the head, and `a ≤ n`. -/
theorem trace_sysReach_full (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀)
    {d : Img V} {hist : List T.State} {a : Nat} (h : Trace fm M d₀ s₀ d hist a) :
    ∃ s rest, hist = s :: rest ∧ SysReach T fm M d₀ s₀ d s ∧ M.clean d ∧ M.recover d = some s ∧
      T.Committed s₀ s ∧ a ≤ rest.length := by
  obtain ⟨s, rest, he, hs⟩ := trace_sysReach hC h0c h0r h
  obtain ⟨s', rest', he', h1, h2, h3, h4⟩ := serial_D2 fm M d₀ s₀ hC h0c h0r h
  rw [he] at he'
  cases he'
  exact ⟨s, rest, he, hs, h1, h2, h3, h4⟩

end General

section TraceEDef
open Classical
variable {T : TSys} {V : Type}

/-- **The serial trace model up to `E`** (R7 T2 edit (a)). As `Trace`, except that a
crash extends the ghost sequence iff the recovered state `r` is `E`-equivalent to the
commit's post-state, and the sequence then continues at `r`; idle crashes also
continue at `r`. -/
inductive TraceE (E : T.State → T.State → Prop) (fm : FailureModel V) (M : Mechanism T.State V)
    (d₀ : Img V) (s₀ : T.State) : Img V → List T.State → Nat → Prop
  | init : TraceE E fm M d₀ s₀ d₀ [s₀] 0
  | commit {d : Img V} {s : T.State} {h : List T.State} {a : Nat} {t : T.Tx} {dev : Dev V} (rel : Bool) :
      TraceE E fm M d₀ s₀ d (s :: h) a → T.Admissible t s → Exec fm ⟨d, []⟩ (M.prog d (T.apply t s)) dev →
      TraceE E fm M d₀ s₀ dev.dur (T.apply t s :: s :: h) (if rel then h.length + 1 else a)
  | release {d : Img V} {s : T.State} {h : List T.State} {a : Nat} :
      TraceE E fm M d₀ s₀ d (s :: h) a → TraceE E fm M d₀ s₀ d (s :: h) h.length
  | crash {d : Img V} {s : T.State} {h : List T.State} {a : Nat} {t : T.Tx} {k : Nat} {img e : Img V}
      {dev : Dev V} {r : T.State} (rel : Bool) :
      TraceE E fm M d₀ s₀ d (s :: h) a → T.Admissible t s → (rel = true → M.ackAt d (T.apply t s) ≤ k) →
      CrashAfter fm d (M.prog d (T.apply t s)) k img → Interrupted fm M img e →
      Exec fm ⟨e, []⟩ (M.repair e) dev → M.recover dev.dur = some r →
      TraceE E fm M d₀ s₀ dev.dur (if E r (T.apply t s) then r :: s :: h else r :: h)
        (if rel then h.length + 1 else a)
  | idleCrash {d : Img V} {s : T.State} {h : List T.State} {a : Nat} {k : Nat} {img e : Img V}
      {dev : Dev V} {r : T.State} :
      TraceE E fm M d₀ s₀ d (s :: h) a → CrashAfter fm d [] k img → Interrupted fm M img e →
      Exec fm ⟨e, []⟩ (M.repair e) dev → M.recover dev.dur = some r → TraceE E fm M d₀ s₀ dev.dur (r :: h) a

end TraceEDef

section General2
open Classical
variable {T : TSys} {V : Type} {fm : FailureModel V} {M : Mechanism T.State V} {d₀ : Img V} {s₀ : T.State}
variable {E : T.State → T.State → Prop}

/-- **`traceE_sysReach`**: every `TraceE` configuration projects to `SysReach`, with no
hypothesis on the backend. -/
theorem traceE_sysReach {d : Img V} {hist : List T.State} {a : Nat}
    (h : TraceE E fm M d₀ s₀ d hist a) : ∃ s rest, hist = s :: rest ∧ SysReach T fm M d₀ s₀ d s := by
  induction h with
  | init => exact ⟨s₀, [], rfl, .init⟩
  | commit rel _ ha hx ih =>
    obtain ⟨s', rest, he, hs⟩ := ih
    cases he
    exact ⟨_, _, rfl, .commit hs ha hx⟩
  | release _ ih => exact ih
  | @crash d s h' a t k img e dev r rel _ ha _ hcr hi hx hrr ih =>
    obtain ⟨s', rest, he, hs⟩ := ih
    cases he
    have hsys : SysReach T fm M d₀ s₀ dev.dur r := .crash hs ha hcr hi hx hrr
    split
    · exact ⟨_, _, rfl, hsys⟩
    · exact ⟨_, _, rfl, hsys⟩
  | idleCrash _ hcr hi hx hrr ih =>
    obtain ⟨s', rest, he, hs⟩ := ih
    cases he
    exact ⟨_, _, rfl, .idleCrash hs hcr hi hx hrr⟩

/-- **Index-level D1/D2/D3 up to an equivalence (`serial_D2E`)**: for every
`CorrectE E` backend over a transition system that respects `E`, every `TraceE E`
configuration is clean, its image recovers a state `E`-equivalent to the head σ_n,
σ_n is `E`-equivalent to a committed state, and the largest released index is at most
`n`. -/
theorem serial_D2E (hE : Equivalence E) (hR : Respects T E) (hC : CorrectE E fm M)
    (h0c : M.clean d₀) (h0r : RecE E M d₀ s₀)
    {d : Img V} {hist : List T.State} {a : Nat} (h : TraceE E fm M d₀ s₀ d hist a) :
    ∃ s rest, hist = s :: rest ∧ M.clean d ∧ RecE E M d s ∧ (∃ s₁, E s s₁ ∧ T.Committed s₀ s₁) ∧
      a ≤ rest.length := by
  induction h with
  | init => exact ⟨s₀, [], rfl, h0c, h0r, ⟨s₀, hE.refl _, TSys.committed_refl _⟩, Nat.le_refl _⟩
  | commit rel _ ha hx ih =>
    obtain ⟨s', rest, he, hcl, hrec, ⟨s₁, hss, hc⟩, hle⟩ := ih
    cases he
    obtain ⟨_, h2, h3⟩ := hC.complete _ _ _ _ hcl hrec hx
    refine ⟨_, _, rfl, h2, h3, ⟨_, (hR _ _ _ hss).2 ha, TSys.committed_step hc ((hR _ _ _ hss).1.1 ha)⟩, ?_⟩
    simp only [List.length_cons]
    split <;> omega
  | release _ ih =>
    obtain ⟨s', rest, he, hcl, hrec, hc, hle⟩ := ih
    cases he
    exact ⟨_, _, rfl, hcl, hrec, hc, Nat.le_refl _⟩
  | @crash d s h' a t k img e dev r rel _ ha hrel hcr hi hx hrr ih =>
    obtain ⟨s', rest, he, hcl, hrec, ⟨s₁, hss, hc⟩, hle⟩ := ih
    cases he
    obtain ⟨h1, h2, h3⟩ := crash_eventE hC hcl hrec hcr hi hx
    have hrecr : RecE E M dev.dur r := ⟨r, hrr, hE.refl _⟩
    by_cases hra : E r (T.apply t s)
    · simp only [hra, ↓reduceIte]
      refine ⟨_, _, rfl, h1, hrecr,
        ⟨_, hE.trans hra ((hR _ _ _ hss).2 ha), TSys.committed_step hc ((hR _ _ _ hss).1.1 ha)⟩, ?_⟩
      simp only [List.length_cons]
      split <;> omega
    · simp only [hra, ↓reduceIte]
      have hrs : E r s := by
        rcases h2 with ⟨r', hr', he'⟩ | ⟨r', hr', he'⟩ <;> rw [hrr] at hr' <;> cases hr'
        · exact he'
        · exact absurd he' hra
      refine ⟨_, _, rfl, h1, hrecr, ⟨s₁, hE.trans hrs hss, hc⟩, ?_⟩
      cases rel with
      | false => simpa using hle
      | true =>
        obtain ⟨r', hr', he'⟩ := h3 (hrel rfl)
        rw [hrr] at hr'; cases hr'
        exact absurd he' hra
  | @idleCrash d s h' a k img e dev r _ hcr hi hx hrr ih =>
    obtain ⟨s', rest, he, hcl, hrec, ⟨s₁, hss, hc⟩, hle⟩ := ih
    cases he
    have h1 := hC.idle _ _ _ _ hcl hrec hcr
    obtain ⟨_, h2, ⟨r', hr', he'⟩⟩ := hC.repairCompletes _ _ _ (interrupted_preservesE hC hi h1) hx
    rw [hrr] at hr'; cases hr'
    exact ⟨_, _, rfl, h2, ⟨r, hrr, hE.refl _⟩, ⟨s₁, hE.trans he' hss, hc⟩, hle⟩

/-- **`trace_traceE`**: for a `Correct` backend, every configuration of F-014's
`Trace` is a configuration of `TraceE Eq` (same image, sequence and index). -/
theorem trace_traceE (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀)
    {d : Img V} {hist : List T.State} {a : Nat} (h : Trace fm M d₀ s₀ d hist a) :
    TraceE Eq fm M d₀ s₀ d hist a := by
  induction h with
  | init => exact .init
  | commit rel _ ha hx ih => exact .commit rel ih ha hx
  | release _ ih => exact .release ih
  | @crash d s h' a t k img e dev r rel htr ha hrel hcr hi hx hrr ih =>
    have hn := TraceE.crash (E := Eq) rel ih ha hrel hcr hi hx hrr
    by_cases hra : r = T.apply t s
    · subst hra; simpa using hn
    · obtain ⟨s2, rest2, he2, _, hr2, _⟩ :=
        serial_D2 fm M d₀ s₀ hC h0c h0r (Trace.crash rel htr ha hrel hcr hi hx hrr)
      simp only [hra, ↓reduceIte] at he2
      cases he2
      rw [hrr] at hr2; cases hr2
      simp only [hra, ↓reduceIte] at hn ⊢
      exact hn
  | @idleCrash d s h' a k img e dev r htr hcr hi hx hrr ih =>
    have hn := TraceE.idleCrash (E := Eq) ih hcr hi hx hrr
    obtain ⟨s2, rest2, he2, _, hr2, _⟩ :=
      serial_D2 fm M d₀ s₀ hC h0c h0r (Trace.idleCrash htr hcr hi hx hrr)
    cases he2
    rw [hrr] at hr2; cases hr2
    exact hn

end General2

/-! ## Model-C4.5 instance -/

section C45
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(h′) `serial_D2_eq`** (C-4.7 Y2, R7 T2 edit (a)): index-level D1/D2/D3 for
serial implementations over every **admissible** (`CorrectEq`) backend, on the trace
model `TraceE StEq`. -/
theorem serial_D2_eq (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat} (h : TraceE (T := tsys5) StEq fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach tsys5 fm M d₀ genesis d σ ∧ M.clean d ∧ RecE StEq M d σ ∧
      (∃ σ₁, StEq σ σ₁ ∧ Reachable σ₁) ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, hcl, hrec, ⟨σ₁, hss, hc⟩, hle⟩ :=
    serial_D2E stEq_equiv tsys5_respects hC h0c ⟨genesis, h0r, stEq_equiv.refl _⟩ h
  obtain ⟨σ', rest', he', hs⟩ := traceE_sysReach h
  rw [he] at he'
  cases he'
  exact ⟨σ, rest, he, hs, hcl, hrec, ⟨σ₁, hss, committed5_iff_steps.1 hc⟩, hle⟩

/-- **`trace_sysReach` on Model-C4.5** (row C-16.4-TRACE). -/
theorem trace_sysReach5 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List St} {a : Nat} (h : Trace (T := tsys5) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach tsys5 fm M d₀ genesis d σ ∧ M.clean d ∧
      M.recover d = some σ ∧ Reachable σ ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, hs, h1, h2, h3, h4⟩ := trace_sysReach_full hC h0c h0r h
  exact ⟨σ, rest, he, hs, h1, h2, committed5_iff_steps.1 h3, h4⟩

/-- **Non-vacuity**: for copy-on-write under FM-R (a `Correct`, hence `CorrectEq`,
backend), `TraceE StEq` has a configuration in which the `ok` of `K_map`'s installation
was released (`a = 1`), so `serial_D2_eq`'s conclusion `a ≤ n` is not trivial. -/
theorem serial_D2_eq_nonvacuous :
    CorrectEq (fmReorder _) C44.Persist.cowSt ∧
    ∃ d, TraceE (T := tsys5) StEq (fmReorder _) C44.Persist.cowSt C44.Persist.cowInit genesis d
      [C43.P2.KMapRun.σK, genesis] 1 := by
  refine ⟨correct_correctEq C44.Persist.cowSt_correct, ?_⟩
  obtain ⟨dev1, hx1⟩ := exec_exists (C44.Persist.fmReorder_flush _)
    (C44.Persist.cowSt.prog C44.Persist.cowInit (tsys5.apply C44.Persist.Cex.tK genesis))
    ⟨C44.Persist.cowInit, []⟩
  have r1 := TraceE.commit (E := StEq) (T := tsys5) (fm := fmReorder _) (M := C44.Persist.cowSt)
    (d₀ := C44.Persist.cowInit) (s₀ := genesis) true .init Cex.tK_adm hx1
  rw [Cex.tK_apply] at r1
  exact ⟨_, r1⟩

end C45

end Quintessence.C47.Block
