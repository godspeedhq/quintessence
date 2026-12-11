import Quintessence.C45.Checks
import Quintessence.C44.Persist

/-!
# MC-T26 on Model-C4.5: (a)–(e) transported, (f) `persist_crash_event`, (g) set-level
# transport, the R6 S5 trace, index-level D2, FA-7 and the S4 device-action bullet (F-014)

Status: **Machine-checked.** `Persistence/` and `C44/Persist.lean` are imported
unchanged.

## The transition system
`tsys5` is C-4.5's `T44`: `State := St`, `Tx :=` a commit with its choice,
`Admissible t σ :=` the Model-C4.5 result is `ok`, `apply`, `Valid := C45.Reachable`.
`tsys5` has the fields of `C44.Persist.tsys` (`result5_eq`: admission and
post-states unchanged) with `Valid := C45.Reachable`; `sysReach5_iff` transports
every F-012 theorem.

## New in C-4.5
* **(f) `persist_crash_event`** (blocking, R6 S5): F-010's `crash_event` lifted to
  every `SysReach` configuration, (i) crash during a commit (with the acknowledged
  conjunct, covering early acknowledgement `ackAt < |prog|`), (ii) idle crash; each
  resumed configuration is again `SysReach` and its state reachable.
* **R6 §3.5 trace** (`Cex.r6_trace_excluded`): `put(k,v₁)`, `put(k,v₂)`, `put(k,v₁)`
  acknowledged, crash, resume at the `v₂` state: excluded by (f) for **every**
  `Correct` backend, while the value-level (b) admits it (`Steps σ₃ σ₂`).
  `Cex.r6_trace_run_exists`: the configuration exists for copy-on-write under FM-R.
* **Index-level D2 for serial implementations** (`Trace`, `serial_D2`): a system
  with a ghost committed sequence and the largest released index `a`; every
  configuration has `a ≤ n` (index of the current state), so every resumption after
  a crash is at an index `≥ a`. This replaces the [IA] step from (f) to D2.
* **(g) set states** (blocking, R6 S7): `CorrectE` (contract up to an equivalence),
  `CorrectEq := CorrectE StEq`, `correct_correctEq`, and `persist_safe_eq`,
  `persist_no_reABA_eq`, `persist_crash_event_eq` for every `CorrectEq` backend.
* **FA-7** (`Cex.rollback_loses_ack`): with a rollback event, an acknowledged
  state is lost (value level too); `SysReach` has no rollback event (E-NoRestore).
* **FS-16.4 fifth bullet (S4)** (`Cex.background_loses_ack`): for **every**
  `Correct` backend, a device program issued outside `M.prog`/`M.repair` can lose an
  acknowledged state; `SysReach`'s constructors issue only `M.prog`, `[]` and
  `M.repair` (`sysReach_cases`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C45.Persist

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.Persistence
open Quintessence.C45 (Step Steps Reachable metaCommitR5 reachable_iff_c44 steps_iff_c44 step_iff_c44)

abbrev Tx := C44.Persist.Tx

/-! ## The transition system `T44` of Model-C4.5 -/

/-- The Model-C4.5 result of a commit with its choice. -/
def result5 : Tx → St → Option St
  | .inv p o args w zf, σ => match invoke L0 σ p o args w zf with
    | .ok σ' _ _ => some σ'
    | _ => none
  | .mc p ops M, σ => match metaCommitR5 σ p ops M with
    | .ok σ' _ => some σ'
    | _ => none

theorem result5_eq : result5 = C44.Persist.result := by
  funext t σ
  cases t with
  | inv => rfl
  | mc p ops M => exact C45.match_ok_eq σ p ops M (fun a _ => some a) none

/-- **`tsys5`** (C-4.5 MC-T26 `T44`, on Model-C4.5): the fields `State`, `Tx`,
`Admissible`, `apply` are those of `C44.Persist.tsys` (justified by `result5_eq`:
the Model-C4.5 result is the Model-C4.4 one), `Valid := C45.Reachable`. -/
def tsys5 : TSys := { C44.Persist.tsys with Valid := Reachable }

theorem tsys5_admissible_iff {t : Tx} {σ : St} : tsys5.Admissible t σ ↔ (result5 t σ).isSome = true := by
  rw [result5_eq]; exact Iff.rfl

theorem tsys5_apply (t : Tx) (σ : St) : tsys5.apply t σ = (result5 t σ).getD σ := by
  rw [result5_eq]; rfl

theorem tsys5_valid (σ : St) : tsys5.Valid σ ↔ Reachable σ := Iff.rfl

/-- `SysReach` does not depend on `Valid` (forward). -/
theorem sysReach_valid_fwd {T : TSys} (P : T.State → Prop) {V : Type} {fm : FailureModel V}
    {M : Mechanism T.State V} {d₀ : Img V} {s₀ : T.State} {d : Img V}
    {s : ({ T with Valid := P } : TSys).State}
    (h : SysReach { T with Valid := P } fm M d₀ s₀ d s) : SysReach T fm M d₀ s₀ d s := by
  induction h with
  | init => exact .init
  | commit _ ha hx ih => exact .commit ih ha hx
  | crash _ ha hcr hi hx hr ih => exact .crash ih ha hcr hi hx hr
  | idleCrash _ hcr hi hx hr ih => exact .idleCrash ih hcr hi hx hr

theorem sysReach_valid_bwd {T : TSys} (P : T.State → Prop) {V : Type} {fm : FailureModel V}
    {M : Mechanism T.State V} {d₀ : Img V} {s₀ : T.State} {d : Img V} {s : T.State}
    (h : SysReach T fm M d₀ s₀ d s) : SysReach { T with Valid := P } fm M d₀ s₀ d s := by
  induction h with
  | init => exact .init
  | commit _ ha hx ih => exact .commit (T := { T with Valid := P }) ih ha hx
  | crash _ ha hcr hi hx hr ih => exact .crash (T := { T with Valid := P }) ih ha hcr hi hx hr
  | idleCrash _ hcr hi hx hr ih => exact .idleCrash (T := { T with Valid := P }) ih hcr hi hx hr

/-- `Chain` does not depend on `Valid`. -/
theorem chain_valid_fwd {T : TSys} (P : T.State → Prop) {s s' : ({ T with Valid := P } : TSys).State}
    {ts : List ({ T with Valid := P } : TSys).Tx}
    (h : TSys.Chain { T with Valid := P } s ts s') : T.Chain s ts s' := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih => exact .cons ha ih

theorem chain_valid_bwd {T : TSys} (P : T.State → Prop) {s s' : T.State} {ts : List T.Tx}
    (h : T.Chain s ts s') : TSys.Chain { T with Valid := P } s ts s' := by
  induction h with
  | nil => exact .nil (T := { T with Valid := P }) _
  | cons ha _ ih => exact .cons (T := { T with Valid := P }) ha ih

theorem sysReach5_iff {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ d : Img V} {s₀ s : St} :
    SysReach tsys5 fm M d₀ s₀ d s ↔ SysReach C44.Persist.tsys fm M d₀ s₀ d s :=
  ⟨sysReach_valid_fwd (T := C44.Persist.tsys) Reachable, sysReach_valid_bwd (T := C44.Persist.tsys) Reachable⟩

theorem committed5_iff_steps {σ σ' : St} : tsys5.Committed σ σ' ↔ Steps σ σ' := by
  refine Iff.trans ?_ ((C44.Persist.committed_iff_steps (σ := σ) (σ' := σ')).trans steps_iff_c44.symm)
  exact ⟨fun ⟨ts, h⟩ => ⟨ts, chain_valid_fwd (T := C44.Persist.tsys) Reachable h⟩,
    fun ⟨ts, h⟩ => ⟨ts, chain_valid_bwd (T := C44.Persist.tsys) Reachable h⟩⟩

theorem step5_of_adm {t : Tx} {σ : St} (h : tsys5.Admissible t σ) : Step σ (tsys5.apply t σ) :=
  step_iff_c44.2 (C44.Persist.step_iff_tx.2 ⟨t, h, rfl⟩)

/-! ## MC-T26 (a)–(d) on Model-C4.5 (transported, for every `Correct` backend) -/

section General
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(a) (`persist_safe`).** -/
theorem persist_safe (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsys5 fm M d₀ genesis d σ) :
    Reachable σ ∧ M.recover d = some σ ∧ M.clean d := by
  obtain ⟨h1, h2, h3⟩ := C44.Persist.persist_safe hC h0c h0r (sysReach5_iff.1 h)
  exact ⟨reachable_iff_c44.2 h1, h2, h3⟩

/-- **MC-T26(b) (`persist_ack_durable`), value level.** -/
theorem persist_ack_durable (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsys5 fm M d₀ genesis d σ)
    (h' : SysReach tsys5 fm M d σ d' σ') : Steps σ σ' :=
  steps_iff_c44.2 (C44.Persist.persist_ack_durable hC h0c h0r (sysReach5_iff.1 h) (sysReach5_iff.1 h'))

/-- **MC-T26(c) (`persist_no_reABA`).** -/
theorem persist_no_reABA (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsys5 fm M d₀ genesis d σ)
    (h' : SysReach tsys5 fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  C44.Persist.persist_no_reABA hC h0c h0r (sysReach5_iff.1 h) (sysReach5_iff.1 h')

/-- **MC-T26(c) (`persist_no_resurrection`).** -/
theorem persist_no_resurrection (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsys5 fm M d₀ genesis d σ)
    (h' : SysReach tsys5 fm M d σ d' σ') {i : Nat} (ha : i ∈ σ.alloc) (hg : i ∉ genesisIds)
    (hl : i ∉ live L0 σ.F) : i ∉ live L0 σ'.F :=
  C44.Persist.persist_no_resurrection hC h0c h0r (sysReach5_iff.1 h) (sysReach5_iff.1 h') ha hg hl

/-- **MC-T26(c) (`persist_minted_fresh`).** -/
theorem persist_minted_fresh (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ σ1 σ2 σ' : St} (h : SysReach tsys5 fm M d₀ genesis d σ)
    {t : Tx} (h1 : Steps σ σ1) (ht : result5 t σ1 = some σ2) (h2 : Steps σ2 σ') :
    ∀ z ∈ C44.Persist.mintsOf t σ1, z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  rw [result5_eq] at ht
  exact C44.Persist.persist_minted_fresh hC h0c h0r (sysReach5_iff.1 h) (steps_iff_c44.1 h1) ht
    (steps_iff_c44.1 h2)

/-- **MC-T26(d) (`persist_reachable_iff`)**, under FA-3. -/
theorem persist_reachable_iff (hC : Correct fm M) (hs : FlushCanSucceed fm)
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis) (σ : St) :
    (∃ d, SysReach tsys5 fm M d₀ genesis d σ) ↔ Reachable σ := by
  rw [reachable_iff_c44, ← C44.Persist.persist_reachable_iff hC hs h0c h0r σ]
  exact ⟨fun ⟨d, h⟩ => ⟨d, sysReach5_iff.1 h⟩, fun ⟨d, h⟩ => ⟨d, sysReach5_iff.2 h⟩⟩

end General

/-- **MC-T26(d) (`persist_backend_independent`).** -/
theorem persist_backend_independent {V₁ V₂ : Type} {fm₁ : FailureModel V₁} {fm₂ : FailureModel V₂}
    {M₁ : Mechanism St V₁} {M₂ : Mechanism St V₂}
    (h₁ : Correct fm₁ M₁) (hs₁ : FlushCanSucceed fm₁) (h₂ : Correct fm₂ M₂) (hs₂ : FlushCanSucceed fm₂)
    {d₁ : Img V₁} {d₂ : Img V₂} (c₁ : M₁.clean d₁) (r₁ : M₁.recover d₁ = some genesis)
    (c₂ : M₂.clean d₂) (r₂ : M₂.recover d₂ = some genesis) (σ : St) :
    (∃ d, SysReach tsys5 fm₁ M₁ d₁ genesis d σ) ↔ (∃ d, SysReach tsys5 fm₂ M₂ d₂ genesis d σ) := by
  rw [persist_reachable_iff h₁ hs₁ c₁ r₁, persist_reachable_iff h₂ hs₂ c₂ r₂]

/-! ## MC-T26(f): the crash event at system level -/

section CrashEvent
variable {T : TSys} {V : Type} {fm : FailureModel V} {M : Mechanism T.State V}

/-- **Generic MC-T26(f)** (any transition system). -/
theorem sys_crash_event (hC : Correct fm M) {d₀ : Img V} {s₀ : T.State}
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀) {d : Img V} {s : T.State}
    (h : SysReach T fm M d₀ s₀ d s) :
    (∀ t, T.Admissible t s → ∀ k img e dev, CrashAfter fm d (M.prog d (T.apply t s)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (M.recover dev.dur = some s ∨ M.recover dev.dur = some (T.apply t s)) ∧
      (M.ackAt d (T.apply t s) ≤ k → M.recover dev.dur = some (T.apply t s)) ∧
      ∀ r, M.recover dev.dur = some r → SysReach T fm M d₀ s₀ dev.dur r ∧ T.Committed s₀ r) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ M.recover dev.dur = some s ∧ SysReach T fm M d₀ s₀ dev.dur s) := by
  obtain ⟨hcl, hr, _⟩ := sys_safe hC h0c h0r h
  refine ⟨fun t ha k img e dev hcr hi hx => ?_, fun k img e dev hcr hi hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := crash_event hC hcl hr hcr hi hx
    refine ⟨h1, h2, h3, fun r hrr => ?_⟩
    have hs : SysReach T fm M d₀ s₀ dev.dur r := .crash h ha hcr hi hx hrr
    exact ⟨hs, (sys_safe hC h0c h0r hs).2.2⟩
  · have h1 := hC.idle _ _ _ _ hcl hr hcr
    obtain ⟨_, h2, h3⟩ := recovery_completes hC hi h1 hx
    exact ⟨h2, h3, .idleCrash h hcr hi hx h3⟩

end CrashEvent

section General2
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(f) (`persist_crash_event`, blocking, C-4.5 S5).** For every block type,
failure model and backend with `Correct fm M`, from a clean image denoting genesis,
and **every** `SysReach` configuration `(d, σ)`:
(i) a crash at any action `k` of any admitted commit `t` at σ, followed by any
interrupted recoveries and a complete recovery, leaves a clean image denoting σ or
`t`'s post-state, and the post-state if the commit was acknowledged (`ackAt ≤ k`,
which covers early acknowledgement); the resumed configuration is reachable;
(ii) an idle crash, likewise, resumes at σ itself. -/
theorem persist_crash_event (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsys5 fm M d₀ genesis d σ) :
    (∀ t, tsys5.Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d (tsys5.apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (M.recover dev.dur = some σ ∨ M.recover dev.dur = some (tsys5.apply t σ)) ∧
      (M.ackAt d (tsys5.apply t σ) ≤ k → M.recover dev.dur = some (tsys5.apply t σ)) ∧
      ∀ r, M.recover dev.dur = some r → SysReach tsys5 fm M d₀ genesis dev.dur r ∧ Reachable r) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ M.recover dev.dur = some σ ∧ SysReach tsys5 fm M d₀ genesis dev.dur σ) := by
  obtain ⟨hi, hii⟩ := sys_crash_event hC h0c h0r h
  refine ⟨fun t ha k img e dev hcr hI hx => ?_, hii⟩
  obtain ⟨h1, h2, h3, h4⟩ := hi t ha k img e dev hcr hI hx
  refine ⟨h1, h2, h3, fun r hr => ⟨(h4 r hr).1, ?_⟩⟩
  exact (persist_safe hC h0c h0r (h4 r hr).1).1

end General2

/-! ## Index-level D2 for serial implementations -/

section Trace
open Classical
variable {T : TSys} {V : Type} (fm : FailureModel V) (M : Mechanism T.State V) (d₀ : Img V) (s₀ : T.State)

/-- **A serial execution with a ghost committed sequence.** `hist = σ_n :: … :: σ_0`
(current state first; index `n = |hist| − 1`) and `a` the largest index revealed
by a released response.
* `commit`: commit `t` runs to the end; if `rel`, its `ok` is released (index `n+1`).
* `release`: at a quiescent configuration a response revealing `σ_n` is released.
* `crash`: a crash at action `k` of commit `t`; if `rel`, its `ok` had been
  released, which FS-16.4 allows only at or after `ackAt`. Recovery returns `r`;
  the ghost sequence continues at `σ_{n+1}` if `r` is `t`'s post-state, else at `σ_n`.
* `idleCrash`: a crash at a quiescent configuration. -/
inductive Trace : Img V → List T.State → Nat → Prop
  | init : Trace d₀ [s₀] 0
  | commit {d : Img V} {s : T.State} {h : List T.State} {a : Nat} {t : T.Tx} {dev : Dev V} (rel : Bool) :
      Trace d (s :: h) a → T.Admissible t s → Exec fm ⟨d, []⟩ (M.prog d (T.apply t s)) dev →
      Trace dev.dur (T.apply t s :: s :: h) (if rel then h.length + 1 else a)
  | release {d : Img V} {s : T.State} {h : List T.State} {a : Nat} :
      Trace d (s :: h) a → Trace d (s :: h) h.length
  | crash {d : Img V} {s : T.State} {h : List T.State} {a : Nat} {t : T.Tx} {k : Nat} {img e : Img V}
      {dev : Dev V} {r : T.State} (rel : Bool) :
      Trace d (s :: h) a → T.Admissible t s → (rel = true → M.ackAt d (T.apply t s) ≤ k) →
      CrashAfter fm d (M.prog d (T.apply t s)) k img → Interrupted fm M img e →
      Exec fm ⟨e, []⟩ (M.repair e) dev → M.recover dev.dur = some r →
      Trace dev.dur (if r = T.apply t s then T.apply t s :: s :: h else s :: h)
        (if rel then h.length + 1 else a)
  | idleCrash {d : Img V} {s : T.State} {h : List T.State} {a : Nat} {k : Nat} {img e : Img V}
      {dev : Dev V} {r : T.State} :
      Trace d (s :: h) a → CrashAfter fm d [] k img → Interrupted fm M img e →
      Exec fm ⟨e, []⟩ (M.repair e) dev → M.recover dev.dur = some r → Trace dev.dur (s :: h) a

/-- **Index-level D1/D2 for serial implementations (`serial_D2`).** For every
`Correct` backend, in every configuration of a serial execution: the image is
clean and recovers **exactly** the current state σ_n of the ghost committed
sequence (D1), σ_n is committed, and the largest released index `a` is at most
`n`. Since a crash keeps `a` (released responses stay released), every resumption
is at an index `≥ a` (D2); with `rel`, this includes acknowledgements released
early, at `ackAt ≤ k` (D3). -/
theorem serial_D2 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀)
    {d : Img V} {hist : List T.State} {a : Nat} (h : Trace fm M d₀ s₀ d hist a) :
    ∃ s rest, hist = s :: rest ∧ M.clean d ∧ M.recover d = some s ∧ T.Committed s₀ s ∧ a ≤ rest.length := by
  induction h with
  | init => exact ⟨s₀, [], rfl, h0c, h0r, TSys.committed_refl _, Nat.le_refl _⟩
  | commit rel _ ha hx ih =>
    obtain ⟨s', rest, he, hcl, hr, hc, hle⟩ := ih
    cases he
    obtain ⟨_, h2, h3⟩ := hC.complete _ _ _ _ hcl hr hx
    refine ⟨_, _, rfl, h2, h3, TSys.committed_step hc ha, ?_⟩
    simp only [List.length_cons]
    split <;> omega
  | release _ ih =>
    obtain ⟨s', rest, he, hcl, hr, hc, hle⟩ := ih
    cases he
    exact ⟨_, _, rfl, hcl, hr, hc, Nat.le_refl _⟩
  | @crash d s h' a t k img e dev r rel _ ha hrel hcr hi hx hrr ih =>
    obtain ⟨s', rest, he, hcl, hr, hc, hle⟩ := ih
    cases he
    obtain ⟨h1, h2, h3⟩ := crash_event hC hcl hr hcr hi hx
    by_cases hra : r = T.apply t s
    · subst hra
      simp only [↓reduceIte]
      refine ⟨_, _, rfl, h1, hrr, TSys.committed_step hc ha, ?_⟩
      simp only [List.length_cons]
      split <;> omega
    · simp only [hra, ↓reduceIte]
      have hrs : r = s := by
        rcases h2 with h2 | h2 <;> rw [hrr] at h2
        · exact Option.some.inj h2
        · exact absurd (Option.some.inj h2) hra
      subst hrs
      refine ⟨_, _, rfl, h1, hrr, hc, ?_⟩
      cases rel with
      | false => simpa using hle
      | true =>
        have := h3 (hrel rfl)
        rw [hrr] at this; exact absurd (Option.some.inj this) hra
  | idleCrash _ hcr hi hx hrr ih =>
    obtain ⟨s', rest, he, hcl, hr, hc, hle⟩ := ih
    cases he
    have h1 := hC.idle _ _ _ _ hcl hr hcr
    obtain ⟨_, h2, h3⟩ := recovery_completes hC hi h1 hx
    rw [hrr] at h3; cases h3
    exact ⟨_, _, rfl, h2, hrr, hc, hle⟩

end Trace

/-! ## MC-T26(g): set states -/

section SetLevel
variable {S V : Type} (E : S → S → Prop)

/-- `recover d` is some state `E`-equivalent to `s`. -/
def RecE (M : Mechanism S V) (d : Img V) (s : S) : Prop := ∃ s₁, M.recover d = some s₁ ∧ E s₁ s

/-- **The storage contract up to an equivalence `E`** (the seven SC clauses with
every `recover … = some s` read as `RecE`). -/
structure CorrectE (fm : FailureModel V) (M : Mechanism S V) : Prop where
  atomic : ∀ d s s' k img, M.clean d → RecE E M d s → CrashAfter fm d (M.prog d s') k img →
    RecE E M img s ∨ RecE E M img s'
  durable : ∀ d s s' k img, M.clean d → RecE E M d s → M.ackAt d s' ≤ k →
    CrashAfter fm d (M.prog d s') k img → RecE E M img s'
  ackIn : AckInProgram M
  complete : ∀ d s s' dev, M.clean d → RecE E M d s → Exec fm ⟨d, []⟩ (M.prog d s') dev →
    dev.pend = [] ∧ M.clean dev.dur ∧ RecE E M dev.dur s'
  repairSafe : ∀ d s k img, RecE E M d s → CrashAfter fm d (M.repair d) k img → RecE E M img s
  repairCompletes : ∀ d s dev, RecE E M d s → Exec fm ⟨d, []⟩ (M.repair d) dev →
    dev.pend = [] ∧ M.clean dev.dur ∧ RecE E M dev.dur s
  idle : ∀ d s k img, M.clean d → RecE E M d s → CrashAfter fm d [] k img → RecE E M img s

variable {E}

/-- List-level `Correct` implies the contract up to any reflexive `E`. -/
theorem correct_correctE (hrefl : ∀ s, E s s) {fm : FailureModel V} {M : Mechanism S V}
    (hC : Correct fm M) : CorrectE E fm M where
  atomic := by
    rintro d s s' k img hcl ⟨s₁, hr, he⟩ hcr
    rcases hC.atomic d s₁ s' k img hcl hr hcr with h | h
    · exact Or.inl ⟨s₁, h, he⟩
    · exact Or.inr ⟨s', h, hrefl _⟩
  durable := by
    rintro d s s' k img hcl ⟨s₁, hr, he⟩ hk hcr
    exact ⟨s', hC.durable d s₁ s' k img hcl hr hk hcr, hrefl _⟩
  ackIn := hC.ackIn
  complete := by
    rintro d s s' dev hcl ⟨s₁, hr, he⟩ hx
    obtain ⟨h1, h2, h3⟩ := hC.complete d s₁ s' dev hcl hr hx
    exact ⟨h1, h2, s', h3, hrefl _⟩
  repairSafe := by
    rintro d s k img ⟨s₁, hr, he⟩ hcr
    exact ⟨s₁, hC.repairSafe d s₁ k img hr hcr, he⟩
  repairCompletes := by
    rintro d s dev ⟨s₁, hr, he⟩ hx
    obtain ⟨h1, h2, h3⟩ := hC.repairCompletes d s₁ dev hr hx
    exact ⟨h1, h2, s₁, h3, he⟩
  idle := by
    rintro d s k img hcl ⟨s₁, hr, he⟩ hcr
    exact ⟨s₁, hC.idle d s₁ k img hcl hr hcr, he⟩

theorem interrupted_preservesE {fm : FailureModel V} {M : Mechanism S V} (hC : CorrectE E fm M)
    {d e : Img V} {s : S} (hi : Interrupted fm M d e) (hd : RecE E M d s) : RecE E M e s := by
  induction hi with
  | refl => exact hd
  | step _ hcr ih => exact hC.repairSafe _ _ _ _ ih hcr

theorem crash_eventE {fm : FailureModel V} {M : Mechanism S V} (hC : CorrectE E fm M)
    {d img e : Img V} {s s' : S} {k : Nat} {dev : Dev V}
    (hcl : M.clean d) (hd : RecE E M d s)
    (hcr : CrashAfter fm d (M.prog d s') k img) (hi : Interrupted fm M img e)
    (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    M.clean dev.dur ∧ (RecE E M dev.dur s ∨ RecE E M dev.dur s') ∧
      (M.ackAt d s' ≤ k → RecE E M dev.dur s') := by
  rcases hC.atomic _ _ _ _ _ hcl hd hcr with h | h
  · have := hC.repairCompletes _ _ _ (interrupted_preservesE hC hi h) hx
    refine ⟨this.2.1, Or.inl this.2.2, fun hk => ?_⟩
    exact (hC.repairCompletes _ _ _ (interrupted_preservesE hC hi (hC.durable _ _ _ _ _ hcl hd hk hcr)) hx).2.2
  · have := hC.repairCompletes _ _ _ (interrupted_preservesE hC hi h) hx
    exact ⟨this.2.1, Or.inr this.2.2, fun _ => this.2.2⟩

/-- A transition system respects `E`: equivalent states admit the same commits,
with equivalent results. -/
def Respects (T : TSys) (E : T.State → T.State → Prop) : Prop :=
  ∀ t s s', E s s' → (T.Admissible t s ↔ T.Admissible t s') ∧ (T.Admissible t s → E (T.apply t s) (T.apply t s'))

/-- **System safety for `CorrectE` backends**: every configuration is clean, its
image recovers a state `E`-equivalent to the current one, and the current state is
`E`-equivalent to a committed one. -/
theorem sys_safeE {T : TSys} {E : T.State → T.State → Prop} (hE : Equivalence E) (hR : Respects T E)
    {fm : FailureModel V} {M : Mechanism T.State V} (hC : CorrectE E fm M)
    {d₀ : Img V} {s₀ : T.State} (h0c : M.clean d₀) (h0r : RecE E M d₀ s₀) {d : Img V} {s : T.State}
    (h : SysReach T fm M d₀ s₀ d s) :
    M.clean d ∧ RecE E M d s ∧ ∃ s₁, E s s₁ ∧ T.Committed s₀ s₁ := by
  induction h with
  | init => exact ⟨h0c, h0r, s₀, hE.refl _, TSys.committed_refl _⟩
  | commit _ ha hx ih =>
    obtain ⟨hcl, hrec, s₁, he, hc⟩ := ih
    obtain ⟨_, h2, h3⟩ := hC.complete _ _ _ _ hcl hrec hx
    have ha1 := (hR _ _ _ he).1.1 ha
    exact ⟨h2, h3, _, (hR _ _ _ he).2 ha, TSys.committed_step hc ha1⟩
  | crash _ ha hcr hi hx hr ih =>
    rename_i d1 s1 t k img e dev r _h0
    obtain ⟨hcl, hrec, s₂, he, hc⟩ := ih
    obtain ⟨h1, h2, _⟩ := crash_eventE hC hcl hrec hcr hi hx
    refine ⟨h1, ⟨r, hr, hE.refl _⟩, ?_⟩
    rcases h2 with ⟨r', hr', he'⟩ | ⟨r', hr', he'⟩ <;> rw [hr] at hr' <;> cases hr'
    · exact ⟨s₂, hE.trans he' he, hc⟩
    · exact ⟨_, hE.trans he' ((hR _ _ _ he).2 ha), TSys.committed_step hc ((hR _ _ _ he).1.1 ha)⟩
  | idleCrash _ hcr hi hx hr ih =>
    rename_i d1 s1 k img e dev r _h0
    obtain ⟨hcl, hrec, s₂, he, hc⟩ := ih
    have h1 := hC.idle _ _ _ _ hcl hrec hcr
    obtain ⟨_, h2, ⟨r', hr', he'⟩⟩ := hC.repairCompletes _ _ _ (interrupted_preservesE hC hi h1) hx
    rw [hr] at hr'; cases hr'
    exact ⟨h2, ⟨r, hr, hE.refl _⟩, s₂, hE.trans he' he, hc⟩

end SetLevel

/-! ### Instantiation on Model-C4.5 states -/

/-- Equality **as set states**: the same set of facts and the same set `Alloc`. -/
def StEq (σ σ' : St) : Prop := SetEq σ.F σ'.F ∧ SetEq σ.alloc σ'.alloc

theorem stEq_equiv : Equivalence StEq :=
  ⟨fun σ => ⟨SetEq.refl _, SetEq.refl _⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩,
    fun ⟨a, b⟩ ⟨c, d⟩ => ⟨a.trans c, b.trans d⟩⟩

/-- **`CorrectEq fm M`** (C-4.5 FS-16.4, S7): the storage contract on set states. -/
abbrev CorrectEq {V : Type} (fm : FailureModel V) (M : Mechanism St V) : Prop := CorrectE StEq fm M

/-- **`correct_correctEq`**: list-level `Correct` is a sufficient condition. -/
theorem correct_correctEq {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M) :
    CorrectEq fm M :=
  correct_correctE (fun σ => ⟨SetEq.refl _, SetEq.refl _⟩) hC

theorem result5_respects {t : Tx} {σ1 σ2 : St} (he : StEq σ1 σ2) :
    ((result5 t σ1).isSome = true ↔ (result5 t σ2).isSome = true) ∧
    ∀ a, result5 t σ1 = some a → ∃ b, result5 t σ2 = some b ∧ StEq a b := by
  cases t with
  | inv p o args w zf =>
    have hq := invoke_setext he.1 he.2 p o args w zf
    simp only [result5]
    revert hq
    cases invoke L0 σ1 p o args w zf <;> cases invoke L0 σ2 p o args w zf <;>
      simp [ResEquiv] <;> intro h1 h2 _ _ <;> exact ⟨h1, h2⟩
  | mc p ops M =>
    have hq := C45.meta_setextR he.1 he.2 p ops M
    simp only [result5]
    revert hq
    cases metaCommitR5 σ1 p ops M <;> cases metaCommitR5 σ2 p ops M <;>
      simp [MResEquiv] <;> intro h1 h2 _ <;> exact ⟨h1, h2⟩

theorem tsys5_respects : Respects tsys5 StEq := by
  intro t s s' he
  obtain ⟨h1, h2⟩ := result5_respects (t := t) he
  refine ⟨tsys5_admissible_iff.trans (h1.trans tsys5_admissible_iff.symm), fun ha => ?_⟩
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.1 (tsys5_admissible_iff.1 ha)
  obtain ⟨b, hb, hab⟩ := h2 a ha'
  have e1 : tsys5.apply t s = a := (tsys5_apply t s).trans (by rw [ha']; rfl)
  have e2 : tsys5.apply t s' = b := (tsys5_apply t s').trans (by rw [hb]; rfl)
  show StEq (tsys5.apply t s) (tsys5.apply t s')
  rw [e1, e2]; exact hab

/-- Alloc grows along every Model-C4.5 step, from **any** state. -/
theorem step_alloc_mono {σ σ' : St} (h : Step σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  cases h with
  | inv p o args w zf Z outs h =>
    obtain ⟨_, _, _, hI⟩ := invoke_ok h
    intro x hx; rw [hI.halloc]; exact List.mem_append_left _ hx
  | mc p ops M h =>
    obtain ⟨ops', _, hmc, _, _⟩ := metaCommitR_ok (C45.metaCommitR5_ok_iff.1 h)
    obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok hmc
    intro x hx; rw [applyOps_alloc hws]; exact List.mem_append_left _ hx

theorem steps_alloc_mono {σ σ' : St} (h : Steps σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ s ih => exact fun x hx => step_alloc_mono s x (ih x hx)

section SetGeneral
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(g)(ii) (`persist_safe_eq`)**: (a) for every `CorrectEq` backend, up to
set equality: the image is clean and recovers a state set-equal to the current
one, which is set-equal to a reachable state. -/
theorem persist_safe_eq (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsys5 fm M d₀ genesis d σ) :
    M.clean d ∧ RecE StEq M d σ ∧ ∃ σ₁, StEq σ σ₁ ∧ Reachable σ₁ := by
  obtain ⟨h1, h2, σ₁, he, hc⟩ := sys_safeE stEq_equiv tsys5_respects hC h0c
    ⟨genesis, h0r, stEq_equiv.refl _⟩ h
  exact ⟨h1, h2, σ₁, he, committed5_iff_steps.1 hc⟩

/-- **MC-T26(g)(ii) (`persist_no_reABA_eq`)**: (c) for every `CorrectEq` backend. -/
theorem persist_no_reABA_eq (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsys5 fm M d₀ genesis d σ)
    (h' : SysReach tsys5 fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  obtain ⟨hcl, hrec, _⟩ := persist_safe_eq hC h0c h0r h
  obtain ⟨_, _, σ₁, he, hc⟩ := sys_safeE stEq_equiv tsys5_respects hC hcl hrec h'
  intro x hx
  exact (he.2 x).2 (steps_alloc_mono (committed5_iff_steps.1 hc) x hx)

/-- **MC-T26(g)(ii) (`persist_crash_event_eq`)**: (f) for every `CorrectEq` backend,
with conclusions up to set equality. -/
theorem persist_crash_event_eq (hC : CorrectEq fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsys5 fm M d₀ genesis d σ) :
    (∀ t, tsys5.Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d (tsys5.apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (RecE StEq M dev.dur σ ∨ RecE StEq M dev.dur (tsys5.apply t σ)) ∧
      (M.ackAt d (tsys5.apply t σ) ≤ k → RecE StEq M dev.dur (tsys5.apply t σ))) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ RecE StEq M dev.dur σ) := by
  obtain ⟨hcl, hrec, _⟩ := persist_safe_eq hC h0c h0r h
  refine ⟨fun t _ k img e dev hcr hi hx => crash_eventE hC hcl hrec hcr hi hx,
    fun k img e dev hcr hi hx => ?_⟩
  have h1 := hC.idle _ _ _ _ hcl hrec hcr
  obtain ⟨_, h2, h3⟩ := hC.repairCompletes _ _ _ (interrupted_preservesE hC hi h1) hx
  exact ⟨h2, h3⟩

end SetGeneral

/-! ## Structural audit of the serial system (FS-16.4 fifth bullet, E-Serial) -/

/-- **`sysReach_cases`** (audit `sysreach-ctors`): every non-initial configuration
of `SysReach` arises from a reached configuration by exactly one of: the program
`M.prog d (apply t s)` of an admitted commit run to the end; a crash during that
program followed by `M.repair` runs; an idle crash (the empty program `[]`)
followed by `M.repair` runs. No other device program occurs. -/
theorem sysReach_cases {T : TSys} {V : Type} {fm : FailureModel V} {M : Mechanism T.State V}
    {d₀ : Img V} {s₀ : T.State} {d : Img V} {s : T.State} (h : SysReach T fm M d₀ s₀ d s) :
    (d = d₀ ∧ s = s₀) ∨
    (∃ d1 s1 t dev, SysReach T fm M d₀ s₀ d1 s1 ∧ T.Admissible t s1 ∧
      Exec fm ⟨d1, []⟩ (M.prog d1 (T.apply t s1)) dev ∧ d = dev.dur ∧ s = T.apply t s1) ∨
    (∃ d1 s1 prog k img e dev, SysReach T fm M d₀ s₀ d1 s1 ∧
      (prog = [] ∨ ∃ t, T.Admissible t s1 ∧ prog = M.prog d1 (T.apply t s1)) ∧
      CrashAfter fm d1 prog k img ∧ Interrupted fm M img e ∧ Exec fm ⟨e, []⟩ (M.repair e) dev ∧
      d = dev.dur ∧ M.recover d = some s) := by
  cases h with
  | init => exact Or.inl ⟨rfl, rfl⟩
  | commit => rename_i h ha hx; exact Or.inr (Or.inl ⟨_, _, _, _, h, ha, hx, rfl, rfl⟩)
  | crash => rename_i h ha hcr hi hx hr; exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, h, Or.inr ⟨_, ha, rfl⟩, hcr, hi, hx, rfl, hr⟩)
  | idleCrash => rename_i h hcr hi hx hr; exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, h, Or.inl rfl, hcr, hi, hx, rfl, hr⟩)

namespace Cex

open Quintessence.C43.P2.KMapRun
open Quintessence.C44.Persist.Cex (tK tPut tK_result)

/-! ## The R6 §3.5 trace -/

/-- `put(k, v₁)` and `put(k, v₂)` by principal 2 (`k = "k"`, `v₁ = "v"`, `v₂ = "w"`). -/
def tV1 : Tx := .inv 2 8 [sv 107, sv 118] [] (fun _ => 0)
def tV2 : Tx := .inv 2 8 [sv 107, sv 119] [] (fun _ => 0)

/-- σ₁ = σ₃ (Map(k, v₁)) and σ₂ (Map(k, v₂)). -/
def σv1 : St := tsys5.apply tV1 σK
def σv2 : St := tsys5.apply tV2 σv1

theorem tK_adm : tsys5.Admissible tK genesis := by
  show (C44.Persist.result tK genesis).isSome = true
  rw [tK_result]; rfl

theorem tK_apply : tsys5.apply tK genesis = σK := by
  show (C44.Persist.result tK genesis).getD genesis = σK
  rw [tK_result]; rfl

theorem tV1_adm_K : tsys5.Admissible tV1 σK := by
  show (C44.Persist.result tV1 σK).isSome = true
  decide

theorem tV2_adm : tsys5.Admissible tV2 σv1 := by
  show (C44.Persist.result tV2 σv1).isSome = true
  decide

theorem tV1_adm : tsys5.Admissible tV1 σv2 := by
  show (C44.Persist.result tV1 σv2).isSome = true
  decide

/-- The third commit `put(k, v₁)` returns to σ₁ **as a value** (no mints). -/
theorem tV1_apply : tsys5.apply tV1 σv2 = σv1 := by
  show (C44.Persist.result tV1 σv2).getD σv2 = σv1
  decide

theorem σv1_ne_σv2 : σv1 ≠ σv2 := by decide

theorem rows_v1 : rows σv1.F 7 = [[sv 107, sv 118]] := by decide
theorem rows_v2 : rows σv2.F 7 = [[sv 107, sv 119]] := by decide

/-- **`Cex.r6_trace_excluded` (C-4.5 S5, R6 §3.5(a)).** For every backend with
`Correct fm M`, every failure model, and every configuration `(d, σ₂)` reached after
`put(k,v₁)`, `put(k,v₂)`: once the third commit `put(k,v₁)` is acknowledged, (i) a
crash during it (at any `k ≥ ackAt`, so early acknowledgement included) and (ii) an
idle crash after it completes both resume at σ₃ = σ₁ (`Map(k, v₁)`), **never** at
σ₂ (`Map(k, v₂)`), by MC-T26(f). (iii) By contrast, MC-T26(b)'s value-level
conclusion holds of the bad trace: σ₂ **is** a Model-C4.5 successor of σ₃. -/
theorem r6_trace_excluded {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} (h : SysReach tsys5 fm M d₀ genesis d σv2) :
    (∀ k img e dev, CrashAfter fm d (M.prog d σv1) k img → Interrupted fm M img e →
      Exec fm ⟨e, []⟩ (M.repair e) dev → M.ackAt d σv1 ≤ k →
      M.recover dev.dur = some σv1 ∧ M.recover dev.dur ≠ some σv2) ∧
    (∀ dev3, Exec fm ⟨d, []⟩ (M.prog d σv1) dev3 → ∀ k img e dev, CrashAfter fm dev3.dur [] k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.recover dev.dur = some σv1 ∧ M.recover dev.dur ≠ some σv2) ∧
    Steps σv1 σv2 := by
  have hne : some σv1 ≠ some σv2 := fun e => σv1_ne_σv2 (Option.some.inj e)
  refine ⟨fun k img e dev hcr hi hx hk => ?_, fun dev3 hx3 k img e dev hcr hi hx => ?_, ?_⟩
  · have := ((persist_crash_event hC h0c h0r h).1 tV1 tV1_adm k img e dev (by rw [tV1_apply]; exact hcr) hi hx).2.2.1
      (by rw [tV1_apply]; exact hk)
    rw [tV1_apply] at this
    exact ⟨this, by rw [this]; exact hne⟩
  · have h3 : SysReach tsys5 fm M d₀ genesis dev3.dur σv1 := by
      have := SysReach.commit h tV1_adm (by rw [tV1_apply]; exact hx3)
      rwa [tV1_apply] at this
    have := ((persist_crash_event hC h0c h0r h3).2 k img e dev hcr hi hx).2.1
    exact ⟨this, by rw [this]; exact hne⟩
  · have := step5_of_adm tV2_adm
    exact Steps.single this

/-- **Non-vacuity of `r6_trace_excluded`**: for copy-on-write under FM-R, a
configuration `(d, σ₂)` is reached by committing `K_map`, `put(k,v₁)`, `put(k,v₂)`. -/
theorem r6_trace_run_exists : ∃ d, SysReach tsys5 (fmReorder _) C44.Persist.cowSt C44.Persist.cowInit genesis d σv2 := by
  obtain ⟨dev1, hx1⟩ := exec_exists (C44.Persist.fmReorder_flush _)
    (C44.Persist.cowSt.prog C44.Persist.cowInit (tsys5.apply tK genesis)) ⟨C44.Persist.cowInit, []⟩
  have r1 := SysReach.commit (T := tsys5) (fm := fmReorder _) (M := C44.Persist.cowSt) .init tK_adm hx1
  rw [tK_apply] at r1
  obtain ⟨dev2, hx2⟩ := exec_exists (C44.Persist.fmReorder_flush _)
    (C44.Persist.cowSt.prog dev1.dur (tsys5.apply tV1 σK)) ⟨dev1.dur, []⟩
  have r2 := SysReach.commit r1 tV1_adm_K hx2
  obtain ⟨dev3, hx3⟩ := exec_exists (C44.Persist.fmReorder_flush _)
    (C44.Persist.cowSt.prog dev2.dur (tsys5.apply tV2 σv1)) ⟨dev2.dur, []⟩
  exact ⟨_, SysReach.commit r2 tV2_adm hx3⟩

/-! ## FA-7 (no rollback) and the S4 fifth bullet: both are needed -/

theorem σK_alloc : 7 ∈ σK.alloc := by decide

theorem genesis_not_after_σK : ¬ Steps σK genesis := by
  intro h
  have := steps_alloc_mono h 7 σK_alloc
  simp [genesis, genesisIds] at this

/-- **`Cex.rollback_loses_ack` (FA-7, C-4.5 S8).** For every `Correct` backend: after
`K_map`'s installation is committed and acknowledged (configuration `(d, σK)`),
replacing the medium by the initial image `d₀` (a restore from an older backup, or
a fallback to an older root) makes recovery return `genesis`, which is not a
committed successor of `σK`, even as a value: D2, MC-T26(b) and (f) all fail
under rollback. `SysReach` has no rollback event (E-NoRestore); FA-7 is the
assumption that none occurs. -/
theorem rollback_loses_ack {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {dev : Dev V} (hx : Exec fm ⟨d₀, []⟩ (M.prog d₀ σK) dev) :
    SysReach tsys5 fm M d₀ genesis dev.dur σK ∧ M.recover dev.dur = some σK ∧
    M.recover d₀ = some genesis ∧ ¬ Steps σK genesis := by
  have r1 : SysReach tsys5 fm M d₀ genesis dev.dur σK := by
    have := SysReach.commit (T := tsys5) (fm := fm) (M := M) .init tK_adm (by rw [tK_apply]; exact hx)
    rwa [tK_apply] at this
  exact ⟨r1, (persist_safe hC h0c h0r r1).2.1, h0r, genesis_not_after_σK⟩

/-- **`Cex.background_loses_ack` (FS-16.4 fifth bullet, C-4.5 S4).** For **every**
backend with `Correct fm M`: after `K_map` is committed (configuration `(d, σK)`,
acknowledged), a device program issued **outside** `M.prog` of an admitted commit
and `M.repair` (here, a background rewrite `M.prog d genesis` that re-publishes an
older state, standing for any maintenance not covered by the contract) runs to the
end without a crash and leaves a clean image that recovers `genesis`. `Correct`
constrains only the programs it defines, so a "serial" implementation that issues
other device actions can lose an acknowledged state; the fifth bullet excludes it,
and `SysReach` issues no such program (`sysReach_cases`). -/
theorem background_loses_ack {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {dev : Dev V} (hx : Exec fm ⟨d₀, []⟩ (M.prog d₀ σK) dev)
    {bg : Dev V} (hbg : Exec fm ⟨dev.dur, []⟩ (M.prog dev.dur genesis) bg) :
    SysReach tsys5 fm M d₀ genesis dev.dur σK ∧ M.clean bg.dur ∧ M.recover bg.dur = some genesis ∧
    ¬ Steps σK genesis := by
  obtain ⟨r1, h1, _, h3⟩ := rollback_loses_ack hC h0c h0r hx
  obtain ⟨_, _, hcl⟩ := persist_safe hC h0c h0r r1
  obtain ⟨_, h4, h5⟩ := hC.complete _ _ _ _ hcl h1 hbg
  exact ⟨r1, h4, h5, h3⟩

end Cex

end Quintessence.C45.Persist
