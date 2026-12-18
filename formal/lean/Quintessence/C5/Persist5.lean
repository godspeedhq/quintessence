import Quintessence.C5.Lemmas5
import Quintessence.C47.Block.Trace

/-!
# RC-24: MC-T26 (a)–(h′), projection and FA-7 on C-5's machine (`tsys5 L`)

Status: **Machine-checked** (phase 11), (g)/(h′) under a set-extensionality hypothesis `Setext5 L`;
both halves are discharged for L₅/E₅ in `MetaSetext5.lean` (`setext5_L5E`). Spec:
`foundations/candidates/C-5.4.md` FS-16 (unchanged from C-4.12), §3.3 RC-24 ("rebuilt on `invoke`
of the new machine"). C-4.12 originals: `C413/PersistL.lean` (`tsysL`, every logic),
`C413/PersistE.lean` (L0E instance, FA-7 / fifth-bullet vectors), `C44/Persist.lean` (`enc`,
`cowSt`, `redoSt`).

The persistence layer (`Quintessence.Persistence`, `C45.Persist`, `C47.Block`) is generic in a
transition system `TSys`; nothing in it reads C-4.12's machine. So the port is a **new transition
system over C-5's states and commits**, with the C-4.12 proofs re-run on it (no conservativity
argument is needed: the generic theorems apply directly, and the clauses become statements about
C-5's own `Steps`/`Reachable`):

* `Tx5` (invocation with `Rel` arguments and allocator choice; meta-commit with placeholders and mint
  list), `result5`, `mintsOf5`, **`tsys5 L`** (`Valid := Reachable L`); `step_iff_tx5`,
  `committed_iff_steps5`, **`committed_iff_reachable5`**, `tsys5_preserves` — every logic;
* (a) `persist_safe5`; (b) `persist_ack_durable5`; (c) `persist_no_reABA5`, `persist_minted_fresh5`,
  `persist_no_resurrection5`; (d) `persist_reachable_iff5`, `persist_backend_independent5`;
  (e) `persist_cow_instance5`, `persist_redo_instance5` (an injective block encoding of C-5 states,
  `enc5`/`dec5`); (f) `persist_crash_event5`; (h) `serial_D25`; projection `trace_sysReach5`;
* (g), (h′): `Setext5 L` (MC-T2b(b′) for both result functions), `tsys5_respects`,
  `persist_safe_eq5`, `persist_no_reABA_eq5`, `persist_crash_event_eq5`, `serial_D2_eq5`;
  `setext5_inv_L5E` discharges the invocation half on L₅/E₅ (`invoke_setext_L5E`); the meta half
  (C-4.12 `C43/MetaSetext.lean` ported to C-5's `applyOp`) is `MetaSetext5.meta_setext5`, and
  `setext5_L5E` (the whole hypothesis on L₅/E₅) is in `MetaSetext5.lean`;
* FA-7 / FS-16.4 fifth bullet: `rollback_loses_ack5`, `background_loses_ack5` on `tsys5 L₅`, with the
  admitted transaction `tKid` (the `Kid` installation, `.mc 1 [installOp code0] [7]`), non-vacuity
  `rollback_loses_ack5_instance` (copy-on-write under FM-R).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5.Persist5

open Quintessence.C43 (Val Srt Str SetEq LRel genesisIds)
open Quintessence.C5
open Quintessence.Persistence
open Quintessence.C45.Persist (Respects CorrectE RecE sys_safeE crash_eventE interrupted_preservesE
  sys_crash_event Trace serial_D2 correct_correctE)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- A transaction of C-5's machine, with the allocator's choice. -/
inductive Tx5 (Fm Qm : Type) where
  | inv (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
  | mc (p : Nat) (ops : List (MetaOpP Fm Qm)) (M : List Nat)

section Machine
variable (L : Logic5 Fm Qm)

def result5 : Tx5 Fm Qm → State Fm Qm → Option (State Fm Qm)
  | .inv p o args w zf, σ => match invoke L σ p o args w zf with
    | .ok σ' _ _ => some σ'
    | _ => none
  | .mc p ops M, σ => match metaCommitP L σ p ops M with
    | .ok σ' _ => some σ'
    | _ => none

def mintsOf5 : Tx5 Fm Qm → State Fm Qm → List Nat
  | .inv p o args w zf, σ => match invoke L σ p o args w zf with
    | .ok _ Z _ => Z.map (fun e => e.2.2)
    | _ => []
  | .mc _ _ M, _ => M

/-- **`tsys5 L`**: FS-16's transition system over C-5's machine. -/
def tsys5 : TSys where
  State := State Fm Qm
  Tx := Tx5 Fm Qm
  Valid := Reachable L
  Admissible t σ := (result5 L t σ).isSome = true
  apply t σ := (result5 L t σ).getD σ

end Machine

section Generic
variable {L : Logic5 Fm Qm}

theorem tsys5_admissible_iff (t : Tx5 Fm Qm) (σ : State Fm Qm) :
    (tsys5 L).Admissible t σ ↔ ∃ σ', result5 L t σ = some σ' := by
  show (result5 L t σ).isSome = true ↔ _
  cases result5 L t σ <;> simp

theorem tsys5_apply_ok {t : Tx5 Fm Qm} {σ σ' : State Fm Qm} (h : result5 L t σ = some σ') :
    (tsys5 L).apply t σ = σ' := by
  show (result5 L t σ).getD σ = σ'; rw [h]; rfl

theorem result5_inv_iff {p o args w zf} {σ σ' : State Fm Qm} :
    result5 L (.inv p o args w zf) σ = some σ' ↔ ∃ Z outs, invoke L σ p o args w zf = .ok σ' Z outs := by
  simp only [result5]
  split <;> simp_all

theorem result5_mc_iff {p ops M} {σ σ' : State Fm Qm} :
    result5 L (.mc p ops M) σ = some σ' ↔ metaCommitP L σ p ops M = .ok σ' M := by
  simp only [result5]
  constructor
  · intro h
    split at h
    · rename_i σ1 M1 hm
      cases h
      obtain ⟨_, _, _, rfl, _⟩ := G.metaCommitP_ok hm
      exact hm
    · cases h
  · intro h; rw [h]

theorem step_iff_tx5 {σ σ' : State Fm Qm} :
    Step L σ σ' ↔ ∃ t, (tsys5 L).Admissible t σ ∧ (tsys5 L).apply t σ = σ' := by
  constructor
  · intro h
    cases h with
    | inv p o args w zf Z outs h =>
      have hr : result5 L (.inv p o args w zf) σ = some σ' := result5_inv_iff.2 ⟨Z, outs, h⟩
      exact ⟨.inv p o args w zf, (tsys5_admissible_iff _ _).2 ⟨_, hr⟩, tsys5_apply_ok hr⟩
    | mc p ops M h =>
      have hr : result5 L (.mc p ops M) σ = some σ' := result5_mc_iff.2 h
      exact ⟨.mc p ops M, (tsys5_admissible_iff _ _).2 ⟨_, hr⟩, tsys5_apply_ok hr⟩
  · rintro ⟨t, ha, rfl⟩
    obtain ⟨σ1, hr⟩ := (tsys5_admissible_iff _ _).1 ha
    rw [tsys5_apply_ok hr]
    cases t with
    | inv p o args w zf =>
      obtain ⟨Z, outs, h⟩ := result5_inv_iff.1 hr
      exact .inv p o args w zf Z outs h
    | mc p ops M => exact .mc p ops M (result5_mc_iff.1 hr)

theorem steps5_trans {a b c : State Fm Qm} (h1 : Steps L a b) (h2 : Steps L b c) : Steps L a c := by
  induction h2 with
  | refl => exact h1
  | tail _ s ih => exact .tail ih s

theorem chain_steps5 {σ σ' : (tsys5 L).State} {ts : List (tsys5 L).Tx} (h : (tsys5 L).Chain σ ts σ') :
    Steps L σ σ' := by
  induction h with
  | nil => exact .refl _
  | cons ha _ ih => exact steps5_trans (.tail (.refl _) (step_iff_tx5.2 ⟨_, ha, rfl⟩)) ih

theorem steps_committed5 {σ σ' : State Fm Qm} (h : Steps L σ σ') : (tsys5 L).Committed σ σ' := by
  induction h with
  | refl => exact TSys.committed_refl _
  | tail _ st ih =>
    obtain ⟨t, ha, rfl⟩ := step_iff_tx5.1 st
    exact TSys.committed_step ih ha

theorem committed_iff_steps5 {σ σ' : State Fm Qm} : (tsys5 L).Committed σ σ' ↔ Steps L σ σ' :=
  ⟨fun ⟨_, h⟩ => chain_steps5 h, steps_committed5⟩

/-- `(tsys5 L).Committed genesis σ ↔ Reachable L σ`. -/
theorem committed_iff_reachable5 (σ : State Fm Qm) : (tsys5 L).Committed genesis σ ↔ Reachable L σ :=
  committed_iff_steps5

theorem tsys5_preserves : (tsys5 L).Preserves := by
  intro t s hv ha
  exact Steps.tail hv (step_iff_tx5.2 ⟨t, ha, rfl⟩)

theorem mints_fresh5 {t : Tx5 Fm Qm} {σ1 σ2 : State Fm Qm} (h : result5 L t σ1 = some σ2) :
    ∀ z ∈ mintsOf5 L t σ1, z ∉ σ1.alloc ∧ z ∈ σ2.alloc := by
  cases t with
  | inv p o args w zf =>
    obtain ⟨Z, outs, hI⟩ := result5_inv_iff.1 h
    intro z hz
    simp only [mintsOf5, hI] at hz
    exact (G.minted_once_invoke hI).2 z hz
  | mc p ops M =>
    intro z hz
    exact (G.minted_once_meta (result5_mc_iff.1 h)).2 z hz

section Mech
variable {V : Type} {fm : FailureModel V} {M : Mechanism (State Fm Qm) V} {d₀ : Img V}

/-- **MC-T26(a)** on C-5's machine, every logic. -/
theorem persist_safe5 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ) :
    Reachable L σ ∧ M.recover d = some σ ∧ M.clean d := by
  obtain ⟨hcl, hr, hc⟩ := sys_safe hC h0c h0r h
  exact ⟨(committed_iff_reachable5 σ).1 hc, hr, hcl⟩

/-- **MC-T26(b)**. -/
theorem persist_ack_durable5 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ)
    (h' : SysReach (tsys5 L) fm M d σ d' σ') : Steps L σ σ' := by
  obtain ⟨_, hr, hcl⟩ := persist_safe5 hC h0c h0r h
  exact committed_iff_steps5.1 (sys_ack_durable hC hcl hr h')

/-- **MC-T26(c), external no-ABA**. -/
theorem persist_no_reABA5 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ)
    (h' : SysReach (tsys5 L) fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  G.never_reminted (persist_safe5 hC h0c h0r h).1 (persist_ack_durable5 hC h0c h0r h h')

/-- **MC-T26(c), minted fresh**. -/
theorem persist_minted_fresh5 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ σ1 σ2 σ' : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ)
    {t : Tx5 Fm Qm} (h1 : Steps L σ σ1) (ht : result5 L t σ1 = some σ2) (h2 : Steps L σ2 σ') :
    ∀ z ∈ mintsOf5 L t σ1, z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  have hr := (persist_safe5 hC h0c h0r h).1
  intro z hz
  obtain ⟨hz1, hz2⟩ := mints_fresh5 ht z hz
  refine ⟨fun hm => hz1 (G.never_reminted hr h1 z hm), ?_⟩
  have hr2 : Reachable L σ2 := Steps.tail (steps5_trans hr h1)
    (step_iff_tx5.2 ⟨t, (tsys5_admissible_iff _ _).2 ⟨_, ht⟩, tsys5_apply_ok ht⟩)
  exact G.never_reminted hr2 h2 z hz2

/-- **MC-T26(c), external no-resurrection** (`live L`). -/
theorem persist_no_resurrection5 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ)
    (h' : SysReach (tsys5 L) fm M d σ d' σ') {i : Nat} (ha : i ∈ σ.alloc) (hg : i ∉ genesisIds)
    (hl : i ∉ live L σ.F) : i ∉ live L σ'.F :=
  G.no_resurrection (persist_safe5 hC h0c h0r h).1 (persist_ack_durable5 hC h0c h0r h h') ha hg hl

/-- **MC-T26(d), completeness**. -/
theorem persist_reachable_iff5 (hC : Correct fm M) (hs : FlushCanSucceed fm)
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis) (σ : State Fm Qm) :
    (∃ d, SysReach (tsys5 L) fm M d₀ genesis d σ) ↔ Reachable L σ :=
  (reachable_iff_committed (T := tsys5 L) (M := M) hC hs h0c h0r σ).trans (committed_iff_reachable5 σ)

/-- **MC-T26(f)**. -/
theorem persist_crash_event5 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ) :
    (∀ t, (tsys5 L).Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d ((tsys5 L).apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (M.recover dev.dur = some σ ∨ M.recover dev.dur = some ((tsys5 L).apply t σ)) ∧
      (M.ackAt d ((tsys5 L).apply t σ) ≤ k → M.recover dev.dur = some ((tsys5 L).apply t σ)) ∧
      ∀ r, M.recover dev.dur = some r → SysReach (tsys5 L) fm M d₀ genesis dev.dur r ∧ Reachable L r) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ M.recover dev.dur = some σ ∧ SysReach (tsys5 L) fm M d₀ genesis dev.dur σ) := by
  obtain ⟨hi, hii⟩ := sys_crash_event hC h0c h0r h
  refine ⟨fun t ha k img e dev hcr hI hx => ?_, hii⟩
  obtain ⟨h1, h2, h3, h4⟩ := hi t ha k img e dev hcr hI hx
  exact ⟨h1, h2, h3, fun r hr => ⟨(h4 r hr).1, (persist_safe5 hC h0c h0r (h4 r hr).1).1⟩⟩

/-- **MC-T26(h)** (`serial_D2`). -/
theorem serial_D25 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List (State Fm Qm)} {a : Nat} (h : Trace (T := tsys5 L) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ M.clean d ∧ M.recover d = some σ ∧ Reachable L σ ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, h1, h2, h3, h4⟩ := serial_D2 (T := tsys5 L) fm M d₀ genesis hC h0c h0r h
  exact ⟨σ, rest, he, h1, h2, (committed_iff_reachable5 σ).1 h3, h4⟩

/-- **Projection** (`trace_sysReach`). -/
theorem trace_sysReach5 (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List (State Fm Qm)} {a : Nat} (h : Trace (T := tsys5 L) fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach (tsys5 L) fm M d₀ genesis d σ ∧ M.clean d ∧
      M.recover d = some σ ∧ Reachable L σ ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, hs, h1, h2, h3, h4⟩ := Quintessence.C47.Block.trace_sysReach_full hC h0c h0r h
  exact ⟨σ, rest, he, hs, h1, h2, committed_iff_steps5.1 h3, h4⟩

end Mech

/-- **MC-T26(d), backend independence**. -/
theorem persist_backend_independent5 {V₁ V₂ : Type} {fm₁ : FailureModel V₁} {fm₂ : FailureModel V₂}
    {M₁ : Mechanism (State Fm Qm) V₁} {M₂ : Mechanism (State Fm Qm) V₂}
    (h₁ : Correct fm₁ M₁) (hs₁ : FlushCanSucceed fm₁) (h₂ : Correct fm₂ M₂) (hs₂ : FlushCanSucceed fm₂)
    {d₁ : Img V₁} {d₂ : Img V₂} (c₁ : M₁.clean d₁) (r₁ : M₁.recover d₁ = some genesis)
    (c₂ : M₂.clean d₂) (r₂ : M₂.recover d₂ = some genesis) (σ : State Fm Qm) :
    (∃ d, SysReach (tsys5 L) fm₁ M₁ d₁ genesis d σ) ↔ (∃ d, SysReach (tsys5 L) fm₂ M₂ d₂ genesis d σ) :=
  backend_independent (T := tsys5 L) (M₁ := M₁) (M₂ := M₂) h₁ hs₁ h₂ hs₂ c₁ r₁ c₂ r₂ σ

/-! ## MC-T26(g), (h′): set states -/

/-- Equality **as set states** on C-5 states. -/
def StEq5 (σ σ' : State Fm Qm) : Prop := SetEq σ.F σ'.F ∧ SetEq σ.alloc σ'.alloc

theorem stEq5_equiv : Equivalence (@StEq5 Fm Qm) :=
  ⟨fun σ => ⟨SetEq.refl _, SetEq.refl _⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩,
    fun ⟨a, b⟩ ⟨c, d⟩ => ⟨a.trans c, b.trans d⟩⟩

/-- The storage contract on set states (C-4.5 FS-16.4, S7). -/
abbrev CorrectEq5 {V : Type} (fm : FailureModel V) (M : Mechanism (State Fm Qm) V) : Prop :=
  CorrectE StEq5 fm M

theorem correct_correctEq5 {V : Type} {fm : FailureModel V} {M : Mechanism (State Fm Qm) V} (hC : Correct fm M) :
    CorrectEq5 fm M :=
  correct_correctE (fun σ => ⟨SetEq.refl _, SetEq.refl _⟩) hC

/-- Set-equivalence of meta-commit results (C-4.12 `MResEquiv`, with `install(I)` indices). -/
def MResEquiv5 : MRes Fm Qm → MRes Fm Qm → Prop
  | .ok σ1 M1, .ok σ2 M2 => SetEq σ1.F σ2.F ∧ SetEq σ1.alloc σ2.alloc ∧ M1 = M2
  | .unauthorized i, .unauthorized j => i = j
  | .install C1, .install C2 => C1 = C2
  | .inadmissible, .inadmissible => True
  | _, _ => False

/-- MC-T2b(b′) for both result functions of `L` (C-4.12 `SetextL`). -/
def Setext5 (L : Logic5 Fm Qm) : Prop :=
  (∀ {σ1 σ2 : State Fm Qm}, SetEq σ1.F σ2.F → SetEq σ1.alloc σ2.alloc → ∀ p o args w zf,
    ResEquiv5 (invoke L σ1 p o args w zf) (invoke L σ2 p o args w zf)) ∧
  (∀ {σ1 σ2 : State Fm Qm}, SetEq σ1.F σ2.F → SetEq σ1.alloc σ2.alloc → ∀ p ops M,
    MResEquiv5 (metaCommitP L σ1 p ops M) (metaCommitP L σ2 p ops M))

theorem result5_respects (hS : Setext5 L) {t : Tx5 Fm Qm} {σ1 σ2 : State Fm Qm} (he : StEq5 σ1 σ2) :
    ((result5 L t σ1).isSome = true ↔ (result5 L t σ2).isSome = true) ∧
    ∀ a, result5 L t σ1 = some a → ∃ b, result5 L t σ2 = some b ∧ StEq5 a b := by
  cases t with
  | inv p o args w zf =>
    have hq := hS.1 he.1 he.2 p o args w zf
    simp only [result5]
    revert hq
    cases invoke L σ1 p o args w zf <;> cases invoke L σ2 p o args w zf <;>
      simp [ResEquiv5] <;> intro h1 h2 _ _ <;> exact ⟨h1, h2⟩
  | mc p ops M =>
    have hq := hS.2 he.1 he.2 p ops M
    simp only [result5]
    revert hq
    cases metaCommitP L σ1 p ops M <;> cases metaCommitP L σ2 p ops M <;>
      simp [MResEquiv5] <;> intro h1 h2 _ <;> exact ⟨h1, h2⟩

theorem tsys5_respects (hS : Setext5 L) : Respects (tsys5 L) StEq5 := by
  intro t s s' he
  obtain ⟨h1, h2⟩ := result5_respects hS (t := t) he
  have hadm : ∀ σ, (tsys5 L).Admissible t σ ↔ (result5 L t σ).isSome = true := fun _ => Iff.rfl
  refine ⟨(hadm s).trans (h1.trans (hadm s').symm), fun ha => ?_⟩
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.1 ((hadm s).1 ha)
  obtain ⟨b, hb, hab⟩ := h2 a ha'
  show StEq5 ((tsys5 L).apply t s) ((tsys5 L).apply t s')
  rw [tsys5_apply_ok ha', tsys5_apply_ok hb]; exact hab

/-- Alloc grows along every step, from **any** state. -/
theorem step5_alloc_mono {σ σ' : State Fm Qm} (h : Step L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  cases h with
  | inv p o args w zf Z outs h =>
    obtain ⟨code, -, -, -, -, -, -, -, -, -, -, rfl, -, -⟩ := invoke_ok5 h
    intro x hx; exact List.mem_append_left _ hx
  | mc p ops M h =>
    obtain ⟨ops', _, hmc, _, _⟩ := G.metaCommitP_ok h
    obtain ⟨ws, hws, rfl, _⟩ := G.metaCommit_ok hmc
    intro x hx; rw [show (State.alloc ⟨ws.F, ws.alloc⟩ : List Nat) = ws.alloc from rfl, G.applyOps_alloc hws]
    exact List.mem_append_left _ hx

theorem steps5_alloc_mono {σ σ' : State Fm Qm} (h : Steps L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ s ih => exact fun x hx => step5_alloc_mono s x (ih x hx)

section SetGeneral
variable {V : Type} {fm : FailureModel V} {M : Mechanism (State Fm Qm) V} {d₀ : Img V}

/-- **MC-T26(g)(ii) `persist_safe_eq`**, every set-extensional logic. -/
theorem persist_safe_eq5 (hS : Setext5 L) (hC : CorrectEq5 fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ) :
    M.clean d ∧ RecE StEq5 M d σ ∧ ∃ σ₁, StEq5 σ σ₁ ∧ Reachable L σ₁ := by
  obtain ⟨h1, h2, σ₁, he, hc⟩ := sys_safeE stEq5_equiv (tsys5_respects hS) hC h0c
    ⟨genesis, h0r, stEq5_equiv.refl _⟩ h
  exact ⟨h1, h2, σ₁, he, committed_iff_steps5.1 hc⟩

/-- **MC-T26(g)(ii) `persist_no_reABA_eq`**. -/
theorem persist_no_reABA_eq5 (hS : Setext5 L) (hC : CorrectEq5 fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ)
    (h' : SysReach (tsys5 L) fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  obtain ⟨hcl, hrec, _⟩ := persist_safe_eq5 hS hC h0c h0r h
  obtain ⟨_, _, σ₁, he, hc⟩ := sys_safeE stEq5_equiv (tsys5_respects hS) hC hcl hrec h'
  intro x hx
  exact (he.2 x).2 (steps5_alloc_mono (committed_iff_steps5.1 hc) x hx)

/-- **MC-T26(g)(ii) `persist_crash_event_eq`**. -/
theorem persist_crash_event_eq5 (hS : Setext5 L) (hC : CorrectEq5 fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : State Fm Qm} (h : SysReach (tsys5 L) fm M d₀ genesis d σ) :
    (∀ t, (tsys5 L).Admissible t σ → ∀ k img e dev, CrashAfter fm d (M.prog d ((tsys5 L).apply t σ)) k img →
      Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ (RecE StEq5 M dev.dur σ ∨ RecE StEq5 M dev.dur ((tsys5 L).apply t σ)) ∧
      (M.ackAt d ((tsys5 L).apply t σ) ≤ k → RecE StEq5 M dev.dur ((tsys5 L).apply t σ))) ∧
    (∀ k img e dev, CrashAfter fm d [] k img → Interrupted fm M img e → Exec fm ⟨e, []⟩ (M.repair e) dev →
      M.clean dev.dur ∧ RecE StEq5 M dev.dur σ) := by
  obtain ⟨hcl, hrec, _⟩ := persist_safe_eq5 hS hC h0c h0r h
  refine ⟨fun t _ k img e dev hcr hi hx => crash_eventE hC hcl hrec hcr hi hx,
    fun k img e dev hcr hi hx => ?_⟩
  have h1 := hC.idle _ _ _ _ hcl hrec hcr
  obtain ⟨_, h2, h3⟩ := hC.repairCompletes _ _ _ (interrupted_preservesE hC hi h1) hx
  exact ⟨h2, h3⟩

/-- **MC-T26(h′) `serial_D2_eq`**. -/
theorem serial_D2_eq5 (hS : Setext5 L) (hC : CorrectEq5 fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis)
    {d : Img V} {hist : List (State Fm Qm)} {a : Nat}
    (h : Quintessence.C47.Block.TraceE (T := tsys5 L) StEq5 fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach (tsys5 L) fm M d₀ genesis d σ ∧ M.clean d ∧ RecE StEq5 M d σ ∧
      (∃ σ₁, StEq5 σ σ₁ ∧ Reachable L σ₁) ∧ a ≤ rest.length := by
  obtain ⟨σ, rest, he, hcl, hrec, ⟨σ₁, hss, hc⟩, hle⟩ :=
    Quintessence.C47.Block.serial_D2E stEq5_equiv (tsys5_respects hS) hC h0c ⟨genesis, h0r, stEq5_equiv.refl _⟩ h
  obtain ⟨σ', rest', he', hs⟩ := Quintessence.C47.Block.traceE_sysReach h
  rw [he] at he'
  cases he'
  exact ⟨σ, rest, he, hs, hcl, hrec, ⟨σ₁, hss, committed_iff_steps5.1 hc⟩, hle⟩

end SetGeneral

end Generic

/-- The invocation half of `Setext5` on L₅/E₅ (every `H`, no hypothesis; `invoke_setext_L5E`). -/
theorem setext5_inv_L5E (H : Str → Str) {σ1 σ2 : State Formula Query} (hF : SetEq σ1.F σ2.F)
    (hA : SetEq σ1.alloc σ2.alloc) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    ResEquiv5 (invoke (L5 H (cost5 H)) σ1 p o args w zf) (invoke (L5 H (cost5 H)) σ2 p o args w zf) :=
  invoke_setext_L5E H hF hA p o args w zf

/-! ## (e) An injective block encoding of C-5 states and two concrete backends -/

section Enc
variable (Fm Qm)

abbrev Blk5 := Fact Fm Qm ⊕ Nat

variable {Fm Qm}

def lefts5 : List (Blk5 Fm Qm) → List (Fact Fm Qm)
  | [] => []
  | .inl f :: l => f :: lefts5 l
  | .inr _ :: l => lefts5 l

def rights5 : List (Blk5 Fm Qm) → List Nat
  | [] => []
  | .inl _ :: l => rights5 l
  | .inr x :: l => x :: rights5 l

def enc5 (σ : State Fm Qm) : List (Blk5 Fm Qm) := σ.F.map Sum.inl ++ σ.alloc.map Sum.inr

def dec5 (l : List (Blk5 Fm Qm)) : Option (State Fm Qm) :=
  if (lefts5 l).map Sum.inl ++ (rights5 l).map Sum.inr = l then some ⟨lefts5 l, rights5 l⟩ else none

theorem lefts5_append (a b : List (Blk5 Fm Qm)) : lefts5 (a ++ b) = lefts5 a ++ lefts5 b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [lefts5, ih]

theorem rights5_append (a b : List (Blk5 Fm Qm)) : rights5 (a ++ b) = rights5 a ++ rights5 b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [rights5, ih]

theorem lefts5_inl (F : List (Fact Fm Qm)) : lefts5 (F.map Sum.inl) = F := by
  induction F with
  | nil => rfl
  | cons x F ih => simp [lefts5, ih]

theorem lefts5_inr (A : List Nat) : lefts5 (A.map Sum.inr : List (Blk5 Fm Qm)) = [] := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [lefts5, ih]

theorem rights5_inl (F : List (Fact Fm Qm)) : rights5 (F.map Sum.inl : List (Blk5 Fm Qm)) = [] := by
  induction F with
  | nil => rfl
  | cons x F ih => simp [rights5, ih]

theorem rights5_inr (A : List Nat) : rights5 (A.map Sum.inr : List (Blk5 Fm Qm)) = A := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [rights5, ih]

theorem dec5_enc5 (σ : State Fm Qm) : dec5 (enc5 σ) = some σ := by
  have hl : lefts5 (enc5 σ) = σ.F := by rw [enc5, lefts5_append, lefts5_inl, lefts5_inr, List.append_nil]
  have hr : rights5 (enc5 σ) = σ.alloc := by rw [enc5, rights5_append, rights5_inl, rights5_inr, List.nil_append]
  unfold dec5; rw [hl, hr]; simp [enc5]

theorem dec5_some {x : List (Blk5 Fm Qm)} {σ : State Fm Qm} (h : dec5 x = some σ) : x = enc5 σ := by
  unfold dec5 at h
  split at h
  · rename_i he; cases h; exact he.symm
  · cases h

end Enc

/-- Shadow-root copy-on-write over C-5 states. -/
def cowSt5 : Mechanism (State Fm Qm) (CBlk (Blk5 Fm Qm)) := (cow (B := Blk5 Fm Qm)).comap enc5 dec5
/-- The redo log over C-5 states. -/
def redoSt5 : Mechanism (State Fm Qm) (RBlk (Blk5 Fm Qm)) := (redo (B := Blk5 Fm Qm)).comap enc5 dec5

theorem cowSt5_correct : Correct (fmReorder _) (cowSt5 (Fm := Fm) (Qm := Qm)) :=
  correct_comap_spec dec5_enc5 (fun _ _ => dec5_some) (cow_correct (fmReorder_honest _) (fmReorder_subset _))
theorem redoSt5_correct : Correct (fmReorder _) (redoSt5 (Fm := Fm) (Qm := Qm)) :=
  correct_comap_spec dec5_enc5 (fun _ _ => dec5_some) (redo_correct (fmReorder_honest _) (fmReorder_subset _))

def junkC5 : Img (CBlk (Blk5 Fm Qm)) := fun _ => .junk
def cowInit5 : Img (CBlk (Blk5 Fm Qm)) :=
  upd (applyW junkC5 (cowPages junkC5 (enc5 (genesis : State Fm Qm)))) 0
    (.root (!activeSlot (junkC5 (Fm := Fm) (Qm := Qm))) (enc5 (genesis : State Fm Qm)).length)
def junkR5 : Img (RBlk (Blk5 Fm Qm)) := fun _ => .junk
def redoInit5 : Img (RBlk (Blk5 Fm Qm)) := upd (applyW junkR5 (ckptE (enc5 (genesis : State Fm Qm)))) 0 .clear

theorem cowInit5_clean : (cowSt5 (Fm := Fm) (Qm := Qm)).clean cowInit5 := trivial
theorem cowInit5_recover : (cowSt5 (Fm := Fm) (Qm := Qm)).recover cowInit5 = some genesis := by
  show (cowRecover cowInit5).bind dec5 = some genesis
  rw [cowInit5, cow_published]; exact dec5_enc5 _

theorem redoInit5_clean : (redoSt5 (Fm := Fm) (Qm := Qm)).clean redoInit5 :=
  (redo_home_written junkR5 (enc5 (genesis : State Fm Qm))).2
theorem redoInit5_recover : (redoSt5 (Fm := Fm) (Qm := Qm)).recover redoInit5 = some genesis := by
  show (redoRecover redoInit5).bind dec5 = some genesis
  rw [redoInit5, (redo_home_written junkR5 (enc5 (genesis : State Fm Qm))).1]; exact dec5_enc5 _

/-- **MC-T26(e)**, copy-on-write, every logic. -/
theorem persist_cow_instance5 (L : Logic5 Fm Qm) :
    Correct (fmReorder _) (cowSt5 (Fm := Fm) (Qm := Qm)) ∧ FlushCanSucceed (fmReorder (CBlk (Blk5 Fm Qm))) ∧
    (cowSt5 (Fm := Fm) (Qm := Qm)).clean cowInit5 ∧ (cowSt5 (Fm := Fm) (Qm := Qm)).recover cowInit5 = some genesis ∧
    ∀ σ, (∃ d, SysReach (tsys5 L) (fmReorder _) cowSt5 cowInit5 genesis d σ) ↔ Reachable L σ :=
  ⟨cowSt5_correct, Quintessence.C44.Persist.fmReorder_flush _, cowInit5_clean, cowInit5_recover,
    persist_reachable_iff5 cowSt5_correct (Quintessence.C44.Persist.fmReorder_flush _) cowInit5_clean cowInit5_recover⟩

/-- **MC-T26(e)**, redo log, every logic. -/
theorem persist_redo_instance5 (L : Logic5 Fm Qm) :
    Correct (fmReorder _) (redoSt5 (Fm := Fm) (Qm := Qm)) ∧ FlushCanSucceed (fmReorder (RBlk (Blk5 Fm Qm))) ∧
    (redoSt5 (Fm := Fm) (Qm := Qm)).clean redoInit5 ∧ (redoSt5 (Fm := Fm) (Qm := Qm)).recover redoInit5 = some genesis ∧
    ∀ σ, (∃ d, SysReach (tsys5 L) (fmReorder _) redoSt5 redoInit5 genesis d σ) ↔ Reachable L σ :=
  ⟨redoSt5_correct, Quintessence.C44.Persist.fmReorder_flush _, redoInit5_clean, redoInit5_recover,
    persist_reachable_iff5 redoSt5_correct (Quintessence.C44.Persist.fmReorder_flush _) redoInit5_clean redoInit5_recover⟩

/-! ## FA-7 and the FS-16.4 fifth bullet on L₅/E₅ -/

/-- The `Kid` installation as a transaction (`Alloc05`'s choice `[7]`). -/
def tKid : Tx5 Formula Query := .mc 1 [.installOp code0] [7]

theorem tKid_res (H : Str → Str) : result5 (L5 H (cost5 H)) tKid genesis = some (σK 7) := by
  have e : (Alloc05 (L5 H (cost5 H))).mc genesis 1 [MetaOpP.installOp code0] = [7] := rfl
  have hadm : admissibleMP (L5 H (cost5 H)) (genesis : State Formula Query) [MetaOpP.installOp code0] [7] = true :=
    e ▸ (adm5_Alloc05 _).1 genesis 1 _
  obtain ⟨m, hm, hok⟩ := kid_mc_ok H [7] hadm
  cases hm
  exact result5_mc_iff.2 hok

theorem tKid_adm (H : Str → Str) : (tsys5 (L5 H (cost5 H))).Admissible tKid genesis :=
  (tsys5_admissible_iff _ _).2 ⟨_, tKid_res H⟩
theorem tKid_apply (H : Str → Str) : (tsys5 (L5 H (cost5 H))).apply tKid genesis = σK 7 :=
  tsys5_apply_ok (tKid_res H)

theorem genesis_not_after_σK5 (H : Str → Str) : ¬ Steps (L5 H (cost5 H)) (σK 7) genesis := by
  intro h
  have := steps5_alloc_mono h 7 (by simp [σK])
  simp [genesis, genesisIds] at this

/-- **FA-7 is necessary, on L₅/E₅** (C-4.12 `rollback_loses_ackE`): after `Kid`'s installation is
committed and acknowledged, a rollback to the initial image recovers `genesis`, which is not a
committed successor of `σK 7`. -/
theorem rollback_loses_ack5 (H : Str → Str) {V : Type} {fm : FailureModel V} {M : Mechanism (State Formula Query) V}
    (hC : Correct fm M) {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {dev : Dev V} (hx : Exec fm ⟨d₀, []⟩ (M.prog d₀ (σK 7)) dev) :
    SysReach (tsys5 (L5 H (cost5 H))) fm M d₀ genesis dev.dur (σK 7) ∧ M.recover dev.dur = some (σK 7) ∧
    M.recover d₀ = some genesis ∧ ¬ Steps (L5 H (cost5 H)) (σK 7) genesis := by
  have r1 : SysReach (tsys5 (L5 H (cost5 H))) fm M d₀ genesis dev.dur (σK 7) := by
    have := SysReach.commit (T := tsys5 (L5 H (cost5 H))) (fm := fm) (M := M) .init (tKid_adm H)
      (by rw [tKid_apply]; exact hx)
    rwa [tKid_apply] at this
  exact ⟨r1, (persist_safe5 hC h0c h0r r1).2.1, h0r, genesis_not_after_σK5 H⟩

/-- **The FS-16.4 fifth bullet is necessary, on L₅/E₅** (C-4.12 `background_loses_ackE`). -/
theorem background_loses_ack5 (H : Str → Str) {V : Type} {fm : FailureModel V}
    {M : Mechanism (State Formula Query) V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {dev : Dev V} (hx : Exec fm ⟨d₀, []⟩ (M.prog d₀ (σK 7)) dev)
    {bg : Dev V} (hbg : Exec fm ⟨dev.dur, []⟩ (M.prog dev.dur genesis) bg) :
    SysReach (tsys5 (L5 H (cost5 H))) fm M d₀ genesis dev.dur (σK 7) ∧ M.clean bg.dur ∧
    M.recover bg.dur = some genesis ∧ ¬ Steps (L5 H (cost5 H)) (σK 7) genesis := by
  obtain ⟨r1, h1, _, h3⟩ := rollback_loses_ack5 H hC h0c h0r hx
  obtain ⟨_, _, hcl⟩ := persist_safe5 hC h0c h0r r1
  obtain ⟨_, h4, h5⟩ := hC.complete _ _ _ _ hcl h1 hbg
  exact ⟨r1, h4, h5, h3⟩

/-- Non-vacuity: copy-on-write under FM-R reaches `(dev, σK 7)` on `tsys5 L₅`. -/
theorem rollback_loses_ack5_instance (H : Str → Str) :
    ∃ dev, Exec (fmReorder _) ⟨cowInit5, []⟩ (cowSt5.prog cowInit5 (σK 7)) dev ∧
      SysReach (tsys5 (L5 H (cost5 H))) (fmReorder _) cowSt5 cowInit5 genesis dev.dur (σK 7) := by
  obtain ⟨dev, hx⟩ := exec_exists (Quintessence.C44.Persist.fmReorder_flush _) (cowSt5.prog cowInit5 (σK 7)) ⟨cowInit5, []⟩
  refine ⟨dev, hx, ?_⟩
  have := SysReach.commit (T := tsys5 (L5 H (cost5 H))) (fm := fmReorder _) (M := cowSt5) .init (tKid_adm H)
    (by rw [tKid_apply]; exact hx)
  rwa [tKid_apply] at this

end Quintessence.C5.Persist5
