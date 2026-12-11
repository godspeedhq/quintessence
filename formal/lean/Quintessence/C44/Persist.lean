import Quintessence.C44.Checks
import Quintessence.Persistence.Obligations
import Quintessence.Persistence.ShadowRoot
import Quintessence.Persistence.RedoLog

/-!
# MC-T26: persistence refinement of Model-C4.4 (FS-16 against F-010) (F-012)

Status: **Machine-checked.** `Quintessence.Persistence` (F-010) is imported
unchanged; nothing in `C43/` or `Persistence/` is edited. New definitions on
F-010's types (`Mechanism.comap`) are added in this file.

## The instantiation (C-4.4 §1.6 N5, row C-16.1-SEQ)

`tsys : Persistence.TSys` has
* `State := ` Model-C4.4 states `(F, Alloc)` (whole state: `F` **and** `Alloc`);
* `Tx := ` a commit **with** its allocator choice (`Tx.inv … zf`, `Tx.mc … M`);
* `Admissible t σ :=` the result of `t` at `σ` is `ok`;
* `apply t σ :=` the post-state if `ok`, else `σ`;
* `Valid := C44.Reachable`.

`committed_iff_reachable : tsys.Committed genesis σ ↔ Reachable σ`.

## MC-T26 (a)–(e)

* (a) `persist_safe`; (b) `persist_ack_durable`; (c) `persist_no_reABA`,
  `persist_minted_fresh`, `persist_no_resurrection`; (d) `persist_reachable_iff`,
  `persist_backend_independent`; (e) `Mechanism.comap`, `correct_comap`,
  `correct_comap_spec`, `enc`/`dec`, `cowSt_correct`, `redoSt_correct`,
  `Cex.persist_cow_instance`, `Cex.persist_redo_instance`, `Cex.persist_kmap_crash`.

## Failure-model assumptions (FS-16.5), as hypotheses

| FS-16.5 | Lean | Where it enters |
|---|---|---|
| FA-1 HonestFlush | `HonestFlush fm` | hypothesis of `cowSt_correct_of`, `redoSt_correct_of` (and so of every MC-T26 instance for `cow`/`redo`) |
| FA-2 CrashSubset | `CrashSubset fm` | same |
| FA-3 FlushCanSucceed | `FlushCanSucceed fm` | hypothesis of (d) only (`persist_reachable_iff`, `persist_backend_independent`) and of the existence half of the concrete run |
| FA-4 process model | structural: `Exec`, `CrashAfter` (volatile `pend` lost at a crash), `Img V := Nat → V` (unbounded) | no hypothesis; a resource fault is a non-resumption (no `SysReach` successor) |
| FA-5 seriality | structural: `SysReach` (one commit in flight) | no hypothesis |
| FA-6 corruption | subsumed by FA-2 (`CrashSubset`: no invented values, no torn blocks); detected corruption = `recover = none`, which `SysReach` never resumes from (D7) | no extra hypothesis |

For a **general** backend, MC-T26 (a)–(c) assume only `Correct fm M` (FS-16.4):
FA-1/FA-2 are whatever was used to prove `Correct`.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Quintessence.Persistence

/-- **Transport of a mechanism along an encoding** (FS-16.4, FS-1.1
representation layer; row C-16.4-ENC). A mechanism over block lists `σ` becomes
one over abstract states `τ` through `enc : τ → σ` with partial inverse `dec`. -/
def Mechanism.comap {σ τ V : Type} (M : Mechanism σ V) (enc : τ → σ) (dec : σ → Option τ) :
    Mechanism τ V where
  recover d := (M.recover d).bind dec
  clean := M.clean
  prog d s := M.prog d (enc s)
  ackAt d s := M.ackAt d (enc s)
  repair := M.repair

theorem comap_recover {σ τ V : Type} {M : Mechanism σ V} {enc : τ → σ} {dec : σ → Option τ}
    {d : Img V} {s : τ} (h : (M.comap enc dec).recover d = some s) :
    ∃ x, M.recover d = some x ∧ dec x = some s := by
  simp only [Mechanism.comap, Option.bind_eq_some_iff] at h; exact h

/-- **`correct_comap`**: `Correct` is preserved by any encoding with a left
inverse (`dec ∘ enc = some`). Stronger than the C-4.4 row (no injectivity
hypothesis on `dec` is needed). -/
theorem correct_comap {σ τ V : Type} {fm : FailureModel V} {M : Mechanism σ V}
    {enc : τ → σ} {dec : σ → Option τ} (hde : ∀ s, dec (enc s) = some s) (hC : Correct fm M) :
    Correct fm (M.comap enc dec) where
  atomic := by
    intro d s s' k img hcl hr hcr
    obtain ⟨x, hx, hdx⟩ := comap_recover hr
    rcases hC.atomic d x (enc s') k img hcl hx hcr with h | h
    · left; simp [Mechanism.comap, h, hdx]
    · right; simp [Mechanism.comap, h, hde]
  durable := by
    intro d s s' k img hcl hr hk hcr
    obtain ⟨x, hx, _⟩ := comap_recover hr
    have := hC.durable d x (enc s') k img hcl hx hk hcr
    simp [Mechanism.comap, this, hde]
  ackIn := fun d s' => hC.ackIn d (enc s')
  complete := by
    intro d s s' dev hcl hr hx
    obtain ⟨x, hxr, _⟩ := comap_recover hr
    obtain ⟨h1, h2, h3⟩ := hC.complete d x (enc s') dev hcl hxr hx
    exact ⟨h1, h2, by simp [Mechanism.comap, h3, hde]⟩
  repairSafe := by
    intro d s k img hr hcr
    obtain ⟨x, hx, hdx⟩ := comap_recover hr
    have := hC.repairSafe d x k img hx hcr
    simp [Mechanism.comap, this, hdx]
  repairCompletes := by
    intro d s dev hr hx
    obtain ⟨x, hxr, hdx⟩ := comap_recover hr
    obtain ⟨h1, h2, h3⟩ := hC.repairCompletes d x dev hxr hx
    exact ⟨h1, h2, by simp [Mechanism.comap, h3, hdx]⟩
  idle := by
    intro d s k img hcl hr hcr
    obtain ⟨x, hx, hdx⟩ := comap_recover hr
    have := hC.idle d x k img hcl hx hcr
    simp [Mechanism.comap, this, hdx]

/-- `correct_comap` with exactly the hypotheses of C-4.4 row C-16.4-ENC. -/
theorem correct_comap_spec {σ τ V : Type} {fm : FailureModel V} {M : Mechanism σ V}
    {enc : τ → σ} {dec : σ → Option τ} :
    (∀ s, dec (enc s) = some s) → (∀ x s, dec x = some s → x = enc s) →
      Correct fm M → Correct fm (M.comap enc dec) :=
  fun h1 _ h3 => correct_comap h1 h3

/-- `SysReach` composes: a configuration reachable from one reached from `(d₀, s₀)`
is reached from `(d₀, s₀)`. -/
theorem sysReach_trans {T : TSys} {V : Type} {fm : FailureModel V} {M : Mechanism T.State V}
    {d₀ d d' : Img V} {s₀ s s' : T.State}
    (h1 : SysReach T fm M d₀ s₀ d s) (h2 : SysReach T fm M d s d' s') : SysReach T fm M d₀ s₀ d' s' := by
  induction h2 with
  | init => exact h1
  | commit _ ha hx ih => exact .commit ih ha hx
  | crash _ ha hcr hi hx hr ih => exact .crash ih ha hcr hi hx hr
  | idleCrash _ hcr hi hx hr ih => exact .idleCrash ih hcr hi hx hr

end Quintessence.Persistence

namespace Quintessence.C44.Persist

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.Persistence
open Quintessence.C44 (Step Steps Reachable)

/-! ## The transition system (row C-16.1-SEQ) -/

/-- A commit **with** its allocator choice (§1.6 N5). -/
inductive Tx where
  | inv (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
  | mc (p : Nat) (ops : List MetaOpR) (M : List Nat)

/-- The Model-C4.4 result of a commit with its choice: `some σ′` iff `ok`. -/
def result : Tx → St → Option St
  | .inv p o args w zf, σ => match invoke L0 σ p o args w zf with
    | .ok σ' _ _ => some σ'
    | _ => none
  | .mc p ops M, σ => match metaCommitR σ p ops M with
    | .ok σ' _ => some σ'
    | _ => none

/-- The Idents a commit with its choice mints (its `Z`-column or its `M`). -/
def mintsOf : Tx → St → List Nat
  | .inv p o args w zf, σ => match invoke L0 σ p o args w zf with
    | .ok _ Z _ => Z.map (fun e => e.2.2)
    | _ => []
  | .mc _ _ M, _ => M

/-- **`C44.Persist.tsys`** (C-4.4 MC-T26). -/
def tsys : TSys where
  State := St
  Tx := Tx
  Valid := Reachable
  Admissible t σ := (result t σ).isSome = true
  apply t σ := (result t σ).getD σ

/-- spec `tsys_admissible_iff`. -/
theorem tsys_admissible_iff (t : Tx) (σ : St) :
    tsys.Admissible t σ ↔ ∃ σ', result t σ = some σ' := by
  show (result t σ).isSome = true ↔ _
  cases result t σ <;> simp

/-- spec `tsys_apply_ok`. -/
theorem tsys_apply_ok {t : Tx} {σ σ' : St} (h : result t σ = some σ') : tsys.apply t σ = σ' := by
  show (result t σ).getD σ = σ'; rw [h]; rfl

/-- spec `tsys_apply_fail`: a failed commit leaves the state unchanged (FS-2.8, D5). -/
theorem tsys_apply_fail {t : Tx} {σ : St} (h : result t σ = none) : tsys.apply t σ = σ := by
  show (result t σ).getD σ = σ; rw [h]; rfl

/-- `ok` results in terms of the core functions. -/
theorem result_inv_iff {p o args w zf} {σ σ' : St} :
    result (.inv p o args w zf) σ = some σ' ↔ ∃ Z outs, invoke L0 σ p o args w zf = .ok σ' Z outs := by
  simp only [result]
  split <;> simp_all

theorem result_mc_iff {p ops M} {σ σ' : St} :
    result (.mc p ops M) σ = some σ' ↔ metaCommitR σ p ops M = .ok σ' M := by
  simp only [result]
  constructor
  · intro h
    split at h
    · rename_i σ1 M1 hm
      cases h
      obtain ⟨_, _, _, rfl, _⟩ := metaCommitR_ok hm
      exact hm
    · cases h
  · intro h; rw [h]

/-- One `tsys` transition is one Model-C4.4 step, and conversely. -/
theorem step_iff_tx {σ σ' : St} : Step σ σ' ↔ ∃ t, tsys.Admissible t σ ∧ tsys.apply t σ = σ' := by
  constructor
  · intro h
    cases h with
    | inv p o args w zf Z outs h =>
      have hr : result (.inv p o args w zf) σ = some σ' := result_inv_iff.2 ⟨Z, outs, h⟩
      exact ⟨.inv p o args w zf, (tsys_admissible_iff _ _).2 ⟨_, hr⟩, tsys_apply_ok hr⟩
    | mc p ops M h =>
      have hr : result (.mc p ops M) σ = some σ' := result_mc_iff.2 h
      exact ⟨.mc p ops M, (tsys_admissible_iff _ _).2 ⟨_, hr⟩, tsys_apply_ok hr⟩
  · rintro ⟨t, ha, rfl⟩
    obtain ⟨σ1, hr⟩ := (tsys_admissible_iff _ _).1 ha
    rw [tsys_apply_ok hr]
    cases t with
    | inv p o args w zf =>
      obtain ⟨Z, outs, h⟩ := result_inv_iff.1 hr
      exact .inv p o args w zf Z outs h
    | mc p ops M => exact .mc p ops M (result_mc_iff.1 hr)

theorem chain_steps {σ σ' : tsys.State} {ts : List tsys.Tx} (h : tsys.Chain σ ts σ') : Steps σ σ' := by
  induction h with
  | nil => exact .refl _
  | cons ha _ ih => exact Steps.head (step_iff_tx.2 ⟨_, ha, rfl⟩) ih

theorem steps_committed {σ σ' : St} (h : Steps σ σ') : tsys.Committed σ σ' := by
  induction h with
  | refl => exact TSys.committed_refl _
  | tail _ st ih =>
    obtain ⟨t, ha, rfl⟩ := step_iff_tx.1 st
    exact TSys.committed_step ih ha

/-- `Committed` in `tsys` is exactly `Steps` of Model-C4.4. -/
theorem committed_iff_steps {σ σ' : St} : tsys.Committed σ σ' ↔ Steps σ σ' :=
  ⟨fun ⟨_, h⟩ => chain_steps h, steps_committed⟩

/-- **`committed_iff_reachable`** (§1.6 N5): `tsys.Committed genesis σ ↔ Reachable σ`. -/
theorem committed_iff_reachable (σ : St) : tsys.Committed genesis σ ↔ Reachable σ := committed_iff_steps

/-- `Valid` (= reachability) is preserved by every admissible transition. -/
theorem tsys_preserves : tsys.Preserves := by
  intro t s hv ha
  exact C44.Reachable.step hv (step_iff_tx.2 ⟨t, ha, rfl⟩)

/-! ## MC-T26 (a)–(d), for every backend satisfying `Correct` -/

section General
variable {V : Type} {fm : FailureModel V} {M : Mechanism St V} {d₀ : Img V}

/-- **MC-T26(a) Safety (`persist_safe`).** For every block type, failure model and
mechanism with `Correct fm M`, from a clean image denoting genesis: every
configuration the serial system reaches, through any commits, crashes and
interrupted recoveries, has a reachable current state, and its image recovers to
exactly that state (whole-state recovery, D1). -/
theorem persist_safe (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ : St} (h : SysReach tsys fm M d₀ genesis d σ) :
    Reachable σ ∧ M.recover d = some σ ∧ M.clean d := by
  obtain ⟨hcl, hr, hc⟩ := sys_safe hC h0c h0r h
  exact ⟨(committed_iff_reachable σ).1 hc, hr, hcl⟩

/-- **MC-T26(b) Acknowledged durability (`persist_ack_durable`).** If `(d, σ)` is
reached (for example right after `σ` was acknowledged), every configuration
reachable from it denotes a Model-C4.4 successor of `σ` (D2, D3). -/
theorem persist_ack_durable (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsys fm M d₀ genesis d σ)
    (h' : SysReach tsys fm M d σ d' σ') : Steps σ σ' := by
  obtain ⟨_, hr, hcl⟩ := persist_safe hC h0c h0r h
  exact committed_iff_steps.1 (sys_ack_durable hC hcl hr h')

/-- **MC-T26(c), external no-ABA (`persist_no_reABA`).** In (b), `Alloc_σ ⊆ Alloc_σ′`. -/
theorem persist_no_reABA (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsys fm M d₀ genesis d σ)
    (h' : SysReach tsys fm M d σ d' σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  C44.never_reminted (persist_safe hC h0c h0r h).1 (persist_ack_durable hC h0c h0r h h')

/-- Every Ident minted by an admitted commit with its choice is outside the
pre-state's `Alloc` and inside the post-state's. -/
theorem mints_fresh {t : Tx} {σ1 σ2 : St} (h : result t σ1 = some σ2) :
    ∀ z ∈ mintsOf t σ1, z ∉ σ1.alloc ∧ z ∈ σ2.alloc := by
  cases t with
  | inv p o args w zf =>
    obtain ⟨Z, outs, hI⟩ := result_inv_iff.1 h
    intro z hz
    simp only [mintsOf, hI] at hz
    exact (minted_once_invoke hI).2 z hz
  | mc p ops M =>
    intro z hz
    exact (C44.minted_once_meta (result_mc_iff.1 h)).2 z hz

/-- **MC-T26(c), "every Ident minted on the way is new" (`persist_minted_fresh`).**
In (b), for every decomposition `σ →* σ₁ →ᵗ σ₂ →* σ′` of a Model-C4.4 run from `σ`
to `σ′`, every Ident minted by the admitted commit `t` is outside `Alloc_σ` (so no
Ident revealed by a released state is minted again) and inside `Alloc_σ′`. -/
theorem persist_minted_fresh (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d : Img V} {σ σ1 σ2 σ' : St} (h : SysReach tsys fm M d₀ genesis d σ)
    {t : Tx} (h1 : Steps σ σ1) (ht : result t σ1 = some σ2) (h2 : Steps σ2 σ') :
    ∀ z ∈ mintsOf t σ1, z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  have hr := (persist_safe hC h0c h0r h).1
  intro z hz
  obtain ⟨hz1, hz2⟩ := mints_fresh ht z hz
  refine ⟨fun hm => hz1 (C44.never_reminted hr h1 z hm), ?_⟩
  have hr2 : Reachable σ2 := C44.Reachable.step (C44.reachable_steps hr h1)
    (step_iff_tx.2 ⟨t, (tsys_admissible_iff _ _).2 ⟨_, ht⟩, tsys_apply_ok ht⟩)
  exact C44.never_reminted hr2 h2 z hz2

/-- **MC-T26(c), external no-resurrection (`persist_no_resurrection`).** In (b),
every `i ∈ Alloc_σ \ Gen` with `i ∉ live(F_σ)` has `i ∉ live(F_σ′)`. -/
theorem persist_no_resurrection (hC : Correct fm M) (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {d d' : Img V} {σ σ' : St} (h : SysReach tsys fm M d₀ genesis d σ)
    (h' : SysReach tsys fm M d σ d' σ') {i : Nat} (ha : i ∈ σ.alloc) (hg : i ∉ genesisIds)
    (hl : i ∉ live L0 σ.F) : i ∉ live L0 σ'.F :=
  C44.no_resurrection (persist_safe hC h0c h0r h).1 (persist_ack_durable hC h0c h0r h h') ha hg hl

/-- **MC-T26(d) Completeness (`persist_reachable_iff`)**, under FA-3. -/
theorem persist_reachable_iff (hC : Correct fm M) (hs : FlushCanSucceed fm)
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis) (σ : St) :
    (∃ d, SysReach tsys fm M d₀ genesis d σ) ↔ Reachable σ :=
  (reachable_iff_committed (T := tsys) (M := M) hC hs h0c h0r σ).trans (committed_iff_reachable σ)

end General

/-- **MC-T26(d) Backend independence (`persist_backend_independent`).** Two
admissible backends, over possibly different block types and failure models (each
with FA-3), resume at exactly the same states. -/
theorem persist_backend_independent {V₁ V₂ : Type} {fm₁ : FailureModel V₁} {fm₂ : FailureModel V₂}
    {M₁ : Mechanism St V₁} {M₂ : Mechanism St V₂}
    (h₁ : Correct fm₁ M₁) (hs₁ : FlushCanSucceed fm₁) (h₂ : Correct fm₂ M₂) (hs₂ : FlushCanSucceed fm₂)
    {d₁ : Img V₁} {d₂ : Img V₂} (c₁ : M₁.clean d₁) (r₁ : M₁.recover d₁ = some genesis)
    (c₂ : M₂.clean d₂) (r₂ : M₂.recover d₂ = some genesis) (σ : St) :
    (∃ d, SysReach tsys fm₁ M₁ d₁ genesis d σ) ↔ (∃ d, SysReach tsys fm₂ M₂ d₂ genesis d σ) :=
  backend_independent (T := tsys) (M₁ := M₁) (M₂ := M₂) h₁ hs₁ h₂ hs₂ c₁ r₁ c₂ r₂ σ

/-! ## Impossibility without the failure-model assumptions (FS-16.5, L-51) -/

/-- Under lost writes (FM-L), **no** mechanism over Model-C4.4 states is
acknowledged-durable from a clean image denoting genesis: some reachable state
differs from genesis (`σK`, the `K_map` installation). -/
theorem persist_lostFlush_impossible {V : Type} (M : Mechanism St V) {d : Img V}
    (hcl : M.clean d) (hr : M.recover d = some genesis) : ¬ AckDurable (fmLostFlush V) M := by
  intro hD
  have := lostFlush_no_durability M hD hcl hr (s' := Quintessence.C43.P2.KMapRun.σK)
  have h2 : Fact.rel 7 1 .frozen [.str, .str] ∈ Quintessence.C43.P2.KMapRun.σK.F :=
    (Quintessence.C43.P2.KMapRun.kmap_repaired_runs).2.2.1
  rw [← this] at h2; simp [genesis] at h2

/-! ## (e) Non-vacuity: an injective block encoding and two concrete backends -/

/-- Blocks: one per fact, one per allocated Ident. -/
abbrev Blk := FactL ⊕ Nat

def lefts : List Blk → List FactL
  | [] => []
  | .inl f :: l => f :: lefts l
  | .inr _ :: l => lefts l

def rights : List Blk → List Nat
  | [] => []
  | .inl _ :: l => rights l
  | .inr x :: l => x :: rights l

/-- **The encoding** `enc : State → List Blk` (FS-1.1 representation layer). -/
def enc (σ : St) : List Blk := σ.F.map Sum.inl ++ σ.alloc.map Sum.inr

/-- Its partial inverse: decode, and accept only canonical encodings. -/
def dec (l : List Blk) : Option St :=
  if (lefts l).map Sum.inl ++ (rights l).map Sum.inr = l then some ⟨lefts l, rights l⟩ else none

theorem lefts_append (a b : List Blk) : lefts (a ++ b) = lefts a ++ lefts b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [lefts, ih]

theorem rights_append (a b : List Blk) : rights (a ++ b) = rights a ++ rights b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [rights, ih]

theorem lefts_inl (F : List FactL) : lefts (F.map Sum.inl) = F := by
  induction F with
  | nil => rfl
  | cons x F ih => simp [lefts, ih]

theorem lefts_inr (A : List Nat) : lefts (A.map Sum.inr) = [] := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [lefts, ih]

theorem rights_inl (F : List FactL) : rights (F.map Sum.inl) = [] := by
  induction F with
  | nil => rfl
  | cons x F ih => simp [rights, ih]

theorem rights_inr (A : List Nat) : rights (A.map Sum.inr) = A := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [rights, ih]

theorem dec_enc (σ : St) : dec (enc σ) = some σ := by
  have hl : lefts (enc σ) = σ.F := by rw [enc, lefts_append, lefts_inl, lefts_inr, List.append_nil]
  have hr : rights (enc σ) = σ.alloc := by rw [enc, rights_append, rights_inl, rights_inr, List.nil_append]
  unfold dec; rw [hl, hr]; simp [enc]

theorem dec_some {x : List Blk} {σ : St} (h : dec x = some σ) : x = enc σ := by
  unfold dec at h
  split at h
  · rename_i he; cases h; exact he.symm
  · cases h

/-- `enc` is injective. -/
theorem enc_inj {σ σ' : St} (h : enc σ = enc σ') : σ = σ' := by
  have := dec_enc σ; rw [h, dec_enc] at this; exact (Option.some.inj this).symm

/-- Shadow-root copy-on-write over Model-C4.4 states. -/
def cowSt : Mechanism St (CBlk Blk) := (cow (B := Blk)).comap enc dec
/-- The redo log over Model-C4.4 states. -/
def redoSt : Mechanism St (RBlk Blk) := (redo (B := Blk)).comap enc dec

/-- `cowSt` is an admissible backend under **FA-1 and FA-2**. -/
theorem cowSt_correct_of {fm : FailureModel (CBlk Blk)} (hf : HonestFlush fm) (hc : CrashSubset fm) :
    Correct fm cowSt :=
  correct_comap_spec dec_enc (fun _ _ => dec_some) (cow_correct hf hc)

/-- `redoSt` is an admissible backend under **FA-1 and FA-2**. -/
theorem redoSt_correct_of {fm : FailureModel (RBlk Blk)} (hf : HonestFlush fm) (hc : CrashSubset fm) :
    Correct fm redoSt :=
  correct_comap_spec dec_enc (fun _ _ => dec_some) (redo_correct hf hc)

theorem cowSt_correct : Correct (fmReorder _) cowSt :=
  cowSt_correct_of (fmReorder_honest _) (fmReorder_subset _)
theorem redoSt_correct : Correct (fmReorder _) redoSt :=
  redoSt_correct_of (fmReorder_honest _) (fmReorder_subset _)

theorem fmReorder_flush (V : Type) : FlushCanSucceed (fmReorder V) := fun _ _ => rfl

/-- Clean initial images denoting genesis. -/
def junkC : Img (CBlk Blk) := fun _ => .junk
def cowInit : Img (CBlk Blk) :=
  upd (applyW junkC (cowPages junkC (enc genesis))) 0 (.root (!activeSlot junkC) (enc genesis).length)
def junkR : Img (RBlk Blk) := fun _ => .junk
def redoInit : Img (RBlk Blk) := upd (applyW junkR (ckptE (enc genesis))) 0 .clear

theorem cowInit_clean : cowSt.clean cowInit := trivial
theorem cowInit_recover : cowSt.recover cowInit = some genesis := by
  show (cowRecover cowInit).bind dec = some genesis
  rw [cowInit, cow_published]; exact dec_enc _

theorem redoInit_clean : redoSt.clean redoInit := (redo_home_written junkR (enc genesis)).2
theorem redoInit_recover : redoSt.recover redoInit = some genesis := by
  show (redoRecover redoInit).bind dec = some genesis
  rw [redoInit, (redo_home_written junkR (enc genesis)).1]; exact dec_enc _

namespace Cex

open Quintessence.C43.P2.KMapRun

/-- **`Cex.persist_cow_instance`**: MC-T26 (a)–(d) apply to copy-on-write over
Model-C4.4 states under FM-R (every hypothesis discharged). -/
theorem persist_cow_instance :
    Correct (fmReorder _) cowSt ∧ FlushCanSucceed (fmReorder (CBlk Blk)) ∧
    cowSt.clean cowInit ∧ cowSt.recover cowInit = some genesis ∧
    ∀ σ, (∃ d, SysReach tsys (fmReorder _) cowSt cowInit genesis d σ) ↔ Reachable σ :=
  ⟨cowSt_correct, fmReorder_flush _, cowInit_clean, cowInit_recover,
    persist_reachable_iff cowSt_correct (fmReorder_flush _) cowInit_clean cowInit_recover⟩

/-- **`Cex.persist_redo_instance`**: the same for the redo log. -/
theorem persist_redo_instance :
    Correct (fmReorder _) redoSt ∧ FlushCanSucceed (fmReorder (RBlk Blk)) ∧
    redoSt.clean redoInit ∧ redoSt.recover redoInit = some genesis ∧
    ∀ σ, (∃ d, SysReach tsys (fmReorder _) redoSt redoInit genesis d σ) ↔ Reachable σ :=
  ⟨redoSt_correct, fmReorder_flush _, redoInit_clean, redoInit_recover,
    persist_reachable_iff redoSt_correct (fmReorder_flush _) redoInit_clean redoInit_recover⟩

/-- The two concrete backends resume at exactly the same states. -/
theorem persist_cow_redo_same (σ : St) :
    (∃ d, SysReach tsys (fmReorder _) cowSt cowInit genesis d σ) ↔
      (∃ d, SysReach tsys (fmReorder _) redoSt redoInit genesis d σ) :=
  persist_backend_independent cowSt_correct (fmReorder_flush _) redoSt_correct (fmReorder_flush _)
    cowInit_clean cowInit_recover redoInit_clean redoInit_recover σ

/-- The `K_map` installation batch with its choice. -/
def tK : Tx := .mc 1 script [7, 8, 9, 10]
/-- The next commit: `put(k, v)` by principal 2 (no mints). -/
def tPut : Tx := .inv 2 8 [sv 107, sv 118] [] (fun _ => 0)

theorem tK_result : result tK genesis = some σK := result_mc_iff.2 C44.Cex.kmap_step

theorem tPut_admissible : tsys.Admissible tPut σK := by
  show (result tPut σK).isSome = true
  decide

/-- **`Cex.persist_kmap_crash` (MC-T26(e), the concrete run), generic part.** For
every backend `M` with `Correct fm M` (any failure model) and every clean image
denoting genesis: after the `K_map` installation is committed (any execution of
its device program), **every** crash at **any** point of the next commit (a
`put`), followed by any interrupted recoveries and a complete recovery, resumes at
a Model-C4.4-reachable state in which the frozen head `Map = 7` is still sealed
with `put = 8`, and that state is `σK` or its `put` successor. -/
theorem kmap_crash_all {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some genesis)
    {devK : Dev V} (hxK : Exec fm ⟨d₀, []⟩ (M.prog d₀ σK) devK)
    {k : Nat} {img e : Img V} {dev : Dev V} {r : St}
    (hcr : CrashAfter fm devK.dur (M.prog devK.dur (tsys.apply tPut σK)) k img)
    (hi : Interrupted fm M img e) (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) (hr : M.recover dev.dur = some r) :
    SysReach tsys fm M d₀ genesis devK.dur σK ∧ SysReach tsys fm M d₀ genesis dev.dur r ∧
    Reachable r ∧ (r = σK ∨ r = tsys.apply tPut σK) ∧
    Fact.rel 7 1 .frozen [.str, .str] ∈ r.F ∧ Fact.seal 7 8 ∈ r.F ∧ Fact.seal 7 9 ∈ r.F := by
  have hK : SysReach tsys fm M d₀ genesis devK.dur σK := by
    have ha : tsys.Admissible tK genesis := (tsys_admissible_iff _ _).2 ⟨_, tK_result⟩
    have := SysReach.commit (T := tsys) (fm := fm) (M := M) (d₀ := d₀) (s₀ := genesis) .init ha
      (by rw [tsys_apply_ok tK_result]; exact hxK)
    rwa [tsys_apply_ok tK_result] at this
  have hC2 : SysReach tsys fm M devK.dur σK dev.dur r := .crash .init tPut_admissible hcr hi hx hr
  have hR := sysReach_trans hK hC2
  obtain ⟨hrr, _, _⟩ := persist_safe hC h0c h0r hR
  have hsteps := persist_ack_durable hC h0c h0r hK hC2
  have hKr : Reachable σK := C44.Cex.σK_reachable
  obtain ⟨_, _, h1, h2, h3, _⟩ := kmap_repaired_runs
  obtain ⟨f1, f2⟩ := C44.frozen_steps hKr h1 hsteps
  -- which of the two states
  obtain ⟨hcl, hrK, _⟩ := sys_safe hC h0c h0r hK
  obtain ⟨_, hor, _⟩ := crash_event hC hcl hrK hcr hi hx
  refine ⟨hK, hR, hrr, ?_, f1, (f2 8).2 h2, (f2 9).2 h3⟩
  rcases hor with h | h <;> rw [hr] at h <;> cases h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **`Cex.persist_kmap_crash` (MC-T26(e)).** Concretely, for copy-on-write
(`cowSt`) and for the redo log (`redoSt`) over FM-R: such a run **exists** — the
`K_map` installation is committed, a crash strikes after the first device action
of the next commit, recovery completes — and it resumes at a reachable state with
the sealed frozen head (and the same holds for every such run, `kmap_crash_all`). -/
theorem persist_kmap_crash :
    (∃ dK d r, SysReach tsys (fmReorder _) cowSt cowInit genesis dK σK ∧
      SysReach tsys (fmReorder _) cowSt dK σK d r ∧
      (∃ img e, CrashAfter (fmReorder _) dK (cowSt.prog dK (tsys.apply tPut σK)) 1 img ∧
        Interrupted (fmReorder _) cowSt img e) ∧
      Reachable r ∧ Fact.rel 7 1 .frozen [.str, .str] ∈ r.F ∧ Fact.seal 7 8 ∈ r.F) ∧
    (∃ dK d r, SysReach tsys (fmReorder _) redoSt redoInit genesis dK σK ∧
      SysReach tsys (fmReorder _) redoSt dK σK d r ∧
      (∃ img e, CrashAfter (fmReorder _) dK (redoSt.prog dK (tsys.apply tPut σK)) 1 img ∧
        Interrupted (fmReorder _) redoSt img e) ∧
      Reachable r ∧ Fact.rel 7 1 .frozen [.str, .str] ∈ r.F ∧ Fact.seal 7 8 ∈ r.F) := by
  constructor
  · obtain ⟨devK, hxK⟩ := exec_exists (fmReorder_flush _) (cowSt.prog cowInit σK) ⟨cowInit, []⟩
    obtain ⟨dv, hdv⟩ := exec_exists (fmReorder_flush _) ((cowSt.prog devK.dur (tsys.apply tPut σK)).take 1)
      ⟨devK.dur, []⟩
    have hcr : CrashAfter (fmReorder _) devK.dur (cowSt.prog devK.dur (tsys.apply tPut σK)) 1
        (applyW dv.dur dv.pend) := ⟨dv, hdv, dv.pend, fun _ h => h, rfl⟩
    obtain ⟨dev, hx⟩ := exec_exists (fmReorder_flush _) (cowSt.repair (applyW dv.dur dv.pend))
      ⟨applyW dv.dur dv.pend, []⟩
    obtain ⟨hcl0, hrK0, _⟩ := sys_safe cowSt_correct cowInit_clean cowInit_recover
      (SysReach.commit (T := tsys) .init ((tsys_admissible_iff _ _).2 ⟨_, tK_result⟩)
        (by rw [tsys_apply_ok tK_result]; exact hxK))
    rw [tsys_apply_ok tK_result] at hrK0
    obtain ⟨_, hor, _⟩ := crash_event cowSt_correct hcl0 hrK0 hcr (.refl _) hx
    have : ∃ r, cowSt.recover dev.dur = some r := by rcases hor with h | h <;> exact ⟨_, h⟩
    obtain ⟨r, hr⟩ := this
    obtain ⟨hK, _, hrr, _, h1, h2, _⟩ :=
      kmap_crash_all cowSt_correct cowInit_clean cowInit_recover hxK hcr (.refl _) hx hr
    exact ⟨devK.dur, dev.dur, r, hK, .crash .init tPut_admissible hcr (.refl _) hx hr,
      ⟨_, _, hcr, .refl _⟩, hrr, h1, h2⟩
  · obtain ⟨devK, hxK⟩ := exec_exists (fmReorder_flush _) (redoSt.prog redoInit σK) ⟨redoInit, []⟩
    obtain ⟨dv, hdv⟩ := exec_exists (fmReorder_flush _) ((redoSt.prog devK.dur (tsys.apply tPut σK)).take 1)
      ⟨devK.dur, []⟩
    have hcr : CrashAfter (fmReorder _) devK.dur (redoSt.prog devK.dur (tsys.apply tPut σK)) 1
        (applyW dv.dur dv.pend) := ⟨dv, hdv, dv.pend, fun _ h => h, rfl⟩
    obtain ⟨dev, hx⟩ := exec_exists (fmReorder_flush _) (redoSt.repair (applyW dv.dur dv.pend))
      ⟨applyW dv.dur dv.pend, []⟩
    obtain ⟨hcl0, hrK0, _⟩ := sys_safe redoSt_correct redoInit_clean redoInit_recover
      (SysReach.commit (T := tsys) .init ((tsys_admissible_iff _ _).2 ⟨_, tK_result⟩)
        (by rw [tsys_apply_ok tK_result]; exact hxK))
    rw [tsys_apply_ok tK_result] at hrK0
    obtain ⟨_, hor, _⟩ := crash_event redoSt_correct hcl0 hrK0 hcr (.refl _) hx
    have : ∃ r, redoSt.recover dev.dur = some r := by rcases hor with h | h <;> exact ⟨_, h⟩
    obtain ⟨r, hr⟩ := this
    obtain ⟨hK, _, hrr, _, h1, h2, _⟩ :=
      kmap_crash_all redoSt_correct redoInit_clean redoInit_recover hxK hcr (.refl _) hx hr
    exact ⟨devK.dur, dev.dur, r, hK, .crash .init tPut_admissible hcr (.refl _) hx hr,
      ⟨_, _, hcr, .refl _⟩, hrr, h1, h2⟩

end Cex

end Quintessence.C44.Persist
