import Quintessence.Persistence.Contract

/-!
# Candidate proof obligations for a persistent foundation (F-010 §6)

Status: **Definitions** (precise statements of obligations), plus the
machine-checked generic consequences that need no particular mechanism.
Nothing here is proved *of any foundational candidate*: these are the
statements a candidate's persistence layer would have to discharge.

Obligations:
* O1 `SnapshotFrame`: a published version's contents depend only on its
  footprint (snapshot consistency).
* O2 `SharingCorrect`: a commit writes its new data only outside every live
  footprint, and the new root reads the intended state (structural sharing).
* O3 branch isolation: proved here from O1 + O2 (`isolation_of_fresh`).
* O4 `SafeReclaim` + `DurableRootLive`: reclaimed blocks are outside every live
  footprint, and the root that recovery would return is always live.
  Reuse of reclaimed blocks is then harmless (`reuse_safe`).
* O5 `Integrity`: under a stated corruption model, recovery returns the right
  state or reports failure; it never returns a wrong state.
* O6 restartability: `Correct` (Contract.lean), with `interrupted_preserves`.
* O7 backend independence: for every backend satisfying the contract, the set of
  reachable abstract states is exactly the set of committed states
  (`reachable_iff_committed`).
-/

namespace Quintessence.Persistence

variable {σ V : Type}

/-- An abstract versioned store: published versions are named by roots. -/
structure VStore (σ V : Type) where
  Root : Type
  /-- The state a root denotes in an image. -/
  read : Img V → Root → Option σ
  /-- The footprint: addresses `read img r` may depend on. -/
  foot : Img V → Root → Nat → Prop
  /-- Retained roots: the current root, branches, pinned snapshots, roots held
  by in-flight readers, and the root on the medium. -/
  live : Img V → Root → Prop

/-- **O1 Snapshot consistency (frame).** -/
def SnapshotFrame (S : VStore σ V) : Prop :=
  ∀ img img' r, (∀ a, S.foot img r a → img' a = img a) → S.read img' r = S.read img r

/-- Writes that touch no live footprint. -/
def FreshWrites (S : VStore σ V) (img : Img V) (ws : List (Nat × V)) : Prop :=
  ∀ w ∈ ws, ∀ r, S.live img r → ¬ S.foot img r w.1

/-- **O2 Structural sharing correctness.** `plan img r s'` gives the data writes
and the new root for committing `s'` on top of root `r`. Data writes are fresh;
the new root (before publication) reads `s'`. Publication itself is the
storage contract's business. -/
def SharingCorrect (S : VStore σ V)
    (plan : Img V → S.Root → σ → List (Nat × V) × S.Root) : Prop :=
  ∀ img r s', S.live img r →
    FreshWrites S img (plan img r s').1 ∧ S.read (applyW img (plan img r s').1) (plan img r s').2 = some s'

/-- O1 + fresh writes: every live root reads the same after the writes, and
after **any** subset of them (as a crash may leave). -/
theorem fresh_preserves_live (S : VStore σ V) (hF : SnapshotFrame S) {img : Img V}
    {ws sv : List (Nat × V)} (hw : FreshWrites S img ws) (hsv : ∀ w ∈ sv, w ∈ ws)
    {r : S.Root} (hr : S.live img r) : S.read (applyW img sv) r = S.read img r :=
  hF img _ r (fun _ ha => applyW_other _ _ _ (fun w hwm e => hw w (hsv w hwm) r hr (e ▸ ha)))

/-- **O3 Branch isolation**, derived: a commit planned on branch `r₁` leaves
every other live branch `r₂` unchanged, also under partial persistence. -/
theorem isolation_of_fresh (S : VStore σ V) (hF : SnapshotFrame S)
    {plan : Img V → S.Root → σ → List (Nat × V) × S.Root} (hS : SharingCorrect S plan)
    {img : Img V} {r₁ r₂ : S.Root} {s' : σ} (h₁ : S.live img r₁) (h₂ : S.live img r₂)
    (sv : List (Nat × V)) (hsv : ∀ w ∈ sv, w ∈ (plan img r₁ s').1) :
    S.read (applyW img sv) r₂ = S.read img r₂ :=
  fresh_preserves_live S hF (hS img r₁ s' h₁).1 hsv h₂

/-- **O4 Safe reclamation.** -/
def SafeReclaim (S : VStore σ V) (free : Img V → Nat → Prop) : Prop :=
  ∀ img a, free img a → ∀ r, S.live img r → ¬ S.foot img r a

/-- **O4′** The root that recovery would return is live (so its blocks are never
reclaimed before a newer root is durable). -/
def DurableRootLive (S : VStore σ V) (recover : Img V → Option σ) : Prop :=
  ∀ img s, recover img = some s → ∃ r, S.live img r ∧ S.read img r = some s

/-- Reusing reclaimed blocks for anything never changes a live root's state,
in particular never the state recovery would return. -/
theorem reuse_safe (S : VStore σ V) (hF : SnapshotFrame S) {free : Img V → Nat → Prop}
    (hR : SafeReclaim S free) {img : Img V} {ws : List (Nat × V)}
    (hws : ∀ w ∈ ws, free img w.1) {r : S.Root} (hr : S.live img r) :
    S.read (applyW img ws) r = S.read img r :=
  fresh_preserves_live S hF (fun w hw r' hr' => hR img w.1 (hws w hw) r' hr')
    (fun _ h => h) hr

/-- **O5 Integrity** relative to an explicit corruption model `Corrupt`
(e.g. "a bounded number of blocks change, and no corrupted block passes its
checksum": the no-collision assumption lives inside `Corrupt`). Recovery
returns the uncorrupted answer or reports failure (`none`). -/
def Integrity (recover : Img V → Option σ) (Corrupt : Img V → Img V → Prop) : Prop :=
  ∀ img img', Corrupt img img' → recover img' = recover img ∨ recover img' = none

/-! ## O7 Backend independence -/

/-- The failure model admits the honest flush outcome (flushes can succeed). -/
def FlushCanSucceed (fm : FailureModel V) : Prop := ∀ d p, fm.flushes d p (applyW d p)

theorem exec_exists {fm : FailureModel V} (hs : FlushCanSucceed fm) :
    ∀ (acts : List (Act V)) (dev : Dev V), ∃ dev', Exec fm dev acts dev' := by
  intro acts
  induction acts with
  | nil => intro dev; exact ⟨dev, .nil _⟩
  | cons a acts ih =>
    intro ⟨dur, p⟩
    cases a with
    | write x v => obtain ⟨d', h⟩ := ih ⟨dur, p ++ [(x, v)]⟩; exact ⟨d', .write h⟩
    | flush => obtain ⟨d', h⟩ := ih ⟨applyW dur p, []⟩; exact ⟨d', .flush (hs dur p) h⟩

/-- Every committed state is reachable by crash-free operation. -/
theorem committed_reachable {T : TSys} {fm : FailureModel V} {M : Mechanism T.State V}
    (hs : FlushCanSucceed fm) {d₀ : Img V} {s₀ : T.State} :
    ∀ {s : T.State} {ts : List T.Tx} {s' : T.State}, T.Chain s ts s' →
      ∀ d, SysReach T fm M d₀ s₀ d s → ∃ d', SysReach T fm M d₀ s₀ d' s' := by
  intro s ts s' h
  induction h with
  | nil => intro d hd; exact ⟨d, hd⟩
  | cons ha _ ih =>
    intro d hd
    obtain ⟨dev, hx⟩ := exec_exists hs (M.prog d _) ⟨d, []⟩
    exact ih _ (.commit hd ha hx)

/-- **O7 Backend independence (machine-checked).** For *every* backend `M`
satisfying the storage contract over a failure model in which flushes can
succeed, the abstract states the system can ever be in (after any commits,
crashes and interrupted recoveries) are **exactly** the committed states. The
set does not depend on `M` or on `fm`. -/
theorem reachable_iff_committed {T : TSys} {fm : FailureModel V} {M : Mechanism T.State V}
    (hC : Correct fm M) (hs : FlushCanSucceed fm) {d₀ : Img V} {s₀ : T.State}
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀) (s : T.State) :
    (∃ d, SysReach T fm M d₀ s₀ d s) ↔ T.Committed s₀ s := by
  constructor
  · rintro ⟨d, hd⟩; exact (sys_safe hC h0c h0r hd).2.2
  · rintro ⟨ts, hch⟩; exact committed_reachable hs hch d₀ .init

theorem backend_independent {T : TSys} {fm₁ : FailureModel V} {V₂ : Type} {fm₂ : FailureModel V₂}
    {M₁ : Mechanism T.State V} {M₂ : Mechanism T.State V₂}
    (h₁ : Correct fm₁ M₁) (hs₁ : FlushCanSucceed fm₁)
    (h₂ : Correct fm₂ M₂) (hs₂ : FlushCanSucceed fm₂)
    {d₁ : Img V} {d₂ : Img V₂} {s₀ : T.State}
    (c₁ : M₁.clean d₁) (r₁ : M₁.recover d₁ = some s₀)
    (c₂ : M₂.clean d₂) (r₂ : M₂.recover d₂ = some s₀) (s : T.State) :
    (∃ d, SysReach T fm₁ M₁ d₁ s₀ d s) ↔ (∃ d, SysReach T fm₂ M₂ d₂ s₀ d s) :=
  (reachable_iff_committed h₁ hs₁ c₁ r₁ s).trans (reachable_iff_committed h₂ hs₂ c₂ r₂ s).symm

end Quintessence.Persistence
