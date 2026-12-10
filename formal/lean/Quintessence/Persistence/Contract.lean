import Quintessence.Persistence.Abstract
import Quintessence.Persistence.Device

/-!
# The storage contract and the system-level theorems it implies (F-010)

Status: **Definition** + machine-checked theorems. Candidate-neutral and
mechanism-neutral.

A *mechanism* is anything that maps abstract states to device programs and
reads abstract states back: shadow-root copy-on-write, a redo log, and so on.
The abstraction function is recovery itself: the abstract state of an image is
whatever `recover` returns.

`Correct fm M` (the **storage contract**) bundles five obligations:

* `Atomic`: a crash at any point during a commit `s → s'` recovers `s` or `s'`;
* `AckDurable`: a crash at or after the acknowledgement point recovers `s'`;
* `Complete`: a commit that runs to the end leaves a clean image recovering `s'`;
* `RepairSafe`: a crash at any point *during recovery's own writes* leaves an
  image recovering the same state (so recovery may be interrupted and re-run);
* `RepairCompletes`: recovery that runs to the end leaves a clean image with
  the same state;

plus `IdleSafe`: a crash with no program running loses nothing.

**Backend independence** is structural: every system-level theorem in this file
is stated for an arbitrary `fm` and `M` and assumes nothing but `Correct fm M`.
-/

namespace Quintessence.Persistence

/-- A persistence mechanism for abstract states `σ` over blocks `V`. -/
structure Mechanism (σ V : Type) where
  /-- Recovery's abstraction: the state an image denotes (`none`: unrecoverable). -/
  recover : Img V → Option σ
  /-- Images from which a new commit may start. -/
  clean : Img V → Prop
  /-- The device program that commits target state `s'` from image `d`. -/
  prog : Img V → σ → List (Act V)
  /-- The commit is acknowledged once this many actions have been issued and
  completed. -/
  ackAt : Img V → σ → Nat
  /-- Recovery's own device program (e.g. redo replay, log truncation). -/
  repair : Img V → List (Act V)

variable {σ V : Type}

section Contract

variable (fm : FailureModel V) (M : Mechanism σ V)

def Atomic : Prop :=
  ∀ d s s' k img, M.clean d → M.recover d = some s →
    CrashAfter fm d (M.prog d s') k img → M.recover img = some s ∨ M.recover img = some s'

def AckDurable : Prop :=
  ∀ d s s' k img, M.clean d → M.recover d = some s → M.ackAt d s' ≤ k →
    CrashAfter fm d (M.prog d s') k img → M.recover img = some s'

def Complete : Prop :=
  ∀ d s s' dev, M.clean d → M.recover d = some s →
    Exec fm ⟨d, []⟩ (M.prog d s') dev → dev.pend = [] ∧ M.clean dev.dur ∧ M.recover dev.dur = some s'

/-- The acknowledgement is issued no later than the end of the commit program. -/
def AckInProgram : Prop := ∀ d s', M.ackAt d s' ≤ (M.prog d s').length

def RepairSafe : Prop :=
  ∀ d s k img, M.recover d = some s → CrashAfter fm d (M.repair d) k img → M.recover img = some s

def RepairCompletes : Prop :=
  ∀ d s dev, M.recover d = some s → Exec fm ⟨d, []⟩ (M.repair d) dev →
    dev.pend = [] ∧ M.clean dev.dur ∧ M.recover dev.dur = some s

def IdleSafe : Prop :=
  ∀ d s k img, M.clean d → M.recover d = some s → CrashAfter fm d [] k img → M.recover img = some s

/-- **The storage contract.** -/
structure Correct : Prop where
  atomic : Atomic fm M
  durable : AckDurable fm M
  ackIn : AckInProgram M
  complete : Complete fm M
  repairSafe : RepairSafe fm M
  repairCompletes : RepairCompletes fm M
  idle : IdleSafe fm M

end Contract

/-- Under HA-CRASH, an idle crash leaves the image unchanged. -/
theorem crash_idle {fm : FailureModel V} (hc : CrashSubset fm) {d img : Img V} {k : Nat}
    (h : CrashAfter fm d [] k img) : img = d := by
  obtain ⟨dev, hx, hcr⟩ := h
  have := exec_nil_inv (by simpa using hx); subst this
  obtain ⟨s, hs, rfl⟩ := hc _ _ _ hcr
  exact applyW_nil_of_sub _ _ hs

theorem idleSafe_of_subset {fm : FailureModel V} (M : Mechanism σ V) (hc : CrashSubset fm) :
    IdleSafe fm M := by
  intro d s k img _ hr h; rw [crash_idle hc h]; exact hr

/-! ## Interrupted recovery -/

/-- Images reachable from `d` by any number of crashes *during recovery's own
writes* (each attempt restarts from the image the previous crash left). -/
inductive Interrupted (fm : FailureModel V) (M : Mechanism σ V) : Img V → Img V → Prop
  | refl (d : Img V) : Interrupted fm M d d
  | step {d e e' : Img V} {k : Nat} :
      Interrupted fm M d e → CrashAfter fm e (M.repair e) k e' → Interrupted fm M d e'

/-- **Theorem (d): interrupted recovery is safe.** Any number of crashes during
recovery leaves an image that recovers to the same state. -/
theorem interrupted_preserves {fm : FailureModel V} {M : Mechanism σ V}
    (h : RepairSafe fm M) {d e : Img V} {s : σ} (hi : Interrupted fm M d e)
    (hd : M.recover d = some s) : M.recover e = some s := by
  induction hi with
  | refl => exact hd
  | step _ hcr ih => exact h _ _ _ _ ih hcr

/-- **Theorem (d′): eventual recovery.** After any number of interrupted
attempts, a recovery that runs to the end yields a clean image denoting the same
state, from which commits may resume. -/
theorem recovery_completes {fm : FailureModel V} {M : Mechanism σ V} (hC : Correct fm M)
    {d e : Img V} {s : σ} (hi : Interrupted fm M d e) (hd : M.recover d = some s)
    {dev : Dev V} (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    dev.pend = [] ∧ M.clean dev.dur ∧ M.recover dev.dur = some s :=
  hC.repairCompletes _ _ _ (interrupted_preserves hC.repairSafe hi hd) hx

/-- **Event theorem.** A crash at action `k` of the commit `s → s'`, followed by
any number of interrupted recoveries and one complete recovery, ends in a clean
image denoting `s` or `s'`; and denoting `s'` if the commit had been
acknowledged (`ackAt ≤ k`). -/
theorem crash_event {fm : FailureModel V} {M : Mechanism σ V} (hC : Correct fm M)
    {d img e : Img V} {s s' : σ} {k : Nat} {dev : Dev V}
    (hcl : M.clean d) (hd : M.recover d = some s)
    (hcr : CrashAfter fm d (M.prog d s') k img) (hi : Interrupted fm M img e)
    (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    M.clean dev.dur ∧ (M.recover dev.dur = some s ∨ M.recover dev.dur = some s') ∧
      (M.ackAt d s' ≤ k → M.recover dev.dur = some s') := by
  rcases hC.atomic _ _ _ _ _ hcl hd hcr with h | h
  · have := recovery_completes hC hi h hx
    refine ⟨this.2.1, Or.inl this.2.2, fun hk => ?_⟩
    have h2 := recovery_completes hC hi (hC.durable _ _ _ _ _ hcl hd hk hcr) hx
    exact h2.2.2
  · have := recovery_completes hC hi h hx
    exact ⟨this.2.1, Or.inr this.2.2, fun _ => this.2.2⟩

/-! ## System level: committed history + crashes + recovery -/

/-- Reachable quiescent configurations `(image, current state)` of a system
that runs admissible commits; any commit may be interrupted by a crash at any
point, followed by any number of interrupted recoveries and a final complete
recovery; a crash may also strike while idle. The new current state after a
crash is *whatever recovery returns*. -/
inductive SysReach (T : TSys) (fm : FailureModel V) (M : Mechanism T.State V)
    (d₀ : Img V) (s₀ : T.State) : Img V → T.State → Prop
  | init : SysReach T fm M d₀ s₀ d₀ s₀
  | commit {d : Img V} {s : T.State} {t : T.Tx} {dev : Dev V} :
      SysReach T fm M d₀ s₀ d s → T.Admissible t s →
      Exec fm ⟨d, []⟩ (M.prog d (T.apply t s)) dev →
      SysReach T fm M d₀ s₀ dev.dur (T.apply t s)
  | crash {d : Img V} {s : T.State} {t : T.Tx} {k : Nat} {img e : Img V} {dev : Dev V}
      {r : T.State} :
      SysReach T fm M d₀ s₀ d s → T.Admissible t s →
      CrashAfter fm d (M.prog d (T.apply t s)) k img → Interrupted fm M img e →
      Exec fm ⟨e, []⟩ (M.repair e) dev → M.recover dev.dur = some r →
      SysReach T fm M d₀ s₀ dev.dur r
  | idleCrash {d : Img V} {s : T.State} {k : Nat} {img e : Img V} {dev : Dev V}
      {r : T.State} :
      SysReach T fm M d₀ s₀ d s → CrashAfter fm d [] k img → Interrupted fm M img e →
      Exec fm ⟨e, []⟩ (M.repair e) dev → M.recover dev.dur = some r →
      SysReach T fm M d₀ s₀ dev.dur r

/-- **System theorem (backend-independent).** For *any* mechanism satisfying
the storage contract, every reachable configuration is clean, its image recovers
to the current state, and that state is a committed successor of the initial
state. Consequently (with `Preserves`) **no crash ever exposes an invalid
state**. -/
theorem sys_safe {T : TSys} {fm : FailureModel V} {M : Mechanism T.State V}
    (hC : Correct fm M) {d₀ : Img V} {s₀ : T.State}
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀) {d : Img V} {s : T.State}
    (h : SysReach T fm M d₀ s₀ d s) :
    M.clean d ∧ M.recover d = some s ∧ T.Committed s₀ s := by
  induction h with
  | init => exact ⟨h0c, h0r, TSys.committed_refl _⟩
  | commit _ ha hx ih =>
    have := hC.complete _ _ _ _ ih.1 ih.2.1 hx
    exact ⟨this.2.1, this.2.2, TSys.committed_step ih.2.2 ha⟩
  | crash _ ha hcr hi hx hr ih =>
    obtain ⟨hcl, hrec, _⟩ := crash_event hC ih.1 ih.2.1 hcr hi hx
    refine ⟨hcl, hr, ?_⟩
    rcases hrec with e | e <;> rw [hr] at e <;> cases e
    · exact ih.2.2
    · exact TSys.committed_step ih.2.2 ha
  | idleCrash _ hcr hi hx hr ih =>
    have h1 := hC.idle _ _ _ _ ih.1 ih.2.1 hcr
    have h2 := recovery_completes hC hi h1 hx
    refine ⟨h2.2.1, hr, ?_⟩
    rw [hr] at h2; cases h2.2.2; exact ih.2.2

theorem sys_valid {T : TSys} {fm : FailureModel V} {M : Mechanism T.State V}
    (hC : Correct fm M) (hp : T.Preserves) {d₀ : Img V} {s₀ : T.State}
    (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀) (hv : T.Valid s₀)
    {d : Img V} {s : T.State} (h : SysReach T fm M d₀ s₀ d s) : T.Valid s :=
  TSys.committed_valid hp (sys_safe hC h0c h0r h).2.2 hv

/-- **Acknowledged durability, system level.** Once a configuration `(d, s)` is
reached (e.g. right after `s` was acknowledged), every configuration reachable
from it, through any commits, crashes and interrupted recoveries, denotes a
committed successor of `s`: the acknowledged state is never lost, only
superseded. -/
theorem sys_ack_durable {T : TSys} {fm : FailureModel V} {M : Mechanism T.State V}
    (hC : Correct fm M) {d : Img V} {s : T.State} (hcl : M.clean d)
    (hr : M.recover d = some s) {d' : Img V} {s' : T.State}
    (h : SysReach T fm M d s d' s') : T.Committed s s' :=
  (sys_safe hC hcl hr h).2.2

/-! ## Negative results that hold for every mechanism -/

/-- Under FM-L (flushes may lose writes), a crash after *any* prefix of *any*
program can leave the original image. -/
theorem lostFlush_keeps_original (d : Img V) :
    ∀ (prog : List (Act V)) (p : List (Nat × V)),
      ∃ p', Exec (fmLostFlush V) ⟨d, p⟩ prog ⟨d, p'⟩ := by
  intro prog
  induction prog with
  | nil => intro p; exact ⟨p, .nil _⟩
  | cons a prog ih =>
    intro p
    cases a with
    | write x v =>
      obtain ⟨p', h⟩ := ih (p ++ [(x, v)])
      exact ⟨p', .write h⟩
    | flush =>
      obtain ⟨p', h⟩ := ih []
      exact ⟨p', .flush ⟨[], by simp, rfl⟩ h⟩

theorem lostFlush_crash (d : Img V) (prog : List (Act V)) (k : Nat) :
    CrashAfter (fmLostFlush V) d prog k d := by
  obtain ⟨p', h⟩ := lostFlush_keeps_original d (prog.take k) []
  exact ⟨_, h, [], by simp, rfl⟩

/-- **Impossibility under lost writes.** If flushes may lose writes, *no*
mechanism is acknowledged-durable for any commit that changes the state. -/
theorem lostFlush_no_durability (M : Mechanism σ V)
    (hD : AckDurable (fmLostFlush V) M) {d : Img V} {s s' : σ}
    (hcl : M.clean d) (hr : M.recover d = some s) : s = s' := by
  have := hD d s s' (M.ackAt d s') d hcl hr (Nat.le_refl _) (lostFlush_crash d _ _)
  rw [hr] at this; exact Option.some.inj this

/-- **Impossibility under unbounded corruption.** If a crash may leave any
image, and some image denotes a third state, *no* mechanism is atomic. -/
theorem corrupt_no_atomicity (M : Mechanism σ V) {d e : Img V} {s s' r : σ}
    (hcl : M.clean d) (hr : M.recover d = some s) (he : M.recover e = some r)
    (h1 : r ≠ s) (h2 : r ≠ s') : ¬ Atomic (fmCorrupt V) M := by
  intro hA
  have hcr : CrashAfter (fmCorrupt V) d (M.prog d s') 0 e :=
    ⟨⟨d, []⟩, by simpa using Exec.nil _, trivial⟩
  rcases hA d s s' 0 e hcl hr hcr with h | h <;> rw [he] at h <;> cases h
  · exact h1 rfl
  · exact h2 rfl

end Quintessence.Persistence
