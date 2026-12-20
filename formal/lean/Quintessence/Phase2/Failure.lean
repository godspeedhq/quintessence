import Quintessence.Phase2.MinInfo
import Quintessence.Persistence.ShadowRoot
import Quintessence.Persistence.RedoLog

/-!
# Phase 2, WP3: partial failure for memory machines

Status: machine-checked theorems. Lean 4 core only. Builds on F-010
(`Quintessence.Persistence`), which is reused, not redone.

## What is shown

1. **Bridge.** A memory machine `M` with an invariant `Inv` (and an optional
   admissibility guard `G`) is an F-010 transition system `toTSys M Inv G`:
   transactions are operations, `Valid = Inv`, `apply = step`
   (`toTSys_preserves`: an inductive invariant gives F-010's `Preserves`).
   Committed chains are exactly runs (`chain_run`, `chain_of_run`,
   `committed_iff_run`).
2. **Every memory machine has a correct mechanism.** F-010's storage contract
   `Correct` is closed under any encoding with a left inverse
   (`Correct.comap`), so shadow-root CoW and the redo log, instantiated on
   `M.State`, satisfy the contract under HA-FLUSH + HA-CRASH
   (`memCow_correct`, `memRedo_correct`).
3. **Recovery returns a committed prefix.** `HReach` is F-010's system model
   (`SysReach`) annotated with the *effective operation history*. It is exact:
   `sys_to_hist` / `hist_to_sys`. For any mechanism satisfying `Correct`
   (`hreach_safe`, `mem_crash_event`, `ack_prefix`, `hreach_trans`):
   after any crash, any number of interrupted recoveries, and a final
   recovery, the image is clean and recovers to `run h s₀` where `h` is the
   effective history; a crash during op `t` yields `h` or `h ++ [t]`, and
   `h ++ [t]` once acknowledged; every later history extends every earlier
   (acknowledged) one.
4. **Consequences.** Every inductive invariant holds after recovery
   (`recovered_inv`), the recovered state is reachable (`recovered_reachable`),
   and recovery composed with any WP2-faithful scheme is faithful to a
   committed prefix (`recovered_faithful`).
5. **Operational limits (taxonomy).** F-010's two impossibilities, restated
   for memory machines and for *every* encoding (`D`, any faithful scheme,
   any mechanism over `D`):
   * lost writes (FM-L): an acknowledged-durable scheme forces every operation
     to be an observational no-op on every recoverable reachable state
     (`lostWrites_trivializes`);
   * unbounded corruption (FM-C): if a mechanism can denote two inequivalent
     reachable states, it is not atomic (`corrupt_operational`).
   They are **operational**, not representational: a faithful encoding always
   exists (the identity, WP1), and the *same* machine is preserved correctly
   under the honest failure models (`counter_separation`).

## Inherited hypotheses (from F-010, stated where used)

* The abstract theorems assume only `Correct fm Mech` (F-010's contract).
* The concrete mechanisms (`memCow`, `memRedo`) need **HA-FLUSH**
  (`HonestFlush fm`) and **HA-CRASH** (`CrashSubset fm`), exactly the
  hypotheses of F-010's `cow_correct` / `redo_correct`.
* F-010's model assumptions (P10) are inherited unchanged: block-atomic
  writes, one fail-stop process, exact reads, unbounded address space, serial
  system (one commit in flight), deterministic recovery abstraction. In
  `memCow` / `memRedo` the whole memory state sits in one block, so the block
  type is unbounded; bounded memory and pages are WP4.
-/

namespace Quintessence.Phase2

open Quintessence.Persistence

namespace MemM

variable {M : MemM}

/-! ## 1. Bridge to F-010 -/

/-- A memory machine with invariant `Inv` and admissibility guard `G` as an
F-010 transition system. Use `G := fun _ _ => True` for total operations. -/
def toTSys (M : MemM) (Inv : M.State → Prop) (G : M.Op → M.State → Prop) : TSys where
  State := M.State
  Tx := M.Op
  Valid := Inv
  Admissible := G
  apply := M.step

/-- The bridge preserves validity: an inductive invariant is F-010-preserved,
for any guard. -/
theorem toTSys_preserves {Inv : M.State → Prop} (G : M.Op → M.State → Prop)
    (hI : M.Inductive Inv) : (toTSys M Inv G).Preserves :=
  fun t s hv _ => hI t s hv

/-- A committed chain is a run (whatever the guard). -/
theorem chain_run {Inv : M.State → Prop} {G : M.Op → M.State → Prop} :
    ∀ {s : (toTSys M Inv G).State} {ts : List (toTSys M Inv G).Tx} {s' : (toTSys M Inv G).State},
      (toTSys M Inv G).Chain s ts s' → s' = M.run ts s := by
  intro s ts s' h
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- With no guard, every run is a committed chain. -/
theorem chain_of_run {Inv : M.State → Prop} :
    ∀ (ts : List M.Op) (s : M.State),
      (toTSys M Inv (fun _ _ => True)).Chain s ts (M.run ts s) := by
  intro ts
  induction ts with
  | nil => intro s; exact TSys.Chain.nil (T := toTSys M Inv (fun _ _ => True)) s
  | cons t ts ih =>
    intro s
    exact TSys.Chain.cons (T := toTSys M Inv (fun _ _ => True)) (show True from trivial)
      (ih (M.step t s))

theorem committed_iff_run {Inv : M.State → Prop} (s₀ s : M.State) :
    (toTSys M Inv (fun _ _ => True)).Committed s₀ s ↔ ∃ h, s = M.run h s₀ := by
  constructor
  · rintro ⟨ts, hc⟩; exact ⟨ts, chain_run hc⟩
  · rintro ⟨h, rfl⟩; exact ⟨h, chain_of_run h s₀⟩

end MemM

/-! ## 2. Correct mechanisms for every memory machine -/

namespace Mechanism

variable {σ τ V : Type}

/-- Transport a mechanism along an encoding `enc : τ → σ` with a partial
left inverse `dec` (a section/retraction pair). Recovery decodes. -/
def _root_.Quintessence.Persistence.Mechanism.comap (Mech : Mechanism σ V) (enc : τ → σ) (dec : σ → Option τ) : Mechanism τ V where
  recover img := (Mech.recover img).bind dec
  clean := Mech.clean
  prog d s' := Mech.prog d (enc s')
  ackAt d s' := Mech.ackAt d (enc s')
  repair := Mech.repair

theorem bind_some {dec : σ → Option τ} {o : Option σ} {s : τ} (h : o.bind dec = some s) :
    ∃ x, o = some x ∧ dec x = some s :=
  Option.bind_eq_some_iff.mp h

/-- **The storage contract is closed under encodings with a left inverse.**
Any F-010-correct mechanism for states `σ` gives a correct mechanism for any
`τ` that embeds in `σ`, under the same failure model. -/
theorem _root_.Quintessence.Persistence.Correct.comap {fm : FailureModel V} {Mech : Mechanism σ V} (hC : Correct fm Mech)
    {enc : τ → σ} {dec : σ → Option τ} (hd : ∀ s, dec (enc s) = some s) :
    Correct fm (Mech.comap enc dec) where
  atomic := by
    intro d s s' k img hcl hr hcr
    obtain ⟨x, hx, hdx⟩ := bind_some hr
    rcases hC.atomic d x (enc s') k img hcl hx hcr with h | h
    · left; show (Mech.recover img).bind dec = some s; rw [h]; exact hdx
    · right; show (Mech.recover img).bind dec = some s'; rw [h]; exact hd s'
  durable := by
    intro d s s' k img hcl hr hk hcr
    obtain ⟨x, hx, _⟩ := bind_some hr
    show (Mech.recover img).bind dec = some s'
    rw [hC.durable d x (enc s') k img hcl hx hk hcr]; exact hd s'
  ackIn := fun d s' => hC.ackIn d (enc s')
  complete := by
    intro d s s' dev hcl hr hx
    obtain ⟨x, hx', _⟩ := bind_some hr
    have h := hC.complete d x (enc s') dev hcl hx' hx
    refine ⟨h.1, h.2.1, ?_⟩
    show (Mech.recover dev.dur).bind dec = some s'
    rw [h.2.2]; exact hd s'
  repairSafe := by
    intro d s k img hr hcr
    obtain ⟨x, hx, hdx⟩ := bind_some hr
    show (Mech.recover img).bind dec = some s
    rw [hC.repairSafe d x k img hx hcr]; exact hdx
  repairCompletes := by
    intro d s dev hr hx
    obtain ⟨x, hx', hdx⟩ := bind_some hr
    have h := hC.repairCompletes d x dev hx' hx
    refine ⟨h.1, h.2.1, ?_⟩
    show (Mech.recover dev.dur).bind dec = some s
    rw [h.2.2]; exact hdx
  idle := by
    intro d s k img hcl hr hcr
    obtain ⟨x, hx, hdx⟩ := bind_some hr
    show (Mech.recover img).bind dec = some s
    rw [hC.idle d x k img hcl hx hcr]; exact hdx

end Mechanism

namespace MemM

variable {M : MemM}

/-- Shadow-root CoW (F-010) storing the memory state in one page. -/
def memCow (M : MemM) : Mechanism M.State (CBlk M.State) :=
  (cow (B := M.State)).comap (fun s => [s]) List.head?

/-- Redo log (F-010) storing the memory state in one page. -/
def memRedo (M : MemM) : Mechanism M.State (RBlk M.State) :=
  (redo (B := M.State)).comap (fun s => [s]) List.head?

/-- **Every memory machine has a mechanism meeting F-010's contract**, under
HA-FLUSH and HA-CRASH (inherited from `cow_correct`). -/
theorem memCow_correct {fm : FailureModel (CBlk M.State)} (hf : HonestFlush fm)
    (hc : CrashSubset fm) : Correct fm (memCow M) :=
  (cow_correct hf hc).comap (fun _ => rfl)

/-- The same via the redo log (inherited from `redo_correct`). -/
theorem memRedo_correct {fm : FailureModel (RBlk M.State)} (hf : HonestFlush fm)
    (hc : CrashSubset fm) : Correct fm (memRedo M) :=
  (redo_correct hf hc).comap (fun _ => rfl)

/-! ## 3. History-annotated system model -/

section Hist

variable {V : Type} (fm : FailureModel V) (Mech : Mechanism M.State V)
  (G : M.Op → M.State → Prop) (d₀ : Img V) (s₀ : M.State)

/-- F-010's `SysReach`, annotated with the **effective operation history**
`h` (the ops whose effect survived), relative to the start state `s₀`. The
current state is always `M.run h s₀`. A crash during op `t` continues with
history `h` (rolled back) or `h ++ [t]` (rolled forward), whichever the
recovered image denotes. -/
inductive HReach : Img V → List M.Op → Prop
  | init : HReach d₀ []
  | commit {d : Img V} {h : List M.Op} {t : M.Op} {dev : Dev V} :
      HReach d h → G t (M.run h s₀) →
      Exec fm ⟨d, []⟩ (Mech.prog d (M.step t (M.run h s₀))) dev →
      HReach dev.dur (h ++ [t])
  | crash {d : Img V} {h h' : List M.Op} {t : M.Op} {k : Nat} {img e : Img V} {dev : Dev V} :
      HReach d h → G t (M.run h s₀) →
      CrashAfter fm d (Mech.prog d (M.step t (M.run h s₀))) k img → Interrupted fm Mech img e →
      Exec fm ⟨e, []⟩ (Mech.repair e) dev → (h' = h ∨ h' = h ++ [t]) →
      Mech.recover dev.dur = some (M.run h' s₀) → HReach dev.dur h'
  | idleCrash {d : Img V} {h : List M.Op} {k : Nat} {img e : Img V} {dev : Dev V} :
      HReach d h → CrashAfter fm d [] k img → Interrupted fm Mech img e →
      Exec fm ⟨e, []⟩ (Mech.repair e) dev → Mech.recover dev.dur = some (M.run h s₀) →
      HReach dev.dur h

end Hist

variable {V : Type} {fm : FailureModel V} {Mech : Mechanism M.State V}
  {G : M.Op → M.State → Prop} {d₀ : Img V} {s₀ : M.State}

/-- **Safety of the annotated model.** For any mechanism meeting F-010's
contract, every reachable configuration is clean and recovers to the state of
its effective history. -/
theorem hreach_safe (hC : Correct fm Mech) (h0c : Mech.clean d₀)
    (h0r : Mech.recover d₀ = some s₀) {d : Img V} {h : List M.Op}
    (hr : HReach fm Mech G d₀ s₀ d h) : Mech.clean d ∧ Mech.recover d = some (M.run h s₀) := by
  induction hr with
  | init => exact ⟨h0c, h0r⟩
  | commit _ _ hx ih =>
    have := hC.complete _ _ _ _ ih.1 ih.2 hx
    exact ⟨this.2.1, by rw [run_snoc]; exact this.2.2⟩
  | crash _ _ hcr hi hx _ hrec ih =>
    exact ⟨(crash_event hC ih.1 ih.2 hcr hi hx).1, hrec⟩
  | idleCrash _ hcr hi hx hrec ih =>
    have h1 := hC.idle _ _ _ _ ih.1 ih.2 hcr
    exact ⟨(recovery_completes hC hi h1 hx).2.1, hrec⟩

/-- The annotated model is **complete** for F-010's system model: every
`SysReach` configuration of the bridged system carries an effective history. -/
theorem sys_to_hist {Inv : M.State → Prop} (hC : Correct fm Mech) (h0c : Mech.clean d₀)
    (h0r : Mech.recover d₀ = some s₀) {d : Img V} {s : (toTSys M Inv G).State}
    (hs : SysReach (toTSys M Inv G) fm Mech d₀ s₀ d s) :
    ∃ h, HReach fm Mech G d₀ s₀ d h ∧ s = M.run h s₀ := by
  induction hs with
  | init => exact ⟨[], .init, rfl⟩
  | commit _ ha hx ih =>
    obtain ⟨h, hh, rfl⟩ := ih
    exact ⟨h ++ [_], .commit hh ha hx, (run_snoc _ _ _).symm⟩
  | @crash d s t k img e dev r hs0 ha hcr hi hx hr ih =>
    obtain ⟨h, hh, rfl⟩ := ih
    obtain ⟨hcl, hrec⟩ := sys_safe hC h0c h0r hs0
    obtain ⟨_, hor, _⟩ := crash_event hC hcl hrec.1 hcr hi hx
    rcases hor with e1 | e1 <;> rw [hr] at e1 <;> cases e1
    · exact ⟨h, .crash hh ha hcr hi hx (Or.inl rfl) hr, rfl⟩
    · refine ⟨h ++ [show M.Op from t], .crash hh ha hcr hi hx (Or.inr rfl) (by rw [run_snoc]; exact hr), ?_⟩
      exact (run_snoc _ _ _).symm
  | @idleCrash d s k img e dev r hs0 hcr hi hx hr ih =>
    obtain ⟨h, hh, rfl⟩ := ih
    obtain ⟨hcl, hrec⟩ := sys_safe hC h0c h0r hs0
    have h1 := hC.idle _ _ _ _ hcl hrec.1 hcr
    have h2 := (recovery_completes hC hi h1 hx).2.2
    rw [hr] at h2; cases h2
    exact ⟨h, .idleCrash hh hcr hi hx hr, rfl⟩

/-- The annotated model is **sound** for F-010's system model (no extra
behaviour): it is exactly `SysReach` with histories. -/
theorem hist_to_sys {Inv : M.State → Prop} {d : Img V} {h : List M.Op}
    (hr : HReach fm Mech G d₀ s₀ d h) : SysReach (toTSys M Inv G) fm Mech d₀ s₀ d (M.run h s₀) := by
  induction hr with
  | init => exact .init
  | commit _ ha hx ih => rw [run_snoc]; exact .commit ih ha hx
  | crash _ ha hcr hi hx _ hrec ih => exact .crash ih ha hcr hi hx hrec
  | idleCrash _ hcr hi hx hrec ih => exact .idleCrash ih hcr hi hx hrec

/-- **Crash event for memory machines.** A crash at any action `k` of the
commit of op `t` from a clean image recovering `run h s₀`, followed by any
number of interrupted recoveries and one complete recovery, ends clean at
`run h s₀` or `run (h ++ [t]) s₀`, and at `run (h ++ [t]) s₀` if the commit was
acknowledged. -/
theorem mem_crash_event (hC : Correct fm Mech) {d img e : Img V} {h : List M.Op}
    {t : M.Op} {k : Nat} {dev : Dev V} (hcl : Mech.clean d)
    (hd : Mech.recover d = some (M.run h s₀))
    (hcr : CrashAfter fm d (Mech.prog d (M.run (h ++ [t]) s₀)) k img)
    (hi : Interrupted fm Mech img e) (hx : Exec fm ⟨e, []⟩ (Mech.repair e) dev) :
    Mech.clean dev.dur ∧
      (Mech.recover dev.dur = some (M.run h s₀) ∨
        Mech.recover dev.dur = some (M.run (h ++ [t]) s₀)) ∧
      (Mech.ackAt d (M.run (h ++ [t]) s₀) ≤ k →
        Mech.recover dev.dur = some (M.run (h ++ [t]) s₀)) :=
  crash_event hC hcl hd hcr hi hx

/-- **Main theorem (WP3): recovery returns a committed prefix, extending the
acknowledged one.** Let `(d, h)` be any configuration (for instance the one
right after an acknowledgement, whose history `h` is the acknowledged prefix).
Every configuration reached from it, through commits, crashes during commits
or idle, and interrupted recoveries, is clean and recovers to
`run (h ++ h') s₀` for its own effective history `h'`: the recovered memory is
the result of a committed op sequence that extends the acknowledged prefix. -/
theorem ack_prefix (hC : Correct fm Mech) (h0c : Mech.clean d₀)
    (h0r : Mech.recover d₀ = some s₀) {d d' : Img V} {h h' : List M.Op}
    (hr : HReach fm Mech G d₀ s₀ d h) (hr' : HReach fm Mech G d (M.run h s₀) d' h') :
    Mech.clean d' ∧ Mech.recover d' = some (M.run (h ++ h') s₀) := by
  have h1 := hreach_safe hC h0c h0r hr
  have h2 := hreach_safe hC h1.1 h1.2 hr'
  rw [run_append]; exact h2

/-- Histories compose: continuing from a reached configuration is the same as
extending its history (so every later history has every earlier one as a
prefix). -/
theorem hreach_trans {d d' : Img V} {h h' : List M.Op}
    (hr : HReach fm Mech G d₀ s₀ d h) (hr' : HReach fm Mech G d (M.run h s₀) d' h') :
    HReach fm Mech G d₀ s₀ d' (h ++ h') := by
  induction hr' with
  | init => rw [List.append_nil]; exact hr
  | @commit e h'' t dev _ ha hx ih =>
    rw [← run_append] at ha hx
    rw [← List.append_assoc]; exact .commit ih ha hx
  | @crash e h₁ h₂ t k img e' dev _ ha hcr hi hx hor hrec ih =>
    rw [← run_append] at ha hcr hrec
    refine .crash ih ha hcr hi hx ?_ hrec
    rcases hor with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (List.append_assoc _ _ _).symm
  | idleCrash _ hcr hi hx hrec ih =>
    rw [← run_append] at hrec
    exact .idleCrash ih hcr hi hx hrec

/-- Every acknowledged history is a prefix of every later history, and the
later image recovers to that history's state. -/
theorem ack_is_prefix (hC : Correct fm Mech) (h0c : Mech.clean d₀)
    (h0r : Mech.recover d₀ = some s₀) {d d' : Img V} {h h' : List M.Op}
    (hr : HReach fm Mech G d₀ s₀ d h) (hr' : HReach fm Mech G d (M.run h s₀) d' h') :
    ∃ hfull, HReach fm Mech G d₀ s₀ d' hfull ∧ h <+: hfull ∧
      Mech.recover d' = some (M.run hfull s₀) :=
  ⟨h ++ h', hreach_trans hr hr', List.prefix_append _ _,
    (hreach_safe hC h0c h0r (hreach_trans hr hr')).2⟩

/-! ## 4. Consequences: invariants and faithfulness after recovery -/

/-- **Every inductive invariant holds after any crash and recovery.** -/
theorem recovered_inv {Inv : M.State → Prop} (hC : Correct fm Mech) (hI : M.Inductive Inv)
    (h0c : Mech.clean d₀) (h0r : Mech.recover d₀ = some s₀) (hv : Inv s₀)
    {d : Img V} {s : M.State} (hs : SysReach (toTSys M Inv G) fm Mech d₀ s₀ d s) : Inv s :=
  sys_valid hC (toTSys_preserves G hI) h0c h0r hv hs

/-- Started from `init`, every recovered state is reachable: it is
`run h init` for its effective history. -/
theorem recovered_reachable {Inv : M.State → Prop} (hC : Correct fm Mech)
    (h0c : Mech.clean d₀) (h0r : Mech.recover d₀ = some M.init)
    {d : Img V} {s : M.State} (hs : SysReach (toTSys M Inv G) fm Mech d₀ M.init d s) :
    ∃ h, s = M.run h M.init ∧ Mech.recover d = some s ∧ M.Reachable s := by
  obtain ⟨h, _, rfl⟩ := sys_to_hist hC h0c h0r hs
  exact ⟨h, rfl, (sys_safe hC h0c h0r hs).2.1, ⟨h, rfl⟩⟩

/-- **Connection to WP2.** Recovery followed by any faithful preservation
scheme `σ` (encode, then decode) reconstructs the behaviour of a committed
prefix: for every future op list, the reconstruction's observation equals the
observation after `h ++ ops`, where `h` is the effective (committed)
history. -/
theorem recovered_faithful {Inv : M.State → Prop} {D : Type} {σ : M.Scheme D}
    (hσ : σ.Faithful) (hC : Correct fm Mech) (h0c : Mech.clean d₀)
    (h0r : Mech.recover d₀ = some M.init)
    {d : Img V} {s : M.State} (hs : SysReach (toTSys M Inv G) fm Mech d₀ M.init d s) :
    ∃ h, Mech.recover d = some (M.run h M.init) ∧
      ∀ ops, M.obs (M.run ops (σ.decode (σ.encode s))) = M.obs (M.run (h ++ ops) M.init) := by
  obtain ⟨h, rfl, hrec, hreach⟩ := recovered_reachable hC h0c h0r hs
  refine ⟨h, hrec, fun ops => ?_⟩
  rw [run_append]; exact hσ _ hreach ops

/-! ## 5. Operational limits (taxonomy) -/

/-- **Lost writes are an operational limit, for every encoding.** Let `σ` be
any faithful scheme into any code type `D`, and `Mech` any mechanism over
codes. If `Mech` is acknowledged-durable under FM-L (flushes may lose writes),
then from every clean image denoting (the code of) a reachable state, every
operation is an observational no-op. So no state-changing operation of any
memory machine can be durably acknowledged under lost writes, however the
state is represented. (From F-010 `lostFlush_no_durability` and WP2
`necessity`.) -/
theorem lostWrites_trivializes {D : Type} {σ : M.Scheme D} (hσ : σ.Faithful)
    (Mech : Mechanism D V) (hD : AckDurable (fmLostFlush V) Mech)
    {d : Img V} {s : M.State} (hs : M.Reachable s) (hcl : Mech.clean d)
    (hr : Mech.recover d = some (σ.encode s)) (t : M.Op) : M.ObsEq s (M.step t s) :=
  necessity hσ s _ hs (reachable_step hs t) (lostFlush_no_durability Mech hD hcl hr)

/-- Contrapositive form: one reachable state with an observable effect rules
out every durable (code, faithful scheme, mechanism) triple with a clean image
denoting it. -/
theorem lostWrites_operational {D : Type} {σ : M.Scheme D} (hσ : σ.Faithful)
    {s : M.State} {t : M.Op} (hs : M.Reachable s) (hne : ¬ M.ObsEq s (M.step t s))
    (Mech : Mechanism D V) {d : Img V} (hcl : Mech.clean d)
    (hr : Mech.recover d = some (σ.encode s)) : ¬ AckDurable (fmLostFlush V) Mech :=
  fun hD => hne (lostWrites_trivializes hσ Mech hD hs hcl hr t)

/-- **Unbounded corruption is an operational limit, for every encoding.** If a
mechanism over codes of a faithful scheme has a clean image denoting the code
of reachable `s` and *some* image denoting the code of a reachable `r` that is
observationally different from `s` and from the commit target `s'`, it is not
atomic under FM-C. (From F-010 `corrupt_no_atomicity` and WP2 `necessity`:
inequivalent reachable states have distinct codes under every faithful
scheme.) -/
theorem corrupt_operational {D : Type} {σ : M.Scheme D} (hσ : σ.Faithful)
    (Mech : Mechanism D V) {d e : Img V} {s s' r : M.State}
    (hs : M.Reachable s) (hs' : M.Reachable s') (hrr : M.Reachable r)
    (h1 : ¬ M.ObsEq r s) (h2 : ¬ M.ObsEq r s') (hcl : Mech.clean d)
    (hd : Mech.recover d = some (σ.encode s)) (he : Mech.recover e = some (σ.encode r)) :
    ¬ Atomic (fmCorrupt V) Mech :=
  corrupt_no_atomicity (s' := σ.encode s') Mech hcl hd he
    (fun h => h1 (necessity hσ r s hrr hs h)) (fun h => h2 (necessity hσ r s' hrr hs' h))

/-- A counter: the simplest machine with an observable state change. -/
abbrev counter : MemM where
  State := Nat
  Op := Unit
  Obs := Nat
  step := fun _ n => n + 1
  obs := id
  init := 0

/-- **Separation: the limit is operational, not representational.** For the
counter, (1) a faithful scheme exists (the identity); (2) under every failure
model satisfying HA-FLUSH and HA-CRASH a mechanism meets the full contract;
(3) under lost writes, no mechanism over any faithful encoding is
acknowledged-durable with a clean image denoting a reachable state. Same
machine, same encodings: only the failure model changed. -/
theorem counter_separation :
    (idScheme : counter.Scheme counter.State).Faithful ∧
    (∀ fm : FailureModel (CBlk counter.State), HonestFlush fm → CrashSubset fm →
      Correct fm (memCow counter)) ∧
    (∀ (V D : Type) (σ : counter.Scheme D), σ.Faithful → ∀ Mech : Mechanism D V,
      AckDurable (fmLostFlush V) Mech →
      ¬ ∃ d s, Mech.clean d ∧ Mech.recover d = some (σ.encode s) ∧ counter.Reachable s) := by
  refine ⟨idScheme_faithful, fun fm hf hc => memCow_correct hf hc, ?_⟩
  rintro V D σ hσ Mech hD ⟨d, s, hcl, hr, hs⟩
  have := lostWrites_trivializes hσ Mech hD hs hcl hr ()
  have h0 : s = s + 1 := this []
  exact Nat.succ_ne_self s h0.symm

end MemM

end Quintessence.Phase2
