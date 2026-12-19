/-!
# V4-C6: PostgreSQL asynchronous commit — S-level model

Status: **Machine-checked** (no `sorry`, no `admit`, no added axioms, no `native_decide`).
Challenge-specific; it does **not** import the C-5/C-6 machine. It is the S-level (FS-13)
semantics of the construction in `validation/results/round4/V4-C6.md`.

* State: commit records `(lsn, xid, sync, ack)` (`ack = none`: a synchronous commit in flight),
  the flush pointer `F`, `now`, `wal_writer_delay = d`.
* Operations: `commit` (forced to sync for DROP TABLE and PREPARE TRANSACTION), `syncReturn`
  (the synchronous commit's flush, then its acknowledgement), `tick` (the WAL writer flushes all),
  `advance` (time passes; the writer's guarantee of the challenge model, flushing every commit
  acknowledged at least `3·d` ago), `crash x` (the environment's choice of cut `x ≥ F`).
* `Inv`: every synchronously acknowledged commit, and every commit acknowledged at least `3·d`
  ago, has `lsn ≤ F`. `inv_reachable`: `Inv` holds in every reachable state.
* Obligations: I1 / I2 / I3 at a crash (`crash_I1_I2_I3`), the dependency guarantee
  (`crash_dependency`), exactness of the outcome set (`crash_sound`, `crash_complete`),
  forced-sync (`forced_sync`), costs (`async_no_flush`, `sync_group`).
* Scenarios A–D: `scA_*` … `scD_*`, by `decide`.
-/

namespace Quintessence.Validation.V4.C6

structure Rec where
  lsn : Nat
  xid : Nat
  sync : Bool
  ack : Option Nat
  deriving DecidableEq, Repr

structure St where
  recs : List Rec
  F : Nat
  now : Nat
  d : Nat
  deriving DecidableEq, Repr

inductive Kind where
  | normal | dropTable | prepare
  deriving DecidableEq, Repr

/-- The effective mode: DROP TABLE and PREPARE TRANSACTION are always synchronous. -/
def effSync (sync : Bool) (k : Kind) : Bool := sync || k != .normal

def due (d now : Nat) (r : Rec) : Bool :=
  match r.ack with
  | some a => decide (a + 3 * d ≤ now)
  | none => false

def mx : List Nat → Nat
  | [] => 0
  | a :: l => max a (mx l)

theorem le_mx (l : List Nat) (b : Nat) (h : b ∈ l) : b ≤ mx l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [mx]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem exists_of_le_mx (l : List Nat) (c : Nat) (h : c ≤ mx l) (hc : 0 < c) :
    ∃ b ∈ l, c ≤ b := by
  induction l with
  | nil => simp [mx] at h; omega
  | cons a l ih =>
    simp only [mx] at h
    by_cases hca : c ≤ a
    · exact ⟨a, List.mem_cons_self .., hca⟩
    · have : c ≤ mx l := by
        have hm : max a (mx l) = if a ≤ mx l then mx l else a := Nat.max_def
        split at hm <;> omega
      obtain ⟨b, hb, hcb⟩ := ih this
      exact ⟨b, List.mem_cons_of_mem _ hb, hcb⟩

/-! ## Operations (`none` = rejected by a guard) -/

/-- `commit`: LSNs increase (guard); asynchronous commits are acknowledged at once. -/
def commit (s : St) (x c : Nat) (sync : Bool) (k : Kind) : Option St :=
  if (s.recs.all (fun r => r.lsn < c)) && (s.F < c) then
    some { s with recs := s.recs ++ [⟨c, x, effSync sync k, if effSync sync k then none else some s.now⟩] }
  else none

def isWaiting (x : Nat) (r : Rec) : Bool := r.xid == x && r.sync && r.ack.isNone

/-- The synchronous commit's flush (to at least its commit LSN), then its acknowledgement. -/
def syncReturn (s : St) (x : Nat) : Option St :=
  if s.recs.any (isWaiting x) then
    some { s with
      F := max s.F (mx ((s.recs.filter (isWaiting x)).map Rec.lsn))
      recs := s.recs.map (fun r => if isWaiting x r then { r with ack := some s.now } else r) }
  else none

/-- `walWriterTick(t)`: the writer flushes every record. -/
def tick (s : St) (t : Nat) : Option St :=
  if s.now ≤ t then some { s with now := t, F := max s.F (mx (s.recs.map Rec.lsn)) } else none

/-- `advance(Δ)`: time passes; the WAL writer's guarantee (challenge model). -/
def advance (s : St) (Δ : Nat) : St :=
  { s with now := s.now + Δ,
           F := max s.F (mx ((s.recs.filter (due s.d (s.now + Δ))).map Rec.lsn)) }

/-- `crash` with the environment's cut `x`; recovery keeps the records up to `x`. -/
def crash (s : St) (x : Nat) : Option St :=
  if s.F ≤ x then some { s with recs := s.recs.filter (fun r => decide (r.lsn ≤ x)), F := x }
  else none

/-! ## Observers -/

def acknowledged (s : St) (x : Nat) : Bool := s.recs.any (fun r => r.xid == x && r.ack.isSome)
def durable (s : St) (x : Nat) : Bool := s.recs.any (fun r => r.xid == x && decide (r.lsn ≤ s.F))

/-- The permitted outcomes of `crash()`: one per distinct cut (`F`, or a commit LSN above `F`). -/
def permitted (s : St) : List (List Nat) :=
  (s.F :: (s.recs.map Rec.lsn).filter (fun l => decide (s.F < l))).map
    (fun k => (s.recs.filter (fun r => decide (r.lsn ≤ k))).map Rec.xid)

/-! ## The invariant -/

def Inv (s : St) : Prop :=
  0 < s.d ∧ ∀ r ∈ s.recs, ((r.sync && r.ack.isSome) || due s.d s.now r) = true → r.lsn ≤ s.F

inductive Step : St → St → Prop where
  | commit (s s' : St) (x c : Nat) (b : Bool) (k : Kind) (h : commit s x c b k = some s') : Step s s'
  | syncReturn (s s' : St) (x : Nat) (h : syncReturn s x = some s') : Step s s'
  | tick (s s' : St) (t : Nat) (h : tick s t = some s') : Step s s'
  | advance (s : St) (Δ : Nat) : Step s (advance s Δ)
  | crash (s s' : St) (x : Nat) (h : crash s x = some s') : Step s s'

inductive Reach (d : Nat) : St → Prop where
  | init : Reach d ⟨[], 0, 0, d⟩
  | step (s s' : St) : Reach d s → Step s s' → Reach d s'

theorem inv_commit (s s' : St) (x c : Nat) (b : Bool) (k : Kind)
    (hi : Inv s) (h : commit s x c b k = some s') : Inv s' := by
  unfold commit at h
  split at h
  · cases h
    refine ⟨hi.1, ?_⟩
    intro r hr hc
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hi.2 r hr hc
    · exfalso
      cases hs : effSync b k <;> simp [hs, due] at hc <;> have := hi.1 <;> omega
  · cases h

theorem inv_syncReturn (s s' : St) (x : Nat) (hi : Inv s) (h : syncReturn s x = some s') :
    Inv s' := by
  unfold syncReturn at h
  split at h
  · cases h
    refine ⟨hi.1, ?_⟩
    intro r' hr' hc
    simp only [List.mem_map] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    by_cases hw : isWaiting x r = true
    · simp only [hw, ite_true]
      have : r.lsn ≤ mx ((s.recs.filter (isWaiting x)).map Rec.lsn) :=
        le_mx _ _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hw⟩, rfl⟩)
      exact Nat.le_trans this (Nat.le_max_right _ _)
    · simp only [hw] at hc ⊢
      simp only [Bool.false_eq_true, ite_false] at hc ⊢
      exact Nat.le_trans (hi.2 r hr hc) (Nat.le_max_left _ _)
  · cases h

theorem inv_tick (s s' : St) (t : Nat) (hi : Inv s) (h : tick s t = some s') : Inv s' := by
  unfold tick at h
  split at h
  · cases h
    refine ⟨hi.1, ?_⟩
    intro r hr _
    exact Nat.le_trans (le_mx _ _ (List.mem_map.mpr ⟨r, hr, rfl⟩)) (Nat.le_max_right _ _)
  · cases h

theorem inv_advance (s : St) (Δ : Nat) (hi : Inv s) : Inv (advance s Δ) := by
  refine ⟨hi.1, ?_⟩
  intro r hr hc
  simp only [advance] at hr hc ⊢
  by_cases hd : due s.d (s.now + Δ) r = true
  · have : r.lsn ≤ mx ((s.recs.filter (due s.d (s.now + Δ))).map Rec.lsn) :=
      le_mx _ _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hd⟩, rfl⟩)
    exact Nat.le_trans this (Nat.le_max_right _ _)
  · simp only [hd, Bool.or_false] at hc
    exact Nat.le_trans (hi.2 r hr (by simp [hc])) (Nat.le_max_left _ _)

theorem inv_crash (s s' : St) (x : Nat) (hi : Inv s) (h : crash s x = some s') : Inv s' := by
  unfold crash at h
  split at h
  · cases h
    refine ⟨hi.1, ?_⟩
    intro r hr _
    have := (List.mem_filter.mp hr).2
    simpa using this
  · cases h

theorem inv_step (s s' : St) (hi : Inv s) (h : Step s s') : Inv s' := by
  cases h
  · exact inv_commit _ _ _ _ _ _ hi ‹_›
  · exact inv_syncReturn _ _ _ hi ‹_›
  · exact inv_tick _ _ _ hi ‹_›
  · exact inv_advance _ _ hi
  · exact inv_crash _ _ _ hi ‹_›

theorem inv_reachable (d : Nat) (hd : 0 < d) (s : St) (h : Reach d s) : Inv s := by
  induction h with
  | init => exact ⟨hd, by simp⟩
  | step s s' _ hst ih => exact inv_step s s' ih hst

/-! ## The crash: I1–I3, dependency, exactness -/

/-- I1 (contains every T with `c(T) ≤ F`), I2 (every synchronously acknowledged T), I3 (every T
acknowledged at least `3·d` before the crash): kept by every permitted cut. -/
theorem crash_I1_I2_I3 (s s' : St) (x : Nat) (hi : Inv s) (h : crash s x = some s')
    (r : Rec) (hr : r ∈ s.recs)
    (hc : r.lsn ≤ s.F ∨ (r.sync = true ∧ r.ack.isSome = true) ∨ due s.d s.now r = true) :
    r ∈ s'.recs := by
  unfold crash at h
  split at h
  · rename_i hx
    cases h
    apply List.mem_filter.mpr
    refine ⟨hr, ?_⟩
    have : r.lsn ≤ s.F := by
      rcases hc with hc | ⟨h1, h2⟩ | hc
      · exact hc
      · exact hi.2 r hr (by simp [h1, h2])
      · exact hi.2 r hr (by simp [hc])
    simp only [decide_eq_true_eq]
    omega
  · cases h

/-- The dependency guarantee, and I1's prefix property: if B is kept, every commit with a smaller
LSN is kept. -/
theorem crash_dependency (s s' : St) (x : Nat) (h : crash s x = some s')
    (a b : Rec) (ha : a ∈ s.recs) (hb : b ∈ s'.recs) (hab : a.lsn ≤ b.lsn) : a ∈ s'.recs := by
  unfold crash at h
  split at h
  · cases h
    have hb' := List.mem_filter.mp hb
    apply List.mem_filter.mpr
    refine ⟨ha, ?_⟩
    have := hb'.2
    simp only [decide_eq_true_eq] at this ⊢
    omega
  · cases h

/-- Not too large: every permitted outcome is an LSN-prefix containing every record `≤ F`. -/
theorem crash_sound (s s' : St) (x : Nat) (h : crash s x = some s') :
    (∀ r ∈ s.recs, r.lsn ≤ s.F → r ∈ s'.recs) ∧
    (∀ a ∈ s.recs, ∀ b ∈ s'.recs, a.lsn ≤ b.lsn → a ∈ s'.recs) ∧
    (∀ r ∈ s'.recs, r ∈ s.recs) := by
  refine ⟨?_, fun a ha b hb hab => crash_dependency s s' x h a b ha hb hab, ?_⟩
  · intro r hr hrF
    unfold crash at h
    split at h
    · rename_i hx
      cases h; apply List.mem_filter.mpr; simp only [decide_eq_true_eq]; exact ⟨hr, by omega⟩
    · cases h
  · intro r hr
    unfold crash at h
    split at h
    · cases h; exact (List.mem_filter.mp hr).1
    · cases h

/-- Not too small: every LSN-prefix `p` of the records that contains every record `≤ F` is the
outcome of the permitted cut `x = max F (largest LSN in p)`. -/
theorem crash_complete (s : St) (p : Rec → Bool)
    (hF : ∀ r ∈ s.recs, r.lsn ≤ s.F → p r = true)
    (hd : ∀ a ∈ s.recs, ∀ b ∈ s.recs, p b = true → a.lsn ≤ b.lsn → p a = true) :
    ∃ x s', crash s x = some s' ∧ ∀ r ∈ s.recs, (r ∈ s'.recs ↔ p r = true) := by
  let x := max s.F (mx ((s.recs.filter p).map Rec.lsn))
  have hx : s.F ≤ x := Nat.le_max_left _ _
  refine ⟨x, { s with recs := s.recs.filter (fun r => decide (r.lsn ≤ x)), F := x }, ?_, ?_⟩
  · simp [crash, hx]
  · intro r hr
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hle⟩
      by_cases hrF : r.lsn ≤ s.F
      · exact hF r hr hrF
      · have h1 : r.lsn ≤ mx ((s.recs.filter p).map Rec.lsn) := by
          have hm : max s.F (mx ((s.recs.filter p).map Rec.lsn))
              = if s.F ≤ mx ((s.recs.filter p).map Rec.lsn)
                then mx ((s.recs.filter p).map Rec.lsn) else s.F := Nat.max_def
          simp only [x] at hle
          split at hm <;> omega
        obtain ⟨l, hl, hrl⟩ := exists_of_le_mx _ _ h1 (by omega)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
        have hb' := List.mem_filter.mp hb
        exact hd r hr b hb'.1 hb'.2 hrl
    · intro hp
      refine ⟨hr, ?_⟩
      have : r.lsn ≤ mx ((s.recs.filter p).map Rec.lsn) :=
        le_mx _ _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, hp⟩, rfl⟩)
      exact Nat.le_trans this (Nat.le_max_right _ _)

/-! ## Forced sync and costs -/

theorem forced_sync (b : Bool) (k : Kind) (hk : k ≠ .normal) : effSync b k = true := by
  cases b <;> cases k <;> simp_all [effSync]

/-- An asynchronous commit performs no flush: `F` is unchanged. -/
theorem async_no_flush (s s' : St) (x c : Nat) (h : commit s x c false .normal = some s') :
    s'.F = s.F := by
  unfold commit at h
  split at h
  · cases h; rfl
  · cases h

/-- A synchronous commit's one flush covers every record with LSN up to its own (group effect). -/
theorem sync_group (s s' : St) (x : Nat) (h : syncReturn s x = some s') (r w : Rec)
    (hw : w ∈ s.recs) (hwx : isWaiting x w = true) (hr : r.lsn ≤ w.lsn) : r.lsn ≤ s'.F := by
  unfold syncReturn at h
  split at h
  · cases h
    have : w.lsn ≤ mx ((s.recs.filter (isWaiting x)).map Rec.lsn) :=
      le_mx _ _ (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, hwx⟩, rfl⟩)
    exact Nat.le_trans hr (Nat.le_trans this (Nat.le_max_right _ _))
  · cases h

/-! ## The example runs (`wal_writer_delay = 200`) -/

def s0 : St := ⟨[], 0, 0, 200⟩

/-- Scenario A: T1 async (c = 100) at t = 0, T2 async (c = 200) at t = 10, crash at t = 20. -/
def scA : Option St := do
  let s ← commit s0 1 100 false .normal
  let s ← commit (advance s 10) 2 200 false .normal
  pure (advance s 10)

theorem scA_permitted : (scA.map permitted) = some [[], [1], [1, 2]] := by decide
theorem scA_not_T2_alone : (scA.map (fun s => (permitted s).contains [2])) = some false := by decide
theorem scA_ack_not_durable :
    (scA.map (fun s => (acknowledged s 1, durable s 1))) = some (true, false) := by decide

/-- Scenario B: T1 async (c = 100) at t = 0; T2 sync (c = 200) at t = 5, returns; crash. -/
def scB : Option St := do
  let s ← commit s0 1 100 false .normal
  let s ← commit (advance s 5) 2 200 true .normal
  syncReturn s 2

theorem scB_permitted : (scB.map permitted) = some [[1, 2]] := by decide

/-- Before T2 returns, T2 is in flight: the crash may keep or lose it. -/
def scB_inflight : Option St := do
  let s ← commit s0 1 100 false .normal
  commit (advance s 5) 2 200 true .normal

theorem scB_inflight_permitted : (scB_inflight.map permitted) = some [[], [1], [1, 2]] := by
  decide

/-- Scenario C: T1 async (c = 100) at t = 0; crash at t = 700. -/
def scC : Option St := do
  let s ← commit s0 1 100 false .normal
  pure (advance s 700)

theorem scC_permitted : (scC.map permitted) = some [[1]] := by decide

/-- The same at t = 599 (< 600): T1 may be lost. -/
theorem scC_599 : ((commit s0 1 100 false .normal).map (fun s => permitted (advance s 599)))
    = some [[], [1]] := by decide

/-- Scenario D: `synchronous_commit = off`, T3 executes DROP TABLE (c = 300). -/
def scD_begin : Option St := commit s0 3 300 false .dropTable

theorem scD_not_acked_before_flush :
    (scD_begin.map (fun s => acknowledged s 3)) = some false := by decide

def scD : Option St := do
  let s ← scD_begin
  syncReturn s 3

theorem scD_kept : (scD.map (fun s => (acknowledged s 3, s.F, permitted s))) =
    some (true, 300, [[3]]) := by decide

end Quintessence.Validation.V4.C6
