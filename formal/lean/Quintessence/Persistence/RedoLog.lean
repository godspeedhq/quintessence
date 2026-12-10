import Quintessence.Persistence.Contract
import Quintessence.Persistence.Pages

/-!
# Mechanism 2: write-ahead redo log with checkpoint (F-010)

Layout: block `0` is the log header (`logged n`: a committed log of `n` pages;
anything else: no committed log). Block `1` is the home metadata `home n`.
Home page `j` lives at `homeA j = 2j+2`, log page `j` at `logA j = 2j+3`.

Commit `s → s'`:
1. write `s'` into the log area; flush (barrier);
2. write header `logged |s'|`; flush; **acknowledge** (the commit is durable
   here, *before* the home area is touched);
3. checkpoint: write `s'` into the home area and `home |s'|`; flush;
4. truncate: write header `clear`; flush.

Recovery reads the log if the header says `logged`, otherwise the home area.
Recovery's own writes (`repair`) redo steps 3–4 from the log; they can be
interrupted and re-run any number of times (redo is idempotent: it writes
values, not deltas).

Results:
* `redo_correct`: under HA-FLUSH and HA-CRASH, `redo` satisfies `Correct`,
  with an acknowledgement point strictly before the end of the program.
* `redoNB_not_atomic`: drop the barrier between the log pages and the header:
  atomicity fails under FM-R.
* `inPlace_not_atomic`: updating a two-page state in place, with a barrier
  after *every* write, is not atomic under *any* failure model that allows the
  idle crash outcome: barriers cannot replace redundancy.
-/

namespace Quintessence.Persistence

variable {B : Type}

inductive RBlk (B : Type) where
  | page (x : B)
  | home (n : Nat)
  | logged (n : Nat)
  | clear
  | junk

def homeA (j : Nat) : Nat := 2 * j + 2
def logA (j : Nat) : Nat := 2 * j + 3

theorem homeA_inj : ∀ i j, homeA i = homeA j → i = j := by intro i j h; simp [homeA] at h; omega
theorem logA_inj : ∀ i j, logA i = logA j → i = j := by intro i j h; simp [logA] at h; omega

def getR : RBlk B → Option B
  | .page x => some x
  | _ => none

def isLogged : RBlk B → Bool
  | .logged _ => true
  | _ => false

def readHome (img : Img (RBlk B)) : Option (List B) :=
  match img 1 with
  | .home n => readAt homeA getR img 0 n
  | _ => none

def redoRecover (img : Img (RBlk B)) : Option (List B) :=
  match img 0 with
  | .logged n => readAt logA getR img 0 n
  | _ => readHome img

def logWrites (s' : List B) : List (Nat × RBlk B) := writesAt logA RBlk.page 0 s'
def homeWrites (s' : List B) : List (Nat × RBlk B) := writesAt homeA RBlk.page 0 s'

def ckptE (xs : List B) : List (Nat × RBlk B) := homeWrites xs ++ [(1, .home xs.length)]

/-- Checkpoint + truncate: the part of a commit after the acknowledgement, and
also recovery's own writes. -/
def ckpt (xs : List B) : List (List (Nat × RBlk B)) := [ckptE xs, [(0, .clear)]]

def redoHead (s' : List B) : List (List (Nat × RBlk B)) :=
  [logWrites s', [(0, .logged s'.length)]]

def redoRepair (img : Img (RBlk B)) : List (Act (RBlk B)) :=
  match img 0 with
  | .logged n =>
    match readAt logA getR img 0 n with
    | some xs => epochProg (ckpt xs)
    | none => []
  | _ => []

def redo : Mechanism (List B) (RBlk B) where
  recover := redoRecover
  clean img := isLogged (img 0) = false
  prog _ s' := epochProg (redoHead s' ++ ckpt s')
  ackAt _ s' := (epochProg (redoHead s')).length
  repair := redoRepair

/-! ### Frame lemmas -/

theorem redo_home_frame {d img : Img (RBlk B)} (hcl : isLogged (d 0) = false)
    (h0 : img 0 = d 0) (h1 : img 1 = d 1) (hh : ∀ i, img (homeA i) = d (homeA i)) :
    redoRecover img = redoRecover d := by
  unfold redoRecover readHome
  rw [h0, h1]
  have hc := readAt_congr homeA getR hh 0
  cases e : d 0 <;> (try simp [e, isLogged] at hcl) <;> (cases d 1 <;> simp [hc])

theorem redo_log_frame {d img : Img (RBlk B)} {n : Nat} (hd : d 0 = .logged n)
    (h0 : img 0 = d 0) (hl : ∀ i, img (logA i) = d (logA i)) :
    redoRecover img = redoRecover d := by
  unfold redoRecover
  rw [h0, hd]
  exact readAt_congr logA getR hl 0 n

theorem logWrites_avoid (s' : List B) :
    ∀ w ∈ logWrites s', w.1 ≠ 0 ∧ w.1 ≠ 1 ∧ ∀ i, w.1 ≠ homeA i := by
  intro w hw
  obtain ⟨j, x, _, rfl⟩ := mem_writesAt _ _ s' 0 w hw
  simp only [logA, homeA]; exact ⟨by omega, by omega, fun i => by omega⟩

theorem ckptE_avoid (xs : List B) : ∀ w ∈ ckptE xs, w.1 ≠ 0 ∧ ∀ i, w.1 ≠ logA i := by
  intro w hw
  simp only [ckptE, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | rfl
  · obtain ⟨j, x, _, rfl⟩ := mem_writesAt _ _ xs 0 w hw
    simp only [logA, homeA]; exact ⟨by omega, fun i => by omega⟩
  · simp only [logA]; exact ⟨by omega, fun i => by omega⟩

/-- Once the header says `logged`, recovery reads the log. -/
theorem redo_log_written (d : Img (RBlk B)) (s' : List B) :
    redoRecover (upd (applyW d (logWrites s')) 0 (.logged s'.length)) = some s' := by
  unfold redoRecover
  rw [upd_same]
  show readAt logA getR _ 0 s'.length = some s'
  rw [readAt_congr logA getR (img' := applyW d (logWrites s'))
    (fun i => upd_other _ _ _ _ (by simp [logA]))]
  exact readAt_writesAt logA RBlk.page getR logA_inj (fun _ => rfl) s' d 0

/-- After the checkpoint and the truncation, recovery reads the home area. -/
theorem redo_home_written (e : Img (RBlk B)) (xs : List B) :
    redoRecover (upd (applyW e (ckptE xs)) 0 .clear) = some xs ∧
      isLogged (upd (applyW e (ckptE xs)) 0 .clear 0) = false := by
  refine ⟨?_, by simp [upd, isLogged]⟩
  unfold redoRecover readHome
  rw [upd_same]
  simp only
  rw [upd_other _ _ _ _ (by decide), ckptE, applyW_append]
  simp only [applyW, upd_same]
  rw [readAt_congr homeA getR (img' := applyW e (homeWrites xs))]
  · exact readAt_writesAt homeA RBlk.page getR homeA_inj (fun _ => rfl) xs e 0
  · intro i
    rw [upd_other _ _ _ _ (by simp [homeA]), upd_other _ _ _ _ (by simp [homeA])]

/-- Checkpoint writes that have reached the medium do not change the
recovered state while the header still says `logged`. -/
theorem ckpt_mid {e : Img (RBlk B)} {n : Nat} {xs : List B}
    (he : e 0 = .logged n) (hl : readAt logA getR e 0 n = some xs)
    (sv : List (Nat × RBlk B)) (hsv : ∀ w ∈ sv, w ∈ ckptE xs) :
    redoRecover (applyW e sv) = some xs := by
  rw [redo_log_frame he
    (applyW_other _ _ _ (fun w hw => (ckptE_avoid xs w (hsv w hw)).1))
    (fun i => applyW_other _ _ _ (fun w hw => (ckptE_avoid xs w (hsv w hw)).2 i))]
  unfold redoRecover; rw [he]; exact hl

/-- **Checkpoint anatomy.** From an image whose header says `logged n` with
log contents `xs`, a crash at any point of the checkpoint program recovers
`xs`, and completing it leaves a clean image recovering `xs`. -/
theorem ckpt_crash {fm : FailureModel (RBlk B)} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {e img : Img (RBlk B)} {n : Nat} {xs : List B} {k : Nat}
    (he : e 0 = .logged n) (hl : readAt logA getR e 0 n = some xs)
    (hcr : CrashAfter fm e (epochProg (ckpt xs)) k img) : redoRecover img = some xs := by
  have hmid := fun sv hsv => ckpt_mid (xs := xs) he hl sv hsv
  obtain ⟨i, sv, hi, hsv, himg, _⟩ := crash_epochs hf hc _ e k img hcr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [ckpt] at hi; omega
  rcases hi' with rfl | rfl | rfl
  · subst himg; exact hmid sv hsv
  · have hb : img = applyW (applyW e (ckptE xs)) sv := himg
    rcases applyW_single _ _ _ sv hsv with q | q
    · rw [hb, q]; exact hmid _ (fun w hw => hw)
    · rw [hb, q]; exact (redo_home_written e xs).1
  · have hb : img = applyW (upd (applyW e (ckptE xs)) 0 .clear) sv := himg
    rw [hb, applyW_nil_of_sub _ _ hsv]
    exact (redo_home_written e xs).1

theorem ckpt_complete {fm : FailureModel (RBlk B)} (hf : HonestFlush fm)
    {e : Img (RBlk B)} {xs : List B} {dev : Dev (RBlk B)}
    (hx : Exec fm ⟨e, []⟩ (epochProg (ckpt xs)) dev) :
    dev.pend = [] ∧ isLogged (dev.dur 0) = false ∧ redoRecover dev.dur = some xs := by
  have := exec_epochs hf _ e dev hx; subst this
  have h := redo_home_written e xs
  exact ⟨rfl, h.2, h.1⟩

/-! ### The commit -/

theorem redo_crash {fm : FailureModel (RBlk B)} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {d img : Img (RBlk B)} {s s' : List B} {k : Nat} (hcl : isLogged (d 0) = false)
    (hr : redoRecover d = some s)
    (hcr : CrashAfter fm d (epochProg (redoHead s' ++ ckpt s')) k img) :
    (redoRecover img = some s ∨ redoRecover img = some s') ∧
      ((epochProg (redoHead s')).length ≤ k → redoRecover img = some s') := by
  have hhome : ∀ sv : List (Nat × RBlk B), (∀ w ∈ sv, w ∈ logWrites s') →
      redoRecover (applyW d sv) = some s := by
    intro sv hsv
    rw [redo_home_frame hcl
      (applyW_other _ _ _ (fun w hw => (logWrites_avoid s' w (hsv w hw)).1))
      (applyW_other _ _ _ (fun w hw => (logWrites_avoid s' w (hsv w hw)).2.1))
      (fun i => applyW_other _ _ _ (fun w hw => (logWrites_avoid s' w (hsv w hw)).2.2 i))]
    exact hr
  -- the image right after the acknowledgement
  let d2 := upd (applyW d (logWrites s')) 0 (.logged s'.length)
  have hd2 : d2 0 = .logged s'.length := upd_same _ _ _
  have hd2l : readAt logA getR d2 0 s'.length = some s' := by
    have := redo_log_written d s'
    unfold redoRecover at this; rw [upd_same] at this; exact this
  obtain ⟨i, sv, hi, hsv, himg, hj⟩ := crash_epochs hf hc _ d k img hcr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    simp [redoHead, ckpt] at hi; omega
  have hack : (epochProg (redoHead s')).length ≤ k → 2 ≤ i := fun hk =>
    hj 2 (by simp [redoHead, ckpt]) (by simpa [redoHead, ckpt] using hk)
  rcases hi' with rfl | rfl | rfl | rfl | rfl
  · subst himg
    exact ⟨Or.inl (hhome sv hsv), fun hk => absurd (hack hk) (by omega)⟩
  · have hb : img = applyW (applyW d (logWrites s')) sv := himg
    rcases applyW_single _ _ _ sv hsv with q | q
    · rw [hb, q]
      exact ⟨Or.inl (hhome _ (fun w hw => hw)), fun hk => absurd (hack hk) (by omega)⟩
    · rw [hb, q]
      exact ⟨Or.inr (redo_log_written d s'), fun _ => redo_log_written d s'⟩
  -- from here on the crash is inside the checkpoint, run from `d2`
  · have hb : img = applyW d2 sv := himg
    rw [hb]
    have := ckpt_mid hd2 hd2l sv hsv
    exact ⟨Or.inr this, fun _ => this⟩
  · have hb : img = applyW (applyW d2 (ckptE s')) sv := himg
    rcases applyW_single _ _ _ sv hsv with q | q
    · rw [hb, q]
      have := ckpt_mid hd2 hd2l (ckptE s') (fun w hw => hw)
      exact ⟨Or.inr this, fun _ => this⟩
    · rw [hb, q]
      have := (redo_home_written d2 s').1
      exact ⟨Or.inr this, fun _ => this⟩
  · have hb : img = applyW (upd (applyW d2 (ckptE s')) 0 .clear) sv := himg
    rw [hb, applyW_nil_of_sub _ _ hsv]
    have := (redo_home_written d2 s').1
    exact ⟨Or.inr this, fun _ => this⟩

/-! ### Recovery's own writes -/

theorem redoRepair_cases {e : Img (RBlk B)} {r : List B} (h : redoRecover e = some r) :
    (∃ n, e 0 = .logged n ∧ readAt logA getR e 0 n = some r ∧
        redoRepair e = epochProg (ckpt r)) ∨
      (isLogged (e 0) = false ∧ redoRepair e = []) := by
  unfold redoRepair
  unfold redoRecover at h
  cases e0 : e 0 with
  | logged n =>
    rw [e0] at h
    left; refine ⟨n, rfl, h, ?_⟩; simp only [h]
  | page x => right; exact ⟨rfl, rfl⟩
  | home n => right; exact ⟨rfl, rfl⟩
  | clear => right; exact ⟨rfl, rfl⟩
  | junk => right; exact ⟨rfl, rfl⟩

theorem epochProg_append {V : Type} (a b : List (List (Nat × V))) :
    epochProg (a ++ b) = epochProg a ++ epochProg b := by
  induction a with
  | nil => rfl
  | cons e a ih => simp [epochProg, ih]

/-- **Theorem (e), mechanism 2.** Under HA-FLUSH and HA-CRASH, the redo log
satisfies the whole storage contract, including interrupted-recovery safety. -/
theorem redo_correct {fm : FailureModel (RBlk B)} (hf : HonestFlush fm) (hc : CrashSubset fm) :
    Correct fm (redo (B := B)) where
  atomic := fun _ _ _ _ _ hcl hr hcr => (redo_crash hf hc hcl hr hcr).1
  durable := fun _ _ _ _ _ hcl hr hk hcr => (redo_crash hf hc hcl hr hcr).2 hk
  ackIn := by
    intro d s'
    show (epochProg (redoHead s')).length ≤ (epochProg (redoHead s' ++ ckpt s')).length
    rw [epochProg_append, List.length_append]; omega
  complete := by
    intro d s s' dev _ _ hx
    have := exec_epochs hf _ d dev hx; subst this
    have e : durAfter d (redoHead s' ++ ckpt s') =
        upd (applyW (upd (applyW d (logWrites s')) 0 (.logged s'.length)) (ckptE s')) 0 .clear := rfl
    have h := redo_home_written (upd (applyW d (logWrites s')) 0 (.logged s'.length)) s'
    exact ⟨rfl, by show isLogged (durAfter d (redoHead s' ++ ckpt s') 0) = false; rw [e]; exact h.2,
      by show redoRecover (durAfter d (redoHead s' ++ ckpt s')) = some s'; rw [e]; exact h.1⟩
  repairSafe := by
    intro d s k img hr hcr
    rcases redoRepair_cases hr with ⟨n, he, hl, hrep⟩ | ⟨_, hrep⟩
    · have hcr' : CrashAfter fm d (epochProg (ckpt s)) k img := by
        have : redo.repair d = epochProg (ckpt s) := hrep
        rw [← this]; exact hcr
      exact ckpt_crash hf hc he hl hcr'
    · have : redo.repair d = [] := hrep
      rw [this] at hcr
      rw [crash_idle hc hcr]; exact hr
  repairCompletes := by
    intro d s dev hr hx
    rcases redoRepair_cases hr with ⟨n, he, hl, hrep⟩ | ⟨hcl, hrep⟩
    · have : redo.repair d = epochProg (ckpt s) := hrep
      rw [this] at hx
      exact ckpt_complete hf hx
    · have : redo.repair d = [] := hrep
      rw [this] at hx
      have := exec_nil_inv hx; subst this
      exact ⟨rfl, hcl, hr⟩
  idle := idleSafe_of_subset _ hc

/-- The redo log acknowledges strictly before its program ends (unlike `cow`,
which acknowledges at the end): durability is reached before the home area is
touched. -/
theorem redo_ack_early (d : Img (RBlk B)) (s' : List B) :
    redo.ackAt d s' < (redo.prog d s').length := by
  show (epochProg (redoHead s')).length < (epochProg (redoHead s' ++ ckpt s')).length
  rw [epochProg_append, List.length_append]
  simp [ckpt, epochProg, wr]

/-! ### Counterexamples -/

/-- Home area holds `[0]`; the log area holds a stale page `7`. -/
def r₀ : Img (RBlk Nat) := fun x =>
  if x = 0 then .clear else if x = 1 then .home 1 else if x = homeA 0 then .page 0
  else if x = logA 0 then .page 7 else .junk

theorem r₀_recover : redoRecover r₀ = some [0] := rfl

/-- Redo log **without the barrier** between the log pages and the header. -/
def redoNB : Mechanism (List B) (RBlk B) :=
  { redo with prog := fun _ s' =>
      epochProg ([logWrites s' ++ [(0, .logged s'.length)]] ++ ckpt s') }

/-- **Counterexample (e′′): dropping the log barrier breaks atomicity** under
FM-R: the header reaches the medium before the log page, and recovery replays a
stale log (`[7]`). -/
theorem redoNB_not_atomic : ¬ Atomic (fmReorder (RBlk Nat)) (redoNB (B := Nat)) := by
  intro hA
  have hcr : CrashAfter (fmReorder (RBlk Nat)) r₀ (redoNB.prog r₀ [1]) 2
      (applyW r₀ [(0, RBlk.logged 1)]) := by
    refine ⟨⟨r₀, [(logA 0, RBlk.page 1), (0, RBlk.logged 1)]⟩, ?_, ?_⟩
    · show Exec _ _ [Act.write (logA 0) (RBlk.page 1), Act.write 0 (RBlk.logged 1)] _
      exact .write (.write (.nil _))
    · exact ⟨[(0, RBlk.logged 1)], by simp, rfl⟩
  have h := hA r₀ [0] [1] 2 _ rfl r₀_recover hcr
  have e : redoRecover (applyW r₀ [(0, RBlk.logged 1)]) = some [7] := rfl
  simp [redoNB, redo, e] at h

/-- Naive in-place update, with a barrier after **every** page write. -/
def inPlace : Mechanism (List B) (RBlk B) :=
  { redo with
    prog := fun _ s' => epochProg ((homeWrites s').map (fun w => [w]) ++ [[(1, .home s'.length)]])
    ackAt := fun _ s' => (epochProg ((homeWrites s').map (fun w => [w]) ++
      [[(1, .home s'.length)]])).length
    repair := fun _ => [] }

/-- Home area holds the two-page state `[0, 0]`. -/
def r₁ : Img (RBlk Nat) := fun x =>
  if x = 0 then .clear else if x = 1 then .home 2
  else if x = homeA 0 then .page 0 else if x = homeA 1 then .page 0 else .junk

/-- **Counterexample: barriers are not enough.** Even with a barrier after
every write and in-order persistence (FM-O), an in-place update of a two-page
state is not atomic: a crash after the first page recovers `[1, 0]`. -/
theorem inPlace_not_atomic_ordered : ¬ Atomic (fmOrdered (RBlk Nat)) (inPlace (B := Nat)) := by
  intro hA
  have hcr : CrashAfter (fmOrdered (RBlk Nat)) r₁ (inPlace.prog r₁ [1, 1]) 2
      (applyW r₁ [(homeA 0, RBlk.page 1)]) := by
    refine ⟨⟨applyW r₁ [(homeA 0, RBlk.page 1)], []⟩, ?_, ⟨0, rfl⟩⟩
    show Exec _ _ [Act.write (homeA 0) (RBlk.page 1), Act.flush] _
    exact .write (.flush rfl (.nil _))
  have h := hA r₁ [0, 0] [1, 1] 2 _ rfl rfl hcr
  have e : redoRecover (applyW r₁ [(homeA 0, RBlk.page 1)]) = some [1, 0] := rfl
  simp [inPlace, redo, e] at h

theorem inPlace_not_atomic : ¬ Atomic (fmReorder (RBlk Nat)) (inPlace (B := Nat)) := by
  intro hA
  have hcr : CrashAfter (fmReorder (RBlk Nat)) r₁ (inPlace.prog r₁ [1, 1]) 2
      (applyW r₁ [(homeA 0, RBlk.page 1)]) := by
    refine ⟨⟨applyW r₁ [(homeA 0, RBlk.page 1)], []⟩, ?_, ⟨[], by simp, rfl⟩⟩
    show Exec _ _ [Act.write (homeA 0) (RBlk.page 1), Act.flush] _
    exact .write (.flush rfl (.nil _))
  have h := hA r₁ [0, 0] [1, 1] 2 _ rfl rfl hcr
  have e : redoRecover (applyW r₁ [(homeA 0, RBlk.page 1)]) = some [1, 0] := rfl
  simp [inPlace, redo, e] at h

end Quintessence.Persistence
