import Quintessence.Persistence.RedoLog

/-!
# Stage D round 2, challenge B3: an incremental redo log whose recovery cost is bounded by the
# un-checkpointed region

Status: machine-checked. No `sorry`, `admit`, `axiom` or `native_decide`.
Result file: `validation/results/round2/P-B3.md`.

The repository's whole-state redo log (`Persistence.RedoLog`) logs the whole state, so its recovery
issues `|state| + 4` actions (`Nested.redo_repair_length`): not independent of the structure size,
as B3 requires. `predo` (a **new backend below the core**, admitted by FS-16.4 like any other) logs
only the pages that differ from the home area:

Layout (same addresses as `RedoLog`): block 0 header (`logged n m`: a committed log of `m` entries
for a state of `n` pages; anything else: no log); block 1 home metadata `home n`; home page `j` at
`homeA j = 2j+2`; log entry `i` at `logA i = 2i+3`, holding `entry j x` ("page `j` is `x`").

Commit `s → s'` from a clean image `d`:
1. `es := delta d 0 s'`, the pages `j < |s'|` whose home block is not already `page s'[j]`;
   write the entries into the log area; barrier;
2. write the header `logged |s'| |es|`; barrier; **acknowledge**;
3. checkpoint: write each entry's page into the home area, and `home |s'|`; barrier;
4. truncate: write header `clear`; barrier.

Recovery's abstraction: if the header says `logged n m`, the state is the home area **patched** by
the `m` log entries (entries for `j ≥ n` ignored), read at `0..n-1`; otherwise the home area.
Recovery's own program (`repair`) is steps 3–4 from the logged entries. Redo writes values, and the
abstraction reads the home area *through* the patch, so a partly applied patch denotes the same state
(`patch_absorb`): recovery is idempotent and restartable at every action.

Results:
* `predo_correct`: `Correct fm predo` under FA-1 (HonestFlush) and FA-2 (CrashSubset), so model D;
* `predo_b3`: B3's nested-recovery statement for `predo` (any depth);
* `repair_length`: recovery issues at most `m + 4` actions, `m` = number of log entries (the
  un-checkpointed region), **independent of the state size**; and `0` actions on a clean image;
* `delta_length`, `delta_changed`: `m ≤ |s'|`, and each entry is a page that actually changed;
* `repair_bound`: recovery writes only blocks `< 2·|r| + 2` (header, home metadata,
  home pages of the recovered state `r`) and no log-area block: it allocates nothing, so it cannot
  run out of space when the medium has zero free blocks;
* `prog_bound`: a commit of `s'` writes only blocks `< 2·|s'| + 2`: with capacity `C` pages the
  format-time layout is the `2C + 2` blocks `0 .. 2C+1`, the log area (`C` blocks) plus the header
  being the declared reserve.
-/

namespace Quintessence.Validation.PB3

open Quintessence.Persistence

variable {B : Type}

inductive PBlk (B : Type) where
  | page (x : B)
  | home (n : Nat)
  | logged (n m : Nat)
  | clear
  | entry (j : Nat) (x : B)
  | junk
  deriving DecidableEq

def getP : PBlk B → Option B
  | .page x => some x
  | _ => none

def getE : PBlk B → Option (Nat × B)
  | .entry j x => some (j, x)
  | _ => none

def isLg : PBlk B → Bool
  | .logged _ _ => true
  | _ => false

/-- The checkpoint writes for a log of entries `es` and a state of `n` pages (entries for `j ≥ n`
are ignored). -/
def patchW (n : Nat) (es : List (Nat × B)) : List (Nat × PBlk B) :=
  (es.filter (fun e => decide (e.1 < n))).map (fun e => (homeA e.1, PBlk.page e.2))

def homeRead (img : Img (PBlk B)) : Option (List B) :=
  match img 1 with
  | .home n => readAt homeA getP img 0 n
  | _ => none

def readLog (img : Img (PBlk B)) (m : Nat) : Option (List (Nat × B)) := readAt logA getE img 0 m

def pRecover (img : Img (PBlk B)) : Option (List B) :=
  match img 0 with
  | .logged n m =>
    match readLog img m with
    | some es => readAt homeA getP (applyW img (patchW n es)) 0 n
    | none => none
  | _ => homeRead img

def ckptP (n : Nat) (es : List (Nat × B)) : List (List (Nat × PBlk B)) :=
  [patchW n es ++ [(1, .home n)], [(0, .clear)]]

def pRepair (img : Img (PBlk B)) : List (Act (PBlk B)) :=
  match img 0 with
  | .logged n m =>
    match readLog img m with
    | some es => epochProg (ckptP n es)
    | none => []
  | _ => []

/-- The changed pages: `(j, x)` for each `j` whose home block is not already `page x`. -/
def delta [DecidableEq B] (d : Img (PBlk B)) : Nat → List B → List (Nat × B)
  | _, [] => []
  | j, x :: xs => if d (homeA j) = .page x then delta d (j + 1) xs else (j, x) :: delta d (j + 1) xs

def logW (es : List (Nat × B)) : List (Nat × PBlk B) :=
  writesAt logA (fun e : Nat × B => PBlk.entry e.1 e.2) 0 es

def pHead [DecidableEq B] (d : Img (PBlk B)) (s' : List B) : List (List (Nat × PBlk B)) :=
  [logW (delta d 0 s'), [(0, .logged s'.length (delta d 0 s').length)]]

def predo [DecidableEq B] : Mechanism (List B) (PBlk B) where
  recover := pRecover
  clean img := isLg (img 0) = false
  prog d s' := epochProg (pHead d s' ++ ckptP s'.length (delta d 0 s'))
  ackAt d s' := (epochProg (pHead d s')).length
  repair := pRepair

/-! ## Image lemmas -/

/-- A block written by `ws` does not depend on the image `ws` is applied to. -/
theorem applyW_indep {V : Type} (ws : List (Nat × V)) (x : Nat) (h : ∃ w ∈ ws, w.1 = x) :
    ∀ d d' : Img V, applyW d ws x = applyW d' ws x := by
  induction ws with
  | nil => obtain ⟨w, hw, _⟩ := h; simp at hw
  | cons w ws ih =>
    intro d d'
    simp only [applyW]
    by_cases h2 : ∃ w' ∈ ws, w'.1 = x
    · exact ih h2 _ _
    · have hw : w.1 = x := by
        obtain ⟨w', hw', e⟩ := h
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact e
        · exact absurd ⟨w', hw', e⟩ h2
      have hne : ∀ w' ∈ ws, w'.1 ≠ x := fun w' hw' e => h2 ⟨w', hw', e⟩
      rw [applyW_other _ _ _ hne, applyW_other _ _ _ hne]
      subst hw; simp [upd]

/-- If every write of `ws` to `x` has value `v`, and there is one, `x` ends up holding `v`. -/
theorem applyW_all_val {V : Type} (ws : List (Nat × V)) (x : Nat) (v : V)
    (hv : ∀ w ∈ ws, w.1 = x → w.2 = v) (h : ∃ w ∈ ws, w.1 = x) :
    ∀ d : Img V, applyW d ws x = v := by
  induction ws with
  | nil => obtain ⟨w, hw, _⟩ := h; simp at hw
  | cons w ws ih =>
    intro d
    simp only [applyW]
    by_cases h2 : ∃ w' ∈ ws, w'.1 = x
    · exact ih (fun w' hw' => hv w' (List.mem_cons_of_mem _ hw')) h2 _
    · have hw : w.1 = x := by
        obtain ⟨w', hw', e⟩ := h
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact e
        · exact absurd ⟨w', hw', e⟩ h2
      have hne : ∀ w' ∈ ws, w'.1 ≠ x := fun w' hw' e => h2 ⟨w', hw', e⟩
      rw [applyW_other _ _ _ hne]
      have := hv w List.mem_cons_self hw
      rw [← hw, upd_same, this]

theorem mem_patchW {n : Nat} {es : List (Nat × B)} {w : Nat × PBlk B} (h : w ∈ patchW n es) :
    ∃ e ∈ es, e.1 < n ∧ w = (homeA e.1, PBlk.page e.2) := by
  simp only [patchW, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨e, ⟨he, hlt⟩, rfl⟩ := h
  exact ⟨e, he, hlt, rfl⟩

theorem homeA_ne_logA (i j : Nat) : homeA i ≠ logA j := by simp [homeA, logA]; omega
theorem homeA_ne_zero (i : Nat) : homeA i ≠ 0 := by simp [homeA]
theorem homeA_ne_one (i : Nat) : homeA i ≠ 1 := by simp [homeA]
theorem logA_ne_zero (i : Nat) : logA i ≠ 0 := by simp [logA]
theorem logA_ne_one (i : Nat) : logA i ≠ 1 := by simp [logA]

/-- **Patch absorption.** Applying any part of the checkpoint (any subset, order, repetition)
before the full patch changes no home page seen through the patch. -/
theorem patch_absorb (e : Img (PBlk B)) (n : Nat) (es : List (Nat × B)) (h : PBlk B)
    (sv : List (Nat × PBlk B)) (hsv : ∀ w ∈ sv, w ∈ patchW n es ++ [(1, h)]) (i : Nat) :
    applyW (applyW e sv) (patchW n es) (homeA i) = applyW e (patchW n es) (homeA i) := by
  by_cases hx : ∃ w ∈ patchW n es, w.1 = homeA i
  · exact applyW_indep _ _ hx _ _
  · have hne : ∀ w ∈ patchW n es, w.1 ≠ homeA i := fun w hw e => hx ⟨w, hw, e⟩
    rw [applyW_other _ _ _ hne, applyW_other _ _ _ hne]
    apply applyW_other
    intro w hw
    rcases List.mem_append.mp (hsv w hw) with hw | hw
    · exact hne w hw
    · simp at hw; subst hw; exact fun e => homeA_ne_one i e.symm

theorem readAt_of_get {V : Type} (addr : Nat → Nat) (get : V → Option B) (img : Img V) :
    ∀ (xs : List B) (j : Nat), (∀ i x, xs[i]? = some x → get (img (addr (j + i))) = some x) →
      readAt addr get img j xs.length = some xs := by
  intro xs
  induction xs with
  | nil => intro j _; rfl
  | cons x xs ih =>
    intro j h
    simp only [List.length_cons, readAt]
    have h0 := h 0 x rfl
    simp only [Nat.add_zero] at h0
    rw [h0]
    have := ih (j + 1) (fun i y hy => by
      have := h (i + 1) y (by simpa using hy)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this)
    rw [this]; rfl

theorem mem_writesAt_bound {V : Type} (addr : Nat → Nat) (mk : B → V) :
    ∀ (xs : List B) (j : Nat) (w : Nat × V), w ∈ writesAt addr mk j xs →
      ∃ i x, j ≤ i ∧ i < j + xs.length ∧ w = (addr i, mk x) := by
  intro xs
  induction xs with
  | nil => intro j w h; simp [writesAt] at h
  | cons x xs ih =>
    intro j w h
    simp only [writesAt, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨j, x, Nat.le_refl _, by simp, rfl⟩
    · obtain ⟨i, y, hi, hi2, rfl⟩ := ih (j + 1) w h
      exact ⟨i, y, by omega, by simp; omega, rfl⟩

/-! ## The changed-page log -/

theorem delta_p1 [DecidableEq B] (d : Img (PBlk B)) :
    ∀ (xs : List B) (j : Nat), ∀ e ∈ delta d j xs, ∃ i, e.1 = j + i ∧ xs[i]? = some e.2 := by
  intro xs
  induction xs with
  | nil => intro j e h; simp [delta] at h
  | cons x xs ih =>
    intro j e h
    simp only [delta] at h
    split at h
    · obtain ⟨i, h1, h2⟩ := ih (j + 1) e h
      exact ⟨i + 1, by omega, by simpa using h2⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨i, h1, h2⟩ := ih (j + 1) e h
        exact ⟨i + 1, by omega, by simpa using h2⟩

theorem delta_p2 [DecidableEq B] (d : Img (PBlk B)) :
    ∀ (xs : List B) (j : Nat) (i : Nat) (x : B), xs[i]? = some x →
      (∃ e ∈ delta d j xs, e.1 = j + i) ∨ d (homeA (j + i)) = .page x := by
  intro xs
  induction xs with
  | nil => intro j i x h; simp at h
  | cons y xs ih =>
    intro j i x h
    cases i with
    | zero =>
      simp at h; subst h
      simp only [delta]
      split
      · rename_i hh; exact Or.inr (by simpa using hh)
      · exact Or.inl ⟨(j, y), List.mem_cons_self, by simp⟩
    | succ i =>
      have h' : xs[i]? = some x := by simpa using h
      rcases ih (j + 1) i x h' with ⟨e, he, he1⟩ | hh
      · refine Or.inl ⟨e, ?_, by rw [he1]; omega⟩
        simp only [delta]; split
        · exact he
        · exact List.mem_cons_of_mem _ he
      · exact Or.inr (by rwa [show j + 1 + i = j + (i + 1) by omega] at hh)

/-- Every log entry is a page that actually changed. -/
theorem delta_changed [DecidableEq B] (d : Img (PBlk B)) :
    ∀ (xs : List B) (j : Nat), ∀ e ∈ delta d j xs, d (homeA e.1) ≠ .page e.2 := by
  intro xs
  induction xs with
  | nil => intro j e h; simp [delta] at h
  | cons x xs ih =>
    intro j e h
    simp only [delta] at h
    split at h
    · exact ih (j + 1) e h
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | h
      · exact hne
      · exact ih (j + 1) e h

/-- The log is no longer than the state (and is empty when nothing changed). -/
theorem delta_length [DecidableEq B] (d : Img (PBlk B)) :
    ∀ (xs : List B) (j : Nat), (delta d j xs).length ≤ xs.length := by
  intro xs
  induction xs with
  | nil => intro j; simp [delta]
  | cons x xs ih =>
    intro j
    simp only [delta]
    split
    · have := ih (j + 1); simp; omega
    · have := ih (j + 1); simp; omega

/-! ## Recovery lemmas -/

theorem pRecover_logged {e : Img (PBlk B)} {n m : Nat} {es : List (Nat × B)}
    (h0 : e 0 = .logged n m) (hl : readLog e m = some es) :
    pRecover e = readAt homeA getP (applyW e (patchW n es)) 0 n := by
  unfold pRecover; rw [h0]; simp only; rw [hl]

theorem pRecover_home {e : Img (PBlk B)} (h0 : isLg (e 0) = false) : pRecover e = homeRead e := by
  unfold pRecover
  cases h : e 0 <;> simp_all [isLg]

/-- Writes that avoid blocks 0, 1 and the home area do not change a clean image's state. -/
theorem home_frame {d img : Img (PBlk B)} (hcl : isLg (d 0) = false)
    (h0 : img 0 = d 0) (h1 : img 1 = d 1) (hh : ∀ i, img (homeA i) = d (homeA i)) :
    pRecover img = pRecover d := by
  have hcl' : isLg (img 0) = false := by rw [h0]; exact hcl
  rw [pRecover_home hcl, pRecover_home hcl']
  unfold homeRead
  rw [h1]
  have hc := readAt_congr homeA getP hh 0
  cases d 1 <;> simp [hc]

/-- **Checkpoint, any part.** A partly applied checkpoint (any subset of its first epoch) leaves the
recovered state unchanged. -/
theorem ckpt_mid {e : Img (PBlk B)} {n m : Nat} {es : List (Nat × B)}
    (h0 : e 0 = .logged n m) (hl : readLog e m = some es)
    (sv : List (Nat × PBlk B)) (hsv : ∀ w ∈ sv, w ∈ patchW n es ++ [(1, .home n)]) :
    pRecover (applyW e sv) = pRecover e := by
  have hav : ∀ w ∈ sv, w.1 ≠ 0 ∧ ∀ i, w.1 ≠ logA i := by
    intro w hw
    rcases List.mem_append.mp (hsv w hw) with hw | hw
    · obtain ⟨e', _, _, rfl⟩ := mem_patchW hw
      exact ⟨homeA_ne_zero _, fun i => homeA_ne_logA _ _⟩
    · simp at hw; subst hw; exact ⟨by simp, fun i => (logA_ne_one i).symm⟩
  have h0' : applyW e sv 0 = .logged n m := by
    rw [applyW_other _ _ _ (fun w hw => (hav w hw).1)]; exact h0
  have hl' : readLog (applyW e sv) m = some es := by
    unfold readLog
    rw [readAt_congr logA getE (img' := e) (fun i => applyW_other _ _ _ (fun w hw => (hav w hw).2 i))]
    exact hl
  rw [pRecover_logged h0' hl', pRecover_logged h0 hl]
  exact readAt_congr homeA getP (patch_absorb e n es _ sv hsv) 0 n

/-- **Checkpoint complete.** After the whole checkpoint and the truncation, the image is clean and
denotes the same state, now read from the home area. -/
theorem ckpt_done {e : Img (PBlk B)} {n m : Nat} {es : List (Nat × B)}
    (h0 : e 0 = .logged n m) (hl : readLog e m = some es) :
    pRecover (upd (applyW e (patchW n es ++ [(1, .home n)])) 0 .clear) = pRecover e ∧
      isLg (upd (applyW e (patchW n es ++ [(1, .home n)])) 0 .clear 0) = false := by
  refine ⟨?_, by simp [upd, isLg]⟩
  rw [pRecover_home (by simp [upd, isLg]), pRecover_logged h0 hl]
  unfold homeRead
  rw [upd_other _ _ _ _ (by decide), applyW_append]
  simp only [applyW, upd_same]
  apply readAt_congr homeA getP
  intro i
  rw [upd_other _ _ _ _ (homeA_ne_zero i), upd_other _ _ _ _ (homeA_ne_one i)]

/-- **Publication.** Once the log entries and the header are written, the image denotes `s'`. -/
theorem published [DecidableEq B] (d : Img (PBlk B)) (s' : List B) :
    let es := delta d 0 s'
    let d2 := upd (applyW d (logW es)) 0 (.logged s'.length es.length)
    d2 0 = .logged s'.length es.length ∧ readLog d2 es.length = some es ∧ pRecover d2 = some s' := by
  intro es d2
  have h0 : d2 0 = .logged s'.length es.length := upd_same _ _ _
  have hl : readLog d2 es.length = some es := by
    unfold readLog
    rw [readAt_congr logA getE (img' := applyW d (logW es)) (fun i => upd_other _ _ _ _ (logA_ne_zero i))]
    exact readAt_writesAt logA _ getE logA_inj (fun _ => rfl) es d 0
  refine ⟨h0, hl, ?_⟩
  rw [pRecover_logged h0 hl]
  apply readAt_of_get
  intro i x hx
  simp only [Nat.zero_add]
  -- the home block `i` of `d2` before the patch is `d`'s
  have hd2 : d2 (homeA i) = d (homeA i) := by
    show upd (applyW d (logW es)) 0 (.logged s'.length es.length) (homeA i) = d (homeA i)
    rw [upd_other _ _ _ _ (homeA_ne_zero i)]
    apply applyW_other
    intro w hw
    obtain ⟨k, y, _, rfl⟩ := mem_writesAt logA (fun e : Nat × B => PBlk.entry e.1 e.2) es 0 w hw
    exact fun e => homeA_ne_logA i k e.symm
  rcases delta_p2 d s' 0 i x hx with ⟨e, he, he1⟩ | hh
  · -- the patch writes `page x` to `homeA i`
    have hv : applyW d2 (patchW s'.length es) (homeA i) = .page x := by
      apply applyW_all_val
      · intro w hw hw1
        obtain ⟨e', he', _, rfl⟩ := mem_patchW hw
        have hj : e'.1 = i := homeA_inj _ _ hw1
        obtain ⟨i', hi', hx'⟩ := delta_p1 d s' 0 e' he'
        have : i' = i := by omega
        subst this
        rw [hx] at hx'; cases hx'; rfl
      · obtain ⟨i', hi', hx'⟩ := delta_p1 d s' 0 e he
        have hlt : e.1 < s'.length := by
          have := (List.getElem?_eq_some_iff.mp hx').1; omega
        refine ⟨(homeA e.1, .page e.2), ?_, by simp [he1]⟩
        simp only [patchW, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨e, ⟨he, hlt⟩, rfl⟩
    rw [hv]; rfl
  · have hno : ∀ w ∈ patchW s'.length es, w.1 ≠ homeA i := by
      intro w hw hw1
      obtain ⟨e', he', _, rfl⟩ := mem_patchW hw
      have hj : e'.1 = i := homeA_inj _ _ hw1
      have := delta_changed d s' 0 e' he'
      obtain ⟨i', hi', hx'⟩ := delta_p1 d s' 0 e' he'
      have : i' = i := by omega
      subst this
      rw [hx] at hx'; cases hx'
      rw [hj] at this
      simp at hh
      exact this hh
    rw [applyW_other _ _ _ hno, hd2]
    simp at hh; rw [hh]; rfl

/-! ## The storage contract -/

theorem predo_crash [DecidableEq B] {fm : FailureModel (PBlk B)} (hf : HonestFlush fm)
    (hc : CrashSubset fm) {d img : Img (PBlk B)} {s s' : List B} {k : Nat}
    (hcl : isLg (d 0) = false) (hr : pRecover d = some s)
    (hcr : CrashAfter fm d (epochProg (pHead d s' ++ ckptP s'.length (delta d 0 s'))) k img) :
    (pRecover img = some s ∨ pRecover img = some s') ∧
      ((epochProg (pHead d s')).length ≤ k → pRecover img = some s') := by
  obtain ⟨h0, hl, hpub⟩ := published d s'
  have hlog : ∀ sv : List (Nat × PBlk B), (∀ w ∈ sv, w ∈ logW (delta d 0 s')) →
      pRecover (applyW d sv) = some s := by
    intro sv hsv
    have hav : ∀ w ∈ sv, w.1 ≠ 0 ∧ w.1 ≠ 1 ∧ ∀ i, w.1 ≠ homeA i := by
      intro w hw
      obtain ⟨k, y, _, rfl⟩ := mem_writesAt logA _ _ 0 w (hsv w hw)
      exact ⟨logA_ne_zero k, logA_ne_one k, fun i e => homeA_ne_logA i k e.symm⟩
    rw [home_frame hcl (applyW_other _ _ _ (fun w hw => (hav w hw).1))
      (applyW_other _ _ _ (fun w hw => (hav w hw).2.1))
      (fun i => applyW_other _ _ _ (fun w hw => (hav w hw).2.2 i))]
    exact hr
  obtain ⟨i, sv, hi, hsv, himg, hj⟩ := crash_epochs hf hc _ d k img hcr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    simp [pHead, ckptP] at hi; omega
  have hack : (epochProg (pHead d s')).length ≤ k → 2 ≤ i := fun hk =>
    hj 2 (by simp [pHead, ckptP]) (by simpa [pHead, ckptP] using hk)
  rcases hi' with rfl | rfl | rfl | rfl | rfl
  · subst himg
    exact ⟨Or.inl (hlog sv hsv), fun hk => absurd (hack hk) (by omega)⟩
  · have hb : img = applyW (applyW d (logW (delta d 0 s'))) sv := himg
    rcases applyW_single _ _ _ sv hsv with q | q
    · rw [hb, q]
      exact ⟨Or.inl (hlog _ (fun w hw => hw)), fun hk => absurd (hack hk) (by omega)⟩
    · rw [hb, q]; exact ⟨Or.inr hpub, fun _ => hpub⟩
  · have hb : img = applyW (upd (applyW d (logW (delta d 0 s'))) 0
        (.logged s'.length (delta d 0 s').length)) sv := himg
    rw [hb, ckpt_mid h0 hl sv hsv]
    exact ⟨Or.inr hpub, fun _ => hpub⟩
  · have hb : img = applyW (applyW (upd (applyW d (logW (delta d 0 s'))) 0
        (.logged s'.length (delta d 0 s').length))
        (patchW s'.length (delta d 0 s') ++ [(1, .home s'.length)])) sv := himg
    rcases applyW_single _ _ _ sv hsv with q | q
    · rw [hb, q, ckpt_mid h0 hl _ (fun w hw => hw)]
      exact ⟨Or.inr hpub, fun _ => hpub⟩
    · rw [hb, q, (ckpt_done h0 hl).1]
      exact ⟨Or.inr hpub, fun _ => hpub⟩
  · have hb : img = applyW (upd (applyW (upd (applyW d (logW (delta d 0 s'))) 0
        (.logged s'.length (delta d 0 s').length))
        (patchW s'.length (delta d 0 s') ++ [(1, .home s'.length)])) 0 .clear) sv := himg
    rw [hb, applyW_nil_of_sub _ _ hsv, (ckpt_done h0 hl).1]
    exact ⟨Or.inr hpub, fun _ => hpub⟩

theorem pRepair_cases {e : Img (PBlk B)} {r : List B} (h : pRecover e = some r) :
    (∃ n m es, e 0 = .logged n m ∧ readLog e m = some es ∧ pRepair e = epochProg (ckptP n es)) ∨
      (isLg (e 0) = false ∧ pRepair e = []) := by
  cases h0 : e 0 with
  | logged n m =>
    cases hl : readLog e m with
    | none =>
      unfold pRecover at h; rw [h0] at h; simp only at h; rw [hl] at h; simp at h
    | some es =>
      left; refine ⟨n, m, es, rfl, hl, ?_⟩
      unfold pRepair; rw [h0]; simp only; rw [hl]
  | page x => right; refine ⟨rfl, ?_⟩; unfold pRepair; rw [h0]
  | home n => right; refine ⟨rfl, ?_⟩; unfold pRepair; rw [h0]
  | clear => right; refine ⟨rfl, ?_⟩; unfold pRepair; rw [h0]
  | entry j x => right; refine ⟨rfl, ?_⟩; unfold pRepair; rw [h0]
  | junk => right; refine ⟨rfl, ?_⟩; unfold pRepair; rw [h0]

/-- **`predo` is admissible** (FS-16.4, list level) under FA-1 and FA-2 (so under model D). -/
theorem predo_correct [DecidableEq B] {fm : FailureModel (PBlk B)} (hf : HonestFlush fm)
    (hc : CrashSubset fm) : Correct fm (predo (B := B)) where
  atomic := fun _ _ _ _ _ hcl hr hcr => (predo_crash hf hc hcl hr hcr).1
  durable := fun _ _ _ _ _ hcl hr hk hcr => (predo_crash hf hc hcl hr hcr).2 hk
  ackIn := by
    intro d s'
    show (epochProg (pHead d s')).length ≤ (epochProg (pHead d s' ++ ckptP s'.length (delta d 0 s'))).length
    rw [epochProg_append, List.length_append]; omega
  complete := by
    intro d s s' dev _ _ hx
    have := exec_epochs hf _ d dev hx; subst this
    obtain ⟨h0, hl, hpub⟩ := published d s'
    have hd := ckpt_done h0 hl
    exact ⟨rfl, hd.2, by rw [← hpub]; exact hd.1⟩
  repairSafe := by
    intro d r k img hr hcr
    change pRecover d = some r at hr
    show pRecover img = some r
    rcases pRepair_cases hr with ⟨n, m, es, h0, hl, hrep⟩ | ⟨_, hrep⟩
    · have hcr' : CrashAfter fm d (epochProg (ckptP n es)) k img := by
        have : (predo (B := B)).repair d = epochProg (ckptP n es) := hrep
        rw [← this]; exact hcr
      obtain ⟨i, sv, hi, hsv, himg, _⟩ := crash_epochs hf hc _ d k img hcr'
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [ckptP] at hi; omega
      rcases hi' with rfl | rfl | rfl
      · subst himg; change pRecover (applyW d sv) = some r; rw [ckpt_mid h0 hl sv hsv]; exact hr
      · have hb : img = applyW (applyW d (patchW n es ++ [(1, .home n)])) sv := himg
        rcases applyW_single _ _ _ sv hsv with q | q
        · rw [hb, q, ckpt_mid h0 hl _ (fun w hw => hw)]; exact hr
        · rw [hb, q, (ckpt_done h0 hl).1]; exact hr
      · have hb : img = applyW (upd (applyW d (patchW n es ++ [(1, .home n)])) 0 .clear) sv := himg
        rw [hb, applyW_nil_of_sub _ _ hsv, (ckpt_done h0 hl).1]; exact hr
    · have : (predo (B := B)).repair d = [] := hrep
      rw [this] at hcr
      rw [crash_idle hc hcr]; exact hr
  repairCompletes := by
    intro d r dev hr hx
    rcases pRepair_cases hr with ⟨n, m, es, h0, hl, hrep⟩ | ⟨hcl, hrep⟩
    · have : (predo (B := B)).repair d = epochProg (ckptP n es) := hrep
      rw [this] at hx
      have := exec_epochs hf _ d dev hx; subst this
      have hd := ckpt_done h0 hl
      exact ⟨rfl, hd.2, by rw [← hr]; exact hd.1⟩
    · have : (predo (B := B)).repair d = [] := hrep
      rw [this] at hx
      have := exec_nil_inv hx; subst this
      exact ⟨rfl, hcl, hr⟩
  idle := idleSafe_of_subset _ hc

/-! ## B3 for `predo`: nested recovery, and its resources -/

/-- **B3 for `predo`.** After a crash at any action `k` of a commit, the member `r` of
`Allowed = {s, s'}` (`s'` once acknowledged) is fixed by the crash image; every image produced by
crashes during recovery, at any nesting depth, recovers `r`; every complete recovery leaves a clean
image denoting `r`. -/
theorem predo_b3 [DecidableEq B] {fm : FailureModel (PBlk B)} (hf : HonestFlush fm)
    (hc : CrashSubset fm) {d m₀ e : Img (PBlk B)} {s s' : List B} {k : Nat}
    (hcl : isLg (d 0) = false) (hd : pRecover d = some s)
    (hcr : CrashAfter fm d ((predo (B := B)).prog d s') k m₀)
    (hi : Interrupted fm predo m₀ e) :
    ∃ r, (r = s ∨ r = s') ∧ ((predo (B := B)).ackAt d s' ≤ k → r = s') ∧
      pRecover m₀ = some r ∧ pRecover e = some r ∧
      ∀ dev, Exec fm ⟨e, []⟩ (pRepair e) dev → isLg (dev.dur 0) = false ∧ pRecover dev.dur = some r := by
  have hC := predo_correct (B := B) hf hc
  have hcr' := hcr
  rcases hC.atomic _ _ _ _ _ hcl hd hcr with h | h
  · refine ⟨s, Or.inl rfl, fun hk => ?_, h, interrupted_preserves hC.repairSafe hi h, fun dev hx => ?_⟩
    · have h2 := hC.durable _ _ _ _ _ hcl hd hk hcr'
      rw [h] at h2; exact Option.some.inj h2
    · have := hC.repairCompletes _ _ _ (interrupted_preserves hC.repairSafe hi h) hx
      exact ⟨this.2.1, this.2.2⟩
  · refine ⟨s', Or.inr rfl, fun _ => rfl, h, interrupted_preserves hC.repairSafe hi h, fun dev hx => ?_⟩
    have := hC.repairCompletes _ _ _ (interrupted_preserves hC.repairSafe hi h) hx
    exact ⟨this.2.1, this.2.2⟩

/-- The block writes a program issues. -/
def pWrites {V : Type} : List (Act V) → List (Nat × V)
  | [] => []
  | .write a v :: r => (a, v) :: pWrites r
  | .flush :: r => pWrites r

theorem pWrites_append {V : Type} (a b : List (Act V)) : pWrites (a ++ b) = pWrites a ++ pWrites b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [pWrites, ih]

theorem pWrites_epochProg {V : Type} (es : List (List (Nat × V))) : pWrites (epochProg es) = es.flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hw : ∀ e : List (Nat × V), pWrites (wr e) = e := by
      intro e; induction e with
      | nil => rfl
      | cons w e ih2 => simp [wr, pWrites] at ih2 ⊢; exact ih2
    simp only [epochProg, pWrites_append, hw, List.flatten_cons]
    simp [pWrites, ih]

/-- **Recovery's action count is bounded by the un-checkpointed region.** From an image whose header
says `logged n m`, recovery issues at most `m + 4` actions, whatever the size of the state; from a
clean image it issues none. -/
theorem repair_length (e : Img (PBlk B)) :
    (∀ n m, e 0 = .logged n m → (pRepair e).length ≤ m + 4) ∧
      (isLg (e 0) = false → pRepair e = []) := by
  refine ⟨fun n m h0 => ?_, fun h0 => ?_⟩
  · unfold pRepair; rw [h0]; simp only
    cases hl : readLog e m with
    | none => simp
    | some es =>
      simp only
      have hlen : es.length = m := readAt_length logA getE e m 0 es hl
      have hp : (patchW n es).length ≤ es.length := by
        simp only [patchW, List.length_map]; exact List.length_filter_le _ _
      simp [ckptP, epochProg, wr]; omega
  · unfold pRepair
    cases h : e 0 <;> simp_all [isLg]

/-- **Recovery's footprint.** Recovery writes only blocks below `2·|r| + 2` (the header, the home
metadata and home pages of the recovered state `r`), and never a log-area block. It allocates
nothing: at zero free blocks it cannot fail for lack of space. -/
theorem repair_bound {e : Img (PBlk B)} {r : List B} (hr : pRecover e = some r) :
    ∀ w ∈ pWrites (pRepair e), w.1 < 2 * r.length + 2 ∧ ∀ i, w.1 ≠ logA i := by
  intro w hw
  rcases pRepair_cases hr with ⟨n, m, es, h0, hl, hrep⟩ | ⟨_, hrep⟩
  · have hn : r.length = n := by
      rw [pRecover_logged h0 hl] at hr; exact readAt_length homeA getP _ n 0 r hr
    rw [hrep, pWrites_epochProg] at hw
    simp only [ckptP, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
      List.mem_singleton] at hw
    rcases hw with (hw | rfl) | rfl
    · obtain ⟨e', _, hlt, rfl⟩ := mem_patchW hw
      exact ⟨by simp [homeA]; omega, fun i => homeA_ne_logA _ _⟩
    · exact ⟨by omega, fun i => (logA_ne_one i).symm⟩
    · exact ⟨by omega, fun i => (logA_ne_zero i).symm⟩
  · rw [hrep] at hw; simp [pWrites] at hw

/-- **A commit's footprint.** Committing `s'` writes only blocks below `2·|s'| + 2`. -/
theorem prog_bound [DecidableEq B] (d : Img (PBlk B)) (s' : List B) :
    ∀ w ∈ pWrites ((predo (B := B)).prog d s'), w.1 < 2 * s'.length + 2 := by
  intro w hw
  have hdl := delta_length d s' 0
  change w ∈ pWrites (epochProg (pHead d s' ++ ckptP s'.length (delta d 0 s'))) at hw
  have H1 : ∀ w ∈ logW (delta d 0 s'), w.1 < 2 * s'.length + 2 := by
    intro w hw
    obtain ⟨i, x, _, hi, rfl⟩ := mem_writesAt_bound logA _ _ 0 w hw
    simp [logA]; omega
  have H3 : ∀ w ∈ patchW s'.length (delta d 0 s'), w.1 < 2 * s'.length + 2 := by
    intro w hw
    obtain ⟨e', _, hlt, rfl⟩ := mem_patchW hw
    simp [homeA]; omega
  rw [pWrites_epochProg] at hw
  simp only [pHead, ckptP, List.cons_append, List.nil_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw
  rcases hw with hw | hw | hw | hw | hw
  · exact H1 w hw
  · subst hw; simp
  · exact H3 w hw
  · subst hw; simp
  · subst hw; simp

#print axioms predo_correct
#print axioms predo_b3
#print axioms repair_length
#print axioms repair_bound
#print axioms prog_bound
#print axioms delta_changed
#print axioms delta_length

end Quintessence.Validation.PB3
