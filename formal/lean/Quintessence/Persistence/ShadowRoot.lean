import Quintessence.Persistence.Contract
import Quintessence.Persistence.Pages

/-!
# Mechanism 1: shadow-root copy-on-write (F-010)

Layout: block `0` is the root `root b n` (active slot `b`, `n` pages). Slot
`b`'s page `j` lives at `slot b j` (odd addresses for `false`, even ≥ 2 for
`true`). A commit writes the new state into the *inactive* slot, flushes
(barrier), writes the new root, flushes, and acknowledges.

This is the two-version special case of copy-on-write with root publication
(no structural sharing: the whole state is rewritten). It isolates the one
question the persistence contract asks of CoW: is *publication* atomic and
durable? Sharing and reclamation are separate obligations (F-010 §6).

Results:
* `cow_correct`: under HA-FLUSH and HA-CRASH, `cow` satisfies the full storage
  contract `Correct`.
* `cowNB_not_atomic`: drop the barrier between the page writes and the root
  write, under FM-R (reordering cache): atomicity fails, and recovery returns
  a stale state that was never committed.
* `cowNB_atomic_ordered`: the same barrier-free program *is* atomic under FM-O
  (in-order persistence): ordering is what the barrier buys.
* `cowEarly_not_durable`: acknowledge before the final flush: still atomic,
  but an acknowledged commit is lost.
* `cow_torn_not_atomic`: under FM-T (torn root block), atomicity fails.
-/

namespace Quintessence.Persistence

variable {B : Type}

inductive CBlk (B : Type) where
  | root (b : Bool) (n : Nat)
  | page (x : B)
  | junk

def slot (b : Bool) (j : Nat) : Nat := 2 * j + (if b then 2 else 1)

theorem slot_ne_zero (b : Bool) (j : Nat) : slot b j ≠ 0 := by
  cases b <;> simp [slot]

theorem slot_inj (b : Bool) : ∀ i j, slot b i = slot b j → i = j := by
  intro i j h; cases b <;> simp [slot] at h <;> omega

theorem slot_ne_slot {b c : Bool} (h : b ≠ c) (i j : Nat) : slot b i ≠ slot c j := by
  cases b <;> cases c <;> simp_all [slot] <;> omega

def getPage : CBlk B → Option B
  | .page x => some x
  | _ => none

def cowRecover (img : Img (CBlk B)) : Option (List B) :=
  match img 0 with
  | .root b n => readAt (slot b) getPage img 0 n
  | _ => none

def activeSlot (img : Img (CBlk B)) : Bool :=
  match img 0 with
  | .root b _ => b
  | _ => false

def cowPages (d : Img (CBlk B)) (s' : List B) : List (Nat × CBlk B) :=
  writesAt (slot (!activeSlot d)) CBlk.page 0 s'

def cowRoot (d : Img (CBlk B)) (s' : List B) : Nat × CBlk B :=
  (0, .root (!activeSlot d) s'.length)

def cowEpochs (d : Img (CBlk B)) (s' : List B) : List (List (Nat × CBlk B)) :=
  [cowPages d s', [cowRoot d s']]

def cow : Mechanism (List B) (CBlk B) where
  recover := cowRecover
  clean := fun _ => True
  prog d s' := epochProg (cowEpochs d s')
  ackAt d s' := (epochProg (cowEpochs d s')).length
  repair _ := []

theorem cowRecover_some {d : Img (CBlk B)} {s : List B} (h : cowRecover d = some s) :
    ∃ n, d 0 = .root (activeSlot d) n ∧ readAt (slot (activeSlot d)) getPage d 0 n = some s := by
  unfold cowRecover at h
  unfold activeSlot
  split at h
  · rename_i b n e; rw [e]; exact ⟨n, rfl, h⟩
  · simp at h

/-- Recovery depends only on the root block and the active slot's pages. -/
theorem cowRecover_frame {d img : Img (CBlk B)} (h0 : img 0 = d 0)
    (hs : ∀ i, img (slot (activeSlot d) i) = d (slot (activeSlot d) i)) {s : List B}
    (hr : cowRecover d = some s) : cowRecover img = some s := by
  obtain ⟨n, hn, hrd⟩ := cowRecover_some hr
  unfold cowRecover
  rw [h0, hn]
  show readAt (slot (activeSlot d)) getPage img 0 n = some s
  rw [readAt_congr _ _ hs]; exact hrd

theorem cowPages_avoid (d : Img (CBlk B)) (s' : List B) :
    ∀ w ∈ cowPages d s', w.1 ≠ 0 ∧ ∀ i, w.1 ≠ slot (activeSlot d) i := by
  intro w hw
  obtain ⟨j, x, _, rfl⟩ := mem_writesAt _ _ s' 0 w hw
  refine ⟨slot_ne_zero _ _, fun i => slot_ne_slot (by cases activeSlot d <;> simp) _ _⟩

/-- Writes confined to the inactive slot do not change the recovered state. -/
theorem cow_inactive_frame (d : Img (CBlk B)) (s' : List B) (sv : List (Nat × CBlk B))
    (hsv : ∀ w ∈ sv, w ∈ cowPages d s') {s : List B} (hr : cowRecover d = some s) :
    cowRecover (applyW d sv) = some s := by
  apply cowRecover_frame _ _ hr
  · exact applyW_other _ _ _ (fun w hw => (cowPages_avoid d s' w (hsv w hw)).1)
  · intro i; exact applyW_other _ _ _ (fun w hw => (cowPages_avoid d s' w (hsv w hw)).2 i)

/-- After the pages and the root are written, recovery yields the new state. -/
theorem cow_published (d : Img (CBlk B)) (s' : List B) :
    cowRecover (upd (applyW d (cowPages d s')) 0 (.root (!activeSlot d) s'.length)) = some s' := by
  unfold cowRecover
  rw [upd_same]
  simp only
  rw [readAt_congr (slot (!activeSlot d)) getPage (img' := applyW d (cowPages d s'))
    (fun i => upd_other _ _ _ _ (slot_ne_zero _ _))]
  exact readAt_writesAt (slot (!activeSlot d)) CBlk.page getPage (slot_inj _) (fun _ => rfl) s' d 0

/-- **Crash anatomy of a CoW commit** under HA-FLUSH and HA-CRASH. -/
theorem cow_crash {fm : FailureModel (CBlk B)} (hf : HonestFlush fm) (hc : CrashSubset fm)
    {d img : Img (CBlk B)} {s s' : List B} {k : Nat} (hr : cowRecover d = some s)
    (hcr : CrashAfter fm d (epochProg (cowEpochs d s')) k img) :
    (cowRecover img = some s ∨ cowRecover img = some s') ∧
      ((epochProg (cowEpochs d s')).length ≤ k → cowRecover img = some s') := by
  obtain ⟨i, sv, hi, hsv, himg, hj⟩ := crash_epochs hf hc _ d k img hcr
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp [cowEpochs] at hi; omega
  rcases hi' with rfl | rfl | rfl
  · subst himg
    have := cow_inactive_frame d s' sv hsv hr
    refine ⟨Or.inl this, fun hk => ?_⟩
    have := hj 2 (by simp [cowEpochs]) (by simpa [cowEpochs] using hk); omega
  · have hd1 : cowRecover (applyW d (cowPages d s')) = some s :=
      cow_inactive_frame d s' _ (fun w hw => hw) hr
    rcases applyW_single _ _ _ sv hsv with e | e
    · have himg' : img = applyW d (cowPages d s') := by rw [himg, e]; rfl
      subst himg'
      refine ⟨Or.inl hd1, fun hk => ?_⟩
      have := hj 2 (by simp [cowEpochs]) (by simpa [cowEpochs] using hk); omega
    · have himg' : img = upd (applyW d (cowPages d s')) 0 (.root (!activeSlot d) s'.length) := by
        rw [himg, e]; rfl
      subst himg'
      exact ⟨Or.inr (cow_published d s'), fun _ => cow_published d s'⟩
  · have himg' : img = upd (applyW d (cowPages d s')) 0 (.root (!activeSlot d) s'.length) := by
      rw [himg, applyW_nil_of_sub _ _ hsv]; rfl
    subst himg'
    exact ⟨Or.inr (cow_published d s'), fun _ => cow_published d s'⟩

/-- **Theorem (e), mechanism 1.** Under HA-FLUSH and HA-CRASH, shadow-root
copy-on-write satisfies the whole storage contract. -/
theorem cow_correct {fm : FailureModel (CBlk B)} (hf : HonestFlush fm) (hc : CrashSubset fm) :
    Correct fm (cow (B := B)) where
  atomic := fun d s s' k img _ hr hcr => (cow_crash hf hc hr hcr).1
  durable := fun d s s' k img _ hr hk hcr => (cow_crash hf hc hr hcr).2 hk
  ackIn := fun _ _ => Nat.le_refl _
  complete := by
    intro d s s' dev _ _ hx
    have := exec_epochs hf _ d dev hx; subst this
    exact ⟨rfl, trivial, cow_published d s'⟩
  repairSafe := by
    intro d s k img hr hcr
    have : img = d := crash_idle hc (by simpa [cow] using hcr)
    subst this; exact hr
  repairCompletes := by
    intro d s dev hr hx
    have := exec_nil_inv (fm := fm) (by simpa [cow] using hx); subst this
    exact ⟨rfl, trivial, hr⟩
  idle := idleSafe_of_subset _ hc

/-! ## Counterexamples -/

/-- A concrete image: active slot `false` holds `[0]`; the inactive slot holds a
stale page `7` from an older version. -/
def d₀ : Img (CBlk Nat) := fun x =>
  if x = 0 then .root false 1 else if x = slot false 0 then .page 0
  else if x = slot true 0 then .page 7 else .junk

theorem d₀_recover : cowRecover d₀ = some [0] := rfl

/-- CoW **without the barrier** between page writes and the root write. -/
def cowNB : Mechanism (List B) (CBlk B) where
  recover := cowRecover
  clean := fun _ => True
  prog d s' := epochProg [cowPages d s' ++ [cowRoot d s']]
  ackAt d s' := (epochProg [cowPages d s' ++ [cowRoot d s']]).length
  repair _ := []

/-- **Counterexample (e′): dropping the barrier breaks atomicity** under FM-R.
The root write reaches the medium, the page write does not, and recovery
returns `[7]`: a stale state that is neither the pre-state `[0]` nor the
post-state `[1]`. -/
theorem cowNB_not_atomic : ¬ Atomic (fmReorder (CBlk Nat)) (cowNB (B := Nat)) := by
  intro hA
  have hcr : CrashAfter (fmReorder (CBlk Nat)) d₀ (cowNB.prog d₀ [1]) 2
      (applyW d₀ [(0, CBlk.root true 1)]) := by
    refine ⟨⟨d₀, [(slot true 0, CBlk.page 1), (0, CBlk.root true 1)]⟩, ?_, ?_⟩
    · show Exec _ _ [Act.write (slot true 0) (CBlk.page 1), Act.write 0 (CBlk.root true 1)] _
      exact .write (.write (.nil _))
    · exact ⟨[(0, .root true 1)], by simp, rfl⟩
  have h := hA d₀ [0] [1] 2 _ trivial d₀_recover hcr
  have e : cowRecover (applyW d₀ [(0, CBlk.root true 1)]) = some [7] := rfl
  simp [cowNB, e] at h

/-- Under FM-O, a crash leaves a *prefix* of the issued writes. -/
theorem ordered_single_epoch {V : Type} (e : List (Nat × V)) (d img : Img V) (k : Nat)
    (h : CrashAfter (fmOrdered V) d (epochProg [e]) k img) :
    ∃ m, img = applyW d (e.take m) := by
  obtain ⟨dev, hx, m, hm⟩ := h
  by_cases hk : k ≤ e.length
  · have hx' : Exec (fmOrdered V) ⟨d, []⟩ (wr (e.take k)) dev := by
      rw [epochProg, take_wr_le e _ k hk] at hx; exact hx
    have := exec_wr_only _ _ _ _ hx'; subst this
    exact ⟨min m k, by simp at hm; rw [hm, List.take_take]⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = e.length + 1 + j := ⟨k - e.length - 1, by omega⟩
    rw [epochProg, take_wr_gt] at hx
    have hx2 := exec_wr (fm := fmOrdered V) e d [] _ dev hx
    have hx3 := exec_flush_inv (fmOrdered_honest V) (by simpa using hx2)
    have := exec_nil_inv (by simpa [epochProg] using hx3); subst this
    refine ⟨e.length, ?_⟩
    rw [List.take_length]; simp at hm; rw [hm]; rfl

/-- **Positive contrast.** The *same* barrier-free program is atomic under FM-O
(in-order persistence): the barrier's job is to impose order. -/
theorem cowNB_atomic_ordered : Atomic (fmOrdered (CBlk B)) (cowNB (B := B)) := by
  intro d s s' k img _ hr hcr
  obtain ⟨m, rfl⟩ := ordered_single_epoch _ d img k hcr
  by_cases hm : m ≤ (cowPages d s').length
  · left
    rw [List.take_append_of_le_length hm]
    exact cow_inactive_frame d s' _ (fun w hw => List.mem_of_mem_take hw) hr
  · right
    rw [List.take_of_length_le (by simp; omega), applyW_append]
    exact cow_published d s'

/-- CoW that **acknowledges before the final flush**. -/
def cowEarly : Mechanism (List B) (CBlk B) :=
  { cow with ackAt := fun d s' => (cowPages d s').length + 2 }

theorem cowEarly_atomic {fm : FailureModel (CBlk B)} (hf : HonestFlush fm)
    (hc : CrashSubset fm) : Atomic fm (cowEarly (B := B)) :=
  (cow_correct hf hc).atomic

/-- **Counterexample (c, concrete half): atomic but not durable.** `cowEarly`
satisfies `Atomic` (above), yet a crash right after the acknowledgement,
with the root write still in the volatile cache, recovers the pre-state. -/
theorem cowEarly_not_durable : ¬ AckDurable (fmReorder (CBlk Nat)) (cowEarly (B := Nat)) := by
  intro hD
  have hcr : CrashAfter (fmReorder (CBlk Nat)) d₀ (cowEarly.prog d₀ [1]) 3
      (applyW d₀ [(slot true 0, CBlk.page 1)]) := by
    refine ⟨⟨applyW d₀ [(slot true 0, CBlk.page 1)], [(0, CBlk.root true 1)]⟩, ?_, ?_⟩
    · show Exec _ _ [Act.write (slot true 0) (CBlk.page 1), Act.flush, Act.write 0 (CBlk.root true 1)] _
      exact .write (.flush rfl (.write (.nil _)))
    · exact ⟨[], by simp, rfl⟩
  have h := hD d₀ [0] [1] 3 _ trivial d₀_recover (by decide) hcr
  have e : cowRecover (applyW d₀ [(slot true 0, CBlk.page 1)]) = some [0] := rfl
  simp [cowEarly, cow, e] at h

/-- **Counterexample: torn root.** Under FM-T the root block may land with a
value that was never written (here `root true 0`), and recovery returns `[]`. -/
theorem cow_torn_not_atomic : ¬ Atomic (fmTorn (CBlk Nat)) (cow (B := Nat)) := by
  intro hA
  have hcr : CrashAfter (fmTorn (CBlk Nat)) d₀ (cow.prog d₀ [1]) 3
      (applyW (applyW d₀ [(slot true 0, CBlk.page 1)]) [(0, .root true 0)]) := by
    refine ⟨⟨applyW d₀ [(slot true 0, CBlk.page 1)], [(0, CBlk.root true 1)]⟩, ?_, ?_⟩
    · show Exec _ _ [Act.write (slot true 0) (CBlk.page 1), Act.flush, Act.write 0 (CBlk.root true 1)] _
      exact .write (.flush rfl (.write (.nil _)))
    · exact ⟨[(0, .root true 0)], by simp, rfl⟩
  have h := hA d₀ [0] [1] 3 _ trivial d₀_recover hcr
  have e : cowRecover (applyW (applyW d₀ [(slot true 0, CBlk.page 1)])
      [(0, CBlk.root true 0)]) = some [] := rfl
  simp [cow, e] at h

end Quintessence.Persistence
