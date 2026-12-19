import Quintessence.C6.PFs6

/-!
# M6-6 (C6-P(i)), piece 2: FA-1′ lemmas and the reduction of `err` and `proc` recoveries to FA-2

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.5.md` Δ-P1 (the carry-over, Fix 105),
Δ-P4 (FA-1′ (a), (b), (e); SC-RM; SC-DR), with C-6.4 Δ-P1 (FA-EX, "landed") and C-6.3 Δ-P1 (SC-9).

An **epoch** starts from a converged state (`Start`: visible = durable, nothing dirty, no unreported
error, every handle up to date). `wlog s es f` lists the writes the implementation issued to `f`.

* `fateI_run`, **`errFault_reduces6`**: in **every** run (writeback failures, process crashes,
  power crashes, `err`s), each file's durable image is an FA-2 outcome (`Fate`, which is
  `reorderCrash` by `fate_iff`) over the epoch's durable image and the writes issued (FA-1′(c)).
  This is the image that SC-9 reads by DurableRead after an `err`, in a recovery of kind power.
* `exactI_run`, **`fa1_b6`**: FA-1′(b). With no power crash, every block whose writebacks did not
  fail, and that is not dirty (in particular after a flush of its file), holds its latest written
  value.
* **`err_only_if6`**: FA-1′(a) for files. A flush reports `err` only if some writeback of that file
  failed in the epoch.
* **`fail_reported6`**: FA-1′(e)'s first sentence, and C-6.5's [IA] under FA-EX. A writeback failure
  on `f` while a handle `h` on `f` is open is reported to `h` by `h`'s next flush, so `h` cannot return
  `ok` first. No parameter is needed for this (P2 semantics).
* **`procSync_reduces6`**: the proc case of the carry-over, under the parameter **`RPH6`** (FA-1′(e)'s
  second sentence). Suppose no `err` was reported to the implementation and no power crash occurred
  (a recovery of kind proc). Then SC-9(ii)'s flush through a fresh handle returns `ok` only if no
  writeback of the file failed. In that case the durable image is exactly `applyW d (writes issued)`,
  and visible = durable.
* **`rph_needed6`**: without `RPH6` the proc reduction fails. This is L-124's trace: a failed and
  evicted writeback, `crash(proc)`, inode eviction; then a fresh handle's flush returns `ok` while the
  durable block is stale.
* **`stale_vis6`** (V20-C1): a reader of the visible image sees content that the writes do not give.
  `logical6`, the image that SC-RM gives to **programs and observers**, depends on the writes only
  (`wlog_eq_wlogH`).
* **`vis_out6`**, **`converge6`**: SC-DR. Outside the written extent, visible = durable. Design (b),
  which rewrites a block with its durable content and writes it back, makes the two agree.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

open Quintessence.Persistence

variable {V : Type}

/-! ## Run bookkeeping -/

/-- The writes a single event issues to file `f`. -/
def wOf (s : Fs V) (f : Nat) : Ev V → List (Nat × V)
  | .write h a v => if s.hf h = f then [(a, v)] else []
  | _ => []

/-- The writes issued to file `f` along a run. -/
def wlog : Fs V → List (Ev V) → Nat → List (Nat × V)
  | _, [], _ => []
  | s, e :: es, f => wOf s f e ++ wlog (step s e).1 es f

/-- The flush outcomes along a run. -/
def outs : Fs V → List (Ev V) → List (Option Bool)
  | _, [] => []
  | s, e :: es => (step s e).2 :: outs (step s e).1 es

/-- No `err` was reported to the implementation along the run. -/
def NoErr (s : Fs V) (es : List (Ev V)) : Prop := some false ∉ outs s es

/-- No power crash along the run. -/
def NoPower (es : List (Ev V)) : Prop := ∀ img, Ev.crashPower img ∉ es

/-- A failed writeback of block `a` of `f`. -/
def isFailAt (f a : Nat) : Ev V → Bool
  | .wb g b ok _ _ => g == f && b == a && !ok
  | _ => false

/-- A failed writeback of some block of `f`. -/
def isFailF (f : Nat) : Ev V → Bool
  | .wb g _ ok _ _ => g == f && !ok
  | _ => false

/-- The number of failed writebacks of `f` along a run. -/
def nfail (es : List (Ev V)) (f : Nat) : Nat := (es.filter (isFailF f)).length

/-- The epoch start. -/
structure Start (s : Fs V) : Prop where
  conv : s.vis = s.dur
  clean : ∀ f, s.dirty f = []
  rep : s.rp = s.es
  seen : ∀ h, s.seen h = s.es (s.hf h)

theorem noPower_tail {e : Ev V} {es : List (Ev V)} (h : NoPower (e :: es)) : NoPower es :=
  fun img hm => h img (List.mem_cons_of_mem _ hm)

theorem rph_tail {e : Ev V} {es : List (Ev V)} (h : RPH6 (e :: es)) : RPH6 es :=
  fun f hm => h f (List.mem_cons_of_mem _ hm)

theorem noErr_tail {s : Fs V} {e : Ev V} {es : List (Ev V)} (h : NoErr s (e :: es)) :
    NoErr (step s e).1 es := fun hm => h (List.mem_cons_of_mem _ hm)

theorem noErr_head {s : Fs V} {e : Ev V} {es : List (Ev V)} (h : NoErr s (e :: es)) :
    (step s e).2 ≠ some false := fun he => h (he ▸ List.mem_cons_self)

/-- Events that leave the device part (durable, visible, dirty) unchanged. -/
theorem dev_same (s : Fs V) (e : Ev V) (h1 : ∀ h a v, e ≠ .write h a v) (h2 : ∀ f a ok l k, e ≠ .wb f a ok l k)
    (h3 : ∀ img, e ≠ .crashPower img) :
    (step s e).1.dur = s.dur ∧ (step s e).1.vis = s.vis ∧ (step s e).1.dirty = s.dirty := by
  cases e with
  | write h a v => exact absurd rfl (h1 h a v)
  | wb f a ok l k => exact absurd rfl (h2 f a ok l k)
  | crashPower img => exact absurd rfl (h3 img)
  | flush h => rw [flush_eq]; split <;> exact ⟨rfl, rfl, rfl⟩
  | openH h f => exact ⟨rfl, rfl, rfl⟩
  | close h => exact ⟨rfl, rfl, rfl⟩
  | crashProc => exact ⟨rfl, rfl, rfl⟩
  | forget f => exact ⟨rfl, rfl, rfl⟩

/-! ## FA-1′(c): the durable image is always an FA-2 outcome -/

/-- The fate invariant for file `f` against the writes `W` issued so far. -/
def FateI (d : Img V) (W : List (Nat × V)) (s : Fs V) (f : Nat) : Prop :=
  ∀ a, (s.dur f a = d a ∨ (a, s.dur f a) ∈ W) ∧ (s.vis f a = s.dur f a ∨ (a, s.vis f a) ∈ W) ∧
    (a ∈ s.dirty f → (a, s.vis f a) ∈ W)

theorem fateI_mono {d : Img V} {W W' : List (Nat × V)} {s : Fs V} {f : Nat} (hW : ∀ x ∈ W, x ∈ W')
    (h : FateI d W s f) : FateI d W' s f := fun a =>
  ⟨(h a).1.imp id (hW _), (h a).2.1.imp id (hW _), fun hm => hW _ ((h a).2.2 hm)⟩

theorem fateI_step (d : Img V) (W : List (Nat × V)) (s : Fs V) (f : Nat) (e : Ev V) (he : Enabled s e)
    (hI : FateI d W s f) : FateI d (W ++ wOf s f e) (step s e).1 f := by
  have mono : ∀ x ∈ W, x ∈ W ++ wOf s f e := fun x hx => List.mem_append_left _ hx
  cases e with
  | write h a v =>
    intro b
    obtain ⟨h1, h2, h3⟩ := hI b
    have hnew : f = s.hf h ∧ b = a → (b, v) ∈ W ++ wOf s f (.write h a v) := by
      rintro ⟨rfl, rfl⟩; simp [wOf]
    rw [write_dur, write_vis]
    refine ⟨h1.imp id (mono _), ?_, fun hm => ?_⟩
    · split
      · next hc => exact Or.inr (hnew hc)
      · exact h2.imp id (mono _)
    · rw [write_dirty] at hm
      split
      · next hc => exact hnew hc
      · next hc => rcases hm with hm | hm
                   · exact absurd hm hc
                   · exact mono _ (h3 hm)
  | wb g a ok land keep =>
    intro b
    obtain ⟨h1, h2, h3⟩ := hI b
    have hd : a ∈ s.dirty g := he
    rw [wb_dur, wb_vis]
    refine ⟨?_, ?_, fun hm => ?_⟩
    · split
      · next hc => obtain ⟨rfl, rfl, _⟩ := hc; exact Or.inr (mono _ ((hI b).2.2 hd))
      · exact h1.imp id (mono _)
    · split
      · next hc =>
        obtain ⟨rfl, rfl, hk⟩ := hc
        have hok : ok = false := by cases ok <;> simp_all
        subst hok
        left; cases land <;> simp
      · split
        · next _ hc => obtain ⟨rfl, rfl, _⟩ := hc; exact Or.inl rfl
        · exact h2.imp id (mono _)
    · rw [wb_dirty] at hm
      rw [if_neg (fun hc => hm.2 ⟨hc.1, hc.2.1⟩)]
      exact mono _ (h3 hm.1)
  | crashPower img =>
    intro b
    have hF := he f b
    refine ⟨?_, Or.inl rfl, fun hm => by cases hm⟩
    show img f b = d b ∨ (b, img f b) ∈ W ++ wOf s f (.crashPower img)
    rcases hF with hF | hF
    · rw [hF]; exact (hI b).1.imp id (mono _)
    · obtain ⟨c, hc, hce⟩ := List.mem_map.1 hF
      simp only [Prod.mk.injEq] at hce
      obtain ⟨rfl, hv⟩ := hce
      rw [← hv]; exact Or.inr (mono _ ((hI c).2.2 hc))
  | flush h =>
    obtain ⟨e1, e2, e3⟩ := dev_same s (.flush h) (by simp) (by simp) (by simp)
    intro b; rw [e1, e2, e3]; exact fateI_mono mono hI b
  | openH h g =>
    intro b; exact fateI_mono mono hI b
  | close h => intro b; exact fateI_mono mono hI b
  | crashProc => intro b; exact fateI_mono mono hI b
  | forget g => intro b; exact fateI_mono mono hI b

theorem fateI_run {d : Img V} {f : Nat} {s s1 : Fs V} {es : List (Ev V)} (hr : Run s es s1) :
    ∀ W, FateI d W s f → FateI d (W ++ wlog s es f) s1 f := by
  induction hr with
  | nil s => intro W h; simpa [wlog] using h
  | @cons s s' e es he _ ih =>
    intro W h
    have := ih _ (fateI_step d W s f e he h)
    simpa [wlog, List.append_assoc] using this

theorem fateI_start {s : Fs V} (hS : Start s) (f : Nat) : FateI (s.dur f) [] s f := fun a =>
  ⟨Or.inl rfl, Or.inl (by rw [hS.conv]), fun hm => by rw [hS.clean f] at hm; cases hm⟩

/-- **FA-1′(c) and the `err` carry-over (C-6.5 Δ-P1, Fix 105).** In every run of an epoch, each
file's durable image is an FA-2 outcome over the epoch's durable image and the writes issued. -/
theorem errFault_reduces6 {s s1 : Fs V} {es : List (Ev V)} (hS : Start s) (hr : Run s es s1) (f : Nat) :
    Fate (s.dur f) (wlog s es f) (s1.dur f) ∧
      ∃ sub : List (Nat × V), (∀ w ∈ sub, w ∈ wlog s es f) ∧ s1.dur f = applyW (s.dur f) sub := by
  have h := fateI_run hr [] (fateI_start hS f)
  simp only [List.nil_append] at h
  have hF : Fate (s.dur f) (wlog s es f) (s1.dur f) := fun a => (h a).1
  exact ⟨hF, (fate_iff _ _ _).1 hF⟩

/-- **SC-DR, outside the written extent.** A block that the epoch did not write is visibly equal to
its durable content. -/
theorem vis_out6 {s s1 : Fs V} {es : List (Ev V)} (hS : Start s) (hr : Run s es s1) (f a : Nat)
    (ha : ∀ v, (a, v) ∉ wlog s es f) : s1.vis f a = s1.dur f a := by
  have h := fateI_run hr [] (fateI_start hS f)
  simp only [List.nil_append] at h
  rcases (h a).2.1 with h | h
  · exact h
  · exact absurd h (ha _)

/-! ## FA-1′(b): exactness of non-failed blocks -/

/-- The exactness invariant for block `a` of `f`. -/
def ExactI (d : Img V) (W : List (Nat × V)) (s : Fs V) (f a : Nat) : Prop :=
  s.vis f a = applyW d W a ∧ (a ∉ s.dirty f → s.dur f a = s.vis f a)

theorem exactI_step (d : Img V) (W : List (Nat × V)) (s : Fs V) (f a : Nat) (e : Ev V)
    (hnf : isFailAt f a e = false) (hnp : ∀ img, e ≠ .crashPower img)
    (hI : ExactI d W s f a) : ExactI d (W ++ wOf s f e) (step s e).1 f a := by
  obtain ⟨h1, h2⟩ := hI
  unfold ExactI
  cases e with
  | write h b v =>
    rw [write_dur, write_vis]
    simp only [wOf]
    refine ⟨?_, fun hm => ?_⟩
    · by_cases hc : f = s.hf h ∧ a = b
      · obtain ⟨rfl, rfl⟩ := hc
        simp [applyW_snoc]
      · rw [if_neg hc, h1]
        split
        · next hf => rw [applyW_snoc, if_neg (fun hab => hc ⟨hf.symm, hab⟩)]
        · simp
    · rw [write_dirty] at hm
      have hc : ¬(f = s.hf h ∧ a = b) := fun hc => hm (Or.inl hc)
      rw [if_neg hc]; exact h2 (fun h => hm (Or.inr h))
  | wb g b ok land keep =>
    have hok : f = g → a = b → ok = true := by
      intro hf hab; subst hf; subst hab; cases ok <;> simp_all [isFailAt]
    rw [wb_dur, wb_vis]
    simp only [wOf, List.append_nil]
    have hv : (if f = g ∧ a = b ∧ (ok || keep) = false then (if land then s.vis g b else s.dur g b) else s.vis f a)
        = s.vis f a := by
      rw [if_neg]; rintro ⟨hf, hab, hk⟩; rw [hok hf hab] at hk; simp at hk
    rw [hv]
    refine ⟨h1, fun hm => ?_⟩
    rw [wb_dirty] at hm
    split
    · next hc => obtain ⟨rfl, rfl, _⟩ := hc; rfl
    · next hn =>
      by_cases hc : f = g ∧ a = b
      · obtain ⟨rfl, rfl⟩ := hc; exact absurd ⟨rfl, rfl, by rw [hok rfl rfl]; rfl⟩ hn
      · exact h2 (fun h => hm ⟨h, hc⟩)
  | crashPower img => exact absurd rfl (hnp img)
  | flush h =>
    obtain ⟨e1, e2, e3⟩ := dev_same s (.flush h) (by simp) (by simp) (by simp)
    simp only [wOf, List.append_nil]; rw [e1, e2, e3]; exact ⟨h1, h2⟩
  | openH h g => simp only [wOf, List.append_nil]; exact ⟨h1, h2⟩
  | close h => simp only [wOf, List.append_nil]; exact ⟨h1, h2⟩
  | crashProc => simp only [wOf, List.append_nil]; exact ⟨h1, h2⟩
  | forget g => simp only [wOf, List.append_nil]; exact ⟨h1, h2⟩

theorem exactI_run {d : Img V} {f a : Nat} {s s1 : Fs V} {es : List (Ev V)} (hr : Run s es s1)
    (hp : NoPower es) (hnf : ∀ e ∈ es, isFailAt f a e = false) :
    ∀ W, ExactI d W s f a → ExactI d (W ++ wlog s es f) s1 f a := by
  induction hr with
  | nil s => intro W h; simpa [wlog] using h
  | @cons s s' e es he _ ih =>
    intro W h
    have := ih (noPower_tail hp) (fun e' he' => hnf e' (List.mem_cons_of_mem _ he')) _
      (exactI_step d W s f a e (hnf e List.mem_cons_self) (fun img hi => hp img (hi ▸ List.mem_cons_self)) h)
    simpa [wlog, List.append_assoc] using this

theorem exactI_start {s : Fs V} (hS : Start s) (f a : Nat) : ExactI (s.dur f) [] s f a :=
  ⟨by rw [hS.conv]; rfl, fun _ => by rw [hS.conv]⟩

/-- **FA-1′(b).** With no power crash: a block of `f` none of whose writebacks failed, and which is
not dirty (for example after a flush of `f`, which waits for every writeback), holds the latest value
written to it. -/
theorem fa1_b6 {s s1 : Fs V} {es : List (Ev V)} (hS : Start s) (hr : Run s es s1) (hp : NoPower es)
    (f a : Nat) (hnf : ∀ e ∈ es, isFailAt f a e = false) (hd : a ∉ s1.dirty f) :
    s1.dur f a = applyW (s.dur f) (wlog s es f) a ∧ s1.vis f a = s1.dur f a := by
  have h := exactI_run hr hp hnf [] (exactI_start hS f a)
  simp only [List.nil_append] at h
  exact ⟨(h.2 hd).trans h.1, (h.2 hd).symm⟩

/-! ## Error sequences -/

theorem es_run {s s1 : Fs V} {es : List (Ev V)} (hr : Run s es s1) (hp : NoPower es) (f : Nat) :
    s1.es f = s.es f + nfail es f := by
  induction hr with
  | nil s => simp [nfail]
  | @cons s s' e es he _ ih =>
    rw [ih (noPower_tail hp)]
    cases e with
    | write h a v => simp [nfail, isFailF, write_es]
    | wb g a ok land keep =>
      simp only [nfail, List.filter_cons, isFailF, wb_es]
      cases ok
      · by_cases hg : g = f
        · subst hg; simp; omega
        · simp [hg, setF, Ne.symm hg]
      · simp
    | flush h => rw [flush_eq]; split <;> simp [nfail, isFailF]
    | crashPower img => exact absurd List.mem_cons_self (hp img)
    | openH h g => simp [nfail, isFailF, step]
    | close h => simp [nfail, isFailF, step]
    | crashProc => simp [nfail, isFailF, step]
    | forget g => simp [nfail, isFailF, step]

theorem rp_run {s s1 : Fs V} {es : List (Ev V)} (hr : Run s es s1) (hp : NoPower es) (hR : RPH6 es)
    (hN : NoErr s es) : s1.rp = s.rp := by
  induction hr with
  | nil s => rfl
  | @cons s s' e es he _ ih =>
    rw [ih (noPower_tail hp) (rph_tail hR) (noErr_tail hN)]
    have h0 := noErr_head hN
    cases e with
    | flush h =>
      rw [flush_eq] at h0 ⊢
      split
      · next hc => rw [if_pos hc] at h0; exact absurd rfl h0
      · rfl
    | forget g => exact absurd List.mem_cons_self (hR g)
    | crashPower img => exact absurd List.mem_cons_self (hp img)
    | write h a v => rfl
    | wb g a ok land keep => rfl
    | openH h g => rfl
    | close h => rfl
    | crashProc => rfl

/-- Every handle has seen at least the epoch's initial error sequence of its file, and reports never
fall below it. -/
def SeenI (s0 s : Fs V) : Prop := (∀ h, s0.es (s.hf h) ≤ s.seen h) ∧ (∀ f, s0.es f ≤ s.rp f) ∧ ∀ f, s0.es f ≤ s.es f

theorem seenI_run {s0 s s1 : Fs V} {es : List (Ev V)} (hr : Run s es s1) (hp : NoPower es) (hI : SeenI s0 s) :
    SeenI s0 s1 := by
  induction hr with
  | nil s => exact hI
  | @cons s s' e es he _ ih =>
    apply ih (noPower_tail hp)
    obtain ⟨h1, h2, h3⟩ := hI
    cases e with
    | write h a v => exact ⟨h1, h2, h3⟩
    | wb g a ok land keep =>
      refine ⟨h1, h2, fun f => ?_⟩
      rw [wb_es]; split
      · exact h3 f
      · by_cases hf : f = g
        · subst hf; simp; exact Nat.le_succ_of_le (h3 f)
        · rw [setF_other _ _ hf]; exact h3 f
    | flush h =>
      rw [flush_eq]; split
      · next hc =>
        refine ⟨fun h' => ?_, fun f => ?_, h3⟩
        · by_cases hh : h' = h
          · subst hh; simp only [setF_same]; exact h3 _
          · simp only [setF_other _ _ hh]; exact h1 h'
        · by_cases hf : f = s.hf h
          · subst hf; simp only [setF_same]; exact Nat.le_trans (h2 _) (Nat.le_max_left _ _)
          · simp only [setF_other _ _ hf]; exact h2 f
      · exact ⟨h1, h2, h3⟩
    | openH h g =>
      refine ⟨fun h' => ?_, h2, h3⟩
      show s0.es (setF s.hf h g h') ≤ setF s.seen h (s.rp g) h'
      by_cases hh : h' = h
      · subst hh; simp only [setF_same]; exact h2 g
      · simp only [setF_other _ _ hh]; exact h1 h'
    | close h => exact ⟨h1, h2, h3⟩
    | crashProc => exact ⟨h1, h2, h3⟩
    | crashPower img => exact absurd List.mem_cons_self (hp img)
    | forget g =>
      refine ⟨h1, fun f => ?_, h3⟩
      show s0.es f ≤ setF s.rp g (s.es g) f
      by_cases hf : f = g
      · subst hf; simp only [setF_same]; exact h3 f
      · simp only [setF_other _ _ hf]; exact h2 f

/-- **FA-1′(a), files (Fix 104's local half).** A flush reports `err` only if a writeback of its file
failed in the epoch. -/
theorem err_only_if6 {s s1 : Fs V} {es : List (Ev V)} (hS : Start s) (hr : Run s es s1) (hp : NoPower es)
    (h : Nat) (herr : (step s1 (.flush h)).2 = some false) : 0 < nfail es (s1.hf h) := by
  have hI : SeenI s s := ⟨fun h => by rw [hS.seen]; exact Nat.le_refl _, fun f => by rw [hS.rep]; exact Nat.le_refl _,
    fun f => Nat.le_refl _⟩
  obtain ⟨h1, _, _⟩ := seenI_run hr hp hI
  have he := es_run hr hp (s1.hf h)
  rw [flush_eq] at herr
  split at herr
  · next hc => have := h1 h; omega
  · cases herr

/-! ## FA-1′(e), first sentence: per-handle reporting -/

/-- Events that leave handle `h` open, on its file, with its error view. -/
def Quiet (h : Nat) : Ev V → Prop
  | .flush h' => h' ≠ h
  | .openH h' _ => h' ≠ h
  | .close h' => h' ≠ h
  | .crashProc => False
  | .crashPower _ => False
  | _ => True

theorem quiet_step {h f : Nat} (t : Fs V) (e : Ev V) (hqe : Quiet h e) (h1 : t.isOpen h = true)
    (h2 : t.hf h = f) (h3 : t.seen h < t.es f) :
    (step t e).1.isOpen h = true ∧ (step t e).1.hf h = f ∧ (step t e).1.seen h < (step t e).1.es f := by
  cases e with
  | write _ _ _ => exact ⟨h1, h2, h3⟩
  | wb g b ok l k =>
    refine ⟨h1, h2, ?_⟩
    show t.seen h < (step t (.wb g b ok l k)).1.es f
    rw [wb_es]; split
    · exact h3
    · by_cases hg : f = g
      · subst hg; simp only [setF_same]; omega
      · rw [setF_other _ _ hg]; exact h3
  | flush h' =>
    have hne : h' ≠ h := hqe
    rw [flush_eq]; split
    · refine ⟨h1, h2, ?_⟩
      show setF t.seen h' _ h < t.es f
      rw [setF_other _ _ (Ne.symm hne)]; exact h3
    · exact ⟨h1, h2, h3⟩
  | openH h' g =>
    have hne : h' ≠ h := hqe
    refine ⟨?_, ?_, ?_⟩
    · show setF t.isOpen h' true h = true; rw [setF_other _ _ (Ne.symm hne)]; exact h1
    · show setF t.hf h' g h = f; rw [setF_other _ _ (Ne.symm hne)]; exact h2
    · show setF t.seen h' (t.rp g) h < t.es f; rw [setF_other _ _ (Ne.symm hne)]; exact h3
  | close h' =>
    have hne : h' ≠ h := hqe
    refine ⟨?_, h2, h3⟩
    show setF t.isOpen h' false h = true; rw [setF_other _ _ (Ne.symm hne)]; exact h1
  | crashProc => exact absurd hqe id
  | crashPower _ => exact absurd hqe id
  | forget _ => exact ⟨h1, h2, h3⟩

/-- **FA-1′(e), first sentence (FA-EX; C-6.5 [IA]).** A writeback failure on `f` while handle `h` is
open on `f` is reported to `h` at `h`'s next flush: `h` cannot return `ok` before it reports `err`. -/
theorem fail_reported6 {s s1 : Fs V} {es : List (Ev V)} {h f a : Nat} {land keep : Bool}
    (ho : s.isOpen h = true) (hf : s.hf h = f) (hle : s.seen h ≤ s.es f)
    (hr : Run (step s (.wb f a false land keep)).1 es s1) (hq : ∀ e ∈ es, Quiet h e) :
    s1.isOpen h = true ∧ s1.hf h = f ∧ (step s1 (.flush h)).2 = some false := by
  have key : ∀ (t t1 : Fs V) (l : List (Ev V)), Run t l t1 → (∀ e ∈ l, Quiet h e) →
      t.isOpen h = true → t.hf h = f → t.seen h < t.es f →
      t1.isOpen h = true ∧ t1.hf h = f ∧ t1.seen h < t1.es f := by
    intro t t1 l hrun
    induction hrun with
    | nil t => intro _ a b c; exact ⟨a, b, c⟩
    | @cons t t' e l he _ ih =>
      intro hq' h1 h2 h3
      obtain ⟨k1, k2, k3⟩ := quiet_step t e (hq' e List.mem_cons_self) h1 h2 h3
      exact ih (fun e' he' => hq' e' (List.mem_cons_of_mem _ he')) k1 k2 k3
  have h0 : (step s (.wb f a false land keep)).1.seen h < (step s (.wb f a false land keep)).1.es f := by
    rw [wb_seen, wb_es]; simp only [Bool.false_eq_true, if_false, setF_same]; omega
  obtain ⟨k1, k2, k3⟩ := key _ _ _ hr hq ho hf h0
  refine ⟨k1, k2, ?_⟩
  rw [flush_eq, k2, if_pos k3]

/-! ## The proc carry-over, under the parameter `RPH6` -/

/-- **Reduction of a proc recovery (C-6.5 Δ-P1; SC-9(ii)).** Under `RPH6` (FA-1′(e), second
sentence), take an epoch with no power crash and no `err` reported to the implementation, so that
the next recovery has kind proc. If SC-9(ii)'s flush of `f` through a fresh handle `h` returns `ok`,
then no writeback of `f` failed, the durable image of `f` is exactly `applyW d (writes issued)`, and
visible = durable. -/
theorem procSync_reduces6 {s s1 : Fs V} {es : List (Ev V)} (hS : Start s) (hr : Run s es s1)
    (hp : NoPower es) (hR : RPH6 es) (hN : NoErr s es) (f h : Nat) (hd : s1.dirty f = [])
    (hok : (step (step s1 (.openH h f)).1 (.flush h)).2 = some true) :
    nfail es f = 0 ∧ s1.dur f = applyW (s.dur f) (wlog s es f) ∧ s1.vis f = s1.dur f := by
  have he := es_run hr hp f
  have hrp := rp_run hr hp hR hN
  have h0 : nfail es f = 0 := by
    rw [flush_eq] at hok
    split at hok
    · cases hok
    · next hc =>
      simp only [step, setF_same] at hc
      rw [hrp, hS.rep] at hc; omega
  have hnf : ∀ a, ∀ e ∈ es, isFailAt f a e = false := by
    intro a e hm
    have hF : isFailF f e = false := by
      cases hc : isFailF f e
      · rfl
      · have : 0 < nfail es f := List.length_pos_of_mem (List.mem_filter.2 ⟨hm, hc⟩)
        omega
    cases e with
    | wb g b ok l k =>
      simp only [isFailF, isFailAt, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
        Bool.not_eq_eq_eq_not, Bool.not_false] at hF ⊢
      rcases hF with hF | hF
      · exact Or.inl (Or.inl hF)
      · exact Or.inr hF
    | _ => rfl
  have hda : ∀ a, a ∉ s1.dirty f := fun a => by rw [hd]; simp
  exact ⟨h0, funext fun a => (fa1_b6 hS hr hp f a (hnf a) (hda a)).1,
    funext fun a => (fa1_b6 hS hr hp f a (hnf a) (hda a)).2⟩

/-! ## Concrete traces: L-124 and V20-C1 -/

/-- Run a list of events (no enabledness check). -/
def endS : Fs V → List (Ev V) → Fs V
  | s, [] => s
  | s, e :: es => endS (step s e).1 es

/-- The all-zero start: one file 0, no handle open. -/
def s0E : Fs Nat := ⟨fun _ _ => 0, fun _ _ => 0, fun _ => [], fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
  fun _ => false⟩

/-- L-124: block 5 is written, its writeback fails and the page is evicted, the process crashes, and
the kernel evicts the inode. -/
def evE : List (Ev Nat) := [.openH 0 0, .write 0 5 1, .wb 0 5 false false false, .crashProc, .forget 0]

theorem s0E_start : Start s0E := ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- **`rph_needed6` (L-124).** Without FA-1′(e)'s second sentence, a recovery of kind proc can read a
stale block. In this run of an epoch there is no power crash and no `err` is reported. A fresh
handle's SC-9 flush returns `ok`, yet block 5 is durably 0 while the write issued was 1. -/
theorem rph_needed6 :
    Run s0E evE (endS s0E evE) ∧ NoPower evE ∧ NoErr s0E evE ∧ ¬ RPH6 evE ∧
      (endS s0E evE).dirty 0 = [] ∧ (step (step (endS s0E evE) (.openH 1 0)).1 (.flush 1)).2 = some true ∧
      (endS s0E evE).dur 0 5 ≠ applyW (s0E.dur 0) (wlog s0E evE 0) 5 := by
  refine ⟨.cons rfl (.cons rfl (.cons (show (5 : Nat) ∈ (step (step s0E (.openH 0 0)).1 (.write 0 5 1)).1.dirty 0 by decide) (.cons trivial (.cons ⟨rfl, fun h hh => ?_⟩ (.nil _))))),
    fun img hm => by simp [evE] at hm, show some false ∉ outs s0E evE by decide, fun h => h 0 (by simp [evE]), by decide, by decide, by decide⟩
  simp [step] at hh

/-- The first three events of `evE`: the failed write is still unreported. -/
def evS : List (Ev Nat) := [.openH 0 0, .write 0 5 1, .wb 0 5 false false false]

/-- **SC-RM's logical image**: what process memory holds, the epoch's durable image updated by every
write issued. -/
def logical6 (s : Fs V) (es : List (Ev V)) (f : Nat) : Img V := applyW (s.dur f) (wlog s es f)

/-- **`stale_vis6` (V20-C1).** A reader of the visible image (a program or an observer evaluated on
it) sees block 5 as 0 although the logical image holds 1, and no `err` has yet been reported. -/
theorem stale_vis6 :
    Run s0E evS (endS s0E evS) ∧ NoErr s0E evS ∧ (endS s0E evS).vis 0 5 ≠ logical6 s0E evS 0 5 :=
  ⟨.cons rfl (.cons rfl (.cons (show (5 : Nat) ∈ (step (step s0E (.openH 0 0)).1 (.write 0 5 1)).1.dirty 0 by decide) (.nil _))), show some false ∉ outs s0E evS by decide, by decide⟩

/-- The writes issued depend only on the handle-to-file map: not on writeback outcomes, crashes or
reports. -/
def wlogH : (Nat → Nat) → List (Ev V) → Nat → List (Nat × V)
  | _, [], _ => []
  | hf, .write h a v :: es, f => (if hf h = f then [(a, v)] else []) ++ wlogH hf es f
  | hf, .openH h g :: es, f => wlogH (setF hf h g) es f
  | hf, .wb _ _ _ _ _ :: es, f => wlogH hf es f
  | hf, .flush _ :: es, f => wlogH hf es f
  | hf, .close _ :: es, f => wlogH hf es f
  | hf, .crashProc :: es, f => wlogH hf es f
  | hf, .crashPower _ :: es, f => wlogH hf es f
  | hf, .forget _ :: es, f => wlogH hf es f

/-- **SC-RM, programs and observers.** The logical image is a function of the writes issued, through
the handle map. Writeback outcomes, evictions and reports do not enter it, whereas they do enter the
visible image (`stale_vis6`). -/
theorem wlog_eq_wlogH (s : Fs V) (es : List (Ev V)) (f : Nat) : wlog s es f = wlogH s.hf es f := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | write h a v => simp only [wlog, wlogH, wOf]; rw [ih]; rfl
    | openH h g => simp only [wlog, wlogH, wOf, List.nil_append]; rw [ih]; rfl
    | flush h =>
      simp only [wlog, wlogH, wOf, List.nil_append]; rw [ih]
      rw [flush_eq]; split <;> rfl
    | wb _ _ _ _ _ => simp only [wlog, wlogH, wOf, List.nil_append]; rw [ih]; rfl
    | close _ => simp only [wlog, wlogH, wOf, List.nil_append]; rw [ih]; rfl
    | crashProc => simp only [wlog, wlogH, wOf, List.nil_append]; rw [ih]; rfl
    | crashPower _ => simp only [wlog, wlogH, wOf, List.nil_append]; rw [ih]; rfl
    | forget _ => simp only [wlog, wlogH, wOf, List.nil_append]; rw [ih]; rfl

/-- **SC-DR design (b), one block.** Rewriting a block with its durable content and writing it back
successfully leaves its visible and durable content equal to the old durable content. -/
theorem converge6 (s : Fs V) (h a : Nat) (land keep : Bool) :
    (step (step s (.write h a (s.dur (s.hf h) a))).1 (.wb (s.hf h) a true land keep)).1.vis (s.hf h) a =
      s.dur (s.hf h) a ∧
    (step (step s (.write h a (s.dur (s.hf h) a))).1 (.wb (s.hf h) a true land keep)).1.dur (s.hf h) a =
      s.dur (s.hf h) a := by
  rw [wb_vis, wb_dur]
  simp [write_vis, write_hf]

end Quintessence.C6.P
