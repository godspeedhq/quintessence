import Quintessence.Persistence.Device

/-!
# M6-6 (C6-P), piece 1: per-file devices, handles and flush outcomes (FA-1′, FA-4w, FA-4p, FA-EX)

Status: **Definitions** and machine-checked image lemmas. Spec: `foundations/candidates/C-6.5.md`
(draft 5), which governs C-6.4, C-6.3 and C-6.2: FS-16.5 FA-1′ (a)–(e) (Fix 82, Fix 92, Fix 104),
FA-4w, FA-4p, FA-EX (Fix 91); FS-16.1 failure events (Fix 75).

The model is an operating system with a page cache, one durable image and one visible image per
file, per-file error sequences, and handles. It follows V3-C11's P2 model
(`Validation/V3/C11/Model.lean`: `openF`, `wb`, `report`), extended to many files and handles:

* `write h a v` writes through an open handle into the page cache (visible at once, dirty);
* `wb f a ok land keep` writes back the dirty block `a` of `f`. If it fails, `f`'s error sequence is
  raised, the durable block keeps its old value or gets the written one (`land`, FA-2's fate), and
  the page is kept or evicted (`keep`; an evicted page shows the durable content);
* `flush h` completes once `f` has no dirty block and reports `err` iff `f`'s error sequence has
  moved past what `h` has seen (per-handle reporting, errseq style);
* `openH h f` gives the new handle the last **reported** error sequence, so a failure that no handle
  has reported is reported to it (P2's `openF`);
* `crashProc` closes every handle and keeps the device (FA-4p); `crashPower img` replaces every
  durable and visible image by an FA-2 outcome over the dirty blocks (FA-4w) and drops the cache;
* `forget f` is Linux's inode eviction (L-124): with no handle open on `f` and no dirty block, the
  kernel drops `f`'s error state, marking every error as reported. **FA-1′(e) is the explicit
  environment assumption that this event does not happen** (`RPH6`, a parameter of every theorem
  that needs (e)'s second sentence; C-6.5 Δ-P4, V20-N1).

FA-EX is built in: every event of the model is an event of the implementation's processes (there is
no foreign process). Resource exhaustion is not modelled (D7).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

open Quintessence.Persistence

variable {V : Type}

/-- Point update of a function on `Nat`. -/
def setF {α : Type} (g : Nat → α) (x : Nat) (y : α) : Nat → α := fun z => if z = x then y else g z

@[simp] theorem setF_same {α : Type} (g : Nat → α) (x : Nat) (y : α) : setF g x y x = y := by simp [setF]
@[simp] theorem setF_other {α : Type} (g : Nat → α) {x z : Nat} (y : α) (h : z ≠ x) : setF g x y z = g z := by
  simp [setF, h]

/-! ## FA-2 outcomes, pointwise -/

/-- **FA-2 fate, pointwise.** Every block holds its old value or a value written to it. -/
def Fate (d : Img V) (p : List (Nat × V)) (img : Img V) : Prop := ∀ a, img a = d a ∨ (a, img a) ∈ p

theorem applyW_cases (d : Img V) (s : List (Nat × V)) (a : Nat) :
    applyW d s a = d a ∨ (a, applyW d s a) ∈ s := by
  induction s generalizing d with
  | nil => exact Or.inl rfl
  | cons w s ih =>
    simp only [applyW]
    rcases ih (upd d w.1 w.2) with h | h
    · rw [h]
      by_cases ha : a = w.1
      · subst ha; right; simp [upd]
      · left; simp [upd, ha]
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem applyW_const (d : Img V) (a : Nat) (x : V) (s : List (Nat × V)) (hs : ∀ w ∈ s, w.1 = a → w.2 = x) :
    (∃ w ∈ s, w.1 = a) → applyW d s a = x := by
  induction s generalizing d with
  | nil => intro ⟨w, hw, _⟩; cases hw
  | cons w s ih =>
    intro ⟨w', hw', hwa⟩
    simp only [applyW]
    by_cases hex : ∃ w ∈ s, w.1 = a
    · exact ih _ (fun w hw => hs w (List.mem_cons_of_mem _ hw)) hex
    · have hw'w : w' = w := by
        rcases List.mem_cons.1 hw' with h | h
        · exact h
        · exact absurd ⟨w', h, hwa⟩ hex
      subst hw'w
      rw [applyW_other _ _ _ (fun w hw e => hex ⟨w, hw, e⟩)]
      simp [upd, hwa, hs w' List.mem_cons_self hwa]

/-- `Fate` is exactly `reorderCrash` (FA-2, `CrashSubset` with every subset). -/
theorem fate_iff (d : Img V) (p : List (Nat × V)) (img : Img V) :
    Fate d p img ↔ ∃ s : List (Nat × V), (∀ w ∈ s, w ∈ p) ∧ img = applyW d s := by
  classical
  constructor
  · intro h
    refine ⟨p.filter (fun w => img w.1 = w.2), fun w hw => (List.mem_filter.1 hw).1, ?_⟩
    funext a
    have hc : ∀ w ∈ p.filter (fun w => img w.1 = w.2), w.1 = a → w.2 = img a := by
      intro w hw hwa
      have := (List.mem_filter.1 hw).2
      subst hwa; exact (of_decide_eq_true this).symm
    rcases h a with ha | ha
    · by_cases hex : ∃ w ∈ p.filter (fun w => img w.1 = w.2), w.1 = a
      · exact (applyW_const d a _ _ hc hex).symm
      · rw [applyW_other _ _ _ (fun w hw e => hex ⟨w, hw, e⟩)]; exact ha
    · exact (applyW_const d a _ _ hc ⟨(a, img a), List.mem_filter.2 ⟨ha, by simp⟩, rfl⟩).symm
  · rintro ⟨s, hs, rfl⟩ a
    rcases applyW_cases d s a with h | h
    · exact Or.inl h
    · exact Or.inr (hs _ h)

theorem fate_trans {d d' img : Img V} {p : List (Nat × V)} (q : List (Nat × V)) (h1 : Fate d p d')
    (h2 : Fate d' q img) (hq : ∀ a, (a, img a) ∈ q → (a, img a) ∈ p) : Fate d p img := by
  intro a
  rcases h2 a with h | h
  · rw [h]; exact h1 a
  · exact Or.inr (hq a h)

theorem applyW_snoc (d : Img V) (l : List (Nat × V)) (b : Nat) (v : V) (a : Nat) :
    applyW d (l ++ [(b, v)]) a = if a = b then v else applyW d l a := by
  rw [applyW_append]; simp [applyW, upd]

/-! ## The operating system -/

/-- The device and OS state (all files, all handles). -/
structure Fs (V : Type) where
  /-- durable image of each file -/
  dur : Nat → Img V
  /-- visible image of each file (reads through the OS) -/
  vis : Nat → Img V
  /-- dirty blocks of each file -/
  dirty : Nat → List Nat
  /-- error sequence of each file -/
  es : Nat → Nat
  /-- the largest error sequence reported to some handle (or dropped by `forget`) -/
  rp : Nat → Nat
  /-- the file of each handle -/
  hf : Nat → Nat
  /-- the error sequence each handle has seen -/
  seen : Nat → Nat
  /-- open handles (of the live process) -/
  isOpen : Nat → Bool

/-- Events. `crashPower` carries the medium's outcome. -/
inductive Ev (V : Type) where
  | write (h a : Nat) (v : V)
  | wb (f a : Nat) (ok land keep : Bool)
  | flush (h : Nat)
  | openH (h f : Nat)
  | close (h : Nat)
  | crashProc
  | crashPower (img : Nat → Img V)
  | forget (f : Nat)

/-- The pending writes of a file: its dirty blocks with their cached values. -/
def pendW (s : Fs V) (f : Nat) : List (Nat × V) := (s.dirty f).map (fun a => (a, s.vis f a))

/-- When an event may occur. -/
def Enabled (s : Fs V) : Ev V → Prop
  | .write h _ _ => s.isOpen h = true
  | .wb f a _ _ _ => a ∈ s.dirty f
  | .flush h => s.isOpen h = true ∧ s.dirty (s.hf h) = []
  | .openH h _ => s.isOpen h = false
  | .close _ => True
  | .crashProc => True
  | .crashPower img => ∀ f, Fate (s.dur f) (pendW s f) (img f)
  | .forget f => s.dirty f = [] ∧ ∀ h, s.isOpen h = true → s.hf h ≠ f

/-- The effect of an event, and a flush's outcome (`some true` = `ok`, `some false` = `err`). -/
def step (s : Fs V) : Ev V → Fs V × Option Bool
  | .write h a v =>
    let f := s.hf h
    ({ s with vis := setF s.vis f (upd (s.vis f) a v),
              dirty := setF s.dirty f (a :: (s.dirty f).filter (fun x => x != a)) }, none)
  | .wb f a ok land keep =>
    let v := s.vis f a
    let d' := if ok || land then upd (s.dur f) a v else s.dur f
    ({ s with dur := setF s.dur f d',
              vis := if ok || keep then s.vis else setF s.vis f (upd (s.vis f) a (d' a)),
              dirty := setF s.dirty f ((s.dirty f).filter (fun x => x != a)),
              es := if ok then s.es else setF s.es f (s.es f + 1) }, none)
  | .flush h =>
    let f := s.hf h
    if s.seen h < s.es f then
      ({ s with seen := setF s.seen h (s.es f), rp := setF s.rp f (max (s.rp f) (s.es f)) }, some false)
    else (s, some true)
  | .openH h f => ({ s with hf := setF s.hf h f, seen := setF s.seen h (s.rp f), isOpen := setF s.isOpen h true }, none)
  | .close h => ({ s with isOpen := setF s.isOpen h false }, none)
  | .crashProc => ({ s with isOpen := (fun _ => false) }, none)
  | .crashPower img =>
    ({ s with dur := img, vis := img, dirty := (fun _ => []), es := s.rp, isOpen := (fun _ => false) }, none)
  | .forget f => ({ s with rp := setF s.rp f (s.es f) }, none)


/-! ## Cell lemmas: the effect of each event on one block -/

section Cells
variable (s : Fs V)

theorem write_dur (h a : Nat) (v : V) : (step s (.write h a v)).1.dur = s.dur := rfl
theorem write_vis (h a : Nat) (v : V) (g b : Nat) :
    (step s (.write h a v)).1.vis g b = if g = s.hf h ∧ b = a then v else s.vis g b := by
  simp only [step, setF, upd]; by_cases hg : g = s.hf h <;> by_cases hb : b = a <;> simp [hg, hb, upd]
theorem write_dirty (h a : Nat) (v : V) (g b : Nat) :
    b ∈ (step s (.write h a v)).1.dirty g ↔ (g = s.hf h ∧ b = a) ∨ b ∈ s.dirty g := by
  simp only [step, setF]
  by_cases hg : g = s.hf h
  · subst hg; simp only [if_true, List.mem_cons, List.mem_filter, bne_iff_ne, ne_eq, true_and]
    by_cases hb : b = a <;> simp [hb]
  · simp [hg]
theorem write_es (h a : Nat) (v : V) : (step s (.write h a v)).1.es = s.es := rfl
theorem write_rp (h a : Nat) (v : V) : (step s (.write h a v)).1.rp = s.rp := rfl
theorem write_hf (h a : Nat) (v : V) : (step s (.write h a v)).1.hf = s.hf := rfl
theorem write_seen (h a : Nat) (v : V) : (step s (.write h a v)).1.seen = s.seen := rfl
theorem write_open (h a : Nat) (v : V) : (step s (.write h a v)).1.isOpen = s.isOpen := rfl

theorem wb_dur (f a : Nat) (ok land keep : Bool) (g b : Nat) :
    (step s (.wb f a ok land keep)).1.dur g b =
      if g = f ∧ b = a ∧ (ok || land) = true then s.vis f a else s.dur g b := by
  simp only [step, setF, upd]
  by_cases hg : g = f <;> by_cases hb : b = a <;> cases ok <;> cases land <;> simp [hg, hb, upd]
theorem wb_vis (f a : Nat) (ok land keep : Bool) (g b : Nat) :
    (step s (.wb f a ok land keep)).1.vis g b =
      if g = f ∧ b = a ∧ (ok || keep) = false then (if land then s.vis f a else s.dur f a) else s.vis g b := by
  simp only [step, setF, upd]
  by_cases hg : g = f <;> by_cases hb : b = a <;> cases ok <;> cases land <;> cases keep <;> simp [hg, hb, upd]
theorem wb_dirty (f a : Nat) (ok land keep : Bool) (g b : Nat) :
    b ∈ (step s (.wb f a ok land keep)).1.dirty g ↔ b ∈ s.dirty g ∧ ¬(g = f ∧ b = a) := by
  simp only [step, setF]
  by_cases hg : g = f
  · subst hg; simp [List.mem_filter]
  · simp [hg]
theorem wb_es (f a : Nat) (ok land keep : Bool) :
    (step s (.wb f a ok land keep)).1.es = if ok then s.es else setF s.es f (s.es f + 1) := rfl
theorem wb_rp (f a : Nat) (ok land keep : Bool) : (step s (.wb f a ok land keep)).1.rp = s.rp := rfl
theorem wb_hf (f a : Nat) (ok land keep : Bool) : (step s (.wb f a ok land keep)).1.hf = s.hf := rfl
theorem wb_seen (f a : Nat) (ok land keep : Bool) : (step s (.wb f a ok land keep)).1.seen = s.seen := rfl
theorem wb_open (f a : Nat) (ok land keep : Bool) : (step s (.wb f a ok land keep)).1.isOpen = s.isOpen := rfl

theorem flush_eq (h : Nat) : step s (.flush h) =
    if s.seen h < s.es (s.hf h) then
      ({ s with seen := setF s.seen h (s.es (s.hf h)), rp := setF s.rp (s.hf h) (max (s.rp (s.hf h)) (s.es (s.hf h))) }, some false)
    else (s, some true) := rfl

end Cells

/-- Runs: a list of enabled events, with the outcomes they produce. -/
inductive Run : Fs V → List (Ev V) → Fs V → Prop
  | nil (s : Fs V) : Run s [] s
  | cons {s s' : Fs V} {e : Ev V} {es : List (Ev V)} :
      Enabled s e → Run (step s e).1 es s' → Run s (e :: es) s'

/-- **FA-1′(e), second sentence, as an environment parameter** (C-6.5 Δ-P4, L-124): no inode
eviction drops a file's error state. -/
def RPH6 (es : List (Ev V)) : Prop := ∀ f, Ev.forget f ∉ es

/-- **DurableRead** (FA-1′(d)): the backend can read the durable image directly. -/
def dread (s : Fs V) (f a : Nat) : V := s.dur f a

theorem run_append {s s' s'' : Fs V} {e1 e2 : List (Ev V)} (h1 : Run s e1 s') (h2 : Run s' e2 s'') :
    Run s (e1 ++ e2) s'' := by
  induction h1 with
  | nil => exact h2
  | cons he _ ih => exact .cons he (ih h2)

theorem run_split {s s'' : Fs V} {e1 e2 : List (Ev V)} (h : Run s (e1 ++ e2) s'') :
    ∃ s', Run s e1 s' ∧ Run s' e2 s'' := by
  induction e1 generalizing s with
  | nil => exact ⟨s, .nil s, h⟩
  | cons e e1 ih =>
    cases h with
    | cons he hr =>
      obtain ⟨s', h1, h2⟩ := ih hr
      exact ⟨s', .cons he h1, h2⟩

end Quintessence.C6.P
