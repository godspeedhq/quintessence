import Quintessence.C6.PSC1m6
import Quintessence.C6.PFs6

/-!
# M6-6 (C6-P(vi)), piece 10: `redoGroup6`, a delayed-class backend proved SC-1m-correct

Status: **Machine-checked.** Spec: C-6.3 Δ-P3(v) (SC-1m), C-6.4 Δ-P3(v) (Fixes 89, 90), and C-4.12's
storage contract (`Correct`).

**Layout.** Slot 0 holds a header `hdr g i s`: generation `g`, base index `i`, base state `s`.
Slots `1, 2, …` hold records `rec g′ j s`. The run is the longest `n` such that slots `1..n` hold
`rec g (i+k) _` of the header's generation, at consecutive indices. Recovery returns
`(i + n, state of slot n)`. It requires every record to have generation `≤ g`, and otherwise
returns `none`.

* **Delayed commit** (`progD`): **one** block write, `rec g j s` at slot `run + 1`, with no flush.
* **Durable commit** (`prog`) and **repair**: write a new header `hdr (g+1) j s` at slot 0, then
  flush. Records left from older generations are dead from then on. Acknowledgement after the flush
  (`ackAt = 2`).

**Results**, under HA-FLUSH and HA-CRASH (`HonestFlush`, `CrashSubset`):

* `redoGroup6_contract`: the C-4.12 contract (`Correct`).
* **`redoGroup6_correct`** (**C6-P(vi)**): SC-1m (`PrefixAtomic6`) for every step relation.
  - (a) Power: a crash over any issued prefix recovers the longest prefix of commits whose
    records all landed.
  - (b) Flush: an `ok` flush leaves a clean image that recovers the last commit.
  - (c) Process: once every issued write has landed, the image recovers the last issued commit.
  Each commit issues a single block, so the strict-prefix case of SC-1m(a) (`Issued`, a crash in
  the middle of a commit) is empty.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

open Quintessence.Persistence

variable {S : Type}

/-- Blocks. -/
inductive RB (S : Type) where
  | junk
  | hdr (g i : Nat) (s : S)
  | rc (g j : Nat) (s : S)

/-- Every record has generation `≤ g`. -/
def WFb (g : Nat) (b : RB S) : Prop := ∀ g' j x, b = .rc g' j x → g' ≤ g

/-- A record of generation `g`. -/
def IsG (g : Nat) (b : RB S) : Prop := ∃ j x, b = .rc g j x

/-- The run of generation `g` from base index `i` has length exactly `n`. -/
def Stop (d : Img (RB S)) (g i n : Nat) : Prop :=
  (∀ k, 1 ≤ k → k ≤ n → ∃ x, d k = .rc g (i + k) x) ∧ ¬ ∃ x, d (n + 1) = .rc g (i + n + 1) x

theorem stop_unique {d : Img (RB S)} {g i n n' : Nat} (h : Stop d g i n) (h' : Stop d g i n') : n = n' := by
  rcases Nat.lt_trichotomy n n' with hl | he | hl
  · exact absurd (h'.1 (n + 1) (by omega) (by omega)) (by rw [← Nat.add_assoc]; exact h.2)
  · exact he
  · exact absurd (h.1 (n' + 1) (by omega) (by omega)) (by rw [← Nat.add_assoc]; exact h'.2)

/-- The state at slot `n` (the base state for `n = 0`). -/
def stAt (d : Img (RB S)) (n : Nat) (s0 : S) : S :=
  if n = 0 then s0 else match d n with
    | .rc _ _ x => x
    | _ => s0

open Classical in
/-- Recovery. -/
noncomputable def rgRecover (d : Img (RB S)) : Option (Nat × S) :=
  match d 0 with
  | .hdr g i s0 => if h : (∀ k, WFb g (d k)) ∧ ∃ n, Stop d g i n then
      some (i + Classical.choose h.2, stAt d (Classical.choose h.2) s0) else none
  | _ => none

theorem rgRecover_of {d : Img (RB S)} {g i n : Nat} {s0 : S} (h0 : d 0 = .hdr g i s0) (hw : ∀ k, WFb g (d k))
    (hs : Stop d g i n) : rgRecover d = some (i + n, stAt d n s0) := by
  unfold rgRecover; rw [h0]; simp only
  have hh : (∀ k, WFb g (d k)) ∧ ∃ n, Stop d g i n := ⟨hw, n, hs⟩
  rw [dif_pos hh]
  have := stop_unique (Classical.choose_spec hh.2) hs
  rw [this]

theorem rgRecover_some {d : Img (RB S)} {r : Nat × S} (h : rgRecover d = some r) :
    ∃ g i n s0, d 0 = .hdr g i s0 ∧ (∀ k, WFb g (d k)) ∧ Stop d g i n ∧ r = (i + n, stAt d n s0) := by
  unfold rgRecover at h
  split at h
  · rename_i g i s0 h0
    split at h
    · rename_i hh
      simp only [Option.some.injEq] at h
      exact ⟨g, i, _, s0, h0, hh.1, Classical.choose_spec hh.2, h.symm⟩
    · cases h
  · cases h

/-- The shape of a clean image. -/
structure Shape (d : Img (RB S)) (g i n : Nat) (s0 cur : S) : Prop where
  hdr : d 0 = .hdr g i s0
  wf : ∀ k, WFb g (d k)
  stop : Stop d g i n
  nostray : ∀ k, n < k → ¬ IsG g (d k)
  cur : stAt d n s0 = cur

theorem shape_recover {d : Img (RB S)} {g i n : Nat} {s0 cur : S} (h : Shape d g i n s0 cur) :
    rgRecover d = some (i + n, cur) := by
  rw [rgRecover_of h.hdr h.wf h.stop, h.cur]

/-- The header generation. -/
def hgen (d : Img (RB S)) : Nat := match d 0 with
  | .hdr g _ _ => g
  | _ => 0

open Classical in
/-- The run length. -/
noncomputable def runLen (d : Img (RB S)) (g i : Nat) : Nat :=
  if h : ∃ n, Stop d g i n then Classical.choose h else 0

theorem runLen_eq {d : Img (RB S)} {g i n : Nat} (h : Stop d g i n) : runLen d g i = n := by
  unfold runLen; rw [dif_pos ⟨n, h⟩]; exact stop_unique (Classical.choose_spec _) h

/-- The two-action header program. -/
def hdrProg (d : Img (RB S)) (j : Nat) (x : S) : List (Act (RB S)) := [.write 0 (.hdr (hgen d + 1) j x), .flush]

/-- **`redoGroup6`.** -/
noncomputable def redoGroup6 : DMech S (RB S) where
  recover := rgRecover
  clean d := ∃ g i n s0 cur, Shape d g i n s0 cur
  prog d s' := hdrProg d s'.1 s'.2
  ackAt _ _ := 2
  repair d := match rgRecover d with
    | some (j, x) => hdrProg d j x
    | none => []
  progD d s' := match d 0 with
    | .hdr g i _ => [(runLen d g i + 1, .rc g s'.1 s'.2)]
    | _ => []

theorem rg_clean {d : Img (RB S)} : (redoGroup6 (S := S)).clean d ↔ ∃ g i n s0 cur, Shape d g i n s0 cur := Iff.rfl

theorem rg_recover (d : Img (RB S)) : (redoGroup6 (S := S)).recover d = rgRecover d := rfl

theorem getD_irr6 {α : Type} (l : List α) (i : Nat) (d d' : α) (hi : i < l.length) : l.getD i d = l.getD i d' := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ## The header program -/

theorem new_hdr {d : Img (RB S)} {g : Nat} (h0 : hgen d = g) (hw : ∀ k, WFb g (d k)) (j : Nat) (x : S) :
    Shape (upd d 0 (.hdr (g + 1) j x)) (g + 1) j 0 x x := by
  refine ⟨upd_same _ _ _, fun k => ?_, ⟨fun k h1 h2 => by omega, ?_⟩, fun k hk => ?_, by simp [stAt]⟩
  · by_cases hk : k = 0
    · subst hk; rw [upd_same]; intro g' j' x' h; cases h
    · rw [upd_other _ _ _ _ hk]; intro g' j' x' h; have := hw k g' j' x' h; omega
  · rintro ⟨y, hy⟩
    rw [upd_other _ _ _ _ (by omega)] at hy
    have := hw 1 _ _ _ hy; omega
  · rw [upd_other _ _ _ _ (by omega)]
    rintro ⟨j', x', hx⟩
    have := hw k _ _ _ hx; omega

theorem hdr_exec {fm : FailureModel (RB S)} (hf : HonestFlush fm) {d : Img (RB S)} {j : Nat} {x : S}
    {dev : Dev (RB S)} (h : Exec fm ⟨d, []⟩ (hdrProg d j x) dev) :
    dev = ⟨upd d 0 (.hdr (hgen d + 1) j x), []⟩ := by
  cases h with
  | write h =>
    cases h with
    | flush hfl h =>
      cases h
      rw [hf _ _ _ hfl]; rfl

theorem hdr_crash {fm : FailureModel (RB S)} (hf : HonestFlush fm) (hc : CrashSubset fm) {d : Img (RB S)}
    {j : Nat} {x : S} {k : Nat} {img : Img (RB S)} (h : CrashAfter fm d (hdrProg d j x) k img) :
    img = d ∨ img = upd d 0 (.hdr (hgen d + 1) j x) := by
  obtain ⟨dev, hx, hcr⟩ := h
  obtain ⟨sub, hs, rfl⟩ := hc _ _ _ hcr
  match k, hx with
  | 0, hx =>
    cases hx
    exact Or.inl (applyW_nil_of_sub _ _ hs)
  | 1, hx =>
    cases hx with
    | write h => cases h; exact applyW_single _ _ _ _ (by simpa using hs)
  | k + 2, hx =>
    simp only [hdrProg, List.take_succ_cons, List.take_nil] at hx
    have := hdr_exec hf (j := j) (x := x) (by simpa [hdrProg] using hx)
    subst this
    exact Or.inr (applyW_nil_of_sub _ _ hs)

theorem hdr_crash_ack {fm : FailureModel (RB S)} (hf : HonestFlush fm) (hc : CrashSubset fm) {d : Img (RB S)}
    {j : Nat} {x : S} {k : Nat} {img : Img (RB S)} (hk : 2 ≤ k) (h : CrashAfter fm d (hdrProg d j x) k img) :
    img = upd d 0 (.hdr (hgen d + 1) j x) := by
  obtain ⟨dev, hx, hcr⟩ := h
  obtain ⟨sub, hs, rfl⟩ := hc _ _ _ hcr
  rw [List.take_of_length_le (by simp [hdrProg]; omega)] at hx
  have := hdr_exec hf hx
  subst this
  exact applyW_nil_of_sub _ _ hs

theorem shape_hgen {d : Img (RB S)} {g i : Nat} {s0 : S} (h : d 0 = .hdr g i s0) : hgen d = g := by
  simp [hgen, h]

/-! ## The C-4.12 contract -/

theorem redoGroup6_contract {fm : FailureModel (RB S)} (hf : HonestFlush fm) (hc : CrashSubset fm) :
    Correct fm (redoGroup6 (S := S)).toMechanism := by
  have key : ∀ (d : Img (RB S)) (g i : Nat) (s0 : S) (j : Nat) (x : S), d 0 = .hdr g i s0 → (∀ k, WFb g (d k)) →
      rgRecover (upd d 0 (.hdr (hgen d + 1) j x)) = some (j, x) ∧ (redoGroup6 (S := S)).clean (upd d 0 (.hdr (hgen d + 1) j x)) := by
    intro d g i s0 j x h0 hw
    have hs := new_hdr (shape_hgen h0) hw j x
    rw [shape_hgen h0]
    exact ⟨by simpa using shape_recover hs, rg_clean.2 ⟨_, _, _, _, _, hs⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d s s' k img ⟨g, i, n, s0, cur, hS⟩ hr hcr
    rcases hdr_crash hf hc hcr with rfl | rfl
    · exact Or.inl hr
    · exact Or.inr (key d g i s0 s'.1 s'.2 hS.hdr hS.wf).1
  · intro d s s' k img ⟨g, i, n, s0, cur, hS⟩ hr hk hcr
    rw [hdr_crash_ack hf hc hk hcr]
    exact (key d g i s0 s'.1 s'.2 hS.hdr hS.wf).1
  · intro d s'; simp [redoGroup6, hdrProg]
  · intro d s s' dev ⟨g, i, n, s0, cur, hS⟩ hr hx
    rw [hdr_exec hf hx]
    exact ⟨rfl, (key d g i s0 s'.1 s'.2 hS.hdr hS.wf).2, (key d g i s0 s'.1 s'.2 hS.hdr hS.wf).1⟩
  · intro d s k img hr hcr
    have hr' : rgRecover d = some s := hr
    obtain ⟨g, i, n, s0, h0, hw, hst, rfl⟩ := rgRecover_some hr'
    have hrep : (redoGroup6 (S := S)).repair d = hdrProg d (i + n) (stAt d n s0) := by
      simp only [redoGroup6, hr']
    rw [hrep] at hcr
    rcases hdr_crash hf hc hcr with rfl | rfl
    · exact hr
    · exact (key d g i s0 _ _ h0 hw).1
  · intro d s dev hr hx
    have hr' : rgRecover d = some s := hr
    obtain ⟨g, i, n, s0, h0, hw, hst, rfl⟩ := rgRecover_some hr'
    have hrep : (redoGroup6 (S := S)).repair d = hdrProg d (i + n) (stAt d n s0) := by
      simp only [redoGroup6, hr']
    rw [hrep] at hx
    rw [hdr_exec hf hx]
    exact ⟨rfl, (key d g i s0 _ _ h0 hw).2, (key d g i s0 _ _ h0 hw).1⟩
  · intro d s k img hcl hr ⟨dev, hx, hcr⟩
    simp only [List.take_nil] at hx
    cases hx
    obtain ⟨sub, hs, rfl⟩ := hc _ _ _ hcr
    rw [applyW_nil_of_sub _ _ hs]; exact hr

/-! ## The delayed segment -/

/-- The expected per-commit writes: commit `k` writes `rec g (i+k) s_k` at slot `n + k`. -/
def expW (g : Nat) : Nat → Nat → List S → List (List (Nat × RB S))
  | _, _, [] => []
  | n, i, s :: ss => [(n + 1, .rc g (i + 1) s)] :: expW g (n + 1) (i + 1) ss

/-- One delayed write extends the run. -/
theorem shape_step {d : Img (RB S)} {g i0 n : Nat} {s0 cur : S} (h : Shape d g i0 n s0 cur) (s : S) :
    Shape (applyW d [(n + 1, .rc g (i0 + n + 1) s)]) g i0 (n + 1) s0 s := by
  simp only [applyW]
  obtain ⟨h0, hw, ⟨hr, hn⟩, hns, hc⟩ := h
  refine ⟨by rw [upd_other _ _ _ _ (by omega)]; exact h0, fun k => ?_, ⟨fun k h1 h2 => ?_, ?_⟩, fun k hk => ?_, ?_⟩
  · by_cases hk : k = n + 1
    · subst hk; rw [upd_same]; intro g' j x hx; cases hx; exact Nat.le_refl _
    · rw [upd_other _ _ _ _ hk]; exact hw k
  · by_cases hk : k = n + 1
    · subst hk; rw [upd_same]; exact ⟨s, by rw [Nat.add_assoc]⟩
    · rw [upd_other _ _ _ _ hk]; exact hr k h1 (by omega)
  · rw [upd_other _ _ _ _ (by omega)]
    rintro ⟨x, hx⟩; exact hns (n + 1 + 1) (by omega) ⟨_, x, hx⟩
  · rw [upd_other _ _ _ _ (by omega)]; exact hns k (by omega)
  · simp [stAt, upd_same]

theorem segW_redo {d : Img (RB S)} {g i0 n : Nat} {s0 cur : S} (h : Shape d g i0 n s0 cur) (ss : List S) :
    segW redoGroup6 d (i0 + n) ss = expW g n (i0 + n) ss := by
  induction ss generalizing d n cur with
  | nil => rfl
  | cons s ss ih =>
    have hp : (redoGroup6 (S := S)).progD d (i0 + n + 1, s) = [(n + 1, .rc g (i0 + n + 1) s)] := by
      simp only [redoGroup6, h.hdr, runLen_eq h.stop]
    simp only [segW, expW, hp]
    have := ih (shape_step h s)
    rw [show i0 + n + 1 = i0 + (n + 1) by omega] at this ⊢
    rw [this]

theorem expW_length (g n i : Nat) (ss : List S) : (expW g n i ss).length = ss.length := by
  induction ss generalizing n i with
  | nil => rfl
  | cons s ss ih => simp [expW, ih]

/-- The image after the first `m` delayed commits. -/
theorem shape_after {d : Img (RB S)} {g i0 n : Nat} {s0 cur : S} (h : Shape d g i0 n s0 cur) (ss : List S)
    (m : Nat) (hm : m ≤ ss.length) :
    Shape (applyW d ((expW g n (i0 + n) ss).take m).flatten) g i0 (n + m) s0 ((cur :: ss).getD m cur) := by
  induction ss generalizing d n cur m with
  | nil => simp at hm; subst hm; simpa [applyW] using h
  | cons s ss ih =>
    cases m with
    | zero => simpa [applyW] using h
    | succ m =>
      simp only [expW, List.take_succ_cons, List.flatten_cons, List.singleton_append, applyW]
      have h1 := shape_step h s
      simp only [applyW] at h1
      have := ih h1 m (by simp at hm; omega)
      rw [show i0 + (n + 1) = i0 + n + 1 by omega] at this
      rw [show n + (m + 1) = n + 1 + m by omega, List.getD_cons_succ,
        getD_irr6 (s :: ss) m cur s (by simp at hm ⊢; omega)]
      exact this

/-- Writes in the first `m` commits. -/
theorem mem_expW {g n i : Nat} {ss : List S} {m : Nat} {w : Nat × RB S} (d0 : S)
    (h : w ∈ ((expW g n i ss).take m).flatten) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ k ≤ ss.length ∧ w = (n + k, .rc g (i + k) (ss.getD (k - 1) d0)) := by
  induction ss generalizing n i m with
  | nil => simp [expW] at h
  | cons s ss ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp only [expW, List.take_succ_cons, List.flatten_cons, List.mem_append, List.mem_singleton] at h
      rcases h with rfl | h
      · exact ⟨1, Nat.le_refl _, by omega, by simp, by simp⟩
      · obtain ⟨k, h1, h2, h3, h4⟩ := ih h
        refine ⟨k + 1, by omega, by omega, by simp; omega, ?_⟩
        rw [h4]
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [show n + 1 + (k' + 1) = n + (k' + 1 + 1) by omega, show i + 1 + (k' + 1) = i + (k' + 1 + 1) by omega]
        simp

/-- The record of commit `k` is among the writes of the first `m ≥ k` commits. -/
theorem expW_entry {g n i : Nat} {ss : List S} {k m : Nat} (h1 : 1 ≤ k) (h2 : k ≤ ss.length) (hm : k ≤ m)
    (d0 : S) : (n + k, (RB.rc g (i + k) (ss.getD (k - 1) d0) : RB S)) ∈ ((expW g n i ss).take m).flatten := by
  induction ss generalizing n i k m with
  | nil => simp at h2; omega
  | cons s ss ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [expW, List.take_succ_cons, List.flatten_cons, List.mem_append, List.mem_singleton]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases k with
    | zero => left; simp
    | succ k =>
      right
      have := ih (n := n + 1) (i := i + 1) (k := k + 1) (m := m) (by omega) (by simp at h2; omega) (by omega)
      simp only [List.getD_cons_succ, Nat.add_sub_cancel] at this ⊢
      rw [show n + (k + 1 + 1) = n + 1 + (k + 1) by omega, show i + (k + 1 + 1) = i + 1 + (k + 1) by omega]
      exact this

theorem expW_getD (g n i : Nat) (ss : List S) (m : Nat) (hl : m < ss.length) :
    ∃ w, (expW g n i ss).getD m [] = [w] := by
  induction ss generalizing n i m with
  | nil => simp at hl
  | cons s ss ih =>
    cases m with
    | zero => exact ⟨_, rfl⟩
    | succ m =>
      simp only [expW, List.getD_cons_succ]
      exact ih (n + 1) (i + 1) m (by simp at hl; omega)

theorem expW_single {g n i : Nat} {ss : List S} {m : Nat} {q : List (Nat × RB S)}
    (h : Issued (expW g n i ss) m q) : q = [] := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases Nat.lt_or_ge m (expW g n i ss).length with hl | hl
  · obtain ⟨hp, hne⟩ := h2 hl
    obtain ⟨w, hw⟩ := expW_getD g n i ss m (by rw [expW_length] at hl; exact hl)
    rw [hw] at hp hne
    obtain ⟨t, ht⟩ := hp
    cases q with
    | nil => rfl
    | cons a q' =>
      simp at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      exact absurd rfl hne
  · exact h3 (by omega)

/-! ## SC-1m -/

/-- The longest landed prefix exists. -/
theorem landed_max (P : Nat → Prop) (m : Nat) (h0 : P 0) :
    ∃ j, j ≤ m ∧ P j ∧ (j = m ∨ ¬ P (j + 1)) := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, h0, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨j, hj, hp, hm⟩ := ih
    rcases hm with rfl | hn
    · by_cases hq : P (j + 1)
      · exact ⟨j + 1, Nat.le_refl _, hq, Or.inl rfl⟩
      · exact ⟨j, by omega, hp, Or.inr hq⟩
    · exact ⟨j, by omega, hp, Or.inr hn⟩

/-- **C6-P(vi): `redoGroup6` meets SC-1m** for every admissibility relation, under HA-CRASH. -/
theorem redoGroup6_correct {fm : FailureModel (RB S)} (hc : CrashSubset fm) (Ok : S → S → Prop) :
    PrefixAtomic6 fm (redoGroup6 (S := S)) Ok := by
  refine ⟨?_, ?_, ?_⟩
  · intro d i s ss ⟨g, i0, n, s0, cur, hS⟩ hr hch m q hI img hcr
    have hrr : (redoGroup6 (S := S)).recover d = some (i0 + n, cur) := shape_recover hS
    rw [hrr] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [segW_redo hS] at hI hcr ⊢
    have hq := expW_single hI
    subst hq
    obtain ⟨hm, _, _⟩ := hI
    rw [expW_length] at hm
    obtain ⟨sub, hsub, rfl⟩ := hc _ _ _ hcr
    simp only [pre, List.append_nil] at hsub
    -- slots and their fates
    have hfate : ∀ a, applyW d sub a = d a ∨ (a, applyW d sub a) ∈ ((expW g n (i0 + n) ss).take m).flatten :=
      fun a => (applyW_cases d sub a).imp id (hsub _)
    let P : Nat → Prop := fun j => ∀ k, 1 ≤ k → k ≤ j →
      applyW d sub (n + k) = .rc g (i0 + n + k) ((cur :: ss).getD k cur)
    obtain ⟨j, hjm, hPj, hjmax⟩ := landed_max P m (fun k h1 h2 => by omega)
    have hlow : ∀ a, a ≤ n → applyW d sub a = d a := by
      intro a ha
      rcases hfate a with h | h
      · exact h
      · obtain ⟨k, h1, _, _, h4⟩ := mem_expW cur h
        simp only [Prod.mk.injEq] at h4; omega
    have hstop : Stop (applyW d sub) g i0 (n + j) := by
      refine ⟨fun k h1 h2 => ?_, ?_⟩
      · by_cases hk : k ≤ n
        · rw [hlow k hk]; exact hS.stop.1 k h1 hk
        · have := hPj (k - n) (by omega) (by omega)
          rw [show n + (k - n) = k by omega] at this
          refine ⟨(cur :: ss).getD (k - n) cur, ?_⟩
          rw [this, show i0 + n + (k - n) = i0 + k by omega]
      · rintro ⟨x, hx⟩
        rcases hfate (n + j + 1) with h | h
        · rw [h] at hx; exact hS.nostray (n + j + 1) (by omega) ⟨_, x, hx⟩
        · obtain ⟨k, h1, h2, h3, h4⟩ := mem_expW cur h
          simp only [Prod.mk.injEq] at h4
          obtain ⟨hk, hv⟩ := h4
          have hkj : k = j + 1 := by omega
          subst hkj
          rcases hjmax with hjm' | hn'
          · omega
          · apply hn'
            intro k' h1' h2'
            by_cases hk' : k' ≤ j
            · exact hPj k' h1' hk'
            · have : k' = j + 1 := by omega
              subst this
              rw [show n + (j + 1) = n + j + 1 by omega, hv]; simp
    have hwf : ∀ k, WFb g (applyW d sub k) := by
      intro k
      rcases hfate k with h | h
      · rw [h]; exact hS.wf k
      · obtain ⟨k', _, _, _, h4⟩ := mem_expW cur h
        simp only [Prod.mk.injEq] at h4
        intro g' j' x hx; rw [h4.2] at hx; cases hx; exact Nat.le_refl _
    have h0 : applyW d sub 0 = .hdr g i0 s0 := by rw [hlow 0 (Nat.zero_le _)]; exact hS.hdr
    refine ⟨j, hjm, ?_, fun j' hj' hl => ?_⟩
    · rw [rg_recover, rgRecover_of h0 hwf hstop]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨by omega, ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.add_zero, List.getD_cons_zero]
        rw [← hS.cur]; simp only [stAt, hlow n (Nat.le_refl _)]
      · simp only [stAt, if_neg (show n + j ≠ 0 by omega), hPj j (by omega) (Nat.le_refl _)]
    · apply Classical.byContradiction; intro hlt
      have hlt : j < j' := by omega
      rcases hjmax with rfl | hn'
      · omega
      · apply hn'
        intro k h1 h2
        have he := hl _ (expW_entry (g := g) (n := n) (i := i0 + n) (ss := ss) (k := k) (m := j') h1 (by omega) (by omega) cur)
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        simpa [Nat.add_assoc] using he
  · intro d i s ss ⟨g, i0, n, s0, cur, hS⟩ hr hch m hm
    have hrr : (redoGroup6 (S := S)).recover d = some (i0 + n, cur) := shape_recover hS
    rw [hrr] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [segW_redo hS]
    have := shape_after hS ss m hm
    exact ⟨rg_clean.2 ⟨_, _, _, _, _, this⟩, by rw [rg_recover, shape_recover this]; congr 2; omega⟩
  · intro d i s ss ⟨g, i0, n, s0, cur, hS⟩ hr hch m q hI
    have hrr : (redoGroup6 (S := S)).recover d = some (i0 + n, cur) := shape_recover hS
    rw [hrr] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [segW_redo hS] at hI ⊢
    have hq := expW_single hI
    subst hq
    obtain ⟨hm, _, _⟩ := hI
    rw [expW_length] at hm
    simp only [pre, List.append_nil]
    rw [rg_recover, shape_recover (shape_after hS ss m hm)]; congr 2; omega

end Quintessence.C6.P
