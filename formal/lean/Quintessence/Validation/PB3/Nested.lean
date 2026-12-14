import Quintessence.Persistence.RedoLog
import Quintessence.Persistence.ShadowRoot

/-!
# Stage D round 2, challenge B3: interrupted, nested and repeated recovery (generic part)

Status: machine-checked. No `sorry`, `admit`, `axiom` or `native_decide`.
Result file: `validation/results/round2/P-B3.md`.

B3 starts from a crash image `m₀` of a commit (B1, or an A-challenge's failure semantics),
runs recovery, crashes it after every one of its device actions, recovers again (crashing again),
to nesting depth 3, then completes. This file proves, for **every** failure model `fm` and
**every** mechanism `M` with `Correct fm M` (FS-16.4 admissibility, list level):

* `b3_nested`: the member of `Allowed(m₀)` is fixed by `m₀` itself (`recover m₀`), every
  interrupted intermediate at **any** nesting depth recovers that member, and every completion
  yields it (decision stability, with the decision point declared to be the end of the crash);
* `b3_depth3`: the literal depth-3 schedule of B3;
* `b3_idem`: `α(recover(recover m)) = α(recover m)`, and the second recovery leaves a clean image;
* `exec_exists`: recovery terminates (every finite program has an execution when the honest flush
  outcome is possible, FA-3); it issues exactly `(M.repair e).length` actions.

Resource side, for the two backends of the repository:
* `cow_repair_nil`: shadow-root copy-on-write recovers with **zero** device actions;
* `redo_repair_footprint`, `redo_repair_length`: the whole-state redo log's recovery writes only the
  header, the home metadata and home pages `j < |r|`, and issues at most `|r| + 4` actions, where
  `r` is the recovered state. So its bound is in the size of the whole state: it does **not** meet
  B3's "independent of the total structure size" (the incremental backend is in `Patch.lean`).
-/

namespace Quintessence.Validation.PB3

open Quintessence.Persistence

variable {σ V : Type}

/-! ## 1. Generic: nested recovery under any admissible backend and any failure model -/

/-- **B3, generic.** Crash a commit at any action `k` (image `m₀`). Then: the recovered member `r`
is fixed by `m₀`; it is the pre-state or the post-state, and the post-state once acknowledged;
every image reachable by crashes during recovery's own actions, at any nesting depth, recovers `r`;
and every complete recovery from such an image leaves a clean image denoting `r`. -/
theorem b3_nested {fm : FailureModel V} {M : Mechanism σ V} (hC : Correct fm M)
    {d m₀ : Img V} {s s' : σ} {k : Nat} (hcl : M.clean d) (hd : M.recover d = some s)
    (hcr : CrashAfter fm d (M.prog d s') k m₀) :
    ∃ r, M.recover m₀ = some r ∧ (r = s ∨ r = s') ∧ (M.ackAt d s' ≤ k → r = s') ∧
      ∀ e, Interrupted fm M m₀ e → M.recover e = some r ∧
        ∀ dev, Exec fm ⟨e, []⟩ (M.repair e) dev →
          dev.pend = [] ∧ M.clean dev.dur ∧ M.recover dev.dur = some r := by
  have hat := hC.atomic _ _ _ _ _ hcl hd hcr
  have key : ∀ r, M.recover m₀ = some r → ∀ e, Interrupted fm M m₀ e → M.recover e = some r ∧
      ∀ dev, Exec fm ⟨e, []⟩ (M.repair e) dev →
        dev.pend = [] ∧ M.clean dev.dur ∧ M.recover dev.dur = some r := by
    intro r hr e hi
    have he := interrupted_preserves hC.repairSafe hi hr
    exact ⟨he, fun dev hx => hC.repairCompletes _ _ _ he hx⟩
  rcases hat with h | h
  · refine ⟨s, h, Or.inl rfl, fun hk => ?_, key s h⟩
    have h2 := hC.durable _ _ _ _ _ hcl hd hk hcr
    rw [h] at h2; exact Option.some.inj h2
  · exact ⟨s', h, Or.inr rfl, fun _ => rfl, key s' h⟩

/-- **B3's literal schedule (depth 3).** Recovery from `m₀` crashes after `k₁` of its actions
(image `m₁`); recovery from `m₁` crashes after `k₂` actions (`m₂`); recovery from `m₂` crashes
after `k₃` actions (`m₃`); recovery from `m₃` runs to completion. Every `kᵢ` is arbitrary (any
action of recovery, or none, or after its end), and every crash outcome admitted by `fm` is
covered. All four images and the final one denote the same member of `Allowed(m₀)`. -/
theorem b3_depth3 {fm : FailureModel V} {M : Mechanism σ V} (hC : Correct fm M)
    {d m₀ m₁ m₂ m₃ : Img V} {s s' : σ} {k k₁ k₂ k₃ : Nat} {dev : Dev V}
    (hcl : M.clean d) (hd : M.recover d = some s)
    (hcr : CrashAfter fm d (M.prog d s') k m₀)
    (h1 : CrashAfter fm m₀ (M.repair m₀) k₁ m₁)
    (h2 : CrashAfter fm m₁ (M.repair m₁) k₂ m₂)
    (h3 : CrashAfter fm m₂ (M.repair m₂) k₃ m₃)
    (hx : Exec fm ⟨m₃, []⟩ (M.repair m₃) dev) :
    ∃ r, (r = s ∨ r = s') ∧ (M.ackAt d s' ≤ k → r = s') ∧
      M.recover m₀ = some r ∧ M.recover m₁ = some r ∧ M.recover m₂ = some r ∧
      M.recover m₃ = some r ∧ M.clean dev.dur ∧ M.recover dev.dur = some r := by
  obtain ⟨r, h0, hr, hack, hall⟩ := b3_nested hC hcl hd hcr
  have i1 : Interrupted fm M m₀ m₁ := .step (.refl _) h1
  have i2 : Interrupted fm M m₀ m₂ := .step i1 h2
  have i3 : Interrupted fm M m₀ m₃ := .step i2 h3
  exact ⟨r, hr, hack, h0, (hall _ i1).1, (hall _ i2).1, (hall _ i3).1,
    ((hall _ i3).2 dev hx).2.1, ((hall _ i3).2 dev hx).2.2⟩

/-- **Idempotence.** Recovering a recovered image changes nothing:
`α(recover(recover m)) = α(recover m)`, and both leave clean images. -/
theorem b3_idem {fm : FailureModel V} {M : Mechanism σ V} (hC : Correct fm M)
    {m : Img V} {r : σ} (hr : M.recover m = some r) {dev dev₂ : Dev V}
    (hx : Exec fm ⟨m, []⟩ (M.repair m) dev) (hx₂ : Exec fm ⟨dev.dur, []⟩ (M.repair dev.dur) dev₂) :
    M.recover dev.dur = some r ∧ M.recover dev₂.dur = some r ∧ M.clean dev₂.dur := by
  have h1 := hC.repairCompletes _ _ _ hr hx
  have h2 := hC.repairCompletes _ _ _ h1.2.2 hx₂
  exact ⟨h1.2.2, h2.2.2, h2.2.1⟩

/-- **Termination.** If the honest flush outcome is always possible (FA-3), every finite program,
recovery's included, has a complete execution. Recovery's action count is the length of
`M.repair e`. -/
theorem exec_exists {fm : FailureModel V} (h3 : ∀ d p, fm.flushes d p (applyW d p)) :
    ∀ (prog : List (Act V)) (dur : Img V) (p : List (Nat × V)), ∃ dev, Exec fm ⟨dur, p⟩ prog dev := by
  intro prog
  induction prog with
  | nil => intro dur p; exact ⟨_, .nil _⟩
  | cons a prog ih =>
    intro dur p
    cases a with
    | write x v => obtain ⟨dev, h⟩ := ih dur (p ++ [(x, v)]); exact ⟨dev, .write h⟩
    | flush => obtain ⟨dev, h⟩ := ih (applyW dur p) []; exact ⟨dev, .flush (h3 _ _) h⟩

/-- B3's starting state, quantified: if a crash during recovery is replaced by *no* crash at all
(the empty interruption chain), the statement is `crash_event`. Together with `b3_nested` this
covers every nesting depth, B3's depth 3 included. -/
theorem b3_allowed_any_depth {fm : FailureModel V} {M : Mechanism σ V} (hC : Correct fm M)
    {d m₀ e : Img V} {s s' : σ} {k : Nat} {dev : Dev V} (hcl : M.clean d)
    (hd : M.recover d = some s) (hcr : CrashAfter fm d (M.prog d s') k m₀)
    (hi : Interrupted fm M m₀ e) (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    M.clean dev.dur ∧ (M.recover dev.dur = some s ∨ M.recover dev.dur = some s') ∧
      (M.ackAt d s' ≤ k → M.recover dev.dur = some s') :=
  crash_event hC hcl hd hcr hi hx

/-! ## 2. Resources of recovery in the repository's backends -/

/-- The block writes a program issues, in order. -/
def writesOf : List (Act V) → List (Nat × V)
  | [] => []
  | .write a v :: r => (a, v) :: writesOf r
  | .flush :: r => writesOf r

theorem writesOf_append (a b : List (Act V)) : writesOf (a ++ b) = writesOf a ++ writesOf b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [writesOf, ih]

theorem writesOf_wr (e : List (Nat × V)) : writesOf (wr e) = e := by
  induction e with
  | nil => rfl
  | cons w e ih => simp [wr, writesOf] at ih ⊢; exact ih

theorem writesOf_epochProg (es : List (List (Nat × V))) : writesOf (epochProg es) = es.flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [epochProg, writesOf_append, writesOf_wr, List.flatten_cons]
    simp [writesOf, ih]

/-- Membership in `writesAt` with both index bounds. -/
theorem mem_writesAt_lt {B : Type} (addr : Nat → Nat) (mk : B → V) :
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

theorem length_writesAt {B : Type} (addr : Nat → Nat) (mk : B → V) :
    ∀ (xs : List B) (j : Nat), (writesAt addr mk j xs).length = xs.length := by
  intro xs
  induction xs with
  | nil => intro j; rfl
  | cons x xs ih => intro j; simp [writesAt, ih]

/-- **Shadow-root copy-on-write recovers with zero device actions** (so with zero blocks, at any
free space, and at every nesting depth trivially). -/
theorem cow_repair_nil {B : Type} (e : Img (CBlk B)) : (cow (B := B)).repair e = [] := rfl

/-- **Whole-state redo: footprint of recovery.** Recovery writes only block 0 (header), block 1
(home metadata) and home pages `homeA j` with `j < |r|`, where `r` is the state the image
recovers. It allocates nothing outside the format-time layout. -/
theorem redo_repair_footprint {B : Type} {e : Img (RBlk B)} {r : List B}
    (hr : redoRecover e = some r) :
    ∀ w ∈ writesOf ((redo (B := B)).repair e),
      w.1 = 0 ∨ w.1 = 1 ∨ ∃ j, j < r.length ∧ w.1 = homeA j := by
  intro w hw
  rcases redoRepair_cases hr with ⟨n, _, _, hrep⟩ | ⟨_, hrep⟩
  · have : (redo (B := B)).repair e = epochProg (ckpt r) := hrep
    rw [this, writesOf_epochProg] at hw
    simp only [ckpt, ckptE, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append, List.mem_singleton] at hw
    rcases hw with (hw | rfl) | rfl
    · obtain ⟨i, x, _, hi, rfl⟩ := mem_writesAt_lt homeA RBlk.page r 0 w hw
      exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · have : (redo (B := B)).repair e = [] := hrep
    rw [this] at hw; simp [writesOf] at hw

/-- **Whole-state redo: action count of recovery** is at most `|r| + 4` (`|r|` page writes, the
home metadata, the header, two barriers), where `r` is the recovered state. -/
theorem redo_repair_length {B : Type} {e : Img (RBlk B)} {r : List B}
    (hr : redoRecover e = some r) : ((redo (B := B)).repair e).length ≤ r.length + 4 := by
  rcases redoRepair_cases hr with ⟨n, _, _, hrep⟩ | ⟨_, hrep⟩
  · have : (redo (B := B)).repair e = epochProg (ckpt r) := hrep
    rw [this]
    have hl : (writesAt homeA (RBlk.page (B := B)) 0 r).length = r.length := length_writesAt _ _ _ _
    simp [ckpt, ckptE, epochProg, wr, homeWrites, hl]
  · have : (redo (B := B)).repair e = [] := hrep
    rw [this]; simp

#print axioms b3_nested
#print axioms b3_depth3
#print axioms b3_idem
#print axioms exec_exists
#print axioms redo_repair_footprint
#print axioms redo_repair_length

end Quintessence.Validation.PB3
