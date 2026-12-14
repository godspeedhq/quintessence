/-!
# Stage D round 2, challenge B4: the A2 side (snapshots = active transactions, reclamation = vacuum)

Status: machine-checked. No `sorry`, `admit`, `axiom` or `native_decide`. No imports.
Result file: `validation/results/round2/P-B4.md`.

A model of one key's committed version chain in P-A2's template `K_mv` (`Old`/`Cur` facts as
versions `(val, begin, end)`, `end = none` for ∞), with the operations B4 interleaves:
`begin` (a snapshot at `start_ts = clock + 1`), `commit` of a write to the key (closes the current
version at `c = clock + 1`, adds `(v, c, ∞)`), `vacuum` (A2's rule: drop versions with
`end ≤ h`; the version visible at `h` has `end > h` and is kept), `finish` (a transaction ends),
`setFloor` (`F` raised, never beyond the clock: P-A2 choice 2). The horizon is
`h = min({start_ts(T) : T active} ∪ {F})`. Keys are independent in A2 (a commit touches only its
write set; vacuum is per key), so one key suffices.

Results:
* `vacuum_asOf`: vacuum preserves `as_of(t)` for every `t ≥ h` (A2's V4);
* `commit_asOf`: a later commit does not change `as_of(t)` for `t < c`;
* `mv_stable`: in **any interleaving** of the five operations, every active snapshot reads, after
  each step, what it read before it: a snapshot taken before the vacuum is protected by the horizon,
  and one taken after it starts above every timestamp the vacuum could remove;
* `vacuum_length`: vacuum never adds a version (it needs no space; it can run at zero free space).
-/

namespace Quintessence.Validation.PB4.MV

structure Ver where
  val : Nat
  b : Nat
  e : Option Nat

def vis (t : Nat) (v : Ver) : Bool :=
  decide (v.b ≤ t) && (match v.e with | none => true | some g => decide (t < g))

def asOf (t : Nat) (l : List Ver) : Option Nat := (l.find? (vis t)).map Ver.val

def keepAbove (h : Nat) (v : Ver) : Bool :=
  match v.e with | none => true | some g => decide (h < g)

/-- A2's vacuum on one key, at horizon `h`. -/
def vacuum (h : Nat) (l : List Ver) : List Ver := l.filter (keepAbove h)

def close (c : Nat) (v : Ver) : Ver := match v.e with | none => { v with e := some c } | some _ => v

/-- A committed write of `x` at commit timestamp `c`. -/
def commit (c x : Nat) (l : List Ver) : List Ver := l.map (close c) ++ [⟨x, c, none⟩]

theorem find_filter (p q : Ver → Bool) :
    ∀ l : List Ver, (∀ v ∈ l, p v = true → q v = true) → (l.filter q).find? p = l.find? p := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons v l ih =>
    intro h
    have ih' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [List.filter_cons]
    cases hp : p v
    · cases hq : q v
      · simp only [Bool.false_eq_true, if_false]; rw [ih']; simp [List.find?_cons, hp]
      · simp only [if_true]; simp [List.find?_cons, hp, ih']
    · have := h v List.mem_cons_self hp
      simp [this, List.find?_cons, hp]

theorem find_map_val (p : Ver → Bool) (f : Ver → Ver) :
    ∀ l : List Ver, (∀ v ∈ l, p (f v) = p v ∧ (f v).val = v.val) →
      ((l.map f).find? p).map Ver.val = (l.find? p).map Ver.val := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons v l ih =>
    intro h
    have ih' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    obtain ⟨h1, h2⟩ := h v List.mem_cons_self
    simp only [List.map_cons, List.find?_cons, h1]
    cases p v
    · exact ih'
    · simp [h2]

/-- **A2's V4.** Vacuum at horizon `h` preserves `as_of(t)` for every `t ≥ h`. -/
theorem vacuum_asOf {h t : Nat} (ht : h ≤ t) (l : List Ver) : asOf t (vacuum h l) = asOf t l := by
  unfold asOf vacuum
  rw [find_filter]
  intro v _ hv
  unfold vis at hv; unfold keepAbove
  cases he : v.e with
  | none => rfl
  | some g => rw [he] at hv; simp at hv ⊢; omega

/-- A commit at `c` changes no `as_of(t)` with `t < c`. -/
theorem commit_asOf {c t x : Nat} (ht : t < c) (l : List Ver) : asOf t (commit c x l) = asOf t l := by
  unfold asOf commit
  rw [List.find?_append]
  have hnew : [(⟨x, c, none⟩ : Ver)].find? (vis t) = none := by
    simp [vis]; omega
  rw [hnew, Option.or_none]
  apply find_map_val
  intro v _
  refine ⟨?_, ?_⟩
  · unfold close vis
    cases he : v.e with
    | none => simp; omega
    | some g => simp [he]
  · unfold close; cases v.e <;> rfl

theorem vacuum_length (h : Nat) (l : List Ver) : (vacuum h l).length ≤ l.length :=
  List.length_filter_le _ _

/-! ## Any interleaving -/

structure St where
  clock : Nat
  floor : Nat
  acts : List Nat
  vs : List Ver

def horizon (F : Nat) : List Nat → Nat
  | [] => F
  | a :: as => min a (horizon F as)

theorem horizon_le_floor (F : Nat) : ∀ l, horizon F l ≤ F := by
  intro l; induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => simp only [horizon]; omega

theorem horizon_le_act (F : Nat) : ∀ l a, a ∈ l → horizon F l ≤ a := by
  intro l; induction l with
  | nil => intro a h; simp at h
  | cons b l ih =>
    intro a h
    simp only [horizon]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih a h; omega

inductive Op where
  | begin
  | write (x : Nat)
  | vacuum
  | finish (a : Nat)
  | setFloor (f : Nat)

def step : Op → St → St
  | .begin, s => { s with clock := s.clock + 1, acts := s.acts ++ [s.clock + 1] }
  | .write x, s => { s with clock := s.clock + 1, vs := commit (s.clock + 1) x s.vs }
  | .vacuum, s => { s with vs := vacuum (horizon s.floor s.acts) s.vs }
  | .finish a, s => { s with acts := s.acts.erase a }
  | .setFloor f, s => if s.floor ≤ f ∧ f ≤ s.clock then { s with floor := f } else s

/-- Every active start and the floor are at most the clock. -/
def Ok (s : St) : Prop := s.floor ≤ s.clock ∧ ∀ a ∈ s.acts, a ≤ s.clock

theorem ok_step {s : St} (h : Ok s) (op : Op) : Ok (step op s) := by
  obtain ⟨h1, h2⟩ := h
  cases op with
  | begin =>
    refine ⟨by simp [step]; omega, fun a ha => ?_⟩
    simp only [step, List.mem_append, List.mem_singleton] at ha ⊢
    rcases ha with ha | rfl
    · have := h2 a ha; omega
    · omega
  | write x => exact ⟨by simp [step]; omega, fun a ha => by have := h2 a ha; simp [step]; omega⟩
  | vacuum => exact ⟨h1, h2⟩
  | finish b => exact ⟨h1, fun a ha => h2 a (List.mem_of_mem_erase ha)⟩
  | setFloor f =>
    simp only [step]; split
    · rename_i hf; exact ⟨hf.2, h2⟩
    · exact ⟨h1, h2⟩

/-- **The race, every operation.** A transaction active before and after any step reads at its
snapshot exactly what it read before the step. With `ok_step`, this holds along every
interleaving of `begin`, writes, `vacuum`, `finish` and `setFloor`, whichever comes first. -/
theorem mv_stable {s : St} (hok : Ok s) (op : Op) {a : Nat} (ha : a ∈ s.acts) :
    asOf a (step op s).vs = asOf a s.vs := by
  cases op with
  | begin => rfl
  | write x => exact commit_asOf (by have := hok.2 a ha; omega) _
  | vacuum => exact vacuum_asOf (horizon_le_act _ _ a ha) _
  | finish b => rfl
  | setFloor f => simp only [step]; split <;> rfl

/-- **A snapshot taken after the vacuum** (at `clock + 1`, above every removed timestamp) reads
the same as without the vacuum: `as_of(clock+1)` is unchanged by vacuum, since `h ≤ F ≤ clock`. -/
theorem fresh_snapshot_safe {s : St} (hok : Ok s) :
    asOf (s.clock + 1) (vacuum (horizon s.floor s.acts) s.vs) = asOf (s.clock + 1) s.vs :=
  vacuum_asOf (by have := horizon_le_floor s.floor s.acts; have := hok.1; omega) _

#print axioms vacuum_asOf
#print axioms commit_asOf
#print axioms mv_stable
#print axioms fresh_snapshot_safe
#print axioms vacuum_length

end Quintessence.Validation.PB4.MV
