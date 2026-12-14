import Quintessence.Persistence.ShadowRoot

/-!
# Stage D round 2, challenge B4: reclamation racing with snapshot creation and mutation, under
# space exhaustion (the A4 side, all histories)

Status: machine-checked. No `sorry`, `admit`, `axiom` or `native_decide`.
Result file: `validation/results/round2/P-B4.md`.

**What is modelled.** P-A4's template `K_cow` for **one dataset with snapshots** (B4's scenario: no
clones, no rollback), abstracted to its reclamation-relevant data: each pool block has an id (a
minted Ident, never reused), a birth txg and, once the head stops referencing it, a death txg. A
snapshot is its txg. Every mutating operation is one txg and one FS commit (P-A4 choice 1).

**Lifespan reading of a tree.** For a single dataset, the head's tree at txg `t` is the set of
blocks born at or before `t` and not yet replaced at `t`; a snapshot taken at txg `t` is that set
(`live t`). The head itself is the set of blocks never replaced (`inHead`). This is how the
template's dead-list rules work: `write` replaces the root-to-leaf path (death := now) and frees
the old path blocks born after the latest snapshot (`freeW`); `destroy_snapshot(s)` frees the
blocks of `s` born after the previous snapshot and absent from the next snapshot (or the head)
(`freeSnap`). That the template's structural trees equal these lifespan sets is the dead-list lemma
of P-A4 §3.2, **informal** there and here (the transport); everything below is proved for **all
operation sequences** of the model.

**Operations** (`step N`): `write old k` (fails `NoSpace`, changing nothing, iff `used + k > N`,
checked before freeing, as in the template); `snap`; `destroy t` (fails iff `t` is not a snapshot;
**no space condition**).

**Results.**
* `inv_step`: the invariant `Inv` (ids fresh and distinct, births/deaths ordered, snapshots distinct,
  **no leak**: every allocated block is in the head or a snapshot) is preserved by every operation.
* `snap_stable`, `chain_stable`: a snapshot that survives any sequence of operations keeps exactly
  the same blocks (C1; no block of a surviving snapshot is freed or reused): **whatever the order of
  `destroy(S_old)`, `snapshot(S_new)` and the mutations** (the reclamation/snapshot race).
* `snap_content`: a new snapshot holds exactly the head's blocks at its txg.
* `destroy_exact`: `destroy t` frees exactly the blocks referenced by `t` and by no other root (C4).
* `write_frees_headonly`: a write frees only blocks referenced by the head alone.
* `nospace`: a write that cannot allocate leaves the state unchanged; `destroy_ok`,
  `destroy_sublist`: `destroy` is admitted at any free count (zero included) and allocates nothing.
* `used_exact`: `used = |⋃ reachable|` (no leak, no double count).
* `b4_sys`, `b4_survive`, `b4_crash_snap`, `b4_crash_destroy`: across crashes at every device action,
  interrupted recoveries (any depth) and completions, for **every** backend with `Correct fm M` and
  every failure model: every reached state satisfies `Inv`, surviving snapshots are unchanged, an
  in-flight `snapshot` leaves `S_new` complete or absent (complete once acknowledged), an in-flight
  `destroy` leaves `S_old` complete or absent.
* `cow_footprint`: device level, the shadow-root backend writes only blocks `≤ 2·|s'|` to commit `s'`.
-/

namespace Quintessence.Validation.PB4

open Quintessence.Persistence

structure Blk where
  id : Nat
  birth : Nat
  death : Option Nat
  deriving DecidableEq

/-- `b` is in the tree of the snapshot (or head state) at txg `t`. -/
def live (t : Nat) (b : Blk) : Bool :=
  decide (b.birth ≤ t) && (match b.death with | none => true | some g => decide (t < g))

/-- `b` is in the current head. -/
def inHead (b : Blk) : Bool := b.death.isNone

structure Pool where
  now : Nat
  nxt : Nat
  blks : List Blk
  snaps : List Nat

def maxBelow (t : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => if u < t then max u (maxBelow t us) else maxBelow t us

def minAbove (t : Nat) : List Nat → Option Nat
  | [] => none
  | u :: us =>
    if t < u then (match minAbove t us with | none => some u | some m => some (min u m))
    else minAbove t us

/-- The next root after snapshot `t`: the next snapshot, else the head. -/
def nextLive (s : Pool) (t : Nat) (b : Blk) : Bool :=
  match minAbove t s.snaps with
  | some u => live u b
  | none => inHead b

/-- The template's `freeSnap`: in `t`'s tree, born after the previous snapshot, not in the next root. -/
def freeD (s : Pool) (t : Nat) (b : Blk) : Bool :=
  live t b && decide (maxBelow t s.snaps < b.birth) && !(nextLive s t b)

/-- The dead-list boundary: the latest snapshot's txg (0 if none). -/
def boundary (s : Pool) : Nat := maxBelow (s.now + 1) s.snaps

/-- The write's effect on one block: an old path block (in the head, id in `old`) is freed if born
after the boundary, otherwise it leaves the head at txg `g`. -/
def updW (L g : Nat) (old : List Nat) (b : Blk) : Option Blk :=
  if inHead b && decide (b.id ∈ old) then (if L < b.birth then none else some { b with death := some g })
  else some b

def fresh : Nat → Nat → Nat → List Blk
  | _, 0, _ => []
  | n, k + 1, g => ⟨n, g, none⟩ :: fresh (n + 1) k g

inductive Op where
  | write (old : List Nat) (k : Nat)
  | snap
  | destroy (t : Nat)

def ok (N : Nat) : Op → Pool → Bool
  | .write _ k, s => decide (s.blks.length + k ≤ N)
  | .snap, _ => true
  | .destroy t, s => decide (t ∈ s.snaps)

def step (N : Nat) : Op → Pool → Pool
  | .write old k, s =>
    if s.blks.length + k ≤ N then
      { now := s.now + 1, nxt := s.nxt + k,
        blks := s.blks.filterMap (updW (boundary s) (s.now + 1) old) ++ fresh s.nxt k (s.now + 1),
        snaps := s.snaps }
    else s
  | .snap, s => { s with now := s.now + 1, snaps := s.snaps ++ [s.now + 1] }
  | .destroy t, s =>
    if t ∈ s.snaps then
      { s with now := s.now + 1, blks := s.blks.filter (fun b => !freeD s t b), snaps := s.snaps.erase t }
    else s

/-- Blocks reachable from some root. -/
def reach (s : Pool) (b : Blk) : Bool := inHead b || s.snaps.any (fun u => live u b)

/-- The ids of snapshot `t`'s tree. -/
def memIds (s : Pool) (t : Nat) : List Nat := (s.blks.filter (live t)).map Blk.id

structure Inv (s : Pool) : Prop where
  ids_lt : ∀ b ∈ s.blks, b.id < s.nxt
  ids_nodup : (s.blks.map Blk.id).Nodup
  birth_pos : ∀ b ∈ s.blks, 1 ≤ b.birth
  birth_le : ∀ b ∈ s.blks, b.birth ≤ s.now
  death_ok : ∀ b ∈ s.blks, ∀ g, b.death = some g → b.birth < g ∧ g ≤ s.now
  snaps_le : ∀ u ∈ s.snaps, u ≤ s.now
  snaps_nodup : s.snaps.Nodup
  noLeak : ∀ b ∈ s.blks, inHead b = true ∨ ∃ u ∈ s.snaps, live u b = true

/-! ## Helper lemmas -/

theorem maxBelow_ge (t : Nat) : ∀ (l : List Nat) (u : Nat), u ∈ l → u < t → u ≤ maxBelow t l := by
  intro l
  induction l with
  | nil => intro u h; simp at h
  | cons v l ih =>
    intro u h hu
    simp only [maxBelow]
    rcases List.mem_cons.mp h with rfl | h
    · rw [if_pos hu]; exact Nat.le_max_left _ _
    · have := ih u h hu; split <;> omega

theorem maxBelow_cases (t : Nat) : ∀ l : List Nat, maxBelow t l = 0 ∨ (maxBelow t l ∈ l ∧ maxBelow t l < t) := by
  intro l
  induction l with
  | nil => simp [maxBelow]
  | cons v l ih =>
    simp only [maxBelow]
    split
    · rename_i hv
      rcases ih with h | ⟨h1, h2⟩
      · right; rw [h]; simp; exact hv
      · right
        by_cases hm : v ≤ maxBelow t l
        · rw [Nat.max_eq_right hm]; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rw [Nat.max_eq_left (by omega)]; exact ⟨List.mem_cons_self, hv⟩
    · rcases ih with h | ⟨h1, h2⟩
      · left; exact h
      · right; exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem minAbove_none (t : Nat) : ∀ (l : List Nat), minAbove t l = none → ∀ u ∈ l, ¬ t < u := by
  intro l
  induction l with
  | nil => intro _ u h; simp at h
  | cons w l ih =>
    intro h0 u h1 h2
    simp only [minAbove] at h0
    split at h0
    · split at h0 <;> simp at h0
    · rcases List.mem_cons.mp h1 with rfl | h1
      · contradiction
      · exact ih h0 u h1 h2

theorem minAbove_some (t : Nat) : ∀ (l : List Nat) (m : Nat), minAbove t l = some m →
    m ∈ l ∧ t < m ∧ ∀ u ∈ l, t < u → m ≤ u := by
  intro l
  induction l with
  | nil => intro m h; simp [minAbove] at h
  | cons v l ih =>
    intro m h
    simp only [minAbove] at h
    split at h
    · rename_i hv
      cases hr : minAbove t l with
      | none =>
        rw [hr] at h; simp at h; subst h
        refine ⟨List.mem_cons_self, hv, fun u hu htu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Nat.le_refl _
        · exfalso
          exact minAbove_none t l hr u hu htu
      | some m' =>
        rw [hr] at h; simp at h; subst h
        obtain ⟨h1, h2, h3⟩ := ih m' hr
        refine ⟨?_, by omega, fun u hu htu => ?_⟩
        · by_cases hvm : v ≤ m'
          · rw [Nat.min_eq_left hvm]; exact List.mem_cons_self
          · rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_of_mem _ h1
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact Nat.min_le_left _ _
          · exact Nat.le_trans (Nat.min_le_right _ _) (h3 u hu htu)
    · obtain ⟨h1, h2, h3⟩ := ih m h
      refine ⟨List.mem_cons_of_mem _ h1, h2, fun u hu htu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · rename_i hv; exact absurd htu hv
      · exact h3 u hu htu

theorem live_iff (t : Nat) (b : Blk) :
    live t b = true ↔ b.birth ≤ t ∧ ∀ g, b.death = some g → t < g := by
  unfold live
  cases h : b.death <;> simp

theorem inHead_iff (b : Blk) : inHead b = true ↔ b.death = none := by
  unfold inHead; cases b.death <;> simp

theorem mem_fresh {n k g : Nat} {b : Blk} (h : b ∈ fresh n k g) :
    n ≤ b.id ∧ b.id < n + k ∧ b.birth = g ∧ b.death = none := by
  induction k generalizing n with
  | zero => simp [fresh] at h
  | succ k ih =>
    simp only [fresh, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2, h3, h4⟩ := ih h; exact ⟨by omega, by omega, h3, h4⟩

theorem fresh_nodup (n k g : Nat) : ((fresh n k g).map Blk.id).Nodup := by
  induction k generalizing n with
  | zero => simp [fresh]
  | succ k ih =>
    simp only [fresh, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (n + 1)⟩
    intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    have := mem_fresh hb; omega

/-- An id-preserving `filterMap` keeps the ids as a sublist. -/
theorem filterMap_ids_sublist (f : Blk → Option Blk) (hf : ∀ b b', f b = some b' → b'.id = b.id) :
    ∀ l : List Blk, ((l.filterMap f).map Blk.id).Sublist (l.map Blk.id) := by
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.filterMap_cons]
    cases h : f b with
    | none => simp only; exact List.Sublist.cons _ ih
    | some b' => simp only [List.map_cons]; rw [hf b b' h]; exact List.Sublist.cons_cons _ ih

theorem updW_id {L g : Nat} {old : List Nat} {b b' : Blk} (h : updW L g old b = some b') :
    b'.id = b.id ∧ b'.birth = b.birth := by
  unfold updW at h
  split at h
  · split at h
    · simp at h
    · simp at h; subst h; simp
  · simp at h; subst h; simp

theorem updW_cases {L g : Nat} {old : List Nat} {b b' : Blk} (h : updW L g old b = some b') :
    b' = b ∨ (inHead b = true ∧ b.id ∈ old ∧ b.birth ≤ L ∧ b' = { b with death := some g }) := by
  unfold updW at h
  split at h
  · rename_i hc
    split at h
    · simp at h
    · rename_i hb
      simp at h hc; right; exact ⟨hc.1, hc.2, by omega, h.symm⟩
  · simp at h; left; exact h.symm

theorem updW_none {L g : Nat} {old : List Nat} {b : Blk} (h : updW L g old b = none) :
    inHead b = true ∧ b.id ∈ old ∧ L < b.birth := by
  unfold updW at h
  split at h
  · rename_i hc
    split at h
    · rename_i hb; simp at hc; exact ⟨hc.1, hc.2, hb⟩
    · simp at h
  · simp at h

/-! ## The invariant is preserved -/

theorem inv_write {N : Nat} {s : Pool} {old : List Nat} {k : Nat} (hI : Inv s)
    (hk : s.blks.length + k ≤ N) : Inv (step N (.write old k) s) := by
  simp only [step, hk, if_true]
  have hids : ∀ b' ∈ s.blks.filterMap (updW (boundary s) (s.now + 1) old),
      ∃ b ∈ s.blks, updW (boundary s) (s.now + 1) old b = some b' := by
    intro b' hb'; obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp hb'; exact ⟨b, hb, he⟩
  constructor
  all_goals dsimp only
  · intro b' hb'
    rcases List.mem_append.mp hb' with hb' | hb'
    · obtain ⟨b, hb, he⟩ := hids b' hb'
      have := (updW_id he).1; have := hI.ids_lt b hb; omega
    · have := mem_fresh hb'; omega
  · rw [List.map_append, List.nodup_append]
    refine ⟨List.Nodup.sublist (filterMap_ids_sublist _ (fun b b' h => (updW_id h).1) s.blks) hI.ids_nodup,
      fresh_nodup _ _ _, ?_⟩
    intro a ha c hc
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp ha
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨b, hb, he⟩ := hids b' hb'
    have h1 := (updW_id he).1; have h2 := hI.ids_lt b hb; have h3 := mem_fresh hc'
    omega
  · intro b' hb'
    rcases List.mem_append.mp hb' with hb' | hb'
    · obtain ⟨b, hb, he⟩ := hids b' hb'
      rw [(updW_id he).2]; exact hI.birth_pos b hb
    · rw [(mem_fresh hb').2.2.1]; omega
  · intro b' hb'
    rcases List.mem_append.mp hb' with hb' | hb'
    · obtain ⟨b, hb, he⟩ := hids b' hb'
      rw [(updW_id he).2]; have := hI.birth_le b hb; omega
    · rw [(mem_fresh hb').2.2.1]; exact Nat.le_refl _
  · intro b' hb' g hg
    rcases List.mem_append.mp hb' with hb' | hb'
    · obtain ⟨b, hb, he⟩ := hids b' hb'
      rcases updW_cases he with rfl | ⟨_, _, _, rfl⟩
      · have := hI.death_ok b' hb g hg; omega
      · simp at hg; subst hg; have := hI.birth_le b hb; dsimp only; omega
    · rw [(mem_fresh hb').2.2.2] at hg; simp at hg
  · intro u hu; have := hI.snaps_le u hu; omega
  · exact hI.snaps_nodup
  · intro b' hb'
    rcases List.mem_append.mp hb' with hb' | hb'
    · obtain ⟨b, hb, he⟩ := hids b' hb'
      rcases updW_cases he with rfl | ⟨hh, _, hL, rfl⟩
      · exact hI.noLeak b' hb
      · -- the replaced block stays in the latest snapshot
        right
        have hpos := hI.birth_pos b hb
        rcases maxBelow_cases (s.now + 1) s.snaps with h0 | ⟨hm, hlt⟩
        · exfalso; unfold boundary at hL; omega
        · refine ⟨boundary s, hm, ?_⟩
          rw [live_iff]
          refine ⟨by simpa using hL, fun g hg => ?_⟩
          simp at hg; subst hg; unfold boundary; omega
    · left; rw [inHead_iff]; exact (mem_fresh hb').2.2.2

theorem inv_snap {N : Nat} {s : Pool} (hI : Inv s) : Inv (step N .snap s) := by
  simp only [step]
  constructor
  all_goals dsimp only
  · exact hI.ids_lt
  · exact hI.ids_nodup
  · exact hI.birth_pos
  · intro b hb; have := hI.birth_le b hb; omega
  · intro b hb g hg; have := hI.death_ok b hb g hg; omega
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · have := hI.snaps_le u hu; omega
    · simp at hu; simp [hu]
  · rw [List.nodup_append]
    refine ⟨hI.snaps_nodup, by simp, ?_⟩
    intro a ha c hc; simp at hc; subst hc; have := hI.snaps_le a ha; omega
  · intro b hb
    rcases hI.noLeak b hb with h | ⟨u, hu, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, List.mem_append_left _ hu, hl⟩

/-- Two distinct snapshots `t ≠ t₀`: a block of `t`'s tree is never freed by `destroy t₀`. -/
theorem not_freeD_of_live {s : Pool} {t t₀ : Nat} {b : Blk} (ht : t ∈ s.snaps)
    (hne : t ≠ t₀) (hl : live t b = true) : freeD s t₀ b = false := by
  unfold freeD
  cases h0 : live t₀ b
  · simp
  · simp only [Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt,
      Bool.not_eq_false']
    rw [live_iff] at hl h0
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; exact Nat.le_trans hl.1 (maxBelow_ge t₀ s.snaps t ht hlt)
    · right
      unfold nextLive
      cases hm : minAbove t₀ s.snaps with
      | none => exact absurd hgt (minAbove_none t₀ s.snaps hm t ht)
      | some m =>
        obtain ⟨_, hm2, hm3⟩ := minAbove_some t₀ s.snaps m hm
        have hmt := hm3 t ht hgt
        simp only
        rw [live_iff]
        exact ⟨by omega, fun g hg => by have := hl.2 g hg; omega⟩

theorem inv_destroy {N : Nat} {s : Pool} {t : Nat} (hI : Inv s) (ht : t ∈ s.snaps) :
    Inv (step N (.destroy t) s) := by
  simp only [step, ht, if_true]
  have hsub : (s.blks.filter (fun b => !freeD s t b)).Sublist s.blks := List.filter_sublist
  have hmem : ∀ b ∈ s.blks.filter (fun b => !freeD s t b), b ∈ s.blks := fun b hb => hsub.subset hb
  constructor
  all_goals dsimp only
  · intro b hb; exact hI.ids_lt b (hmem b hb)
  · exact (hsub.map Blk.id).nodup hI.ids_nodup
  · intro b hb; exact hI.birth_pos b (hmem b hb)
  · intro b hb; have := hI.birth_le b (hmem b hb); omega
  · intro b hb g hg; have := hI.death_ok b (hmem b hb) g hg; omega
  · intro u hu
    have := hI.snaps_le u ((List.Nodup.mem_erase_iff hI.snaps_nodup).mp hu).2; omega
  · exact hI.snaps_nodup.erase t
  · intro b hb
    have hb0 := hmem b hb
    have hnf : freeD s t b = false := by simpa using (List.mem_filter.mp hb).2
    rcases hI.noLeak b hb0 with h | ⟨u, hu, hl⟩
    · exact Or.inl h
    · by_cases hut : u = t
      · subst hut
        -- `b` is in `t`; not freed, so it is in the previous snapshot or in the next root
        unfold freeD at hnf
        rw [hl] at hnf
        simp only [Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt,
          Bool.not_eq_false'] at hnf
        rw [live_iff] at hl
        rcases hnf with hp | hn
        · have hpos := hI.birth_pos b hb0
          rcases maxBelow_cases u s.snaps with h0 | ⟨hm, hlt⟩
          · omega
          · cases hd : b.death with
            | none => left; rw [inHead_iff]; exact hd
            | some g =>
              right
              refine ⟨maxBelow u s.snaps, (List.mem_erase_of_ne (by omega)).mpr hm, ?_⟩
              rw [live_iff]
              exact ⟨hp, fun g' hg' => by rw [hd] at hg'; cases hg'; have := hl.2 g hd; omega⟩
        · unfold nextLive at hn
          cases hm : minAbove u s.snaps with
          | none => rw [hm] at hn; exact Or.inl hn
          | some m =>
            rw [hm] at hn
            obtain ⟨hm1, hm2, _⟩ := minAbove_some u s.snaps m hm
            exact Or.inr ⟨m, (List.mem_erase_of_ne (by omega)).mpr hm1, hn⟩
      · exact Or.inr ⟨u, (List.mem_erase_of_ne hut).mpr hu, hl⟩

theorem inv_step {N : Nat} {op : Op} {s : Pool} (hI : Inv s) (hok : ok N op s = true) :
    Inv (step N op s) := by
  cases op with
  | write old k => exact inv_write hI (by simpa [ok] using hok)
  | snap => exact inv_snap hI
  | destroy t => exact inv_destroy hI (by simpa [ok] using hok)

theorem now_mono (N : Nat) (op : Op) (s : Pool) : s.now ≤ (step N op s).now := by
  cases op with
  | write old k => simp only [step]; split <;> simp
  | snap => simp [step]
  | destroy t => simp only [step]; split <;> simp

/-! ## Snapshots are stable: the reclamation/snapshot race -/

theorem filterMap_filter_ids (f : Blk → Option Blk) (p : Blk → Bool) :
    ∀ l : List Blk, (∀ b ∈ l, p b = true → ∃ b', f b = some b' ∧ b'.id = b.id ∧ p b' = true) →
      (∀ b ∈ l, p b = false → ∀ b', f b = some b' → p b' = false) →
      (((l.filterMap f).filter p).map Blk.id) = ((l.filter p).map Blk.id) := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons b l ih =>
    intro h1 h2
    have ih' := ih (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
      (fun b hb => h2 b (List.mem_cons_of_mem _ hb))
    rw [List.filterMap_cons, List.filter_cons]
    cases hp : p b
    · simp only [Bool.false_eq_true, if_false]
      cases hf : f b with
      | none => exact ih'
      | some b' =>
        simp only [List.filter_cons, h2 b List.mem_cons_self hp b' hf, Bool.false_eq_true, if_false]
        exact ih'
    · obtain ⟨b', hf, hid, hp'⟩ := h1 b List.mem_cons_self hp
      rw [hf]; simp only [List.filter_cons, hp', if_true, List.map_cons, hid]
      rw [ih']

/-- **One step.** A snapshot `t` that exists after any admitted operation (and is not the one the
operation creates) existed before, with exactly the same blocks. -/
theorem snap_stable {N : Nat} {op : Op} {s : Pool} {t : Nat} (hI : Inv s)
    (hok : ok N op s = true) (ht : t ∈ (step N op s).snaps) (hle : t ≤ s.now) :
    t ∈ s.snaps ∧ memIds (step N op s) t = memIds s t := by
  cases op with
  | write old k =>
    have hk : s.blks.length + k ≤ N := by simpa [ok] using hok
    simp only [step, hk, if_true] at ht ⊢
    refine ⟨ht, ?_⟩
    unfold memIds
    simp only [List.filter_append, List.map_append]
    have hfr : (fresh s.nxt k (s.now + 1)).filter (live t) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb; have := mem_fresh hb; rw [live_iff]; omega
    rw [hfr, List.map_nil, List.append_nil]
    apply filterMap_filter_ids
    · intro b hb hl
      cases hu : updW (boundary s) (s.now + 1) old b with
      | none =>
        exfalso
        have := updW_none hu
        have h1 := maxBelow_ge (s.now + 1) s.snaps t ht (by omega)
        rw [live_iff] at hl; unfold boundary at this; omega
      | some b' =>
        refine ⟨b', rfl, (updW_id hu).1, ?_⟩
        rcases updW_cases hu with rfl | ⟨_, _, _, rfl⟩
        · exact hl
        · rw [live_iff] at hl ⊢; exact ⟨hl.1, fun g hg => by simp at hg; omega⟩
    · intro b hb hl b' hu
      rcases updW_cases hu with rfl | ⟨hh, _, _, rfl⟩
      · exact hl
      · rw [inHead_iff] at hh
        have : ¬ b.birth ≤ t := by
          intro hc; rw [← Bool.not_eq_true, live_iff] at hl
          exact hl ⟨hc, fun g hg => by rw [hh] at hg; cases hg⟩
        cases hlv : live t { b with death := some (s.now + 1) }
        · rfl
        · rw [live_iff] at hlv; exact absurd hlv.1 this
  | snap =>
    simp only [step] at ht ⊢
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨ht, rfl⟩
    · simp at ht; omega
  | destroy t₀ =>
    have h0 : t₀ ∈ s.snaps := by simpa [ok] using hok
    simp only [step, h0, if_true] at ht ⊢
    obtain ⟨hne, hts⟩ := (List.Nodup.mem_erase_iff hI.snaps_nodup).mp ht
    refine ⟨hts, ?_⟩
    unfold memIds
    simp only
    rw [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro b hb
    cases hl : live t b
    · simp
    · simp [not_freeD_of_live hts hne hl]


/-! ## Any history, exactness, exhaustion -/

/-- The template as a transition system: admitted = the operation does not fail. -/
def T (N : Nat) : TSys where
  State := Pool
  Tx := Op
  Valid := Inv
  Admissible op s := ok N op s = true
  apply := step N

theorem T_preserves (N : Nat) : (T N).Preserves := fun _ _ hv ha => inv_step hv ha

/-- **Any history.** A snapshot that exists at the start and at the end of any sequence of admitted
operations (in any order: destroys of other snapshots, new snapshots, writes) has exactly the same
blocks at the end. Snapshot txgs are never reused, so "exists at both ends" means "was never
destroyed". This covers both orders of B4's race: `S_new` created before or after `destroy(S_old)`
started, with the mutations anywhere. -/
theorem chain_stable {N : Nat} {s s' : (T N).State} {ops : List (T N).Tx} (h : (T N).Chain s ops s') :
    ∀ u, Inv s → u ∈ Pool.snaps s' → u ≤ Pool.now s → u ∈ Pool.snaps s ∧ memIds s' u = memIds s u := by
  induction h with
  | nil => intro u _ hu _; exact ⟨hu, rfl⟩
  | @cons s₁ op _ _ ha _ ih =>
    intro u hI hu hle
    have hI' : Inv (step N op s₁) := inv_step hI ha
    obtain ⟨h1, h2⟩ := ih u hI' hu (Nat.le_trans hle (now_mono N op s₁))
    obtain ⟨h3, h4⟩ := snap_stable hI ha h1 hle
    exact ⟨h3, h2.trans h4⟩

/-- **`S_new`'s content.** A new snapshot holds exactly the head's blocks at its txg; it did not exist
before. -/
theorem snap_content {N : Nat} {s : Pool} (hI : Inv s) :
    memIds (step N .snap s) (s.now + 1) = (s.blks.filter inHead).map Blk.id ∧
      s.now + 1 ∈ (step N .snap s).snaps ∧ s.now + 1 ∉ s.snaps := by
  refine ⟨?_, by simp [step], fun h => by have := hI.snaps_le _ h; omega⟩
  unfold memIds
  simp only [step]
  congr 1
  apply List.filter_congr
  intro b hb
  have h1 := hI.birth_le b hb
  have h2 := hI.death_ok b hb
  unfold live inHead
  cases hd : b.death with
  | none => simp; omega
  | some g => have := (h2 g hd).2; simp; omega

/-- **C4: `destroy t` frees exactly the blocks referenced by `t` and by no other root.** -/
theorem destroy_exact {s : Pool} {t : Nat} {b : Blk} (hI : Inv s) (ht : t ∈ s.snaps)
    (hb : b ∈ s.blks) :
    freeD s t b = true ↔
      (live t b = true ∧ inHead b = false ∧ ∀ u ∈ s.snaps, u ≠ t → live u b = false) := by
  constructor
  · intro hf
    have hf' := hf
    unfold freeD at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hf
    obtain ⟨⟨hl, hp⟩, hn⟩ := hf
    refine ⟨hl, ?_, fun u hu hne => ?_⟩
    · cases hh : inHead b
      · rfl
      · exfalso
        rw [inHead_iff] at hh
        unfold nextLive at hn
        cases hm : minAbove t s.snaps with
        | none => rw [hm] at hn; unfold inHead at hn; rw [hh] at hn; simp at hn
        | some m =>
          rw [hm] at hn
          obtain ⟨_, hm2, _⟩ := minAbove_some t s.snaps m hm
          rw [live_iff] at hl
          have : live m b = true := by
            rw [live_iff]; exact ⟨by omega, fun g hg => by rw [hh] at hg; cases hg⟩
          simp_all
    · cases hlu : live u b
      · rfl
      · rw [not_freeD_of_live hu hne hlu] at hf'; cases hf'
  · rintro ⟨hl, hh, hu⟩
    unfold freeD
    simp only [hl, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    have hl' := (live_iff t b).mp hl
    constructor
    · have hpos := hI.birth_pos b hb
      rcases maxBelow_cases t s.snaps with h0 | ⟨hm, hlt⟩
      · omega
      · apply Nat.lt_of_not_le
        intro hle
        have : live (maxBelow t s.snaps) b = true := by
          rw [live_iff]; exact ⟨hle, fun g hg => by have := hl'.2 g hg; omega⟩
        rw [hu _ hm (by omega)] at this; cases this
    · unfold nextLive
      cases hm : minAbove t s.snaps with
      | none => exact hh
      | some m =>
        obtain ⟨hm1, hm2, _⟩ := minAbove_some t s.snaps m hm
        exact hu m hm1 (by omega)

/-- **A write frees only blocks referenced by the head alone** (old path blocks born after the
latest snapshot). -/
theorem write_frees_headonly {s : Pool} {old : List Nat} {b : Blk} (hI : Inv s) (hb : b ∈ s.blks)
    (h : updW (boundary s) (s.now + 1) old b = none) :
    inHead b = true ∧ ∀ u ∈ s.snaps, live u b = false := by
  obtain ⟨hh, _, hL⟩ := updW_none h
  refine ⟨hh, fun u hu => ?_⟩
  have := maxBelow_ge (s.now + 1) s.snaps u hu (by have := hI.snaps_le u hu; omega)
  unfold boundary at hL
  cases hl : live u b
  · rfl
  · rw [live_iff] at hl; omega

/-- **Exhaustion: `NoSpace` is an atomic failure.** A write that cannot allocate is not admitted and
leaves the state unchanged. -/
theorem nospace {N : Nat} {s : Pool} {old : List Nat} {k : Nat} (h : N < s.blks.length + k) :
    ok N (.write old k) s = false ∧ step N (.write old k) s = s := by
  have : ¬ (s.blks.length + k ≤ N) := by omega
  simp [ok, step, this]

/-- **`destroy` is admitted at any free count**, zero included: its only condition is that the
snapshot exists. -/
theorem destroy_ok (N : Nat) {s : Pool} {t : Nat} (ht : t ∈ s.snaps) : ok N (.destroy t) s = true := by
  simp [ok, ht]

/-- **`destroy` and `snapshot` allocate nothing** (reserve `r = 0` at the pool level). -/
theorem destroy_sublist (N : Nat) (s : Pool) (t : Nat) : (step N (.destroy t) s).blks.Sublist s.blks := by
  simp only [step]; split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem snap_blks (N : Nat) (s : Pool) : (step N .snap s).blks = s.blks := rfl

/-- **Space exactness**: every allocated block is reachable, so `used = |⋃ reachable|` (ids are
distinct, `Inv.ids_nodup`, so nothing is counted twice). -/
theorem used_exact {s : Pool} (hI : Inv s) : (s.blks.filter (reach s)).length = s.blks.length := by
  rw [List.filter_eq_self.mpr]
  intro b hb
  unfold reach
  rcases hI.noLeak b hb with h | ⟨u, hu, hl⟩
  · simp [h]
  · simp only [Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨u, hu, hl⟩

/-- **No reuse.** Every block after a step is an old block or carries an id never used before
(`≥ nxt`); freed ids are never re-allocated. -/
theorem ids_old_or_fresh (N : Nat) (op : Op) (s : Pool) :
    ∀ b ∈ (step N op s).blks, b.id ∈ s.blks.map Blk.id ∨ s.nxt ≤ b.id := by
  intro b hb
  cases op with
  | write old k =>
    simp only [step] at hb
    split at hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨b0, hb0, he⟩ := List.mem_filterMap.mp hb
        left; rw [(updW_id he).1]; exact List.mem_map_of_mem hb0
      · right; exact (mem_fresh hb).1
    · left; exact List.mem_map_of_mem hb
  | snap => left; exact List.mem_map_of_mem hb
  | destroy t => left; exact List.mem_map_of_mem ((destroy_sublist N s t).subset hb)

/-! ## Across crashes, for every admissible backend and every failure model -/

variable {V : Type}

/-- Every configuration a system reaches (commits, crashes at every action, interrupted recoveries,
completions) is a valid pool. -/
theorem b4_sys {N : Nat} {fm : FailureModel V} {M : Mechanism Pool V} (hC : Correct fm M)
    {d₀ : Img V} {s₀ : Pool} (h0c : M.clean d₀) (h0r : M.recover d₀ = some s₀) (hv : Inv s₀)
    {d : Img V} {s : Pool} (h : SysReach (T N) fm M d₀ s₀ d s) : Inv s :=
  sys_valid (T := T N) hC (T_preserves N) h0c h0r hv h

/-- **Surviving snapshots are unchanged across crashes.** From any reached configuration `(d₁, s₁)`,
every later configuration (any commits, crashes, interrupted recoveries) in which snapshot `u`
still exists gives it exactly the blocks it had in `s₁`. -/
theorem b4_survive {N : Nat} {fm : FailureModel V} {M : Mechanism Pool V} (hC : Correct fm M)
    {d₁ : Img V} {s₁ : Pool} (h1c : M.clean d₁) (h1r : M.recover d₁ = some s₁) (hv : Inv s₁)
    {d : Img V} {s : Pool} (h : SysReach (T N) fm M d₁ s₁ d s) {u : Nat} (hu₁ : u ∈ s₁.snaps)
    (hu : u ∈ s.snaps) : memIds s u = memIds s₁ u := by
  obtain ⟨ops, hc⟩ := sys_ack_durable (T := T N) hC h1c h1r h
  exact (chain_stable hc u hv hu (hv.snaps_le u hu₁)).2

/-- **In-flight `snapshot`.** A crash at any action of the snapshot commit, then any interrupted
recoveries and a complete one: `S_new` is absent (pre-state) or present with exactly the head's
blocks; present once acknowledged. -/
theorem b4_crash_snap {N : Nat} {fm : FailureModel V} {M : Mechanism Pool V} (hC : Correct fm M)
    {d img e : Img V} {s : Pool} {k : Nat} {dev : Dev V} (hI : Inv s)
    (hcl : M.clean d) (hd : M.recover d = some s)
    (hcr : CrashAfter fm d (M.prog d (step N .snap s)) k img) (hi : Interrupted fm M img e)
    (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    M.clean dev.dur ∧
      ((M.recover dev.dur = some s ∧ s.now + 1 ∉ s.snaps) ∨
        (M.recover dev.dur = some (step N .snap s) ∧ s.now + 1 ∈ (step N .snap s).snaps ∧
          memIds (step N .snap s) (s.now + 1) = (s.blks.filter inHead).map Blk.id)) ∧
      (M.ackAt d (step N .snap s) ≤ k → M.recover dev.dur = some (step N .snap s)) := by
  obtain ⟨hc, hr, hack⟩ := crash_event hC hcl hd hcr hi hx
  obtain ⟨c1, c2, c3⟩ := snap_content (N := N) hI
  refine ⟨hc, ?_, hack⟩
  rcases hr with h | h
  · exact Or.inl ⟨h, c3⟩
  · exact Or.inr ⟨h, c2, c1⟩

/-- **In-flight `destroy(S_old)`.** `S_old` is present with all its blocks (pre-state) or gone (no
partial presence); gone once acknowledged. -/
theorem b4_crash_destroy {N : Nat} {fm : FailureModel V} {M : Mechanism Pool V} (hC : Correct fm M)
    {d img e : Img V} {s : Pool} {t k : Nat} {dev : Dev V} (hI : Inv s) (ht : t ∈ s.snaps)
    (hcl : M.clean d) (hd : M.recover d = some s)
    (hcr : CrashAfter fm d (M.prog d (step N (.destroy t) s)) k img) (hi : Interrupted fm M img e)
    (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    M.clean dev.dur ∧
      ((M.recover dev.dur = some s ∧ t ∈ s.snaps) ∨
        (M.recover dev.dur = some (step N (.destroy t) s) ∧ t ∉ (step N (.destroy t) s).snaps)) ∧
      (M.ackAt d (step N (.destroy t) s) ≤ k → M.recover dev.dur = some (step N (.destroy t) s)) := by
  obtain ⟨hc, hr, hack⟩ := crash_event hC hcl hd hcr hi hx
  refine ⟨hc, ?_, hack⟩
  rcases hr with h | h
  · exact Or.inl ⟨h, ht⟩
  · refine Or.inr ⟨h, ?_⟩
    simp only [step, ht, if_true]
    exact hI.snaps_nodup.not_mem_erase

/-! ## Device level: the shadow-root backend's footprint -/

def writesOf {W : Type} : List (Act W) → List (Nat × W)
  | [] => []
  | .write a v :: r => (a, v) :: writesOf r
  | .flush :: r => writesOf r

theorem writesOf_append {W : Type} (a b : List (Act W)) : writesOf (a ++ b) = writesOf a ++ writesOf b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [writesOf, ih]

theorem writesOf_epochProg {W : Type} (es : List (List (Nat × W))) : writesOf (epochProg es) = es.flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hw : ∀ e : List (Nat × W), writesOf (wr e) = e := by
      intro e; induction e with
      | nil => rfl
      | cons w e ih2 => simp [wr, writesOf] at ih2 ⊢; exact ih2
    simp only [epochProg, writesOf_append, hw, List.flatten_cons]
    simp [writesOf, ih]

theorem mem_writesAt_bound {B W : Type} (addr : Nat → Nat) (mk : B → W) :
    ∀ (xs : List B) (j : Nat) (w : Nat × W), w ∈ writesAt addr mk j xs →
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

/-- **Shadow-root footprint.** Committing a state of `n` pages writes only blocks `≤ 2n`. With a
format-time capacity of `C` pages the layout is the `2C + 1` blocks `0 .. 2C`; a commit whose
post-state is no larger than its pre-state (a reclamation) always fits where the pre-state did. -/
theorem cow_footprint {B : Type} (d : Img (CBlk B)) (s' : List B) :
    ∀ w ∈ writesOf ((cow (B := B)).prog d s'), w.1 ≤ 2 * s'.length := by
  intro w hw
  change w ∈ writesOf (epochProg (cowEpochs d s')) at hw
  rw [writesOf_epochProg] at hw
  simp only [cowEpochs, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
    List.mem_singleton] at hw
  rcases hw with hw | rfl
  · obtain ⟨i, x, _, hi, rfl⟩ := mem_writesAt_bound _ _ _ 0 w (by simpa [cowPages] using hw)
    simp only [slot]; split <;> omega
  · simp [cowRoot]

#print axioms inv_step
#print axioms snap_stable
#print axioms chain_stable
#print axioms snap_content
#print axioms destroy_exact
#print axioms write_frees_headonly
#print axioms nospace
#print axioms destroy_ok
#print axioms used_exact
#print axioms ids_old_or_fresh
#print axioms b4_sys
#print axioms b4_survive
#print axioms b4_crash_snap
#print axioms b4_crash_destroy
#print axioms cow_footprint

end Quintessence.Validation.PB4
