/-!
# V3-I8: Tiered Retention Composite TRC = HotRing(h) ▷ GFL(b, A, E, Cap) — S-level model

Status: challenge-specific, standalone (does **not** import the C-5 machine, nor V3-I1's file).
No `sorry`, no `native_decide`, no new axiom. See `validation/results/round3/V3-I8.md`.

Declared reuse: the floor-block nesting lemma is re-proved here; its proof uses the same two
core lemmas (`Int.mul_ediv_mul_of_pos`, `Int.ediv_ediv_of_nonneg`) as V3-I1's `blk_nest`, which
was read. No definition or file is imported from V3-I1.

Entries carry a **ghost** `g` (the original value); no operation reads it.

* `blk_nest_pow`, `gfl_path` (**PO2, catch-up**): demoting a hot entry at clock `c` gives exactly
  the interval of a GFL that received it at birth and was ticked along any clock path to `c`.
* `inv_append`, `inv_tick`, `inv_flush` (**PO1**): R1–R5 (and G1–G3 for the cold tier w.r.t.
  birth ticks, interval = block of the ghost) are preserved; failures change nothing.
* `sum_sound` (**PO6**).
* `crash_append_*` (**PO5**, Durable): I8's demotion protocol (cold record, delete hot, new hot,
  ack) with recovery rule (i): every crash point recovers to the pre-state, the pre-state plus the
  one demotion, or the post-state; no id is lost or duplicated.
* `ex_*`: I8's example run, the crash variant and the Volatile variant; `ex_watermark_conflict`:
  the **literal** definition of `durable_watermark` and the sentence "In Durable mode this equals
  `nx − 1`" disagree on the state after `append(1234)` (witness for the result's §0).
-/

namespace Quintessence.Validation.V3.I8

deriving instance DecidableEq for Except

/-! ## Blocks and levels -/

def blk (P v : Int) : Int := v / P * P

theorem blk_le {P : Int} (hP : 0 < P) (v : Int) : blk P v ≤ v :=
  Int.ediv_mul_le v (Int.ne_of_gt hP)

theorem lt_blk_add {P : Int} (hP : 0 < P) (v : Int) : v < blk P v + P := by
  have h := Int.lt_ediv_add_one_mul_self v hP
  unfold blk; rw [Int.add_mul, Int.one_mul] at h; exact h

theorem blk_nest {P m : Int} (hP : 0 < P) (hm : 0 < m) (v : Int) :
    blk (P * m) (blk P v) = blk (P * m) v := by
  unfold blk
  have h1 : v / P * P / (P * m) = v / P / m := by
    rw [Int.mul_comm (v / P) P]; exact Int.mul_ediv_mul_of_pos _ _ hP
  have h2 : v / (P * m) = v / P / m := (Int.ediv_ediv_of_nonneg (Int.le_of_lt hP)).symm
  rw [h1, h2]

def level (A : List Nat) (age : Nat) : Nat := (A.filter (fun a => decide (a ≤ age))).length

theorem level_mono (A : List Nat) {x y : Nat} (h : x ≤ y) : level A x ≤ level A y := by
  unfold level
  induction A with
  | nil => simp
  | cons a A ih =>
      simp only [List.filter_cons]
      by_cases hx : a ≤ x
      · have hy : a ≤ y := Nat.le_trans hx h
        simp [hx, hy]; omega
      · by_cases hy : a ≤ y
        · simp [hx, hy]; omega
        · simp [hx, hy]; omega

def pw (b : Nat) (j : Nat) : Int := (b : Int) ^ j

theorem pw_pos {b : Nat} (hb : 0 < b) : ∀ j, 0 < pw b j
  | 0 => by simp [pw]
  | j + 1 => by
      have ih := pw_pos hb j
      have : pw b (j + 1) = pw b j * (b : Int) := by simp [pw, Int.pow_succ]
      rw [this]; exact Int.mul_pos ih (by omega)

theorem pw_add (b i : Nat) : ∀ k, pw b (i + k) = pw b i * pw b k
  | 0 => by simp [pw]
  | k + 1 => by
      have ih := pw_add b i k
      have e1 : pw b (i + (k + 1)) = pw b (i + k) * (b : Int) := by
        rw [← Nat.add_assoc]; simp [pw, Int.pow_succ]
      have e2 : pw b (k + 1) = pw b k * (b : Int) := by simp [pw, Int.pow_succ]
      rw [e1, e2, ih, Int.mul_assoc]

theorem blk_nest_pow {b : Nat} (hb : 0 < b) {i j : Nat} (h : i ≤ j) (v : Int) :
    blk (pw b j) (blk (pw b i) v) = blk (pw b j) v := by
  have e : pw b j = pw b i * pw b (j - i) := by
    rw [← pw_add]; congr 1; omega
  rw [e]; exact blk_nest (pw_pos hb i) (pw_pos hb (j - i)) v

/-! ## The composite -/

structure Prm where
  h : Nat
  b : Nat
  A : List Nat
  E : Option Nat
  Cap : Option Nat

structure Ent where
  id : Nat
  t : Nat
  lvl : Nat
  lo : Int
  hi : Int
  g : Int
deriving DecidableEq, Repr

structure St where
  c : Nat
  nx : Nat
  hot : List Ent
  cold : List Ent
  lost : List Nat
deriving DecidableEq, Repr

inductive Err | Full | ZeroTick | Unknown | Expunged | Lost
deriving DecidableEq, Repr

/-- GFL coarsening of an entry at clock `c`, from its **stored** interval. -/
def coarsen (p : Prm) (c : Nat) (e : Ent) : Ent :=
  let l := level p.A (c - e.t)
  { e with lvl := l, lo := blk (pw p.b l) e.lo, hi := blk (pw p.b l) e.lo + pw p.b l - 1 }

def alive (p : Prm) (c : Nat) (e : Ent) : Bool :=
  match p.E with
  | none => true
  | some E => decide (c - e.t < E)

def full (p : Prm) (n : Nat) : Bool :=
  match p.Cap with
  | none => false
  | some k => decide (k ≤ n)

def newEnt (S : St) (v : Int) : Ent := ⟨S.nx, S.c, 0, v, v, v⟩

def append (p : Prm) (S : St) (v : Int) : Except Err (St × Nat) :=
  match S.hot with
  | e :: rest =>
      if p.h ≤ S.hot.length then
        if full p S.cold.length then .error .Full
        else .ok ({ S with cold := S.cold ++ [coarsen p S.c e], hot := rest ++ [newEnt S v], nx := S.nx + 1 }, S.nx)
      else .ok ({ S with hot := S.hot ++ [newEnt S v], nx := S.nx + 1 }, S.nx)
  | [] => .ok ({ S with hot := [newEnt S v], nx := S.nx + 1 }, S.nx)

def tick (p : Prm) (S : St) (k : Nat) : Except Err St :=
  if k = 0 then .error .ZeroTick
  else
    let c' := S.c + k
    .ok { S with c := c', hot := S.hot.filter (alive p c'),
                 cold := (S.cold.filter (alive p c')).map (coarsen p c') }

def flush (p : Prm) (S : St) : Except Err St :=
  if S.hot.length > 0 && full p (S.cold.length + S.hot.length - 1) then .error .Full
  else .ok { S with cold := S.cold ++ S.hot.map (coarsen p S.c), hot := [] }

inductive Tier | Hot | Cold
deriving DecidableEq, Repr

def observe (S : St) (n : Nat) : Except Err (Int × Int × Nat × Tier) :=
  if S.nx ≤ n then .error .Unknown
  else if n ∈ S.lost then .error .Lost
  else match S.hot.find? (fun e => e.id == n) with
    | some e => .ok (e.lo, e.hi, 0, .Hot)
    | none => match S.cold.find? (fun e => e.id == n) with
      | some e => .ok (e.lo, e.hi, e.lvl, .Cold)
      | none => .error .Expunged

def inRange (t1 t2 : Nat) (e : Ent) : Bool := decide (t1 ≤ e.t ∧ e.t ≤ t2)

def sumLo (L : List Ent) : Int := (L.map Ent.lo).sum
def sumHi (L : List Ent) : Int := (L.map Ent.hi).sum
def sumG (L : List Ent) : Int := (L.map Ent.g).sum

def sumBounds (S : St) (t1 t2 : Nat) : Int × Int :=
  let L := (S.hot ++ S.cold).filter (inRange t1 t2)
  (sumLo L, sumHi L)

/-- Volatile crash: every hot id becomes Lost. -/
def crashVolatile (S : St) : St := { S with hot := [], lost := S.lost ++ S.hot.map Ent.id }

/-! ## PO2: catch-up correctness -/

theorem getLast_cons_getD (c c0 : Nat) (cs : List Nat) :
    ((c :: cs).getLast?).getD c0 = (cs.getLast?).getD c := by
  simp [List.getLast?_cons]

/-- A GFL entry coarsened (from its stored interval) at every clock of a non-decreasing path
holds the block of its original value at the level of its age at the last clock. -/
theorem gfl_path (p : Prm) (hb : 0 < p.b) : ∀ (cs : List Nat) (x : Ent) (c0 : Nat),
    x.t ≤ c0 → x.lo = blk (pw p.b (level p.A (c0 - x.t))) x.g → (∀ c ∈ cs, c0 ≤ c) →
    cs.Pairwise (· ≤ ·) →
    (cs.foldl (fun y c => coarsen p c y) x).lo = blk (pw p.b (level p.A ((cs.getLast?.getD c0) - x.t))) x.g ∧
    (cs.foldl (fun y c => coarsen p c y) x).t = x.t ∧ (cs.foldl (fun y c => coarsen p c y) x).g = x.g
  | [], x, c0, _, hx, _, _ => ⟨by simpa using hx, rfl, rfl⟩
  | c :: cs, x, c0, ht, hx, hge, hpw => by
      have hc0c : c0 ≤ c := hge c (by simp)
      have hcoarse : (coarsen p c x).lo = blk (pw p.b (level p.A (c - (coarsen p c x).t))) (coarsen p c x).g := by
        simp only [coarsen]; rw [hx, blk_nest_pow hb (level_mono p.A (by omega))]
      have ih := gfl_path p hb cs (coarsen p c x) c (by simp [coarsen]; omega) hcoarse
        (fun d hd => (List.pairwise_cons.1 hpw).1 d hd) (List.pairwise_cons.1 hpw).2
      simp only [List.foldl_cons]
      rw [getLast_cons_getD]
      simpa [coarsen] using ih

/-- **PO2.** Demoting an exact (hot) entry at clock `c` gives the interval of a GFL that received
it at its birth tick and coarsened it along any non-decreasing clock path ending at `c`. -/
theorem catchup (p : Prm) (hb : 0 < p.b) (hA : ∀ a ∈ p.A, 1 ≤ a) (e : Ent) (he : e.lo = e.g)
    (cs : List Nat) (c : Nat) (hne : cs.getLast? = some c) (hge : ∀ d ∈ cs, e.t ≤ d)
    (hpw : cs.Pairwise (· ≤ ·)) :
    (cs.foldl (fun y d => coarsen p d y) e).lo = (coarsen p c e).lo := by
  have h0 : level p.A 0 = 0 := by
    unfold level; rw [List.filter_eq_nil_iff.2]; · rfl
    intro a ha; have := hA a ha; simp; omega
  have hx : e.lo = blk (pw p.b (level p.A (e.t - e.t))) e.g := by
    simp [h0, pw, blk, he]
  have := (gfl_path p hb cs e e.t (Nat.le_refl _) hx hge hpw).1
  rw [this, hne]; simp [coarsen, he]

/-! ## PO1: invariants R1–R5 -/

structure Inv (p : Prm) (S : St) : Prop where
  coldSorted : S.cold.Pairwise (fun a b => a.id < b.id)
  hotSorted : S.hot.Pairwise (fun a b => a.id < b.id)
  suffix : ∀ a ∈ S.cold, ∀ b ∈ S.hot, a.id < b.id
  fresh : ∀ e ∈ S.hot ++ S.cold, e.id < S.nx ∧ e.t ≤ S.c ∧ alive p S.c e = true
  hotCap : S.hot.length ≤ p.h
  hotExact : ∀ e ∈ S.hot, e.lo = e.g ∧ e.hi = e.g ∧ e.lvl = 0
  coldGFL : ∀ e ∈ S.cold, e.lvl = level p.A (S.c - e.t) ∧ e.lo = blk (pw p.b e.lvl) e.g ∧
    e.hi = e.lo + pw p.b e.lvl - 1
  capOk : ∀ k, p.Cap = some k → S.cold.length ≤ k

def wf (p : Prm) : Prop := 0 < p.b ∧ 1 ≤ p.h ∧ ∀ E, p.E = some E → 0 < E

theorem coarsen_exact (p : Prm) (c : Nat) (e : Ent) (he : e.lo = e.g) :
    (coarsen p c e).lvl = level p.A (c - e.t) ∧ (coarsen p c e).lo = blk (pw p.b (coarsen p c e).lvl) e.g ∧
    (coarsen p c e).hi = (coarsen p c e).lo + pw p.b (coarsen p c e).lvl - 1 := by
  simp [coarsen, he]

theorem inv_tick (p : Prm) (hw : wf p) (S S' : St) (k : Nat) (hI : Inv p S) (h : tick p S k = .ok S') :
    Inv p S' := by
  unfold tick at h
  split at h
  · cases h
  · injection h with h; subst h
    constructor
    · rw [List.pairwise_map]; exact hI.coldSorted.filter _
    · exact hI.hotSorted.filter _
    · intro a ha b hb
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      exact hI.suffix a0 (List.mem_filter.1 ha0).1 b (List.mem_filter.1 hb).1
    · intro e he
      rcases List.mem_append.1 he with h1 | h1
      · have hm := List.mem_filter.1 h1
        have := hI.fresh e (List.mem_append_left _ hm.1)
        exact ⟨this.1, by dsimp only; omega, hm.2⟩
      · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 h1
        have hm := List.mem_filter.1 ha0
        have := hI.fresh a0 (List.mem_append_right _ hm.1)
        refine ⟨this.1, by simp [coarsen]; omega, ?_⟩
        exact hm.2
    · exact Nat.le_trans (List.length_filter_le _ _) hI.hotCap
    · intro e he; exact hI.hotExact e (List.mem_filter.1 he).1
    · intro e he
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 he
      have hm := (List.mem_filter.1 ha0).1
      obtain ⟨hl, hlo, _⟩ := hI.coldGFL a0 hm
      have ht := (hI.fresh a0 (List.mem_append_right _ hm)).2.1
      refine ⟨by simp [coarsen], ?_, by simp [coarsen]⟩
      simp only [coarsen]
      rw [hlo, hl, blk_nest_pow hw.1 (level_mono p.A (by omega))]
    · intro j hj
      have := hI.capOk j hj
      simp only [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) this

theorem inv_append (p : Prm) (hw : wf p) (S S' : St) (v : Int) (n : Nat) (hI : Inv p S)
    (h : append p S v = .ok (S', n)) : Inv p S' := by
  have aliveNew : alive p S.c (newEnt S v) = true := by
    unfold alive newEnt; split
    · rfl
    · next E hE => simp; exact hw.2.2 E hE
  unfold append at h
  split at h
  · next e rest hhot =>
    split at h
    · split at h
      · cases h
      · next hlen hfull =>
        injection h with h; injection h with h; subst h
        have hS := hI.hotSorted; rw [hhot] at hS
        have hsuf := hI.suffix; rw [hhot] at hsuf
        have hfr := hI.fresh; rw [hhot] at hfr
        have hex := hI.hotExact; rw [hhot] at hex
        constructor
        · rw [List.pairwise_append]
          refine ⟨hI.coldSorted, by simp, ?_⟩
          intro a ha b hb; simp at hb; subst hb
          simpa [coarsen] using hsuf a ha e (by simp)
        · rw [List.pairwise_append]
          refine ⟨(List.pairwise_cons.1 hS).2, by simp, ?_⟩
          intro a ha b hb; simp at hb; subst hb
          exact (hfr a (by simp [ha])).1
        · intro a ha b hb
          rcases List.mem_append.1 ha with ha | ha
          · rcases List.mem_append.1 hb with hb | hb
            · exact hsuf a ha b (by simp [hb])
            · simp at hb; subst hb; exact (hfr a (by simp [ha])).1
          · simp at ha; subst ha
            rcases List.mem_append.1 hb with hb | hb
            · simpa [coarsen] using (List.pairwise_cons.1 hS).1 b hb
            · simp at hb; subst hb; simpa [coarsen, newEnt] using (hfr e (by simp)).1
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | hx) | (hx | hx)
          · have := hfr x (by simp [hx]); exact ⟨by dsimp only; omega, this.2.1, this.2.2⟩
          · subst hx; exact ⟨by simp [newEnt], by simp [newEnt], aliveNew⟩
          · have := hfr x (by simp [hx]); exact ⟨by dsimp only; omega, this.2.1, this.2.2⟩
          · subst hx; have := hfr e (by simp)
            exact ⟨by simp [coarsen]; omega, by simp [coarsen]; omega, this.2.2⟩
        · have := hI.hotCap; rw [hhot] at this; simp at this ⊢; omega
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hex x (by simp [hx])
          · simp at hx; subst hx; simp [newEnt]
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨a, b, c⟩ := hI.coldGFL x hx; exact ⟨a, b, c⟩
          · simp at hx; subst hx; exact coarsen_exact p S.c e (hex e (by simp)).1
        · intro j hj
          have : full p S.cold.length = false := by simpa using hfull
          unfold full at this; rw [hj] at this; simp at this; simp; omega
    · next hlen =>
      injection h with h; injection h with h; subst h
      have hfr := hI.fresh
      constructor
      · exact hI.coldSorted
      · rw [List.pairwise_append]
        refine ⟨hI.hotSorted, by simp, ?_⟩
        intro a ha b hb; simp at hb; subst hb; exact (hfr a (by simp [ha])).1
      · intro a ha b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hI.suffix a ha b hb
        · simp at hb; subst hb; exact (hfr a (by simp [ha])).1
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | hx) | hx
        · have := hfr x (by simp [hx]); exact ⟨by dsimp only; omega, this.2.1, this.2.2⟩
        · subst hx; exact ⟨by simp [newEnt], by simp [newEnt], aliveNew⟩
        · have := hfr x (by simp [hx]); exact ⟨by dsimp only; omega, this.2.1, this.2.2⟩
      · simp; omega
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hI.hotExact x hx
        · simp at hx; subst hx; simp [newEnt]
      · exact hI.coldGFL
      · exact hI.capOk
  · next hhot =>
    injection h with h; injection h with h; subst h
    have hfr := hI.fresh
    constructor
    · exact hI.coldSorted
    · simp
    · intro a ha b hb; simp at hb; subst hb; exact (hfr a (by simp [ha])).1
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · subst hx; exact ⟨by simp [newEnt], by simp [newEnt], aliveNew⟩
      · have := hfr x (by simp [hx]); exact ⟨by dsimp only; omega, this.2.1, this.2.2⟩
    · simp; exact hw.2.1
    · intro x hx; simp at hx; subst hx; simp [newEnt]
    · exact hI.coldGFL
    · exact hI.capOk

theorem inv_flush (p : Prm) (S S' : St) (hI : Inv p S) (h : flush p S = .ok S') : Inv p S' := by
  unfold flush at h
  split at h
  · cases h
  · next hfull =>
    injection h with h; subst h
    constructor
    · rw [List.pairwise_append, List.pairwise_map]
      refine ⟨hI.coldSorted, hI.hotSorted.imp (fun h => by simpa [coarsen] using h), ?_⟩
      intro a ha b hb
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
      simpa [coarsen] using hI.suffix a ha b0 hb0
    · simp
    · intro a _ b hb; simp at hb
    · intro x hx
      simp only [List.nil_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hI.fresh x (List.mem_append_right _ hx)
      · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hx
        have := hI.fresh b0 (List.mem_append_left _ hb0)
        exact ⟨by simpa [coarsen] using this.1, by simpa [coarsen] using this.2.1,
          this.2.2⟩
    · simp
    · intro x hx; simp at hx
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hI.coldGFL x hx
      · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hx
        exact coarsen_exact p S.c b0 (hI.hotExact b0 hb0).1
    · intro j hj
      have := hI.capOk j hj
      simp only [List.length_append, List.length_map]
      cases hh : S.hot.length with
      | zero => omega
      | succ m =>
        have : full p (S.cold.length + S.hot.length - 1) = false := by
          simp [hh] at hfull; simpa [hh] using hfull
        unfold full at this; rw [hj] at this; simp at this; omega

/-! ## PO6: `sum_bounds` contains the true sum -/

theorem ent_sound (p : Prm) (hw : wf p) (S : St) (hI : Inv p S) :
    ∀ e ∈ S.hot ++ S.cold, e.lo ≤ e.g ∧ e.g ≤ e.hi := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · obtain ⟨h1, h2, _⟩ := hI.hotExact e h; omega
  · obtain ⟨_, h2, h3⟩ := hI.coldGFL e h
    have hp := pw_pos hw.1 e.lvl
    have a := blk_le hp e.g; have b := lt_blk_add hp e.g
    rw [← h2] at a b; omega

theorem sum_le (L : List Ent) (h : ∀ e ∈ L, e.lo ≤ e.g ∧ e.g ≤ e.hi) : sumLo L ≤ sumG L ∧ sumG L ≤ sumHi L := by
  induction L with
  | nil => simp [sumLo, sumG, sumHi]
  | cons e L ih =>
      have he := h e (by simp)
      have := ih (fun x hx => h x (by simp [hx]))
      simp only [sumLo, sumG, sumHi, List.map_cons, List.sum_cons] at this ⊢; omega

theorem sum_sound (p : Prm) (hw : wf p) (S : St) (hI : Inv p S) (t1 t2 : Nat) :
    (sumBounds S t1 t2).1 ≤ sumG ((S.hot ++ S.cold).filter (inRange t1 t2)) ∧
    sumG ((S.hot ++ S.cold).filter (inRange t1 t2)) ≤ (sumBounds S t1 t2).2 :=
  sum_le _ (fun e he => ent_sound p hw S hI e (List.mem_filter.1 he).1)

/-! ## PO5: the demotion protocol under crash (Durable) -/

/-- A durable image: the two tiers' records and the id counter record. -/
structure Img where
  c : Nat
  nx : Nat
  hot : List Ent
  cold : List Ent
deriving DecidableEq

def img (S : St) : Img := ⟨S.c, S.nx, S.hot, S.cold⟩

/-- I8's protocol for `append(v)` with demotion of `e` (hot = e :: rest), after `k` steps:
1 cold record of `e`; 2 delete hot `e`; 3 new hot record (with the id counter); 4 ack. -/
def protoImg (p : Prm) (S : St) (e : Ent) (rest : List Ent) (v : Int) : Nat → Img
  | 0 => img S
  | 1 => ⟨S.c, S.nx, e :: rest, S.cold ++ [coarsen p S.c e]⟩
  | 2 => ⟨S.c, S.nx, rest, S.cold ++ [coarsen p S.c e]⟩
  | _ => ⟨S.c, S.nx + 1, rest ++ [newEnt S v], S.cold ++ [coarsen p S.c e]⟩

/-- Recovery rule (i): drop the hot copy of any id present in both tiers. (Rule (ii), GFL
roll-forward, is the identity here: the clock is unchanged; rule (iii) is Volatile only.) -/
def recover (I : Img) : Img :=
  { I with hot := I.hot.filter (fun e => !(I.cold.any (fun x => x.id == e.id))) }

theorem recover_clean (I : Img) (h : ∀ a ∈ I.cold, ∀ b ∈ I.hot, a.id ≠ b.id) : recover I = I := by
  unfold recover
  congr 1
  apply List.filter_eq_self.2
  intro b hb
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  intro a ha; exact h a ha b hb

theorem crash_append_0 (p : Prm) (S : St) (e : Ent) (rest : List Ent) (v : Int) (hI : Inv p S)
    (hh : S.hot = e :: rest) : recover (protoImg p S e rest v 0) = img S := by
  apply recover_clean
  intro a ha b hb; simp [protoImg, img] at ha hb; exact Nat.ne_of_lt (hI.suffix a ha b hb)

/-- Crash after step 1 or 2: the pre-state plus the one oldest-first demotion. -/
theorem crash_append_12 (p : Prm) (S : St) (e : Ent) (rest : List Ent) (v : Int) (hI : Inv p S)
    (hh : S.hot = e :: rest) (k : Nat) (hk : k = 1 ∨ k = 2) :
    recover (protoImg p S e rest v k) = ⟨S.c, S.nx, rest, S.cold ++ [coarsen p S.c e]⟩ := by
  have hS := hI.hotSorted; rw [hh] at hS
  have hsuf := hI.suffix; rw [hh] at hsuf
  have hrest : rest.filter (fun b => !((S.cold ++ [coarsen p S.c e]).any (fun x => x.id == b.id))) = rest := by
    apply List.filter_eq_self.2
    intro b hb
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq, List.mem_append, List.mem_singleton]
    intro a ha
    rcases ha with ha | ha
    · exact Nat.ne_of_lt (hsuf a ha b (by simp [hb]))
    · subst ha; simpa [coarsen] using Nat.ne_of_lt ((List.pairwise_cons.1 hS).1 b hb)
  rcases hk with rfl | rfl
  · have : ((S.cold ++ [coarsen p S.c e]).any (fun x => x.id == e.id)) = true := by simp [coarsen]
    simp only [recover, protoImg, List.filter_cons, this, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hrest]
  · simp only [recover, protoImg]; rw [hrest]

/-- The post-state of an `append` that demotes. -/
theorem append_demote (p : Prm) (S : St) (e : Ent) (rest : List Ent) (v : Int)
    (hh : S.hot = e :: rest) (hl : p.h ≤ S.hot.length) (hf : full p S.cold.length = false) :
    append p S v = .ok ({ S with cold := S.cold ++ [coarsen p S.c e], hot := rest ++ [newEnt S v], nx := S.nx + 1 }, S.nx) := by
  unfold append; rw [hh] at hl ⊢; simp only [List.length_cons] at hl; simp [hl, hf]

/-- Crash after step 3 (or after the ack): the post-state. -/
theorem crash_append_3 (p : Prm) (S : St) (e : Ent) (rest : List Ent) (v : Int) (hI : Inv p S)
    (hh : S.hot = e :: rest) (k : Nat) (hk : 3 ≤ k) :
    recover (protoImg p S e rest v k) = ⟨S.c, S.nx + 1, rest ++ [newEnt S v], S.cold ++ [coarsen p S.c e]⟩ := by
  have hpk : protoImg p S e rest v k = ⟨S.c, S.nx + 1, rest ++ [newEnt S v], S.cold ++ [coarsen p S.c e]⟩ := by
    match k, hk with
    | k + 3, _ => rfl
  rw [hpk]
  have hS := hI.hotSorted; rw [hh] at hS
  have hsuf := hI.suffix; rw [hh] at hsuf
  have hfr := hI.fresh; rw [hh] at hfr
  apply recover_clean
  intro a ha b hb
  simp only [List.mem_append, List.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Nat.ne_of_lt (hsuf a ha b (by simp [hb]))
  · subst hb; simp only [newEnt]; exact Nat.ne_of_lt (hfr a (by simp [ha])).1
  · subst ha; simpa [coarsen] using Nat.ne_of_lt ((List.pairwise_cons.1 hS).1 b hb)
  · subst ha hb; simpa [coarsen, newEnt] using Nat.ne_of_lt (hfr e (by simp)).1

/-! ## The example run (h = 2, Durable, b = 10, A = (5, 20), E = 50, Cap = ∞) -/

def P0 : Prm := ⟨2, 10, [5, 20], some 50, none⟩
def S0 : St := ⟨0, 0, [], [], []⟩

def okA : Except Err (St × Nat) → St
  | .ok r => r.1
  | .error _ => S0
def okS : Except Err St → St
  | .ok r => r
  | .error _ => S0

def x1 : St := okA (append P0 S0 1234)
def x2 : St := okS (tick P0 x1 30)
def x3 : St := okA (append P0 x2 56)
def x4 : St := okA (append P0 x3 (-7))
def x5 : St := okS (tick P0 x4 20)
def x6 : St := okS (flush P0 x5)

theorem ex_run :
    (append P0 S0 1234).map Prod.snd = .ok 0 ∧
    observe x2 0 = .ok (1234, 1234, 0, .Hot) ∧
    (append P0 x2 56).map Prod.snd = .ok 1 ∧
    (append P0 x3 (-7)).map Prod.snd = .ok 2 := by decide +kernel

theorem ex_run2 :
    observe x4 0 = .ok (1200, 1299, 2, .Cold) ∧
    observe x5 0 = .error .Expunged ∧ observe x5 1 = .ok (56, 56, 0, .Hot) ∧
    observe x5 2 = .ok (-7, -7, 0, .Hot) := by decide +kernel

theorem ex_run3 :
    observe x6 1 = .ok (0, 99, 2, .Cold) ∧ observe x6 2 = .ok (-100, -1, 2, .Cold) ∧
    sumBounds x6 0 50 = (-100, 98) ∧ sumG ((x6.hot ++ x6.cold).filter (inRange 0 50)) = 49 := by decide +kernel

/-- PO4 (non-product witness): `append(−7)` changed `observe(0)` from exact to coarse. -/
theorem ex_nonproduct : observe x3 0 = .ok (1234, 1234, 0, .Hot) ∧ observe x4 0 = .ok (1200, 1299, 2, .Cold) := by
  decide +kernel

/-- The crash variant: crash during `append(−7)` after protocol step 1. -/
theorem ex_crash : recover (protoImg P0 x3 ⟨0, 0, 0, 1234, 1234, 1234⟩ [⟨1, 30, 0, 56, 56, 56⟩] (-7) 1) =
    ⟨30, 2, [⟨1, 30, 0, 56, 56, 56⟩], [⟨0, 0, 2, 1200, 1299, 1234⟩]⟩ := by decide +kernel

/-- After the crash variant, `append(−7)` returns id 2 without demotion. -/
def xr : St := ⟨30, 2, [⟨1, 30, 0, 56, 56, 56⟩], [⟨0, 0, 2, 1200, 1299, 1234⟩], []⟩
theorem ex_crash_next : (append P0 xr (-7)).map (fun r => (r.2, r.1.cold.length)) = .ok (2, 1) := by decide +kernel

/-- The Volatile variant: crash after the third append, no flush. -/
def xv : St := crashVolatile x4
theorem ex_volatile : observe xv 0 = .ok (1200, 1299, 2, .Cold) ∧ observe xv 1 = .error .Lost ∧
    observe xv 2 = .error .Lost := by decide +kernel

/-! ## `durable_watermark`: the literal definition and the Durable-mode sentence -/

/-- Phase of id `n` is cold, expunged (`n < nx`, not live) or "lost-acknowledged". The literal
reading counts Lost ids only if `ackLost`; the example (`= 0`) forces `ackLost = false`. -/
def coveredLit (S : St) (ackLost : Bool) (n : Nat) : Bool :=
  S.cold.any (fun e => e.id == n) ||
    (decide (n < S.nx) && !(S.hot.any (fun e => e.id == n)) && !(S.cold.any (fun e => e.id == n)) &&
      !(decide (n ∈ S.lost))) ||
    (ackLost && decide (n ∈ S.lost))

/-- The largest `d` with every id `≤ d` covered (`-1` if none). -/
def wmLit (S : St) (ackLost : Bool) : Int :=
  ((List.range S.nx).takeWhile (coveredLit S ackLost)).length - 1

theorem ex_watermark_volatile : wmLit xv false = 0 ∧ wmLit xv true = 2 := by decide +kernel

/-- **Inconsistency witness.** Durable mode, after `append(1234)`: the literal definition gives
`-1` (id 0 is Hot), the sentence "In Durable mode this equals `nx − 1`" gives `0`. -/
theorem ex_watermark_conflict : wmLit x1 false = -1 ∧ wmLit x1 true = -1 ∧ (x1.nx : Int) - 1 = 0 := by decide +kernel

end Quintessence.Validation.V3.I8

#print axioms Quintessence.Validation.V3.I8.gfl_path
#print axioms Quintessence.Validation.V3.I8.inv_append
#print axioms Quintessence.Validation.V3.I8.inv_tick
#print axioms Quintessence.Validation.V3.I8.inv_flush
#print axioms Quintessence.Validation.V3.I8.sum_sound
#print axioms Quintessence.Validation.V3.I8.crash_append_12
#print axioms Quintessence.Validation.V3.I8.crash_append_3
#print axioms Quintessence.Validation.V3.I8.ex_run
#print axioms Quintessence.Validation.V3.I8.ex_run3
#print axioms Quintessence.Validation.V3.I8.ex_watermark_conflict
