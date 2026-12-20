import Quintessence.Phase2.Memory
import Quintessence.Persistence.Abstract

/-!
# Phase 2, WP4: bounded memory (paging) and its interaction with durability

Status: machine-checked theorems. Lean 4 core only.

## Model

Logical memory is flat and unbounded: `Nat → V`. Physically it is split into
pages of `P` cells (cell `a` lives at page `a / P`, offset `a % P`). The
physical system `CSys` has

* a **cache** (RAM) of frames `⟨page, data, dirty⟩`, at most `k` of them;
* a **backing store** `disk : Nat → (Nat → V)` (all pages);
* an I/O counter (`io`: misses + write-backs).

On a miss, if the cache is full, an **arbitrary eviction policy**
`pol : CSys V → Nat` (any function of the whole state, so possibly adversarial)
names a victim; if the name is not resident the head frame is used. A dirty
victim is written back. Hits move the frame to the front (so `lru` below is
genuinely least-recently-used).

## Results

* **Refinement (`paging_correct`)**: for every policy and every `k` (even
  `k = 0`), every read/write sequence returns exactly what flat unbounded
  memory returns. Invariant (`Rel`): the logical view equals *cache overlay
  backing store*, and clean frames agree with the store (`Good`).
* **Boundedness (`paging_bounded`)**: for `k ≥ 1` the cache never holds more
  than `k` frames, and every access is served from a resident frame
  (`fetch_resident`). So the whole logical memory need not reside in RAM.
* **Clients (`client_same`)**: any deterministic controller (Mealy machine)
  driving memory through reads and writes, viewed as a WP1 memory machine, has
  the same behaviour over paged memory as over flat memory. This covers any
  memory machine implemented over flat memory (the controller state holds the
  program counter and registers).
* **Durability interaction.** `steal_forced`: with `k = 1`, *every* policy
  writes back an uncommitted dirty page during a two-page update, so after a
  crash the durable store is neither the pre- nor the post-state
  (`steal_breaks_atomicity`): without a log, write-back of uncommitted data
  breaks atomicity. With the **WAL rule** (a page may be written back only
  after a durable before-image record for it), undo recovery returns exactly
  the pre-state before commit and the post-state after a forced commit:
  `wal_recover`, and F-010's abstract contract `AbsContract` (atomic +
  acknowledged-durable) holds (`wal_contract`). Dropping the rule breaks
  `AbsAtomic` (`nowal_not_atomic`). This is the steal/force corner of
  Haerder–Reuter (1983) and the WAL rule of ARIES (Mohan et al., 1992)
  [cited, not verified here].
* **Cost (computational, not representational).** `io` counts misses +
  write-backs. Machine-checked *instances* (`lru_scan_k2`, `lru_scan_k3`):
  a cyclic scan over `k + 1` pages under LRU misses on every access; under
  MRU the same scan costs less (`mru_scan_k2`) while returning identical
  values (`semantics_same_cost_differs`). The general bounds of the
  external-memory model (Aggarwal–Vitter 1988) and LRU's `k`-competitiveness
  (Sleator–Tarjan 1985) are **cited, not proved**.
-/

namespace Quintessence.Phase2.Paging

/-- Point update of a function. -/
def setF {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

theorem setF_apply {α : Type} (f : Nat → α) (i : Nat) (x : α) (j : Nat) :
    setF f i x j = if j = i then x else f j := rfl

variable {V : Type}

/-- A cache frame: page number, page contents, dirty bit. -/
structure Frame (V : Type) where
  pn : Nat
  data : Nat → V
  dirty : Bool

/-- The physical system: cache (RAM), backing store, I/O count. -/
structure CSys (V : Type) where
  cache : List (Frame V)
  disk : Nat → Nat → V
  io : Nat

/-- First frame holding page `p`. -/
def look : List (Frame V) → Nat → Option (Frame V)
  | [], _ => none
  | f :: fs, p => if f.pn = p then some f else look fs p

theorem look_cons (f : Frame V) (fs : List (Frame V)) (p : Nat) :
    look (f :: fs) p = if f.pn = p then some f else look fs p := rfl

theorem look_pn {c : List (Frame V)} {p : Nat} {f : Frame V} (h : look c p = some f) :
    f.pn = p := by
  induction c with
  | nil => simp [look] at h
  | cons g gs ih =>
    by_cases hg : g.pn = p
    · rw [look_cons, ite_eq_left hg] at h; cases h; exact hg
    · rw [look_cons, ite_eq_right hg] at h; exact ih h

/-- Remove every frame of page `q`. -/
def drop (q : Nat) (c : List (Frame V)) : List (Frame V) := c.filter (fun g => decide (g.pn ≠ q))

theorem drop_cons_eq {q : Nat} {g : Frame V} {gs : List (Frame V)} (hg : g.pn = q) :
    drop q (g :: gs) = drop q gs := by simp [drop, hg]

theorem drop_cons_ne {q : Nat} {g : Frame V} {gs : List (Frame V)} (hg : g.pn ≠ q) :
    drop q (g :: gs) = g :: drop q gs := by simp [drop, hg]

theorem look_drop_ne {q p : Nat} (hqp : q ≠ p) (c : List (Frame V)) :
    look (drop q c) p = look c p := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    by_cases hg : g.pn = q
    · rw [drop_cons_eq hg, ih, look_cons, ite_eq_right (by rw [hg]; exact hqp)]
    · rw [drop_cons_ne hg, look_cons, look_cons, ih]

theorem look_drop_self (q : Nat) (c : List (Frame V)) : look (drop q c) q = none := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    by_cases hg : g.pn = q
    · rw [drop_cons_eq hg, ih]
    · rw [drop_cons_ne hg, look_cons, ite_eq_right hg, ih]

theorem length_drop_lt {q : Nat} {f : Frame V} {c : List (Frame V)} (h : look c q = some f) :
    (drop q c).length < c.length := by
  induction c with
  | nil => simp [look] at h
  | cons g gs ih =>
    by_cases hg : g.pn = q
    · rw [drop_cons_eq hg]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · rw [drop_cons_ne hg]
      rw [look_cons, ite_eq_right hg] at h
      exact Nat.succ_lt_succ (ih h)

/-- Update the first frame of page `p`. -/
def updFirst (g : Frame V → Frame V) : List (Frame V) → Nat → List (Frame V)
  | [], _ => []
  | f :: fs, p => if f.pn = p then g f :: fs else f :: updFirst g fs p

theorem updFirst_cons (g : Frame V → Frame V) (f : Frame V) (fs : List (Frame V)) (p : Nat) :
    updFirst g (f :: fs) p = if f.pn = p then g f :: fs else f :: updFirst g fs p := rfl

theorem look_updFirst_same {g : Frame V → Frame V} (hg : ∀ f, (g f).pn = f.pn)
    (c : List (Frame V)) (p : Nat) : look (updFirst g c p) p = (look c p).map g := by
  induction c with
  | nil => rfl
  | cons f fs ih =>
    rw [updFirst_cons]
    by_cases hf : f.pn = p
    · rw [ite_eq_left hf, look_cons, ite_eq_left (by rw [hg]; exact hf), look_cons, ite_eq_left hf]; rfl
    · rw [ite_eq_right hf, look_cons, ite_eq_right hf, ih, look_cons, ite_eq_right hf]

theorem look_updFirst_ne {g : Frame V → Frame V} (hg : ∀ f, (g f).pn = f.pn)
    (c : List (Frame V)) {p q : Nat} (hq : q ≠ p) : look (updFirst g c p) q = look c q := by
  induction c with
  | nil => rfl
  | cons f fs ih =>
    rw [updFirst_cons]
    by_cases hf : f.pn = p
    · rw [ite_eq_left hf, look_cons, ite_eq_right (by rw [hg, hf]; exact Ne.symm hq), look_cons,
        ite_eq_right (by rw [hf]; exact Ne.symm hq)]
    · rw [ite_eq_right hf, look_cons, look_cons, ih]

theorem length_updFirst (g : Frame V → Frame V) (c : List (Frame V)) (p : Nat) :
    (updFirst g c p).length = c.length := by
  induction c with
  | nil => rfl
  | cons f fs ih =>
    rw [updFirst_cons]
    by_cases hf : f.pn = p
    · rw [ite_eq_left hf]; rfl
    · rw [ite_eq_right hf]; exact congrArg (· + 1) ih

/-! ## Logical view and the overlay invariant -/

/-- The logical contents of page `p`: the cached frame if resident, else the
backing store (cache overlay store). -/
def pageView (st : CSys V) (p : Nat) : Nat → V :=
  match look st.cache p with
  | some f => f.data
  | none => st.disk p

theorem pageView_some {st : CSys V} {p : Nat} {f : Frame V} (h : look st.cache p = some f) :
    pageView st p = f.data := by simp [pageView, h]

theorem pageView_none {st : CSys V} {p : Nat} (h : look st.cache p = none) :
    pageView st p = st.disk p := by simp [pageView, h]

theorem pageView_eq {st st' : CSys V} {p : Nat} (hl : look st'.cache p = look st.cache p)
    (hd : st'.disk p = st.disk p) : pageView st' p = pageView st p := by
  simp only [pageView, hl, hd]

/-- Clean resident frames agree with the backing store. -/
def Good (st : CSys V) : Prop :=
  ∀ p f, look st.cache p = some f → f.dirty = false → st.disk p = f.data

/-! ## Eviction (with write-back of dirty pages) -/

def evictF (st : CSys V) (q : Nat) (f : Frame V) : CSys V :=
  ⟨drop q st.cache, if f.dirty then setF st.disk q f.data else st.disk,
    if f.dirty then st.io + 1 else st.io⟩

/-- Evict page `q` (no-op if not resident); a dirty frame is written back. -/
def evict (st : CSys V) (q : Nat) : CSys V :=
  match look st.cache q with
  | none => st
  | some f => evictF st q f

theorem evict_some {st : CSys V} {q : Nat} {f : Frame V} (h : look st.cache q = some f) :
    evict st q = evictF st q f := by simp [evict, h]

theorem evict_none {st : CSys V} {q : Nat} (h : look st.cache q = none) : evict st q = st := by
  simp [evict, h]

theorem evictF_view {st : CSys V} {q : Nat} {f : Frame V} (hG : Good st)
    (h : look st.cache q = some f) : pageView (evictF st q f) = pageView st := by
  funext p
  by_cases hpq : p = q
  · subst hpq
    rw [pageView_none (st := evictF st p f) (look_drop_self p st.cache), pageView_some h]
    show (if f.dirty then setF st.disk p f.data else st.disk) p = f.data
    cases hd : f.dirty
    · simp only [Bool.false_eq_true, ite_false]; exact hG p f h hd
    · simp [setF]
  · apply pageView_eq (look_drop_ne (Ne.symm hpq) st.cache)
    show (if f.dirty then setF st.disk q f.data else st.disk) p = st.disk p
    cases f.dirty <;> simp [setF, hpq]

theorem evictF_good {st : CSys V} {q : Nat} {f : Frame V} (hG : Good st) :
    Good (evictF st q f) := by
  intro p g hg hdg
  have hpq : p ≠ q := by
    intro e; subst e
    have h' : look (drop p st.cache) p = some g := hg
    rw [look_drop_self] at h'; cases h'
  have hg' : look st.cache p = some g := by
    have h' : look (drop q st.cache) p = some g := hg
    rw [look_drop_ne (Ne.symm hpq)] at h'; exact h'
  show (if f.dirty then setF st.disk q f.data else st.disk) p = g.data
  cases f.dirty
  · exact hG p g hg' hdg
  · simp only [ite_true, setF, hpq, ite_false]; exact hG p g hg' hdg

theorem evict_view {st : CSys V} (q : Nat) (hG : Good st) : pageView (evict st q) = pageView st := by
  cases h : look st.cache q with
  | none => rw [evict_none h]
  | some f => rw [evict_some h]; exact evictF_view hG h

theorem evict_good {st : CSys V} (q : Nat) (hG : Good st) : Good (evict st q) := by
  cases h : look st.cache q with
  | none => rw [evict_none h]; exact hG
  | some f => rw [evict_some h]; exact evictF_good hG

theorem look_evict_none {st : CSys V} {p : Nat} (q : Nat) (h0 : look st.cache p = none) :
    look (evict st q).cache p = none := by
  cases hq : look st.cache q with
  | none => rw [evict_none hq]; exact h0
  | some f =>
    rw [evict_some hq]
    show look (drop q st.cache) p = none
    by_cases hpq : p = q
    · subst hpq; exact look_drop_self p st.cache
    · rw [look_drop_ne (Ne.symm hpq)]; exact h0

/-! ## Eviction policy, fetch, write -/

/-- The victim: the policy's choice if resident, else the head frame. -/
def victim (pol : CSys V → Nat) (st : CSys V) : Nat :=
  if (look st.cache (pol st)).isSome then pol st
  else match st.cache with
    | [] => 0
    | f :: _ => f.pn

theorem victim_resident (pol : CSys V → Nat) {st : CSys V} (hne : st.cache ≠ []) :
    ∃ f, look st.cache (victim pol st) = some f := by
  unfold victim
  split
  · next h => exact Option.isSome_iff_exists.mp h
  · obtain ⟨f, fs, hc⟩ : ∃ f fs, st.cache = f :: fs := by
      cases hcc : st.cache with
      | nil => exact absurd hcc hne
      | cons f fs => exact ⟨f, fs, rfl⟩
    rw [hc]
    exact ⟨f, by simp [look]⟩

/-- Make room for one more frame if the cache is full. -/
def makeRoom (k : Nat) (pol : CSys V → Nat) (st : CSys V) : CSys V :=
  if k ≤ st.cache.length then evict st (victim pol st) else st

/-- Load page `p` from the store as a clean frame (one I/O). -/
def load (st : CSys V) (p : Nat) : CSys V :=
  ⟨⟨p, st.disk p, false⟩ :: st.cache, st.disk, st.io + 1⟩

/-- Move a resident frame to the front (recency order). -/
def touch (st : CSys V) (p : Nat) (f : Frame V) : CSys V :=
  ⟨f :: drop p st.cache, st.disk, st.io⟩

/-- Make page `p` resident: a hit moves it to the front; a miss evicts if
needed and loads it. -/
def fetch (k : Nat) (pol : CSys V → Nat) (st : CSys V) (p : Nat) : CSys V :=
  match look st.cache p with
  | some f => touch st p f
  | none => load (makeRoom k pol st) p

theorem fetch_hit {k : Nat} {pol : CSys V → Nat} {st : CSys V} {p : Nat} {f : Frame V}
    (h : look st.cache p = some f) : fetch k pol st p = touch st p f := by simp [fetch, h]

theorem fetch_miss {k : Nat} {pol : CSys V → Nat} {st : CSys V} {p : Nat}
    (h : look st.cache p = none) : fetch k pol st p = load (makeRoom k pol st) p := by
  simp [fetch, h]

theorem look_touch {st : CSys V} {p : Nat} {f : Frame V} (h : look st.cache p = some f)
    (p' : Nat) : look (touch st p f).cache p' = look st.cache p' := by
  show look (f :: drop p st.cache) p' = _
  rw [look_cons]
  by_cases hp : p' = p
  · subst hp; rw [ite_eq_left (look_pn h), h]
  · rw [ite_eq_right (fun e => hp (by rw [← e, look_pn h]))]
    exact look_drop_ne (Ne.symm hp) st.cache

theorem look_load_self (st : CSys V) (p : Nat) :
    look (load st p).cache p = some ⟨p, st.disk p, false⟩ := by
  show look (⟨p, st.disk p, false⟩ :: st.cache) p = _
  rw [look_cons, ite_eq_left rfl]

theorem look_load_ne (st : CSys V) {p p' : Nat} (hp : p' ≠ p) :
    look (load st p).cache p' = look st.cache p' := by
  show look (⟨p, st.disk p, false⟩ :: st.cache) p' = _
  rw [look_cons, ite_eq_right (Ne.symm hp)]

theorem load_view {st : CSys V} {p : Nat} (h0 : look st.cache p = none) :
    pageView (load st p) = pageView st := by
  funext p'
  by_cases hp : p' = p
  · subst hp; rw [pageView_some (look_load_self st p'), pageView_none h0]
  · exact pageView_eq (look_load_ne st hp) rfl

theorem load_good {st : CSys V} (p : Nat) (hG : Good st) : Good (load st p) := by
  intro p' g hg hd
  by_cases hp : p' = p
  · subst hp; rw [look_load_self] at hg; cases hg; rfl
  · rw [look_load_ne st hp] at hg; exact hG _ _ hg hd

theorem makeRoom_view {k : Nat} {pol : CSys V → Nat} {st : CSys V} (hG : Good st) :
    pageView (makeRoom k pol st) = pageView st := by
  unfold makeRoom; split
  · exact evict_view _ hG
  · rfl

theorem makeRoom_good {k : Nat} {pol : CSys V → Nat} {st : CSys V} (hG : Good st) :
    Good (makeRoom k pol st) := by
  unfold makeRoom; split
  · exact evict_good _ hG
  · exact hG

theorem makeRoom_none {k : Nat} {pol : CSys V → Nat} {st : CSys V} {p : Nat}
    (h0 : look st.cache p = none) : look (makeRoom k pol st).cache p = none := by
  unfold makeRoom; split
  · exact look_evict_none _ h0
  · exact h0

theorem makeRoom_len {k : Nat} (pol : CSys V → Nat) {st : CSys V} (hk : 1 ≤ k)
    (hle : st.cache.length ≤ k) : (makeRoom k pol st).cache.length < k := by
  unfold makeRoom; split
  · next hkl =>
    have hne : st.cache ≠ [] := by
      intro e; rw [e] at hkl; simp at hkl; omega
    obtain ⟨f, hf⟩ := victim_resident pol hne
    rw [evict_some hf]
    have := length_drop_lt hf
    show (drop _ st.cache).length < k
    omega
  · next hkl => omega

theorem fetch_view {k : Nat} {pol : CSys V → Nat} {st : CSys V} (p : Nat) (hG : Good st) :
    pageView (fetch k pol st p) = pageView st := by
  cases h : look st.cache p with
  | some f =>
    rw [fetch_hit h]; funext p'; exact pageView_eq (look_touch h p') rfl
  | none => rw [fetch_miss h, load_view (makeRoom_none h), makeRoom_view hG]

theorem fetch_good {k : Nat} {pol : CSys V → Nat} {st : CSys V} (p : Nat) (hG : Good st) :
    Good (fetch k pol st p) := by
  cases h : look st.cache p with
  | some f =>
    rw [fetch_hit h]; intro p' g hg hd; rw [look_touch h] at hg; exact hG p' g hg hd
  | none => rw [fetch_miss h]; exact load_good p (makeRoom_good hG)

/-- After a fetch, the page is resident: every access is served from RAM. -/
theorem fetch_resident (k : Nat) (pol : CSys V → Nat) (st : CSys V) (p : Nat) :
    ∃ f, look (fetch k pol st p).cache p = some f := by
  cases h : look st.cache p with
  | some f => rw [fetch_hit h]; exact ⟨f, by rw [look_touch h]; exact h⟩
  | none => rw [fetch_miss h]; exact ⟨_, look_load_self _ p⟩

theorem fetch_len {k : Nat} (pol : CSys V → Nat) {st : CSys V} (p : Nat) (hk : 1 ≤ k)
    (hle : st.cache.length ≤ k) : (fetch k pol st p).cache.length ≤ k := by
  cases h : look st.cache p with
  | some f =>
    rw [fetch_hit h]
    have := length_drop_lt h
    show (drop p st.cache).length + 1 ≤ k
    omega
  | none =>
    rw [fetch_miss h]
    have := makeRoom_len pol hk hle
    show (makeRoom k pol st).cache.length + 1 ≤ k
    omega

/-- Write offset `o` of a frame (marks it dirty). -/
def wrFrame (o : Nat) (v : V) (f : Frame V) : Frame V := ⟨f.pn, setF f.data o v, true⟩

/-- Write offset `o` of resident page `p` in the cache. -/
def wr (st : CSys V) (p o : Nat) (v : V) : CSys V :=
  ⟨updFirst (wrFrame o v) st.cache p, st.disk, st.io⟩

theorem wr_view_same {st : CSys V} {p : Nat} {f : Frame V} (h : look st.cache p = some f)
    (o : Nat) (v : V) : pageView (wr st p o v) p = setF (pageView st p) o v := by
  have hl : look (wr st p o v).cache p = some (wrFrame o v f) := by
    show look (updFirst (wrFrame o v) st.cache p) p = _
    rw [look_updFirst_same (g := wrFrame o v) (fun _ => rfl), h]; rfl
  rw [pageView_some hl, pageView_some h]; rfl

theorem wr_view_ne (st : CSys V) {p p' : Nat} (hp : p' ≠ p) (o : Nat) (v : V) :
    pageView (wr st p o v) p' = pageView st p' :=
  pageView_eq (look_updFirst_ne (g := wrFrame o v) (fun _ => rfl) st.cache hp) rfl

theorem wr_good {st : CSys V} {p : Nat} {f : Frame V} (hG : Good st)
    (h : look st.cache p = some f) (o : Nat) (v : V) : Good (wr st p o v) := by
  intro p' g hg hd
  by_cases hp : p' = p
  · subst hp
    have h' : look (updFirst (wrFrame o v) st.cache p') p' = some g := hg
    rw [look_updFirst_same (g := wrFrame o v) (fun _ => rfl), h] at h'
    cases h'; cases hd
  · have h' : look (updFirst (wrFrame o v) st.cache p) p' = some g := hg
    rw [look_updFirst_ne (g := wrFrame o v) (fun _ => rfl) _ hp] at h'
    exact hG p' g h' hd

/-! ## Operations, flat memory, refinement -/

/-- Memory operations on cells. -/
inductive MOp (V : Type) where
  | read (a : Nat)
  | write (a : Nat) (v : V)

/-- Flat unbounded memory: the specification. -/
def fStep : MOp V → (Nat → V) → Option V × (Nat → V)
  | .read a, m => (some (m a), m)
  | .write a v, m => (none, setF m a v)

/-- Paged memory with `k` frames, page size `P`, eviction policy `pol`. -/
def cStep (P k : Nat) (pol : CSys V → Nat) : MOp V → CSys V → Option V × CSys V
  | .read a, st => (some (pageView (fetch k pol st (a / P)) (a / P) (a % P)), fetch k pol st (a / P))
  | .write a v, st => (none, wr (fetch k pol st (a / P)) (a / P) (a % P) v)

def fRun : List (MOp V) → (Nat → V) → List (Option V)
  | [], _ => []
  | o :: os, m => (fStep o m).1 :: fRun os (fStep o m).2

def cRun (P k : Nat) (pol : CSys V → Nat) : List (MOp V) → CSys V → List (Option V)
  | [], _ => []
  | o :: os, st => (cStep P k pol o st).1 :: cRun P k pol os (cStep P k pol o st).2

def cFinal (P k : Nat) (pol : CSys V → Nat) : List (MOp V) → CSys V → CSys V
  | [], st => st
  | o :: os, st => cFinal P k pol os (cStep P k pol o st).2

/-- Initial paged system: empty cache, the store holds the initial memory. -/
def initC (P : Nat) (m : Nat → V) : CSys V := ⟨[], fun p o => m (p * P + o), 0⟩

/-- The refinement relation: overlay invariant plus logical view = flat memory. -/
def Rel (P : Nat) (st : CSys V) (m : Nat → V) : Prop :=
  Good st ∧ ∀ a, pageView st (a / P) (a % P) = m a

theorem addr_eq {P a b : Nat} (h1 : b / P = a / P) (h2 : b % P = a % P) : b = a := by
  rw [← Nat.div_add_mod b P, ← Nat.div_add_mod a P, h1, h2]

theorem rel_init (P : Nat) (m : Nat → V) : Rel P (initC P m) m := by
  refine ⟨fun p f h => by simp [initC, look] at h, fun a => ?_⟩
  show m (a / P * P + a % P) = m a
  rw [Nat.div_add_mod']

/-- One step of paged memory simulates one step of flat memory. -/
theorem step_rel {P k : Nat} {pol : CSys V → Nat} {st : CSys V} {m : Nat → V}
    (hR : Rel P st m) (o : MOp V) :
    (cStep P k pol o st).1 = (fStep o m).1 ∧ Rel P (cStep P k pol o st).2 (fStep o m).2 := by
  cases o with
  | read a =>
    refine ⟨?_, fetch_good _ hR.1, ?_⟩
    · show some (pageView (fetch k pol st (a / P)) (a / P) (a % P)) = some (m a)
      rw [fetch_view _ hR.1, hR.2 a]
    · intro b
      show pageView (fetch k pol st (a / P)) (b / P) (b % P) = m b
      rw [fetch_view _ hR.1]; exact hR.2 b
  | write a v =>
    obtain ⟨f, hf⟩ := fetch_resident k pol st (a / P)
    refine ⟨rfl, wr_good (fetch_good _ hR.1) hf _ _, ?_⟩
    intro b
    show pageView (wr (fetch k pol st (a / P)) (a / P) (a % P) v) (b / P) (b % P) = setF m a v b
    by_cases hb : b / P = a / P
    · rw [hb, wr_view_same hf, fetch_view _ hR.1, setF_apply, setF_apply]
      by_cases hm : b % P = a % P
      · rw [ite_eq_left hm, ite_eq_left (addr_eq hb hm)]
      · rw [ite_eq_right hm, ite_eq_right (fun e => hm (by rw [e])), ← hb, hR.2 b]
    · rw [wr_view_ne _ hb, fetch_view _ hR.1, hR.2 b, setF_apply,
        ite_eq_right (fun e => hb (by rw [e]))]

theorem run_rel {P k : Nat} {pol : CSys V → Nat} :
    ∀ (ops : List (MOp V)) (st : CSys V) (m : Nat → V), Rel P st m →
      cRun P k pol ops st = fRun ops m := by
  intro ops
  induction ops with
  | nil => intro _ _ _; rfl
  | cons o os ih =>
    intro st m hR
    have h := step_rel (k := k) (pol := pol) hR o
    show (cStep P k pol o st).1 :: cRun P k pol os (cStep P k pol o st).2 =
      (fStep o m).1 :: fRun os (fStep o m).2
    rw [h.1, ih _ _ h.2]

/-- **Refinement (WP4 main theorem, semantics).** For every eviction policy
(any function of the whole state, possibly adversarial), every number of
frames `k`, every page size `P` and every initial memory, every sequence of
reads and writes returns exactly the values flat unbounded memory returns. -/
theorem paging_correct (P k : Nat) (pol : CSys V → Nat) (m : Nat → V) (ops : List (MOp V)) :
    cRun P k pol ops (initC P m) = fRun ops m :=
  run_rel ops _ _ (rel_init P m)

theorem cap_step {P k : Nat} (pol : CSys V → Nat) (hk : 1 ≤ k) {st : CSys V}
    (hle : st.cache.length ≤ k) (o : MOp V) : (cStep P k pol o st).2.cache.length ≤ k := by
  cases o with
  | read a => exact fetch_len pol _ hk hle
  | write a v =>
    show (updFirst _ (fetch k pol st (a / P)).cache _).length ≤ k
    rw [length_updFirst]; exact fetch_len pol _ hk hle

theorem cap_run {P k : Nat} (pol : CSys V → Nat) (hk : 1 ≤ k) :
    ∀ (ops : List (MOp V)) (st : CSys V), st.cache.length ≤ k →
      (cFinal P k pol ops st).cache.length ≤ k := by
  intro ops
  induction ops with
  | nil => intro st h; exact h
  | cons o os ih => intro st h; exact ih _ (cap_step pol hk h o)

/-- **Boundedness.** With `k ≥ 1`, after any operation sequence (hence at
every intermediate point) at most `k` pages are resident. -/
theorem paging_bounded (P : Nat) {k : Nat} (pol : CSys V → Nat) (hk : 1 ≤ k) (m : Nat → V)
    (ops : List (MOp V)) : (cFinal P k pol ops (initC P m)).cache.length ≤ k :=
  cap_run pol hk ops _ (Nat.zero_le _)

/-! ## Clients: memory machines implemented over memory -/

/-- A deterministic controller (Mealy machine) that drives memory: on input
`i` in state `q` it issues `act q i`, then moves to `upd q i r` where `r` is
the response. Any memory machine implemented over flat memory has this form
(the controller state holds the program counter and registers; a multi-step
operation is a sequence of inputs). -/
structure Client (V I O : Type) where
  Q : Type
  q0 : Q
  act : Q → I → MOp V
  upd : Q → I → Option V → Q
  out : Q → O

namespace Client

variable {I O : Type}

/-- The client over flat memory, as a WP1 memory machine. -/
def flatM (C : Client V I O) (m0 : Nat → V) : MemM where
  State := C.Q × (Nat → V)
  Op := I
  Obs := O
  step i s := (C.upd s.1 i (fStep (C.act s.1 i) s.2).1, (fStep (C.act s.1 i) s.2).2)
  obs s := C.out s.1
  init := (C.q0, m0)

/-- The client over paged memory with `k` frames and policy `pol`. -/
def pagedM (C : Client V I O) (P k : Nat) (pol : CSys V → Nat) (m0 : Nat → V) : MemM where
  State := C.Q × CSys V
  Op := I
  Obs := O
  step i s := (C.upd s.1 i (cStep P k pol (C.act s.1 i) s.2).1, (cStep P k pol (C.act s.1 i) s.2).2)
  obs s := C.out s.1
  init := (C.q0, initC P m0)

theorem client_sim (C : Client V I O) (P k : Nat) (pol : CSys V → Nat) (m0 : Nat → V) :
    ∀ (ops : List I) (s : C.Q × CSys V) (t : C.Q × (Nat → V)), s.1 = t.1 → Rel P s.2 t.2 →
      (C.pagedM P k pol m0).obs ((C.pagedM P k pol m0).run ops s) =
        (C.flatM m0).obs ((C.flatM m0).run ops t) := by
  intro ops
  induction ops with
  | nil => intro s t hq _; show C.out s.1 = C.out t.1; rw [hq]
  | cons i is ih =>
    intro s t hq hR
    obtain ⟨q, cs⟩ := s
    obtain ⟨q', m⟩ := t
    simp only at hq hR
    subst hq
    have h := step_rel (k := k) (pol := pol) hR (C.act q i)
    refine ih _ _ ?_ ?_
    · show C.upd q i (cStep P k pol (C.act q i) cs).1 = C.upd q i (fStep (C.act q i) m).1
      rw [h.1]
    · exact h.2

/-- **Any client has the same behaviour over bounded paged memory as over
flat unbounded memory**, for every eviction policy and every `k`. -/
theorem client_same (C : Client V I O) (P k : Nat) (pol : CSys V → Nat) (m0 : Nat → V) :
    (C.pagedM P k pol m0).behaviour (C.pagedM P k pol m0).init =
      (C.flatM m0).behaviour (C.flatM m0).init :=
  funext fun ops => client_sim C P k pol m0 ops _ _ rfl (rel_init P m0)

end Client

/-! ## Durability interaction: write-back of uncommitted data -/

/-- With one frame, any page fault on a different page evicts the resident
frame, whatever the policy says. -/
theorem makeRoom_one (pol : CSys V → Nat) {st : CSys V} {f : Frame V} (hc : st.cache = [f]) :
    makeRoom 1 pol st = evictF st f.pn f := by
  have hv : victim pol st = f.pn := by
    unfold victim
    rw [hc]
    by_cases hx : f.pn = pol st
    · simp [look, hx]
    · simp [look, hx]
  unfold makeRoom
  rw [ite_eq_left (by rw [hc]; exact Nat.le_refl _), hv, evict_some (f := f) (by rw [hc]; simp [look])]

theorem fetch_one_miss (pol : CSys V → Nat) {st : CSys V} {f : Frame V} {p : Nat}
    (hc : st.cache = [f]) (hp : f.pn ≠ p) : fetch 1 pol st p = load (evictF st f.pn f) p := by
  rw [fetch_miss (by rw [hc]; simp [look, hp]), makeRoom_one pol hc]

/-- State after the first write of the example (policy-independent). -/
def stealS1 : CSys Nat := wr (load (initC 1 (fun _ => 0)) 0) 0 0 1

def stealFr : Frame Nat := ⟨0, setF (fun _ => 0) 0 1, true⟩

theorem stealS1_cache : stealS1.cache = [stealFr] := rfl

/-- **Steal is forced.** One frame, page size 1, initial memory all `0`; a
transaction writes `1` to cells 0 and 1. For **every** eviction policy, the
second write evicts the dirty, uncommitted page 0 and writes it back: the
backing store then holds cell 0 = 1 and cell 1 = 0. -/
theorem steal_forced (pol : CSys Nat → Nat) :
    (cFinal 1 1 pol [.write 0 1, .write 1 1] (initC 1 (fun _ => 0))).disk 0 0 = 1 ∧
    (cFinal 1 1 pol [.write 0 1, .write 1 1] (initC 1 (fun _ => 0))).disk 1 0 = 0 := by
  have e : cFinal 1 1 pol [.write 0 1, .write 1 1] (initC 1 (fun _ => 0)) =
      wr (fetch 1 pol stealS1 1) 1 0 1 := rfl
  rw [e, fetch_one_miss pol stealS1_cache (by decide)]
  exact ⟨rfl, rfl⟩

/-- **Counterexample: write-back of uncommitted data without a log breaks
atomicity.** A crash right after the two writes (before any commit) loses the
cache; recovery without a log can only read the store, whose memory is
neither the pre-state (all `0`) nor the post-state (cells 0, 1 = `1`). Holds
for every eviction policy. -/
theorem steal_breaks_atomicity (pol : CSys Nat → Nat) :
    let st := cFinal 1 1 pol [.write 0 1, .write 1 1] (initC 1 (fun _ => 0))
    let durable : Nat → Nat := fun a => st.disk a 0
    durable ≠ (fun _ => 0) ∧ durable ≠ setF (setF (fun _ => 0) 0 1) 1 1 := by
  intro st durable
  obtain ⟨h0, h1⟩ := steal_forced pol
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrFun h 0
    have h0' : durable 0 = 1 := h0
    rw [h0'] at this; exact absurd this (by decide)
  · have := congrFun h 1
    have h1' : durable 1 = 0 := h1
    rw [h1'] at this; exact absurd this (by decide)

/-! ### The WAL rule restores atomicity (steal + force, undo logging)

Abstract model of one transaction from pre-state `S0` to post-state `S1` over
a store `D : Nat → Pg` (pages) and a durable undo log `L` (newest first) of
before-images `(page, value)`. Steps:

* `log p`: make the before-image of page `p` (its current durable value)
  durable in the log;
* `writeBack p x`: the cache writes back page `p` with **any** value `x`
  (uncommitted data; any eviction policy, any order), **provided** `p` has a
  durable log record (the WAL rule);
* `commit`: the commit record is written once the store holds `S1` (force).

A crash may happen at any point; recovery undoes from the log unless the
commit record is durable. -/

section WAL

variable {Pg : Type}

def keys : List (Nat × Pg) → List Nat := List.map Prod.fst

/-- Undo recovery: restore before-images, newest first, so the oldest record
of each page wins. -/
def undo (D : Nat → Pg) : List (Nat × Pg) → Nat → Pg
  | [] => D
  | (p, b) :: L => undo (setF D p b) L

def recoverU (D : Nat → Pg) (L : List (Nat × Pg)) (c : Bool) : Nat → Pg :=
  if c then D else undo D L

inductive WalReach (S0 S1 : Nat → Pg) : (Nat → Pg) → List (Nat × Pg) → Bool → Prop
  | init : WalReach S0 S1 S0 [] false
  | log {D : Nat → Pg} {L : List (Nat × Pg)} (p : Nat) :
      WalReach S0 S1 D L false → WalReach S0 S1 D ((p, D p) :: L) false
  | writeBack {D : Nat → Pg} {L : List (Nat × Pg)} (p : Nat) (x : Pg) :
      WalReach S0 S1 D L false → p ∈ keys L → WalReach S0 S1 (setF D p x) L false
  | commit {D : Nat → Pg} {L : List (Nat × Pg)} :
      WalReach S0 S1 D L false → D = S1 → WalReach S0 S1 D L true

/-- The same steps **without** the WAL rule (write-back needs no log record). -/
inductive NoWalReach (S0 S1 : Nat → Pg) : (Nat → Pg) → List (Nat × Pg) → Bool → Prop
  | init : NoWalReach S0 S1 S0 [] false
  | log {D : Nat → Pg} {L : List (Nat × Pg)} (p : Nat) :
      NoWalReach S0 S1 D L false → NoWalReach S0 S1 D ((p, D p) :: L) false
  | writeBack {D : Nat → Pg} {L : List (Nat × Pg)} (p : Nat) (x : Pg) :
      NoWalReach S0 S1 D L false → NoWalReach S0 S1 (setF D p x) L false
  | commit {D : Nat → Pg} {L : List (Nat × Pg)} :
      NoWalReach S0 S1 D L false → D = S1 → NoWalReach S0 S1 D L true

theorem setF_self (D : Nat → Pg) (p : Nat) : setF D p (D p) = D := by
  funext j; by_cases h : j = p <;> simp [setF, h]

theorem setF_setF_same (D : Nat → Pg) (p : Nat) (x y : Pg) :
    setF (setF D p x) p y = setF D p y := by
  funext j; by_cases h : j = p <;> simp [setF, h]

theorem setF_comm (D : Nat → Pg) {p q : Nat} (h : p ≠ q) (x y : Pg) :
    setF (setF D p x) q y = setF (setF D q y) p x := by
  funext j
  by_cases hq : j = q
  · subst hq; simp [setF, Ne.symm h]
  · by_cases hp : j = p
    · subst hp; simp [setF, hq]
    · simp [setF, hp, hq]

/-- Writing back a logged page does not change what undo recovers. -/
theorem undo_setF {p : Nat} {x : Pg} :
    ∀ {L : List (Nat × Pg)} {D : Nat → Pg}, p ∈ keys L → undo (setF D p x) L = undo D L := by
  intro L
  induction L with
  | nil => intro D hp; simp [keys] at hp
  | cons e L ih =>
    intro D hp
    obtain ⟨q, b⟩ := e
    show undo (setF (setF D p x) q b) L = undo (setF D q b) L
    by_cases hq : q = p
    · subst hq; rw [setF_setF_same]
    · rw [setF_comm D (Ne.symm hq)]
      have hp' : p ∈ keys L := by
        rcases List.mem_cons.mp hp with e | e
        · exact absurd e.symm hq
        · exact e
      exact ih hp'

theorem wal_inv {S0 S1 : Nat → Pg} {D : Nat → Pg} {L : List (Nat × Pg)} {c : Bool}
    (h : WalReach S0 S1 D L c) : (c = false → undo D L = S0) ∧ (c = true → D = S1) := by
  induction h with
  | init => exact ⟨fun _ => rfl, fun h => by cases h⟩
  | @log D L p _ ih =>
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    show undo (setF D p (D p)) L = S0
    rw [setF_self]; exact ih.1 rfl
  | writeBack p x _ hp ih =>
    exact ⟨fun _ => (by rw [undo_setF hp]; exact ih.1 rfl), fun h => (by cases h)⟩
  | commit _ hD _ => exact ⟨fun h => (by cases h), fun _ => hD⟩

/-- **WAL recovery theorem.** Under the WAL rule, for any interleaving of log
records and write-backs of arbitrary (uncommitted) values, recovery returns
exactly the pre-state if the commit record is not durable, and the post-state
if it is. -/
theorem wal_recover {S0 S1 : Nat → Pg} {D : Nat → Pg} {L : List (Nat × Pg)} {c : Bool}
    (h : WalReach S0 S1 D L c) : recoverU D L c = if c then S1 else S0 := by
  have hi := wal_inv h
  cases c
  · exact hi.1 rfl
  · exact hi.2 rfl

/-- Single-transaction recovery relation in F-010's abstract form:
`walRel S0 S1 acked r`: after a crash during the transaction `S0 → S1`, with
`acked` = commit record durable, recovery may return `r`. -/
def walRel (S0 S1 : Nat → Pg) (acked : Bool) (r : Nat → Pg) : Prop :=
  ∃ D L, WalReach S0 S1 D L acked ∧ r = recoverU D L acked

def noWalRel (S0 S1 : Nat → Pg) (acked : Bool) (r : Nat → Pg) : Prop :=
  ∃ D L, NoWalReach S0 S1 D L acked ∧ r = recoverU D L acked

/-- **Paging with steal composes with F-010's contract under the WAL rule**:
the recovery relation is atomic and acknowledged-durable (`AbsContract`). -/
theorem wal_contract : Persistence.AbsContract (σ := Nat → Pg) walRel := by
  refine ⟨?_, ?_⟩
  · rintro s s' a r ⟨D, L, hw, hr⟩
    rw [hr, wal_recover hw]
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro s s' r ⟨D, L, hw, hr⟩
    rw [hr, wal_recover hw]; rfl

/-- **Without the WAL rule, atomicity fails** (machine-checked counterexample):
write back page 0 of a two-page transaction before logging it; recovery
returns a state that is neither the pre- nor the post-state. -/
theorem nowal_not_atomic : ¬ Persistence.AbsAtomic (σ := Nat → Nat) noWalRel := by
  intro hA
  have h := hA (fun _ => 0) (fun p => if p < 2 then 1 else 0) false (setF (fun _ => 0) 0 1)
    ⟨setF (fun _ => 0) 0 1, [], NoWalReach.writeBack 0 1 .init, rfl⟩
  rcases h with h | h
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)

end WAL

/-! ## Cost: semantics is preserved, cost is not (computational limit)

`io` counts misses (loads) plus write-backs. `paging_correct` says every
policy returns the same values; the I/O count depends on the policy and the
access pattern. Below, machine-checked *instances* of the classic fact that a
cyclic scan over `k + 1` pages under LRU misses on every access, and that
another policy (MRU) does better on the same scan. General results are cited,
not proved: the external-memory model and its sorting/scanning bounds
(Aggarwal and Vitter, 1988), LRU being `k`-competitive and no deterministic
online policy doing better than `k` (Sleator and Tarjan, 1985), and Belady's
optimal offline policy (1966). -/

/-- Least recently used: the last frame (hits move frames to the front). -/
def lru (st : CSys V) : Nat :=
  match st.cache.getLast? with
  | some f => f.pn
  | none => 0

/-- Most recently used: the head frame. -/
def mru (st : CSys V) : Nat :=
  match st.cache with
  | f :: _ => f.pn
  | [] => 0

/-- `r` rounds of reading pages `0, …, n - 1` in order (page size 1). -/
def scan (n : Nat) : Nat → List (MOp Nat)
  | 0 => []
  | r + 1 => (List.range n).map MOp.read ++ scan n r

def zeros : Nat → Nat := fun _ => 0

/-- LRU, 2 frames, cyclic scan over 3 pages, 3 rounds: all 9 accesses miss. -/
theorem lru_scan_k2 : (cFinal 1 2 lru (scan 3 3) (initC 1 zeros)).io = 9 := by decide

/-- LRU, 3 frames, cyclic scan over 4 pages, 3 rounds: all 12 accesses miss. -/
theorem lru_scan_k3 : (cFinal 1 3 lru (scan 4 3) (initC 1 zeros)).io = 12 := by decide

/-- MRU on the same scan as `lru_scan_k2`: 6 I/Os instead of 9. -/
theorem mru_scan_k2 : (cFinal 1 2 mru (scan 3 3) (initC 1 zeros)).io = 6 := by decide

/-- **Semantics preserved, cost not.** LRU and MRU return identical values
on the scan (both equal flat memory, by `paging_correct`), yet their I/O
counts differ. The limitation is computational, not representational. -/
theorem semantics_same_cost_differs :
    cRun 1 2 lru (scan 3 3) (initC 1 zeros) = cRun 1 2 mru (scan 3 3) (initC 1 zeros) ∧
    (cFinal 1 2 lru (scan 3 3) (initC 1 zeros)).io = 9 ∧
    (cFinal 1 2 mru (scan 3 3) (initC 1 zeros)).io = 6 :=
  ⟨by rw [paging_correct, paging_correct], lru_scan_k2, mru_scan_k2⟩

end Quintessence.Phase2.Paging
