/-!
# V3-C9: replicated multi-value register with dotted causal contexts — S-level model

Challenge-specific; does **not** import the C-5 machine. No `sorry`, no `native_decide`.

The model implements the challenge's formulas literally (`put`, `sync`, `get`), with replicas
indexed by `Nat`, a version vector as a padded `List Nat` (`vget`, `vmax`), and `Sib` as a list of
`(dot, value)` pairs read **as a set** (`Same` compares membership). `none` is the tombstone of
`delete`, hidden from `values`.

The ghost history `H` records every issued dot with its value and the context its client presented
(`Ev`). The causal order is `d₁ < d₂ :⇔ Cov ctx(d₂) d₁`.

Machine-checked:
* **Denotation** (obligation 4) as an invariant of every reachable system: `reach_inv`, whose first
  component says that at every replica `(d, v) ∈ Sib ↔ Max H CC d v`, i.e. the siblings are
  exactly the maximal delivered writes (`Max`). Per-step lemmas: `put_good`, `other_good`,
  `sync_good`.
* **Join and convergence** (obligation 1, invariant 4): `good_det` (a replica state is determined
  by its CC), `sync_comm`, `sync_assoc`, `sync_idem` (up to `Same`, the challenge's equality:
  equal Sib as a set and equal CC), on any states that satisfy the invariant for one history,
  hence on all reachable ones (`reach_join`).
  `sync_not_comm_unrelated` shows that the invariant is needed.
* **No lost updates** (obligation 2): `put_keeps`, `sync_drop` (a sibling disappears only when a
  write whose context covers its dot is merged).
* **No false concurrency / antichain** (obligation 3): `no_false_concurrency`.
* **Invariants 1 and 3**: `inv1` (every sibling's dot is in CC); invariant 3 holds by
  representation (a version vector denotes a down-closed set).
* **Contrast** (obligation 6): `lww_loses` and `dvv_keeps`.
* **Example run**, steps 1–8: `ex_step1` … `ex_step8`, plus `ex_delete`.

Declared hypothesis: contexts presented to `put` are ones handed out by `get` (opaque contexts),
or empty (blind put). This is the `G` component of `Sys`.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Quintessence.Validation.V3.C9

abbrev Dot := Nat × Nat
abbrev VV := List Nat

def vget : VV → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: a, r+1 => vget a r

def vmax : VV → VV → VV
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => max x y :: vmax a b

theorem vget_vmax : ∀ (a b : VV) (r : Nat), vget (vmax a b) r = max (vget a r) (vget b r)
  | [], b, r => by simp [vmax, vget]
  | x :: a, [], r => by cases r <;> simp [vmax, vget]
  | x :: a, y :: b, 0 => by simp [vmax, vget]
  | x :: a, y :: b, r+1 => by simp [vmax, vget, vget_vmax a b r]

def unit : Nat → Nat → VV
  | 0, n => [n]
  | r+1, n => 0 :: unit r n

theorem vget_unit : ∀ (r n r' : Nat), vget (unit r n) r' = if r' = r then n else 0
  | 0, n, 0 => rfl
  | 0, n, r'+1 => by simp [unit, vget]
  | r+1, n, 0 => by simp [unit, vget]
  | r+1, n, r'+1 => by simp [unit, vget, vget_unit r n r']

theorem le_max_iff' (a x y : Nat) : a ≤ max x y ↔ a ≤ x ∨ a ≤ y := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.max_eq_right h]; omega
  · rw [Nat.max_eq_left h]; omega

/-- Dot `d = (r, n)` is in the down-closed set denoted by version vector `c`. -/
def Cov (c : VV) (d : Dot) : Prop := d.2 ≤ vget c d.1

instance (c : VV) (d : Dot) : Decidable (Cov c d) := inferInstanceAs (Decidable (d.2 ≤ _))

theorem cov_vmax (a b : VV) (d : Dot) : Cov (vmax a b) d ↔ Cov a d ∨ Cov b d := by
  simp only [Cov, vget_vmax, le_max_iff']

/-! ## Replica state and operations -/

variable {V : Type} [DecidableEq V]

/-- A replica: `Sib ⊆ Dot × Value` (`none` = tombstone), and `CC`. -/
structure Rep (V : Type) where
  sib : List (Dot × Option V)
  cc : VV
  deriving DecidableEq, Repr

def newDot (r : Nat) (x : Rep V) (ctx : VV) : Dot := (r, max (vget x.cc r) (vget ctx r) + 1)

/-- `put(r, v, ctx)` (and `delete` with `v = none`). -/
def put (r : Nat) (x : Rep V) (v : Option V) (ctx : VV) : Rep V :=
  { sib := x.sib.filter (fun p => !decide (Cov ctx p.1)) ++ [(newDot r x ctx, v)],
    cc := vmax (vmax x.cc ctx) (unit r (newDot r x ctx).2) }

/-- `sync(r, s)`: replica `s` (here `dst`) merges replica `r`'s state (`src`). -/
def sync (src dst : Rep V) : Rep V :=
  { sib := dst.sib.filter (fun p => src.sib.any (fun q => q.1 == p.1) || !decide (Cov src.cc p.1))
          ++ src.sib.filter (fun p => !decide (Cov dst.cc p.1)),
    cc := vmax dst.cc src.cc }

/-- `get`'s value set (tombstones hidden) and its context. -/
def values (x : Rep V) : List V := x.sib.filterMap (·.2)
def get (x : Rep V) : List V × VV := (values x, x.cc)
/-- The "siblings count" observation. -/
def siblings (x : Rep V) : Nat := x.sib.length

theorem put_cov (r : Nat) (x : Rep V) (v : Option V) (ctx : VV) (d : Dot) :
    Cov (put r x v ctx).cc d ↔ Cov x.cc d ∨ Cov ctx d ∨ d = newDot r x ctx := by
  obtain ⟨a, b⟩ := d
  simp only [put, Cov, newDot, vget_vmax, vget_unit, le_max_iff', Prod.mk.injEq]
  by_cases h : a = r
  · subst h; simp; omega
  · simp [h] <;> omega

theorem put_mem (r : Nat) (x : Rep V) (v : Option V) (ctx : VV) (d : Dot) (u : Option V) :
    (d, u) ∈ (put r x v ctx).sib ↔ ((d, u) ∈ x.sib ∧ ¬ Cov ctx d) ∨ (d = newDot r x ctx ∧ u = v) := by
  simp [put, List.mem_filter]

theorem sync_cov (x y : Rep V) (d : Dot) : Cov (sync x y).cc d ↔ Cov y.cc d ∨ Cov x.cc d :=
  cov_vmax _ _ _

theorem sync_mem (x y : Rep V) (d : Dot) (u : Option V) :
    (d, u) ∈ (sync x y).sib ↔
      ((d, u) ∈ y.sib ∧ ((∃ w, (d, w) ∈ x.sib) ∨ ¬ Cov x.cc d)) ∨
      ((d, u) ∈ x.sib ∧ ¬ Cov y.cc d) := by
  simp only [sync, List.mem_append, List.mem_filter, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (⟨h1, ⟨⟨q, w⟩, hq, rfl⟩ | h2⟩ | h)
    · exact Or.inl ⟨h1, Or.inl ⟨w, hq⟩⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
    · exact Or.inr h
  · rintro (⟨h1, ⟨w, hw⟩ | h2⟩ | h)
    · exact Or.inl ⟨h1, Or.inl ⟨(d, w), hw, rfl⟩⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
    · exact Or.inr h

/-! ## Ghost history and the denotation -/

/-- An issued write event: its dot, value, and the context its client presented. -/
structure Ev (V : Type) where
  d : Dot
  v : Option V
  ctx : VV

/-- `(d, v)` is a **maximal** delivered write w.r.t. `c`: issued with value `v`, delivered
(`Cov c d`), and not in the context of any delivered write. -/
def Max (H : List (Ev V)) (c : VV) (d : Dot) (v : Option V) : Prop :=
  (∃ e ∈ H, e.d = d ∧ e.v = v) ∧ Cov c d ∧ ∀ e ∈ H, Cov c e.d → ¬ Cov e.ctx d

/-- A context is causally closed: it contains the context of every write it contains. -/
def Closed (H : List (Ev V)) (c : VV) : Prop :=
  ∀ e ∈ H, Cov c e.d → ∀ d', Cov e.ctx d' → Cov c d'

/-- The replica invariant: Sib = maximal delivered writes (obligation 4), and CC is closed. -/
def Good (H : List (Ev V)) (x : Rep V) : Prop :=
  (∀ d v, (d, v) ∈ x.sib ↔ Max H x.cc d v) ∧ Closed H x.cc

def Fresh (H : List (Ev V)) (d0 : Dot) : Prop := ∀ e ∈ H, e.d ≠ d0 ∧ ¬ Cov e.ctx d0

/-- Invariant 1: every sibling's dot is in CC. -/
theorem inv1 {H : List (Ev V)} {x : Rep V} (g : Good H x) {d : Dot} {v : Option V}
    (h : (d, v) ∈ x.sib) : Cov x.cc d := ((g.1 d v).1 h).2.1

theorem put_good (H : List (Ev V)) (r : Nat) (x : Rep V) (v0 : Option V) (ctx : VV)
    (g : Good H x) (hc : Closed H ctx) (hf : Fresh H (newDot r x ctx)) :
    Good (H ++ [⟨newDot r x ctx, v0, ctx⟩]) (put r x v0 ctx) := by
  have nd : ¬ Cov ctx (newDot r x ctx) := by simp [Cov, newDot]; omega
  refine ⟨fun d v => ?_, ?_⟩
  · rw [put_mem]
    constructor
    · rintro (⟨hs, hnc⟩ | ⟨rfl, rfl⟩)
      · obtain ⟨⟨e, he, hed, hev⟩, hcv, hall⟩ := (g.1 d v).1 hs
        refine ⟨⟨e, List.mem_append_left _ he, hed, hev⟩, (put_cov ..).2 (Or.inl hcv), ?_⟩
        intro e' he' hce'
        rcases List.mem_append.1 he' with he' | he'
        · rcases (put_cov ..).1 hce' with h | h | h
          · exact hall e' he' h
          · exact fun hh => hnc (hc e' he' h d hh)
          · exact absurd h (hf e' he').1
        · simp at he'; subst he'; exact hnc
      · refine ⟨⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩,
          (put_cov ..).2 (Or.inr (Or.inr rfl)), ?_⟩
        intro e' he' _
        rcases List.mem_append.1 he' with he' | he'
        · exact (hf e' he').2
        · simp at he'; subst he'; exact nd
    · rintro ⟨⟨e, he, hed, hev⟩, hcv, hall⟩
      by_cases hd : d = newDot r x ctx
      · right; refine ⟨hd, ?_⟩
        rcases List.mem_append.1 he with he | he
        · exact absurd (hed.trans hd) (hf e he).1
        · simp at he; subst he; exact hev.symm
      · left
        have hnew := hall _ (List.mem_append_right _ (List.mem_singleton_self _))
          ((put_cov ..).2 (Or.inr (Or.inr rfl)))
        have heH : e ∈ H := by
          rcases List.mem_append.1 he with he | he
          · exact he
          · simp at he; subst he; exact absurd hed.symm hd
        have hcx : Cov x.cc d := by
          rcases (put_cov ..).1 hcv with h | h | h
          · exact h
          · exact absurd h hnew
          · exact absurd h hd
        refine ⟨(g.1 d v).2 ⟨⟨e, heH, hed, hev⟩, hcx, fun e' he' hc' =>
          hall e' (List.mem_append_left _ he') ((put_cov ..).2 (Or.inl hc'))⟩, hnew⟩
  · intro e he hce d' hd'
    rcases List.mem_append.1 he with he | he
    · rcases (put_cov ..).1 hce with h | h | h
      · exact (put_cov ..).2 (Or.inl (g.2 e he h d' hd'))
      · exact (put_cov ..).2 (Or.inr (Or.inl (hc e he h d' hd')))
      · exact absurd h (hf e he).1
    · simp at he; subst he; exact (put_cov ..).2 (Or.inr (Or.inl hd'))

theorem other_good (H : List (Ev V)) (e0 : Ev V) (y : Rep V) (g : Good H y)
    (hn : ¬ Cov y.cc e0.d) : Good (H ++ [e0]) y := by
  refine ⟨fun d v => ?_, ?_⟩
  · rw [g.1 d v]
    constructor
    · rintro ⟨⟨e, he, hed, hev⟩, hcv, hall⟩
      refine ⟨⟨e, List.mem_append_left _ he, hed, hev⟩, hcv, fun e' he' hc' => ?_⟩
      rcases List.mem_append.1 he' with he' | he'
      · exact hall e' he' hc'
      · simp at he'; subst he'; exact absurd hc' hn
    · rintro ⟨⟨e, he, hed, hev⟩, hcv, hall⟩
      have heH : e ∈ H := by
        rcases List.mem_append.1 he with he | he
        · exact he
        · simp at he; subst he; rw [hed] at hn; exact absurd hcv hn
      exact ⟨⟨e, heH, hed, hev⟩, hcv, fun e' he' hc' => hall e' (List.mem_append_left _ he') hc'⟩
  · intro e he hce d' hd'
    rcases List.mem_append.1 he with he | he
    · exact g.2 e he hce d' hd'
    · simp at he; subst he; exact absurd hce hn

theorem sync_good (H : List (Ev V)) (x y : Rep V) (gx : Good H x) (gy : Good H y) :
    Good H (sync x y) := by
  refine ⟨fun d v => ?_, ?_⟩
  · rw [sync_mem]
    constructor
    · rintro (⟨hs, hx⟩ | ⟨hs, hny⟩)
      · obtain ⟨ex, hcy, ally⟩ := (gy.1 d v).1 hs
        refine ⟨ex, (sync_cov ..).2 (Or.inl hcy), fun e he hce hed => ?_⟩
        rcases (sync_cov ..).1 hce with h | h
        · exact ally e he h hed
        · have hcx : Cov x.cc d := gx.2 e he h d hed
          rcases hx with ⟨w, hw⟩ | hn
          · exact ((gx.1 d w).1 hw).2.2 e he h hed
          · exact hn hcx
      · obtain ⟨ex, hcx, allx⟩ := (gx.1 d v).1 hs
        refine ⟨ex, (sync_cov ..).2 (Or.inr hcx), fun e he hce hed => ?_⟩
        rcases (sync_cov ..).1 hce with h | h
        · exact hny (gy.2 e he h d hed)
        · exact allx e he h hed
    · rintro ⟨ex, hcv, hall⟩
      by_cases hy : Cov y.cc d
      · have hs := (gy.1 d v).2 ⟨ex, hy, fun e he hc => hall e he ((sync_cov ..).2 (Or.inl hc))⟩
        left; refine ⟨hs, ?_⟩
        by_cases hx : Cov x.cc d
        · exact Or.inl ⟨v, (gx.1 d v).2
            ⟨ex, hx, fun e he hc => hall e he ((sync_cov ..).2 (Or.inr hc))⟩⟩
        · exact Or.inr hx
      · have hx : Cov x.cc d := by
          rcases (sync_cov ..).1 hcv with h | h
          · exact absurd h hy
          · exact h
        right
        exact ⟨(gx.1 d v).2 ⟨ex, hx, fun e he hc => hall e he ((sync_cov ..).2 (Or.inr hc))⟩, hy⟩
  · intro e he hce d' hd'
    rcases (sync_cov ..).1 hce with h | h
    · exact (sync_cov ..).2 (Or.inl (gy.2 e he h d' hd'))
    · exact (sync_cov ..).2 (Or.inr (gx.2 e he h d' hd'))

/-! ## Convergence and the join laws (obligation 1) -/

/-- The challenge's equality of replica states: equal Sib as a set of dot-value pairs, equal CC. -/
def Same (x y : Rep V) : Prop :=
  (∀ r, vget x.cc r = vget y.cc r) ∧ ∀ p, p ∈ x.sib ↔ p ∈ y.sib

/-- A good replica state is determined by its CC. -/
theorem good_det {H : List (Ev V)} {x y : Rep V} (gx : Good H x) (gy : Good H y)
    (hcc : ∀ r, vget x.cc r = vget y.cc r) : Same x y := by
  refine ⟨hcc, fun ⟨d, v⟩ => ?_⟩
  have hc : ∀ d, Cov x.cc d ↔ Cov y.cc d := fun d => by simp only [Cov, hcc]
  rw [gx.1, gy.1]
  simp only [Max, hc]

theorem sync_comm {H : List (Ev V)} {x y : Rep V} (gx : Good H x) (gy : Good H y) :
    Same (sync x y) (sync y x) :=
  good_det (sync_good H x y gx gy) (sync_good H y x gy gx)
    (fun r => by simp only [sync, vget_vmax]; exact Nat.max_comm _ _)

theorem sync_assoc {H : List (Ev V)} {a b c : Rep V} (ga : Good H a) (gb : Good H b)
    (gc : Good H c) : Same (sync (sync a b) c) (sync a (sync b c)) :=
  good_det (sync_good H _ _ (sync_good H a b ga gb) gc)
    (sync_good H _ _ ga (sync_good H b c gb gc))
    (fun r => by
      simp only [sync, vget_vmax]
      rw [Nat.max_assoc])

theorem sync_idem {H : List (Ev V)} {x : Rep V} (gx : Good H x) : Same (sync x x) x :=
  good_det (sync_good H x x gx gx) gx (fun r => by simp only [sync, vget_vmax, Nat.max_self])

/-- Without the invariant, merge is not commutative: the same dot bound to different values. -/
theorem sync_not_comm_unrelated :
    let x : Rep Nat := ⟨[((0, 1), some 1)], [1]⟩
    let y : Rep Nat := ⟨[((0, 1), some 2)], [1]⟩
    (sync x y).sib ≠ (sync y x).sib := by decide

/-! ## Obligations 2 and 3 -/

/-- `put` removes only siblings covered by the new write's context. -/
theorem put_keeps (r : Nat) (x : Rep V) (v0 : Option V) (ctx : VV) {d : Dot} {v : Option V}
    (h : (d, v) ∈ x.sib) (hn : ¬ Cov ctx d) : (d, v) ∈ (put r x v0 ctx).sib :=
  (put_mem ..).2 (Or.inl ⟨h, hn⟩)

/-- **No lost updates** (obligation 2): a sibling of `y` is dropped by merging `x` only if `x`
has delivered a write whose context covers its dot. -/
theorem sync_drop {H : List (Ev V)} {x y : Rep V} (gx : Good H x) (gy : Good H y)
    {d : Dot} {v : Option V} (hs : (d, v) ∈ y.sib) (hd : (d, v) ∉ (sync x y).sib) :
    ∃ e ∈ H, Cov x.cc e.d ∧ Cov e.ctx d := by
  have hcx : Cov x.cc d := by
    refine Classical.byContradiction fun hn => hd ((sync_mem ..).2 (Or.inl ⟨hs, Or.inr hn⟩))
  have hnot : ¬ Max H x.cc d v := fun hm =>
    hd ((sync_mem ..).2 (Or.inl ⟨hs, Or.inl ⟨v, (gx.1 d v).2 hm⟩⟩))
  obtain ⟨ex, _, _⟩ := (gy.1 d v).1 hs
  refine Classical.byContradiction fun hne => hnot ⟨ex, hcx, fun e he hc hce => hne ⟨e, he, hc, hce⟩⟩

/-- **No false concurrency** (obligation 3): if write `e₁` is in the context of write `e₂`, they are
never siblings at the same replica. So Sib is an antichain of the causal order. -/
theorem no_false_concurrency {H : List (Ev V)} {x : Rep V} (g : Good H x) {e₁ e₂ : Ev V}
    (h₂ : e₂ ∈ H) (hlt : Cov e₂.ctx e₁.d) {v₁ v₂ : Option V}
    (s₁ : (e₁.d, v₁) ∈ x.sib) (s₂ : (e₂.d, v₂) ∈ x.sib) : False :=
  ((g.1 _ _).1 s₁).2.2 e₂ h₂ (inv1 g s₂) hlt

/-! ## The whole replicated system -/

structure Sys (V : Type) where
  reps : Nat → Rep V
  H : List (Ev V)
  /-- contexts handed out by `get` (clients present one of these, or `[]`) -/
  G : List VV

def upd (f : Nat → Rep V) (r : Nat) (a : Rep V) : Nat → Rep V := fun i => if i = r then a else f i

def Sys.init : Sys V := ⟨fun _ => ⟨[], []⟩, [], []⟩

inductive Step : Sys V → Sys V → Prop
  | get {s : Sys V} (y : Nat) : Step s { s with G := (s.reps y).cc :: s.G }
  | put {s : Sys V} (r : Nat) (v : Option V) (ctx : VV) (hctx : ctx ∈ s.G ∨ ctx = []) :
      Step s ⟨upd s.reps r (put r (s.reps r) v ctx),
              s.H ++ [⟨newDot r (s.reps r) ctx, v, ctx⟩], s.G⟩
  | sync {s : Sys V} (x y : Nat) :
      Step s { s with reps := upd s.reps y (sync (s.reps x) (s.reps y)) }

inductive Reach : Sys V → Prop
  | init : Reach Sys.init
  | step {s t : Sys V} : Reach s → Step s t → Reach t

/-- `k s r`: replica `r`'s own counter. -/
def k (s : Sys V) (r : Nat) : Nat := vget (s.reps r).cc r

structure Inv (s : Sys V) : Prop where
  good : ∀ y, Good s.H (s.reps y)
  issued : ∀ e ∈ s.H, 1 ≤ e.d.2 ∧ e.d.2 ≤ k s e.d.1
  own : ∀ y r, vget (s.reps y).cc r ≤ k s r
  ctxb : ∀ e ∈ s.H, ∀ r, vget e.ctx r ≤ k s r
  ctxs : ∀ c ∈ s.G, Closed s.H c ∧ ∀ r, vget c r ≤ k s r

theorem inv_init : Inv (Sys.init : Sys V) := by
  refine ⟨fun y => ⟨fun d v => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [Sys.init, Max, Closed, k, vget]

theorem vget_put_cc (r : Nat) (x : Rep V) (v : Option V) (ctx : VV) (j : Nat) :
    vget (put r x v ctx).cc j =
      if j = r then max (vget x.cc r) (vget ctx r) + 1 else max (vget x.cc j) (vget ctx j) := by
  simp only [put, newDot, vget_vmax, vget_unit]
  split
  · subst_vars; omega
  · simp

theorem step_inv {s t : Sys V} (hs : Inv s) (st : Step s t) : Inv t := by
  cases st with
  | get y =>
    refine ⟨hs.good, hs.issued, hs.own, hs.ctxb, ?_⟩
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨(hs.good y).2, hs.own y⟩
    · exact hs.ctxs c hc
  | put r v ctx hctx =>
    -- the context is closed and bounded
    have hcb : Closed s.H ctx ∧ ∀ j, vget ctx j ≤ k s j := by
      rcases hctx with h | rfl
      · exact hs.ctxs ctx h
      · refine ⟨fun e he hc => ?_, fun j => by simp [vget]⟩
        have := (hs.issued e he).1; simp [Cov, vget] at hc; omega
    have hkr : vget ctx r ≤ vget (s.reps r).cc r := hcb.2 r
    have hn : (newDot r (s.reps r) ctx).2 = k s r + 1 := by
      show max (vget (s.reps r).cc r) (vget ctx r) + 1 = vget (s.reps r).cc r + 1
      rw [Nat.max_eq_left hkr]
    have hfr : Fresh s.H (newDot r (s.reps r) ctx) := by
      intro e he
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := (hs.issued e he).2; rw [h] at h1; simp [newDot, k] at h1 hkr; omega
      · have h1 := hs.ctxb e he r; simp [Cov, newDot] at h; simp [k] at h1 hkr; omega
    -- new own counters
    have hk' : ∀ j, k ⟨upd s.reps r (put r (s.reps r) v ctx),
        s.H ++ [⟨newDot r (s.reps r) ctx, v, ctx⟩], s.G⟩ j =
        if j = r then k s r + 1 else k s j := by
      intro j
      by_cases hj : j = r
      · subst hj
        simp [k, upd, vget_put_cc, Nat.max_eq_left hkr]
      · simp only [k, upd, if_neg hj]
    have hmono : ∀ j, k s j ≤ k ⟨upd s.reps r (put r (s.reps r) v ctx),
        s.H ++ [⟨newDot r (s.reps r) ctx, v, ctx⟩], s.G⟩ j := by
      intro j; rw [hk']
      by_cases hj : j = r
      · rw [if_pos hj, hj]; exact Nat.le_succ _
      · rw [if_neg hj]; exact Nat.le_refl _
    refine ⟨fun y => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [upd]
      split
      · subst_vars; exact put_good _ _ _ _ _ (hs.good _) hcb.1 hfr
      · refine other_good _ _ _ (hs.good y) ?_
        have := hs.own y r; simp [Cov, newDot]; simp [k] at this hkr; omega
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact ⟨(hs.issued e he).1, Nat.le_trans (hs.issued e he).2 (hmono _)⟩
      · simp at he; subst he
        refine ⟨by rw [hn]; omega, ?_⟩
        show (newDot r (s.reps r) ctx).2 ≤ k _ r
        rw [hk', if_pos rfl, hn]
        exact Nat.le_refl _
    · intro y j
      rw [hk']
      simp only [upd]
      by_cases hy : y = r
      · subst hy
        rw [if_pos rfl, vget_put_cc]
        by_cases hj : j = y
        · subst hj; rw [if_pos rfl, if_pos rfl, Nat.max_eq_left hkr]; exact Nat.le_refl _
        · rw [if_neg hj, if_neg hj]; exact Nat.max_le.2 ⟨hs.own _ j, hcb.2 j⟩
      · rw [if_neg hy]
        by_cases hj : j = r
        · subst hj; rw [if_pos rfl]; exact Nat.le_trans (hs.own y _) (Nat.le_succ _)
        · rw [if_neg hj]; exact hs.own y j
    · intro e he j
      rcases List.mem_append.1 he with he | he
      · exact Nat.le_trans (hs.ctxb e he j) (hmono j)
      · simp at he; subst he; exact Nat.le_trans (hcb.2 j) (hmono j)
    · intro c hc
      obtain ⟨hcl, hcbd⟩ := hs.ctxs c hc
      refine ⟨fun e he hce d' hd' => ?_, fun j => Nat.le_trans (hcbd j) (hmono j)⟩
      rcases List.mem_append.1 he with he | he
      · exact hcl e he hce d' hd'
      · simp at he; subst he
        have h1 := hcbd r
        have hce' : (newDot r (s.reps r) ctx).2 ≤ vget c r := hce
        rw [hn] at hce'; simp only [k] at h1 hce'; omega
  | sync x y =>
    have hk' : ∀ j, k { s with reps := upd s.reps y (sync (s.reps x) (s.reps y)) } j =
        if j = y then max (k s y) (vget (s.reps x).cc y) else k s j := by
      intro j; simp only [k, upd]; split
      · subst_vars; simp [sync, vget_vmax]
      · rfl
    have hmono : ∀ j, k s j ≤ k { s with reps := upd s.reps y (sync (s.reps x) (s.reps y)) } j := by
      intro j; rw [hk']
      by_cases hj : j = y
      · rw [if_pos hj, hj]; exact Nat.le_max_left _ _
      · rw [if_neg hj]; exact Nat.le_refl _
    refine ⟨fun z => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [upd]; split
      · exact sync_good _ _ _ (hs.good x) (hs.good y)
      · exact hs.good z
    · intro e he
      exact ⟨(hs.issued e he).1, Nat.le_trans (hs.issued e he).2 (hmono _)⟩
    · intro z j
      simp only [upd]
      split
      · simp only [sync, vget_vmax]
        have h1 := hs.own y j; have h2 := hs.own x j
        exact Nat.le_trans (Nat.max_le.2 ⟨h1, h2⟩) (hmono j)
      · exact Nat.le_trans (hs.own z j) (hmono j)
    · intro e he j; exact Nat.le_trans (hs.ctxb e he j) (hmono j)
    · intro c hc
      exact ⟨(hs.ctxs c hc).1, fun j => Nat.le_trans ((hs.ctxs c hc).2 j) (hmono j)⟩

/-- **Every reachable system satisfies the invariant** (obligation 4 at every replica). -/
theorem reach_inv {s : Sys V} (h : Reach s) : Inv s := by
  induction h with
  | init => exact inv_init
  | step _ st ih => exact step_inv ih st

/-- **Convergence** (obligation 1): in a reachable system, any two replicas with equal CC are equal
states, and merge is commutative, associative and idempotent (a join), under any order and
multiplicity of delivery. -/
theorem reach_join {s : Sys V} (h : Reach s) (a b c : Nat) :
    Same (sync (s.reps a) (s.reps b)) (sync (s.reps b) (s.reps a)) ∧
    Same (sync (sync (s.reps a) (s.reps b)) (s.reps c))
         (sync (s.reps a) (sync (s.reps b) (s.reps c))) ∧
    Same (sync (s.reps a) (s.reps a)) (s.reps a) := by
  have g := (reach_inv h).good
  exact ⟨sync_comm (g a) (g b), sync_assoc (g a) (g b) (g c), sync_idem (g a)⟩

/-! ## Obligation 6: last-writer-wins with per-server version vectors loses a write -/

/-- One value per key, a per-server version vector, and a (timestamp, replica) for LWW. -/
structure LW where
  val : Option Nat
  vv : VV
  ts : Nat
  rep : Nat
  deriving DecidableEq, Repr

def dominates (a b : VV) : Bool := (List.range 4).all (fun r => vget b r ≤ vget a r)

def lwPut (r : Nat) (x : LW) (v ts : Nat) : LW :=
  ⟨some v, vmax x.vv (unit r (vget x.vv r + 1)), ts, r⟩

def lwMerge (src dst : LW) : LW :=
  if dominates src.vv dst.vv then src
  else if dominates dst.vv src.vv then dst
  else if dst.ts < src.ts || (dst.ts == src.ts && dst.rep < src.rep) then { src with vv := vmax src.vv dst.vv }
  else { dst with vv := vmax src.vv dst.vv }

def lw0 : LW := ⟨none, [], 0, 0⟩

/-- Two concurrent blind writes (v1 at A at time 5, v2 at B at time 7): after the merge in either
direction only v2 survives. -/
theorem lww_loses :
    (lwMerge (lwPut 0 lw0 1 5) (lwPut 1 lw0 2 7)).val = some 2 ∧
    (lwMerge (lwPut 1 lw0 2 7) (lwPut 0 lw0 1 5)).val = some 2 := by decide

def r0 : Rep Nat := ⟨[], []⟩

/-- The dotted design keeps both. -/
theorem dvv_keeps :
    values (sync (put 0 r0 (some 1) []) (put 1 r0 (some 2) [])) = [2, 1] ∧
    values (sync (put 1 r0 (some 2) []) (put 0 r0 (some 1) [])) = [1, 2] := by decide

/-! ## Example run (A = 0, B = 1; v1 = 1, v2 = 2, v3 = 3, w = 4, z = 5) -/

def a1 : Rep Nat := put 0 r0 (some 1) []
def a2 : Rep Nat := put 0 a1 (some 2) []

/-- Step 1: `get` on the empty replica is `({}, {})`; client1's put gets dot (A,1), client2's
blind put gets dot (A,2). -/
theorem ex_step1 : get r0 = ([], []) ∧ newDot 0 r0 [] = (0, 1) ∧ newDot 0 a1 [] = (0, 2) := by
  decide

/-- Step 2: `get(A)` returns values {v1, v2} and ctx {A:2}. -/
theorem ex_step2 : get a2 = ([1, 2], [2, 0]) ∨ get a2 = ([1, 2], [2]) := by decide

def a3 : Rep Nat := put 0 a2 (some 3) (get a2).2

/-- Step 3: client3 puts v3 with ctx {A:2}: dot (A,3), Sib_A = {(A,3):v3}. -/
theorem ex_step3 : a3.sib = [((0, 3), some 3)] := by decide

def b1 : Rep Nat := put 1 r0 (some 4) []

/-- Step 4: at B, a blind put of w gets dot (B,1). -/
theorem ex_step4 : b1.sib = [((1, 1), some 4)] := by decide

def a5 : Rep Nat := sync b1 a3

/-- Step 5: `sync(B, A)`: Sib_A = {(A,3):v3, (B,1):w}, CC_A = {A:3, B:1}. -/
theorem ex_step5 : a5.sib = [((0, 3), some 3), ((1, 1), some 4)] ∧ a5.cc = [3, 1] := by decide

def b6 : Rep Nat := sync a5 b1

def sameB (x y : Rep Nat) : Bool :=
  (List.range 3).all (fun r => vget x.cc r == vget y.cc r) &&
  x.sib.all (fun p => y.sib.contains p) && y.sib.all (fun p => x.sib.contains p)

/-- Step 6: `sync(A, B)`: B's state equals A's (as a set of siblings, and CC). -/
theorem ex_step6 : sameB b6 a5 = true := by decide

def b7 : Rep Nat := put 1 b6 (some 5) [3, 1]
def a7 : Rep Nat := sync b7 a5

/-- Step 7: `get` gives {v3, w}; `put(z, {A:3, B:1})` at B gives {(B,2):z}; after sync both
replicas hold {z}. -/
theorem ex_step7 : (get b6).1 = [4, 3] ∧ b7.sib = [((1, 2), some 5)] ∧
    a7.sib = [((1, 2), some 5)] ∧ sameB a7 b7 = true ∧ values a7 = [5] := by decide

/-- Step 8: re-delivering A's state from step 1 changes nothing. -/
theorem ex_step8 : sameB (sync a2 a7) a7 = true ∧ (sync a2 a7) = a7 := by decide

/-- `delete` is a put of a tombstone: hidden from `values`, still a dot (a sibling). -/
theorem ex_delete : values (put 0 a7 none a7.cc) = [] ∧ siblings (put 0 a7 none a7.cc) = 1 := by
  decide

#print axioms reach_inv
#print axioms reach_join
#print axioms sync_drop
#print axioms no_false_concurrency
#print axioms ex_step7

end Quintessence.Validation.V3.C9
