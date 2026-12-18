/-!
# V3-I1: Graceful-Forgetting Ledger GFL(b, A, E, Cap) — S-level model

Status: challenge-specific, standalone (does **not** import the C-5 machine). It is the S-level
(FS-13) semantics of the construction in `validation/results/round3/V3-I1.md`. No `sorry`,
no `native_decide`, no new axiom.

Entries carry a **ghost** field `g` (the original appended value). The model is polymorphic in
the ghost type `G`: no operation or observation inspects `g` (they are parametric in `G`), so
instantiating `G := Unit` gives the real store, whose state is `(c, nx, L)` exactly as in I1.
`G := Int` is used only to state soundness (PO2, PO5).

* `blk P v = ⌊v/P⌋·P` (I1's `lo(block_j(v))` with `P = b^j`); `blk_nest` is PO1's nesting law.
* `tick_tick`: `tick k₂ ∘ tick k₁ = tick (k₁+k₂)` on **every** state (PO1, second half).
* `inv_append`, `inv_tick`, `inv_expire`: the ghost invariant (`lo = blk (b^ℓ) g`, `ℓ = level(c−t)`,
  `t ≤ c`) is preserved; `sound` (PO2), `forget_mono` (PO3).
* `recover_partial`, `recover_idem` (PO4): after the clock record is written, a crash after **any
  subset** of entry rewrites, followed by recovery from the stored intervals, gives exactly the
  completed tick; recovery is idempotent.
* `sum_bounds_sound`, `sum_bounds_width` (PO5).
* `prefix_inv_append`, `prefix_inv_tick` (PO7): with `append`/`tick` only, expunged ids are a
  downward-closed set; `cex_expire_now` shows the proviso is needed.
* `ex_*`: the example run of I1, by `decide`.
-/

namespace Quintessence.Validation.V3.I1

deriving instance DecidableEq for Except

/-! ## Blocks -/

/-- Start of the aligned `P`-block containing `v` (`P > 0`): `⌊v/P⌋·P`. -/
def blk (P v : Int) : Int := v / P * P

theorem blk_le {P : Int} (hP : 0 < P) (v : Int) : blk P v ≤ v :=
  Int.ediv_mul_le v (Int.ne_of_gt hP)

theorem lt_blk_add {P : Int} (hP : 0 < P) (v : Int) : v < blk P v + P := by
  have h := Int.lt_ediv_add_one_mul_self v hP
  unfold blk; rw [Int.add_mul, Int.one_mul] at h; exact h

theorem blk_one (v : Int) : blk 1 v = v := by simp [blk]

/-- **PO1 (nesting).** Coarsening from a stored finer block start is exact. -/
theorem blk_nest {P m : Int} (hP : 0 < P) (hm : 0 < m) (v : Int) :
    blk (P * m) (blk P v) = blk (P * m) v := by
  unfold blk
  have h1 : v / P * P / (P * m) = v / P / m := by
    rw [Int.mul_comm (v / P) P]; exact Int.mul_ediv_mul_of_pos _ _ hP
  have h2 : v / (P * m) = v / P / m := (Int.ediv_ediv_of_nonneg (Int.le_of_lt hP)).symm
  rw [h1, h2]

theorem blk_idem {P : Int} (hP : 0 < P) (v : Int) : blk P (blk P v) = blk P v := by
  have := blk_nest hP (show (0:Int) < 1 by decide) v
  simpa using this

/-- Containment: the coarser block contains the finer one (P ∣ P·m). -/
theorem blk_contain {P m : Int} (hP : 0 < P) (hm : 0 < m) (v : Int) :
    blk (P * m) v ≤ blk P v ∧ blk P v + P ≤ blk (P * m) v + P * m := by
  have hPm : 0 < P * m := Int.mul_pos hP hm
  refine ⟨?_, ?_⟩
  · rw [← blk_nest hP hm v]; exact blk_le hPm _
  · -- both sides are multiples of P, and blk P v < blk (P m) v + P m
    have hlt : blk P v < blk (P * m) v + P * m := by
      have := lt_blk_add hPm (blk P v); rwa [blk_nest hP hm] at this
    have e1 : blk P v = (v / P) * P := rfl
    have e2 : blk (P * m) v + P * m = ((v / (P * m)) * m + m) * P := by
      unfold blk; rw [Int.add_mul, Int.mul_assoc, Int.mul_comm m P]
    rw [e1, e2] at hlt ⊢
    have : v / P < v / (P * m) * m + m := Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hP)
    have : v / P + 1 ≤ v / (P * m) * m + m := this
    have := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hP)
    rwa [Int.add_mul, Int.one_mul] at this

/-- Powers of the base. -/
def pw (b : Nat) (j : Nat) : Int := (b : Int) ^ j

theorem pw_pos {b : Nat} (hb : 2 ≤ b) (j : Nat) : 0 < pw b j :=
  Int.pow_pos (by omega)

theorem pw_split (b : Nat) {j j' : Nat} (h : j ≤ j') : pw b j' = pw b j * pw b (j' - j) := by
  unfold pw; rw [← Int.pow_add]; congr 1; omega

theorem blk_nest_pw {b : Nat} (hb : 2 ≤ b) {j j' : Nat} (h : j ≤ j') (v : Int) :
    blk (pw b j') (blk (pw b j) v) = blk (pw b j') v := by
  rw [pw_split b h]; exact blk_nest (pw_pos hb j) (pw_pos hb _) v

/-! ## Parameters, levels, state -/

structure Par where
  b : Nat
  A : List Nat            -- a₁ < … < a_K
  E : Option Nat          -- none = ∞
  Cap : Option Nat        -- none = ∞

/-- `level(age)`. For strictly increasing `A` the number of `a_j ≤ age` equals `max{j : a_j ≤ age}`
(0 if none), which is I1's definition. -/
def level (A : List Nat) (age : Nat) : Nat := (A.filter (fun a => decide (a ≤ age))).length

theorem level_mono (A : List Nat) {x y : Nat} (h : x ≤ y) : level A x ≤ level A y := by
  unfold level
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.filter_cons]
    by_cases hx : a ≤ x
    · have hy : a ≤ y := Nat.le_trans hx h
      simp [hx, hy]; exact ih
    · by_cases hy : a ≤ y
      · simp [hx, hy]; exact Nat.le_succ_of_le ih
      · simp [hx, hy]; exact ih

structure Ent (G : Type) where
  id : Nat
  t : Nat
  lv : Nat
  lo : Int
  g : G          -- ghost: never read by an operation or observation
deriving DecidableEq, Repr

structure St (G : Type) where
  c : Nat
  nx : Nat
  L : List (Ent G)
deriving DecidableEq, Repr

def St.init (G : Type) : St G := ⟨0, 0, []⟩

def expired (P : Par) (c t : Nat) : Bool :=
  match P.E with
  | none => false
  | some E => decide (E ≤ c - t)

/-- The per-entry tick rule at the new clock `c'`: expunge, or coarsen **from the stored interval**. -/
def step {G : Type} (P : Par) (c' : Nat) (e : Ent G) : Option (Ent G) :=
  if expired P c' e.t then none
  else let l := level P.A (c' - e.t)
       some { e with lv := l, lo := blk (pw P.b l) e.lo }

inductive Fail where
  | Full | ZeroTick | Unknown | Expunged
deriving DecidableEq, Repr

def append {G : Type} (P : Par) (v : Int) (g : G) (s : St G) : Except Fail (Nat × St G) :=
  match P.Cap with
  | some k => if s.L.length = k then .error .Full
              else .ok (s.nx, ⟨s.c, s.nx + 1, s.L ++ [⟨s.nx, s.c, 0, v, g⟩]⟩)
  | none => .ok (s.nx, ⟨s.c, s.nx + 1, s.L ++ [⟨s.nx, s.c, 0, v, g⟩]⟩)

def tickS {G : Type} (P : Par) (k : Nat) (s : St G) : St G :=
  ⟨s.c + k, s.nx, s.L.filterMap (step P (s.c + k))⟩

def tick {G : Type} (P : Par) (k : Nat) (s : St G) : Except Fail (St G) :=
  if k = 0 then .error .ZeroTick else .ok (tickS P k s)

def find {G : Type} (s : St G) (n : Nat) : Option (Ent G) := s.L.find? (fun e => e.id == n)

def expireNow {G : Type} (s : St G) (n : Nat) : Except Fail (St G) :=
  if s.nx ≤ n then .error .Unknown
  else match find s n with
    | none => .error .Expunged
    | some _ => .ok ⟨s.c, s.nx, s.L.filter (fun e => e.id != n)⟩

/-- `observe(n) = (I_n, ℓ_n)` with `I_n = [lo, hi]`. -/
def observe {G : Type} (P : Par) (s : St G) (n : Nat) : Except Fail ((Int × Int) × Nat) :=
  if s.nx ≤ n then .error .Unknown
  else match find s n with
    | none => .error .Expunged
    | some e => .ok ((e.lo, e.lo + pw P.b e.lv - 1), e.lv)

def precision {G : Type} (P : Par) (s : St G) (n : Nat) : Except Fail Int :=
  (observe P s n).map (fun r => pw P.b r.2)

inductive Verdict where | Consistent | Inconsistent
deriving DecidableEq, Repr

def assertV {G : Type} (P : Par) (s : St G) (n : Nat) (v : Int) : Except Fail Verdict :=
  (observe P s n).map (fun r => if r.1.1 ≤ v ∧ v ≤ r.1.2 then .Consistent else .Inconsistent)

def inWin {G : Type} (t1 t2 : Nat) (e : Ent G) : Bool := decide (t1 ≤ e.t ∧ e.t ≤ t2)

def sumLo {G : Type} (L : List (Ent G)) : Int := (L.map (·.lo)).foldr (· + ·) 0
def sumHi {G : Type} (P : Par) (L : List (Ent G)) : Int :=
  (L.map (fun e => e.lo + pw P.b e.lv - 1)).foldr (· + ·) 0

def sumBounds {G : Type} (P : Par) (s : St G) (t1 t2 : Nat) : Int × Int :=
  let W := s.L.filter (inWin t1 t2)
  (sumLo W, sumHi P W)

def liveCount {G : Type} (s : St G) : Nat := s.L.length

/-! ## PO1: tick composition, on every state -/

theorem step_step {G : Type} (P : Par) (hb : 2 ≤ P.b) {c1 c2 : Nat} (h : c1 ≤ c2) (e : Ent G) :
    (step P c1 e).bind (step P c2) = step P c2 e := by
  unfold step
  have hage : c1 - e.t ≤ c2 - e.t := Nat.sub_le_sub_right h _
  have hlev := level_mono P.A hage
  by_cases h1 : expired P c1 e.t = true
  · have h2 : expired P c2 e.t = true := by
      unfold expired at h1 ⊢
      cases hE : P.E with
      | none => simp [hE] at h1
      | some E => simp [hE] at h1 ⊢; omega
    simp [h1, h2]
  · simp only [h1, Bool.false_eq_true, ite_false, Option.bind_some]
    by_cases h2 : expired P c2 e.t = true
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ite_false]
      rw [blk_nest_pw hb hlev]

theorem tick_tick {G : Type} (P : Par) (hb : 2 ≤ P.b) (k1 k2 : Nat) (s : St G) :
    tickS P k2 (tickS P k1 s) = tickS P (k1 + k2) s := by
  unfold tickS
  simp only [List.filterMap_filterMap, Nat.add_assoc]
  congr 1
  apply congrArg (fun f => List.filterMap f s.L)
  funext e
  exact step_step P hb (c1 := s.c + k1) (c2 := s.c + (k1 + k2)) (by omega) e

/-- `tick(k1); tick(k2) = tick(k1+k2)` as operations (both sides succeed for `k1, k2 ≥ 1`). -/
theorem tick_tick_op {G : Type} (P : Par) (hb : 2 ≤ P.b) {k1 k2 : Nat} (h1 : k1 ≠ 0) (h2 : k2 ≠ 0)
    (s : St G) :
    (tick P k1 s >>= tick P k2) = tick P (k1 + k2) s := by
  unfold tick
  simp only [h1, h2, ite_false, show k1 + k2 ≠ 0 by omega]
  show Except.ok (tickS P k2 (tickS P k1 s)) = _
  rw [tick_tick P hb]

/-! ## Ghost invariant, soundness (PO2), monotone forgetting (PO3) -/

/-- G1 + G2 strengthened with the ghost value: `lo = blk(b^ℓ) g`, `ℓ = level(c − t)`, `t ≤ c`. -/
def EntOK (P : Par) (c : Nat) (e : Ent Int) : Prop :=
  e.t ≤ c ∧ e.lv = level P.A (c - e.t) ∧ e.lo = blk (pw P.b e.lv) e.g

def Inv (P : Par) (s : St Int) : Prop := ∀ e ∈ s.L, EntOK P s.c e

theorem inv_init (P : Par) : Inv P (St.init Int) := by intro e h; simp [St.init] at h

theorem inv_append (P : Par) (v : Int) (s s' : St Int) (n : Nat) (hI : Inv P s)
    (hA : P.A.all (fun a => decide (1 ≤ a)) = true)
    (h : append P v v s = .ok (n, s')) : Inv P s' := by
  have hlev0 : level P.A 0 = 0 := by
    unfold level; rw [List.filter_eq_nil_iff.mpr]; · rfl
    intro a ha; have := (List.all_eq_true.mp hA) a ha; simp at this ⊢; omega
  have key : ∀ e ∈ s.L ++ [⟨s.nx, s.c, 0, v, v⟩], EntOK P s.c e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hI e he
    · simp at he; subst he
      refine ⟨Nat.le_refl _, ?_, ?_⟩
      · simp [hlev0]
      · simp [pw, blk_one]
  unfold append at h
  cases hc : P.Cap with
  | none => simp [hc] at h; obtain ⟨_, rfl⟩ := h; exact key
  | some k =>
    simp [hc] at h; by_cases hk : s.L.length = k
    · simp [hk] at h
    · simp [hk] at h; obtain ⟨_, rfl⟩ := h; exact key

theorem inv_tick (P : Par) (hb : 2 ≤ P.b) (k : Nat) (s : St Int) (hI : Inv P s) :
    Inv P (tickS P k s) := by
  intro e' he'
  simp only [tickS, List.mem_filterMap] at he'
  obtain ⟨e, he, hs⟩ := he'
  obtain ⟨ht, hlv, hlo⟩ := hI e he
  unfold step at hs
  by_cases hx : expired P (s.c + k) e.t = true
  · simp [hx] at hs
  · simp only [hx, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
    subst hs
    have hle : e.lv ≤ level P.A (s.c + k - e.t) := by
      rw [hlv]; exact level_mono _ (by omega)
    refine ⟨show e.t ≤ s.c + k by omega, rfl, ?_⟩
    simp only
    rw [hlo, blk_nest_pw hb hle]

theorem inv_expire (P : Par) (s s' : St Int) (n : Nat) (hI : Inv P s)
    (h : expireNow s n = .ok s') : Inv P s' := by
  unfold expireNow at h
  by_cases h1 : s.nx ≤ n
  · simp [h1] at h
  · simp only [h1, ite_false] at h
    cases hf : find s n with
    | none => simp [hf] at h
    | some _ =>
      simp [hf] at h; subst h
      intro e he; simp at he; exact hI e he.1

/-- **PO2 (soundness).** The original value lies in the stored interval. -/
theorem sound (P : Par) (hb : 2 ≤ P.b) (s : St Int) (hI : Inv P s) :
    ∀ e ∈ s.L, e.lo ≤ e.g ∧ e.g ≤ e.lo + pw P.b e.lv - 1 := by
  intro e he
  obtain ⟨_, _, hlo⟩ := hI e he
  rw [hlo]
  exact ⟨blk_le (pw_pos hb _) _, by have := lt_blk_add (pw_pos hb e.lv) e.g; omega⟩

/-- **PO3 (monotone forgetting).** An entry that survives a tick has an interval containing its
interval before the tick. -/
theorem forget_mono (P : Par) (hb : 2 ≤ P.b) (k : Nat) (s : St Int) (hI : Inv P s)
    (e : Ent Int) (he : e ∈ s.L) (e' : Ent Int) (hs : step P (s.c + k) e = some e') :
    e'.id = e.id ∧ e'.lo ≤ e.lo ∧ e.lo + pw P.b e.lv ≤ e'.lo + pw P.b e'.lv := by
  obtain ⟨ht, hlv, hlo⟩ := hI e he
  unfold step at hs
  by_cases hx : expired P (s.c + k) e.t = true
  · simp [hx] at hs
  · simp only [hx, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
    subst hs
    have hle : e.lv ≤ level P.A (s.c + k - e.t) := by rw [hlv]; exact level_mono _ (by omega)
    refine ⟨rfl, ?_⟩
    show blk (pw P.b (level P.A (s.c + k - e.t))) e.lo ≤ e.lo ∧
      e.lo + pw P.b e.lv ≤ blk (pw P.b (level P.A (s.c + k - e.t))) e.lo + pw P.b (level P.A (s.c + k - e.t))
    rw [hlo, blk_nest_pw hb hle, pw_split P.b hle]
    exact blk_contain (pw_pos hb e.lv) (pw_pos hb (level P.A (s.c + k - e.t) - e.lv)) e.g

/-! ## PO4: roll-forward recovery -/

/-- I1's recovery at the durable clock `c'`: re-apply expunge and coarsening to every stored entry,
from its **current** stored interval. -/
def recover {G : Type} (P : Par) (s : St G) : St G := ⟨s.c, s.nx, s.L.filterMap (step P s.c)⟩

/-- The durable image after the clock record `c' = c + k` is written and an **arbitrary subset**
`done` of the entry rewrites has persisted (any program order, any crash point). -/
def partialTick {G : Type} (P : Par) (k : Nat) (done : Ent G → Bool) (s : St G) : St G :=
  ⟨s.c + k, s.nx, s.L.filterMap (fun e => if done e then step P (s.c + k) e else some e)⟩

theorem step_idem {G : Type} (P : Par) (hb : 2 ≤ P.b) (c : Nat) (e : Ent G) :
    (step P c e).bind (step P c) = step P c e := step_step P hb (Nat.le_refl c) e

theorem recover_partial {G : Type} (P : Par) (hb : 2 ≤ P.b) (k : Nat) (done : Ent G → Bool)
    (s : St G) : recover P (partialTick P k done s) = tickS P k s := by
  unfold recover partialTick tickS
  simp only [List.filterMap_filterMap]
  congr 1
  apply congrArg (fun f => List.filterMap f s.L)
  funext e
  by_cases hd : done e = true
  · simp only [hd, ite_true]; exact step_idem P hb _ e
  · simp [hd]

theorem recover_idem {G : Type} (P : Par) (hb : 2 ≤ P.b) (s : St G) :
    recover P (recover P s) = recover P s := by
  unfold recover
  simp only [List.filterMap_filterMap]
  congr 1
  apply congrArg (fun f => List.filterMap f s.L)
  funext e; exact step_idem P hb _ e

/-- Recovery of a completed tick changes nothing (crash after the last rewrite). -/
theorem recover_complete {G : Type} (P : Par) (hb : 2 ≤ P.b) (k : Nat) (s : St G) :
    recover P (tickS P k s) = tickS P k s := by
  have := recover_partial P hb k (fun _ => true) s
  unfold partialTick at this; simp at this
  rw [← this]; exact recover_idem P hb _

/-! ## PO5: `sum_bounds` -/

def sumG (L : List (Ent Int)) : Int := (L.map (·.g)).foldr (· + ·) 0
def width (P : Par) (L : List (Ent Int)) : Int :=
  (L.map (fun e => pw P.b e.lv - 1)).foldr (· + ·) 0

theorem sum_bounds_list (P : Par) (hb : 2 ≤ P.b) (L : List (Ent Int))
    (h : ∀ e ∈ L, e.lo ≤ e.g ∧ e.g ≤ e.lo + pw P.b e.lv - 1) :
    sumLo L ≤ sumG L ∧ sumG L ≤ sumHi P L ∧ sumHi P L - sumLo L = width P L := by
  induction L with
  | nil => simp [sumLo, sumG, sumHi, width]
  | cons a L ih =>
    have ha := h a (List.mem_cons_self ..)
    have ih := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [sumLo, sumG, sumHi, width, List.map_cons, List.foldr_cons] at ih ⊢
    omega

/-- **PO5.** `sum_bounds(t1,t2)` contains the true sum of the original values of the live entries
in the window, and its width is `Σ (b^{ℓ_n} − 1)`. -/
theorem sum_bounds_sound (P : Par) (hb : 2 ≤ P.b) (s : St Int) (hI : Inv P s) (t1 t2 : Nat) :
    let W := s.L.filter (inWin t1 t2)
    (sumBounds P s t1 t2).1 ≤ sumG W ∧ sumG W ≤ (sumBounds P s t1 t2).2 ∧
    (sumBounds P s t1 t2).2 - (sumBounds P s t1 t2).1 = width P W := by
  intro W
  exact sum_bounds_list P hb W (fun e he => sound P hb s hI e (List.mem_filter.mp he).1)

/-! ## PO7: expunged ids form a downward-closed set (append and tick only) -/

def live {G : Type} (s : St G) (n : Nat) : Prop := ∃ e ∈ s.L, e.id = n

def PInv {G : Type} (s : St G) : Prop :=
  (∀ e ∈ s.L, e.t ≤ s.c ∧ e.id < s.nx) ∧
  (∀ e ∈ s.L, ∀ e' ∈ s.L, e.id ≤ e'.id → e.t ≤ e'.t) ∧
  (∀ n n', n' ≤ n → n < s.nx → ¬ live s n → ¬ live s n')

theorem prefix_inv_init (G : Type) : PInv (St.init G) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [St.init, live]

theorem prefix_inv_append {G : Type} (P : Par) (v : Int) (g : G) (s s' : St G) (n : Nat)
    (hI : PInv s) (h : append P v g s = .ok (n, s')) : PInv s' := by
  obtain ⟨h1, h2, h3⟩ := hI
  have key : PInv (⟨s.c, s.nx + 1, s.L ++ [⟨s.nx, s.c, 0, v, g⟩]⟩ : St G) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · have := h1 e he; exact ⟨this.1, by simp; omega⟩
      · simp at he; subst he; simp
    · intro e he e' he' hid
      rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp he' with he' | he'
      · exact h2 e he e' he' hid
      · simp at he'; subst he'; exact (h1 e he).1
      · simp at he; subst he; have := (h1 e' he').2; simp at hid; omega
      · simp at he he'; subst he; subst he'; exact Nat.le_refl _
    · intro m m' hm hlt hnl hl'
      simp only [live, List.mem_append, List.mem_singleton] at hnl hl'
      obtain ⟨e', he', hid'⟩ := hl'
      have hm_ne : m ≠ s.nx := by
        intro hmn; apply hnl; exact ⟨⟨s.nx, s.c, 0, v, g⟩, Or.inr rfl, hmn.symm⟩
      have hmlt : m < s.nx := by simp at hlt; omega
      rcases he' with he' | he'
      · exact h3 m m' hm hmlt (fun ⟨e, he, hid⟩ => hnl ⟨e, Or.inl he, hid⟩) ⟨e', he', hid'⟩
      · subst he'; simp at hid'; omega
  unfold append at h
  cases hc : P.Cap with
  | none => simp [hc] at h; obtain ⟨_, rfl⟩ := h; exact key
  | some k =>
    simp [hc] at h; by_cases hk : s.L.length = k
    · simp [hk] at h
    · simp [hk] at h; obtain ⟨_, rfl⟩ := h; exact key

theorem prefix_inv_tick {G : Type} (P : Par) (k : Nat) (s : St G) (hI : PInv s) :
    PInv (tickS P k s) := by
  obtain ⟨h1, h2, h3⟩ := hI
  have mem : ∀ e', e' ∈ (tickS P k s).L ↔ ∃ e ∈ s.L, step P (s.c + k) e = some e' := by
    intro e'; simp [tickS]
  have stepf : ∀ (e e' : Ent G), step P (s.c + k) e = some e' →
      e'.id = e.id ∧ e'.t = e.t ∧ expired P (s.c + k) e.t = false := by
    intro e e' hs; unfold step at hs
    by_cases hx : expired P (s.c + k) e.t = true
    · simp [hx] at hs
    · simp only [hx, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
      subst hs; simp at hx; exact ⟨rfl, rfl, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e' he'
    obtain ⟨e, he, hs⟩ := (mem e').1 he'
    obtain ⟨hid, ht, _⟩ := stepf e e' hs
    have := h1 e he; simp [tickS]; omega
  · intro a ha b hb hab
    obtain ⟨e, he, hs⟩ := (mem a).1 ha
    obtain ⟨f, hf, hs'⟩ := (mem b).1 hb
    obtain ⟨i1, t1, _⟩ := stepf e a hs
    obtain ⟨i2, t2, _⟩ := stepf f b hs'
    rw [t1, t2]; exact h2 e he f hf (by omega)
  · intro m m' hm hlt hnl hl'
    obtain ⟨b, hb, hidb⟩ := hl'
    obtain ⟨f, hf, hs'⟩ := (mem b).1 hb
    obtain ⟨if', tf', xf'⟩ := stepf f b hs'
    by_cases hlm : live s m
    · obtain ⟨e, he, hide⟩ := hlm
      -- e is live before but not after, so it expired; f has a smaller id, so it expired too
      have hex : expired P (s.c + k) e.t = true := by
        cases hstep : step P (s.c + k) e with
        | none =>
          unfold step at hstep
          by_cases hx : expired P (s.c + k) e.t = true
          · exact hx
          · simp [hx] at hstep
        | some e'' =>
          exfalso; apply hnl
          obtain ⟨i3, _, _⟩ := stepf e e'' hstep
          exact ⟨e'', (mem e'').2 ⟨e, he, hstep⟩, by rw [i3, hide]⟩
      have htle : f.t ≤ e.t := h2 f hf e he (by omega)
      have : expired P (s.c + k) f.t = true := by
        unfold expired at hex ⊢
        cases hE : P.E with
        | none => simp [hE] at hex
        | some E => simp [hE] at hex ⊢; omega
      rw [this] at xf'; exact Bool.noConfusion xf'
    · exact h3 m m' hm (by simpa [tickS] using hlt) hlm ⟨f, hf, by rw [← if', hidb]⟩


/-! ## G3 and G4 -/

/-- **G3** after every tick: no live entry has age `≥ E` (ages change only at ticks; an appended
entry has age 0 < E because `E > a_K ≥ 1`). -/
theorem g3_tick {G : Type} (P : Par) (k : Nat) (s : St G) :
    ∀ e ∈ (tickS P k s).L, expired P (tickS P k s).c e.t = false := by
  intro e' he'
  simp only [tickS, List.mem_filterMap] at he'
  obtain ⟨e, _, hs⟩ := he'
  unfold step at hs
  by_cases hx : expired P (s.c + k) e.t = true
  · simp [hx] at hs
  · simp only [hx, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
    subst hs; simpa [tickS] using hx

/-- **G4**: `|dom L| ≤ Cap` is preserved by `append` (its `Full` guard) and `tick`. -/
def CapOK {G : Type} (P : Par) (s : St G) : Prop :=
  ∀ k, P.Cap = some k → s.L.length ≤ k

theorem g4_append {G : Type} (P : Par) (v : Int) (g : G) (s s' : St G) (n : Nat)
    (hI : CapOK P s) (h : append P v g s = .ok (n, s')) : CapOK P s' := by
  intro k hk
  unfold append at h; rw [hk] at h
  by_cases hl : s.L.length = k
  · simp [hl] at h
  · simp [hl] at h; obtain ⟨_, rfl⟩ := h
    have := hI k hk; simp; omega

theorem g4_tick {G : Type} (P : Par) (k : Nat) (s : St G) (hI : CapOK P s) :
    CapOK P (tickS P k s) := by
  intro m hm
  exact Nat.le_trans (List.length_filterMap_le _ _) (hI m hm)

/-! ## Example run (I1): b = 10, A = (5, 20), E = 50, Cap = ∞ -/

def P0 : Par := ⟨10, [5, 20], some 50, none⟩

def okv {α : Type} : Except Fail α → Option α
  | .ok a => some a
  | .error _ => none

def r1 := okv (append P0 1234 () (St.init Unit))           -- id 0
def s1 : St Unit := ⟨0, 1, [⟨0, 0, 0, 1234, ()⟩]⟩
def s2 : St Unit := tickS P0 3 s1                            -- c = 3
def r3 := okv (append P0 (-7) () s2)                         -- id 1
def s3 : St Unit := ⟨3, 2, [⟨0, 0, 0, 1234, ()⟩, ⟨1, 3, 0, -7, ()⟩]⟩
def s4 : St Unit := tickS P0 2 s3                            -- c = 5
def s5 : St Unit := tickS P0 18 s4                           -- c = 23
def s6 : St Unit := tickS P0 27 s5                           -- c = 50

theorem ex_append0 : r1 = some (0, s1) := by decide
theorem ex_append1 : r3 = some (1, s3) := by decide
theorem ex_c5 : s4 = ⟨5, 2, [⟨0, 0, 1, 1230, ()⟩, ⟨1, 3, 0, -7, ()⟩]⟩ := by decide
theorem ex_c23 : s5 = ⟨23, 2, [⟨0, 0, 2, 1200, ()⟩, ⟨1, 3, 2, -100, ()⟩]⟩ := by decide
theorem ex_obs23 :
    observe P0 s5 0 = .ok ((1200, 1299), 2) ∧
    assertV P0 s5 0 1250 = .ok .Consistent ∧
    assertV P0 s5 0 1300 = .ok .Inconsistent ∧
    sumBounds P0 s5 0 23 = (1100, 1298) := by decide
/-- The path via level 1 agrees (`[−10,−1]` then `[−100,−1]`) with direct coarsening. -/
theorem ex_path : blk 100 (blk 10 (-7)) = -100 ∧ blk 10 (-7) = -10 ∧ blk 100 (-7) = -100 := by decide
theorem ex_c50 : s6 = ⟨50, 2, [⟨1, 3, 2, -100, ()⟩]⟩ := by decide
theorem ex_obs50 :
    observe P0 s6 0 = .error .Expunged ∧ observe P0 s6 5 = .error .Unknown ∧
    sumBounds P0 s6 0 50 = (-100, -1) := by decide
/-- Crash during `tick(1)` after the clock record `c' = 51`, before (or after) the entry rewrite. -/
theorem ex_crash :
    recover P0 (partialTick P0 1 (fun _ => false) s6) = ⟨51, 2, [⟨1, 3, 2, -100, ()⟩]⟩ ∧
    recover P0 (partialTick P0 1 (fun _ => true) s6) = ⟨51, 2, [⟨1, 3, 2, -100, ()⟩]⟩ := by decide
theorem ex_tick0 : tick P0 0 s6 = .error .ZeroTick := by decide

/-- PO7's proviso is needed: with `expire_now`, the expunged ids need not be downward closed. -/
theorem cex_expire_now :
    expireNow (⟨0, 2, [⟨0, 0, 0, 5, ()⟩, ⟨1, 0, 0, 6, ()⟩]⟩ : St Unit) 1 =
      .ok ⟨0, 2, [⟨0, 0, 0, 5, ()⟩]⟩ := by decide

end Quintessence.Validation.V3.I1

#print axioms Quintessence.Validation.V3.I1.blk_nest
#print axioms Quintessence.Validation.V3.I1.tick_tick
#print axioms Quintessence.Validation.V3.I1.sound
#print axioms Quintessence.Validation.V3.I1.forget_mono
#print axioms Quintessence.Validation.V3.I1.recover_partial
#print axioms Quintessence.Validation.V3.I1.recover_idem
#print axioms Quintessence.Validation.V3.I1.sum_bounds_sound
#print axioms Quintessence.Validation.V3.I1.prefix_inv_tick
#print axioms Quintessence.Validation.V3.I1.inv_append
#print axioms Quintessence.Validation.V3.I1.ex_c23
#print axioms Quintessence.Validation.V3.I1.g4_append
#print axioms Quintessence.Validation.V3.I1.g3_tick
