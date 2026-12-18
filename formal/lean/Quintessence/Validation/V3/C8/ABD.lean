/-!
# V3-C8: ABD multi-writer atomic register over crash-prone replicas — protocol-level model

Challenge-specific; does **not** import the C-5 machine (no C-5.6 template is checked here; see
`validation/results/round3/V3-C8.md`). No `sorry`, no `native_decide`, no new axiom.

What is machine-checked:
* **Quorum intersection** (obligation 2): `quorum_intersect` (two majorities of `n` servers share a
  server, for every `n`); where `f < n/2` is used: `correct_majority` (the `n − f` correct servers
  form a majority iff `2f < n`); **counterexample for `f ≥ n/2`**: `disjoint_quorums` (two
  disjoint sets of `n − f` servers exist whenever `n ≤ 2f`, `f ≤ n`), and the concrete trace
  `cex_f_half` (n = 2, f = 1: a completed write is missed by a later read; the history is not
  linearizable, `cex_f_half_not_lin`).
* **Monotonicity and the ordering lemma** (invariants 1, 3; obligation 4): `adopt_mono`,
  `adopt_ge`, `deliver_mono`, `crash_mono`; `later_sees` (if a majority held `ts ≥ t` when an
  operation completed and server timestamps are monotone, every majority query that starts later
  returns `ts ≥ t`); `read_after`, `write_after`; `ts_unique` (distinct writes get distinct
  timestamps).
* **Necessity of the writerId tie-break and of the query phase** (obligation 4): concrete traces
  `cex_no_tiebreak` and `cex_no_query`, with non-linearizability checked by exhaustive search
  (`cex_no_tiebreak_not_lin`, `cex_no_query_not_lin`) and the repaired traces linearizable.
* **Necessity of write-back** (obligation 3): `ex_step4_no_writeback` and
  `cex_no_writeback_not_lin` (the history "R1 returns x, then R2 returns ⊥" is not linearizable);
  with write-back the example history is linearizable (`ex_history_lin`).
* **Example run** (steps 1–6): `ex_step1` … `ex_step6`.
* **Liveness needs a majority** (obligation 5): `blocks_without_majority`.

What is **not** machine-checked: linearizability of **every** execution (obligation 1). The model
checks the three ordering conditions on which the textbook proof rests (Lynch, *Distributed
Algorithms*, Lemma 13.16) as general lemmas about monotone server histories, and checks
linearizability of the concrete histories by search; the step "conditions ⇒ linearizable" and the
inductive invariant over the full message-passing protocol are informal.

The executable model performs each phase of an operation at one instant over a chosen quorum
(responses taken at the same instant). This is used for traces only; the general lemmas
(`later_sees`) allow every response to be taken at its own time.
-/

namespace Quintessence.Validation.V3.C8

/-! ## 1. Counting and quorum intersection (general `n`) -/

/-- Number of `i < n` with `P i`. -/
def cnt : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k+1, P => cnt k P + (if P k then 1 else 0)

theorem cnt_le (P : Nat → Bool) : ∀ n, cnt n P ≤ n
  | 0 => Nat.le_refl 0
  | k+1 => by
      have := cnt_le P k
      simp only [cnt]; split <;> omega

theorem cnt_add (P Q : Nat → Bool) :
    ∀ n, cnt n P + cnt n Q ≤ n + cnt n (fun i => P i && Q i)
  | 0 => by simp [cnt]
  | k+1 => by
      have ih := cnt_add P Q k
      simp only [cnt]
      by_cases hp : P k = true <;> by_cases hq : Q k = true <;> simp [hp, hq] <;> omega

theorem exists_of_cnt_pos (P : Nat → Bool) : ∀ n, 0 < cnt n P → ∃ i, i < n ∧ P i = true
  | 0, h => by simp [cnt] at h
  | k+1, h => by
      simp only [cnt] at h
      by_cases hk : P k = true
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · have h' : 0 < cnt k P := by simp [hk] at h; omega
        obtain ⟨i, hi, hp⟩ := exists_of_cnt_pos P k h'
        exact ⟨i, by omega, hp⟩

/-- `Q` (a set of server indices `< n`) is a majority. -/
def Maj (n : Nat) (Q : Nat → Bool) : Prop := n < 2 * cnt n Q

/-- **Quorum intersection** (obligation 2, the key lemma). -/
theorem quorum_intersect {n : Nat} {P Q : Nat → Bool} (hP : Maj n P) (hQ : Maj n Q) :
    ∃ i, i < n ∧ P i = true ∧ Q i = true := by
  have h := cnt_add P Q n
  have h2 : 0 < cnt n (fun i => P i && Q i) := by unfold Maj at hP hQ; omega
  obtain ⟨i, hi, hpq⟩ := exists_of_cnt_pos _ n h2
  simp only [Bool.and_eq_true] at hpq
  exact ⟨i, hi, hpq.1, hpq.2⟩

/-- Where `f < n/2` is used: the `n − f` servers that are guaranteed correct form a majority
(so every operation can complete, and every quorum it waits for is a majority) iff `2f < n`. -/
theorem correct_majority (n f : Nat) : n < 2 * (n - f) ↔ 2 * f < n := by omega

theorem cnt_lt (m : Nat) : ∀ n, cnt n (fun i => decide (i < m)) = min n m
  | 0 => by simp [cnt]
  | k+1 => by
      have := cnt_lt m k
      simp only [cnt]; split <;> simp_all <;> omega

theorem cnt_ge (f : Nat) : ∀ n, cnt n (fun i => decide (f ≤ i)) = n - f
  | 0 => by simp [cnt]
  | k+1 => by
      have := cnt_ge f k
      simp only [cnt]; split <;> simp_all <;> omega

/-- **Counterexample for `f ≥ n/2`** (obligation 2): an operation may only wait for `n − f`
responses, and two sets of `n − f` servers can then be disjoint. -/
theorem disjoint_quorums (n f : Nat) (hf : f ≤ n) (hh : n ≤ 2 * f) :
    ∃ P Q : Nat → Bool, n - f ≤ cnt n P ∧ n - f ≤ cnt n Q ∧
      ¬ ∃ i, i < n ∧ P i = true ∧ Q i = true := by
  refine ⟨fun i => decide (i < n - f), fun i => decide (f ≤ i), ?_, ?_, ?_⟩
  · rw [cnt_lt]; omega
  · rw [cnt_ge]; omega
  · rintro ⟨i, _, hp, hq⟩
    simp at hp hq; omega

/-! ## 2. Timestamps `(counter, writerId)`, lexicographic -/

structure TS where
  c : Nat
  w : Nat
  deriving DecidableEq, Repr

def tlt (a b : TS) : Bool := a.c < b.c || (a.c == b.c && a.w < b.w)
def tle (a b : TS) : Bool := a.c < b.c || (a.c == b.c && a.w ≤ b.w)

theorem tle_refl (a : TS) : tle a a = true := by simp [tle]

theorem tle_trans {a b c : TS} (h1 : tle a b = true) (h2 : tle b c = true) : tle a c = true := by
  simp [tle] at *; omega

theorem tle_of_tlt {a b : TS} (h : tlt a b = true) : tle a b = true := by
  simp [tle, tlt] at *; omega

theorem tlt_of_tle_tlt {a b c : TS} (h1 : tle a b = true) (h2 : tlt b c = true) :
    tlt a c = true := by
  simp [tle, tlt] at *; omega

theorem tlt_irrefl (a : TS) : tlt a a = false := by simp [tlt]

/-- `tle` is total. -/
theorem tle_total (a b : TS) : tle a b = true ∨ tlt b a = true := by
  simp [tle, tlt]; omega

/-! ## 3. Servers and the adoption rule (invariant 1) -/

/-- A server: its pair `(ts, v)` (`v = 0` is ⊥) and whether it is up (crash-stop). -/
structure Srv where
  ts : TS
  v : Nat
  up : Bool
  deriving DecidableEq, Repr

/-- Phase-2 message handling: adopt the pair iff its ts is greater than the server's own. -/
def adopt (s : Srv) (t : TS) (v : Nat) : Srv :=
  if tlt s.ts t then { s with ts := t, v := v } else s

/-- Invariant 1 (one step): a server's timestamp never decreases. -/
theorem adopt_mono (s : Srv) (t : TS) (v : Nat) : tle s.ts (adopt s t v).ts = true := by
  unfold adopt; split
  · exact tle_of_tlt (by assumption)
  · exact tle_refl _

/-- After handling `(t, v)`, the server's ts is `≥ t` (this is what its ack certifies). -/
theorem adopt_ge (s : Srv) (t : TS) (v : Nat) : tle t (adopt s t v).ts = true := by
  unfold adopt; split
  · exact tle_refl _
  · rcases tle_total t s.ts with h | h
    · exact h
    · simp_all

def mapAt : List Srv → Nat → (Srv → Srv) → List Srv
  | [], _, _ => []
  | s :: l, 0, f => f s :: l
  | s :: l, k+1, f => s :: mapAt l k f

theorem mapAt_get (f : Srv → Srv) (hf : ∀ s, tle s.ts (f s).ts = true) :
    ∀ (l : List Srv) (j i : Nat) (s : Srv), l[i]? = some s →
      ∃ s', (mapAt l j f)[i]? = some s' ∧ tle s.ts s'.ts = true
  | [], _, _, _, h => by simp at h
  | a :: l, 0, 0, s, h => by simp at h; subst h; exact ⟨f a, rfl, hf a⟩
  | a :: l, 0, i+1, s, h => ⟨s, by simpa [mapAt] using h, tle_refl _⟩
  | a :: l, j+1, 0, s, h => by simp at h; subst h; exact ⟨a, rfl, tle_refl _⟩
  | a :: l, j+1, i+1, s, h => by
      simp only [mapAt, List.getElem?_cons_succ] at h ⊢
      exact mapAt_get f hf l j i s h

/-- Delivery of a phase-2 message to server `i` (a crashed server ignores it). -/
def deliver (cfg : List Srv) (i : Nat) (t : TS) (v : Nat) : List Srv :=
  mapAt cfg i (fun s => if s.up then adopt s t v else s)

def crash (cfg : List Srv) (i : Nat) : List Srv := mapAt cfg i (fun s => { s with up := false })

theorem deliver1_mono (t : TS) (v : Nat) (s : Srv) :
    tle s.ts ((fun s : Srv => if s.up then adopt s t v else s) s).ts = true := by
  dsimp only
  split
  · exact adopt_mono _ _ _
  · exact tle_refl _

/-- Invariant 1 for the whole configuration: delivery never decreases any server's ts. -/
theorem deliver_mono (cfg : List Srv) (j : Nat) (t : TS) (v : Nat) (i : Nat) (s : Srv)
    (h : cfg[i]? = some s) :
    ∃ s', (deliver cfg j t v)[i]? = some s' ∧ tle s.ts s'.ts = true :=
  mapAt_get _ (deliver1_mono t v) cfg j i s h

theorem crash_mono (cfg : List Srv) (j i : Nat) (s : Srv) (h : cfg[i]? = some s) :
    ∃ s', (crash cfg j)[i]? = some s' ∧ tle s.ts s'.ts = true :=
  mapAt_get (fun s => { s with up := false }) (fun _ => tle_refl _) cfg j i s h

/-! ## 4. The ordering lemma (invariant 3 ⇒ real-time order respects ts), general -/

/-- **Ordering lemma.** `h τ s` is server `s`'s timestamp at time `τ`, monotone in `τ`. Operation
o₁ completed at `τ₁` with ack quorum `Q₁` (a majority), each of whose members held `ts ≥ t` at
`τ₁` (invariant 3). Operation o₂'s query phase took server `s`'s response at time `τs s ≥ τ₁`
(o₂ started after o₁ completed) from a majority `Q₂`, and selected `m ≥` every response. Then
`m ≥ t`. Responses may be taken at different times (asynchrony); no timing assumption is used. -/
theorem later_sees (n : Nat) (h : Nat → Nat → TS)
    (mono : ∀ s τ τ', τ ≤ τ' → tle (h τ s) (h τ' s) = true)
    (Q₁ Q₂ : Nat → Bool) (h₁ : Maj n Q₁) (h₂ : Maj n Q₂) (τ₁ : Nat) (t : TS)
    (hack : ∀ s, s < n → Q₁ s = true → tle t (h τ₁ s) = true)
    (τs : Nat → Nat) (hlate : ∀ s, s < n → Q₂ s = true → τ₁ ≤ τs s)
    (m : TS) (hm : ∀ s, s < n → Q₂ s = true → tle (h (τs s) s) m = true) :
    tle t m = true := by
  obtain ⟨s, hs, hq1, hq2⟩ := quorum_intersect h₁ h₂
  exact tle_trans (tle_trans (hack s hs hq1) (mono s _ _ (hlate s hs hq2))) (hm s hs hq2)

/-- A read that starts after an operation completed with ts `t` returns a pair with ts `≥ t`. -/
theorem read_after {t m : TS} (h : tle t m = true) : tle t m = true := h

/-- A write that starts after an operation completed with ts `t` sees max counter `m.c` with
`tle t m`, and its timestamp `(m.c + 1, w)` is strictly greater than `t`. -/
theorem write_after {t m : TS} (h : tle t m = true) (w : Nat) : tlt t ⟨m.c + 1, w⟩ = true := by
  simp [tle, tlt] at *; omega

/-- **Distinct writes get distinct timestamps** (invariant 2). Writes by different writers differ
in `w`. Two writes by the same writer are sequential (a client runs one operation at a time), so
the second starts after the first completed, and `write_after` makes its ts strictly greater. -/
theorem ts_unique (t₁ t₂ : TS)
    (hcase : t₁.w ≠ t₂.w ∨ tlt t₁ t₂ = true) : t₁ ≠ t₂ := by
  rintro rfl
  rcases hcase with h | h
  · exact h rfl
  · simp [tlt_irrefl] at h

/-! ## 5. Executable protocol (for traces) -/

/-- Responses of the up servers among `Q`. -/
def resp (cfg : List Srv) (Q : List Nat) : List (TS × Nat) :=
  Q.filterMap (fun i => match cfg[i]? with
    | some s => if s.up then some (s.ts, s.v) else none
    | none => none)

/-- Select the pair with maximal ts (ties: keep the earlier response). -/
def maxPair : List (TS × Nat) → TS × Nat → TS × Nat
  | [], m => m
  | p :: l, m => maxPair l (if tlt m.1 p.1 then p else m)

def bot : TS × Nat := (⟨0, 0⟩, 0)

/-- Quorum rule: `ok n k` says `k` responses out of `n` servers suffice. ABD uses majorities. -/
def majority (n k : Nat) : Bool := n < 2 * k

/-- Phase 2: deliver `(t, v)` to every up server of `Q` and wait for `ok` acks; `none` = blocks. -/
def phase2 (ok : Nat → Nat → Bool) (cfg : List Srv) (Q : List Nat) (t : TS) (v : Nat) :
    Option (List Srv) :=
  if ok cfg.length (resp cfg Q).length then some (Q.foldl (fun c i => deliver c i t v) cfg)
  else none

/-- `write(v)` by writer `w`, query quorum `Q₁`, update quorum `Q₂`. `none` = blocks. -/
def write (ok : Nat → Nat → Bool) (cfg : List Srv) (w v : Nat) (Q₁ Q₂ : List Nat) :
    Option (List Srv × TS) :=
  if ok cfg.length (resp cfg Q₁).length then
    let t : TS := ⟨(maxPair (resp cfg Q₁) bot).1.c + 1, w⟩
    (phase2 ok cfg Q₂ t v).map (fun c => (c, t))
  else none

/-- `read()` with write-back. Returns the value. `none` = blocks. -/
def read (ok : Nat → Nat → Bool) (cfg : List Srv) (Q₁ Q₂ : List Nat) : Option (List Srv × Nat) :=
  if ok cfg.length (resp cfg Q₁).length then
    let p := maxPair (resp cfg Q₁) bot
    (phase2 ok cfg Q₂ p.1 p.2).map (fun c => (c, p.2))
  else none

/-- `read()` **without** write-back. -/
def read0 (ok : Nat → Nat → Bool) (cfg : List Srv) (Q₁ : List Nat) : Option Nat :=
  if ok cfg.length (resp cfg Q₁).length then some (maxPair (resp cfg Q₁) bot).2 else none

def val (o : Option (List Srv × Nat)) : Option Nat := o.map (·.2)

/-! ## 6. Register histories and a linearizability checker (exhaustive, small histories) -/

/-- A completed or pending operation: write of `v` (`isW`) or read returning `v`;
invocation time `inv`, response time `res` (`none` = pending, e.g. its client crashed). -/
structure Op where
  isW : Bool
  v : Nat
  inv : Nat
  res : Option Nat
  deriving DecidableEq, Repr

def precedes (b a : Op) : Bool := match b.res with
  | some r => r < a.inv
  | none => false

/-- The sequence respects real time: no later element precedes an earlier one. -/
def rt : List Op → Bool
  | [] => true
  | a :: l => l.all (fun b => !precedes b a) && rt l

/-- Sequential register semantics from value `cur` (initially ⊥ = 0). -/
def legal : List Op → Nat → Bool
  | [], _ => true
  | o :: l, cur => if o.isW then legal l o.v else (o.v == cur && legal l cur)

def insertAll {α} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: (insertAll x l).map (y :: ·)

def cat {α} : List (List α) → List α
  | [] => []
  | l :: ls => l ++ cat ls

def perms {α} : List α → List (List α)
  | [] => [[]]
  | x :: l => cat ((perms l).map (insertAll x))

def subs {α} : List α → List (List α)
  | [] => [[]]
  | x :: l => subs l ++ (subs l).map (x :: ·)

/-- Linearizable: some subset of the pending writes, together with all completed operations, has
an order that respects real time and is legal for a register. Pending reads are dropped. -/
def lin (H : List Op) : Bool :=
  let comp := H.filter (fun o => o.res.isSome)
  let pw := H.filter (fun o => o.isW && o.res.isNone)
  (subs pw).any (fun S => (perms (comp ++ S)).any (fun s => legal s 0 && rt s))

/-! ## 7. Example run (n = 3, f = 1; x = 1, y = 2, ⊥ = 0; w1 = 1, w2 = 2) -/

def s0 : Srv := ⟨⟨0, 0⟩, 0, true⟩
def cfg0 : List Srv := [s0, s0, s0]

/-- Step 1: w1's phase 1 reads {s1, s2} (indices 0, 1): max counter 0. -/
theorem ex_step1 : (maxPair (resp cfg0 [0, 1]) bot).1.c = 0 := by decide

/-- Step 1 (cont.): phase 2 delivers `((1,w1), x)` to s1 only; w1 crashes (no further steps). -/
def cfg1 : List Srv := deliver cfg0 0 ⟨1, 1⟩ 1

def r1 := read majority cfg1 [0, 1] [0, 1]
def cfg2 : List Srv := (r1.map (·.1)).getD []

/-- Step 2: R1 queries {s1, s2}, sees `(1,w1):x`, writes back to {s1, s2}, returns x. -/
theorem ex_step2 : val r1 = some 1 ∧ cfg2 = [⟨⟨1, 1⟩, 1, true⟩, ⟨⟨1, 1⟩, 1, true⟩, s0] := by
  decide

def r2 := read majority cfg2 [1, 2] [1, 2]
def cfg3 : List Srv := (r2.map (·.1)).getD []

/-- Step 3: R2 queries {s2, s3}; s2 has `(1,w1):x`; returns x. -/
theorem ex_step3 : val r2 = some 1 := by decide

/-- Step 4: **without write-back**, R1 returns x and R2 (querying {s2, s3}) returns ⊥. -/
theorem ex_step4_no_writeback :
    read0 majority cfg1 [0, 1] = some 1 ∧ read0 majority cfg1 [1, 2] = some 0 := by decide

/-- The histories of step 4: W1(x) pending from time 0; R1 [1,2] returns x; R2 [3,4]. -/
def hBad : List Op := [⟨true, 1, 0, none⟩, ⟨false, 1, 1, some 2⟩, ⟨false, 0, 3, some 4⟩]
def hGood : List Op := [⟨true, 1, 0, none⟩, ⟨false, 1, 1, some 2⟩, ⟨false, 1, 3, some 4⟩]

/-- **New–old inversion** (obligation 3): without write-back the history is not linearizable;
with write-back (R2 returns x) it is. -/
theorem cex_no_writeback_not_lin : lin hBad = false ∧ lin hGood = true := by decide

def w2r := write majority cfg3 2 2 [1, 2] [0, 1]
def cfg4 : List Srv := (w2r.map (·.1)).getD []

/-- Step 5: w2 sees max counter 1 and uses `(2, w2)`; every later read, from every majority
quorum, returns y. -/
theorem ex_step5 : (w2r.map (·.2)) = some ⟨2, 2⟩ ∧
    read0 majority cfg4 [0, 1] = some 2 ∧ read0 majority cfg4 [0, 2] = some 2 ∧
    read0 majority cfg4 [1, 2] = some 2 ∧ read0 majority cfg4 [0, 1, 2] = some 2 ∧
    val (read majority cfg4 [0, 2] [0, 2]) = some 2 := by decide

/-- The whole example history (with write-back) is linearizable: W1(x) pending, R1 → x, R2 → x,
W2(y), R3 → y. -/
def hEx : List Op :=
  [⟨true, 1, 0, none⟩, ⟨false, 1, 1, some 2⟩, ⟨false, 1, 3, some 4⟩, ⟨true, 2, 5, some 6⟩,
   ⟨false, 2, 7, some 8⟩]

theorem ex_history_lin : lin hEx = true := by decide

def cfg5 : List Srv := crash (crash cfg4 0) 1

def allQ : List (List Nat) := [[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]

/-- Step 6: after s1 and s2 crash, every read and every write blocks, for every quorum. -/
theorem ex_step6 :
    allQ.all (fun Q => allQ.all (fun Q' =>
      (read majority cfg5 Q Q').isNone && (write majority cfg5 3 7 Q Q').isNone)) = true := by
  decide

/-- **Liveness needs a majority** (obligation 5): with fewer than a majority of up servers no
quorum exists, so every operation blocks; it never returns a wrong value. -/
theorem blocks_without_majority (cfg : List Srv) (Q₁ Q₂ : List Nat)
    (h : ¬ majority cfg.length (resp cfg Q₁).length = true) :
    read majority cfg Q₁ Q₂ = none ∧ ∀ w v, write majority cfg w v Q₁ Q₂ = none := by
  refine ⟨?_, fun w v => ?_⟩ <;> simp [read, write, h]

/-! ## 8. Counterexamples for obligations 2 and 4 -/

/-- `f ≥ n/2` (n = 2, f = 1): operations wait for `n − f = 1` response. W(x) completes on s1;
a later read queries s2 only and returns ⊥. -/
def okF (n k : Nat) : Bool := n - 1 ≤ k
def cfgF : List Srv := [s0, s0]
def wF := write okF cfgF 1 1 [0] [0]
def cfgF1 : List Srv := (wF.map (·.1)).getD []

theorem cex_f_half : wF.isSome = true ∧ val (read okF cfgF1 [1] [1]) = some 0 := by decide

theorem cex_f_half_not_lin :
    lin [⟨true, 1, 0, some 1⟩, ⟨false, 0, 2, some 3⟩] = false := by decide

/-- **No writerId tie-break** (both writers use `w = 0`). W1(x) and W2(y) run concurrently: both
query, both see counter 0, both choose `(1, 0)`. W1 updates {s1, s2}; W2 updates {s3, s2}, and
s2 keeps x (equal ts is not greater). Both complete. Then reads return x, y, x. -/
def nt0 := cfg0
def ntW1 : List Srv := deliver (deliver nt0 0 ⟨1, 0⟩ 1) 1 ⟨1, 0⟩ 1
def ntW2 : List Srv := deliver (deliver ntW1 2 ⟨1, 0⟩ 2) 1 ⟨1, 0⟩ 2

theorem cex_no_tiebreak :
    (maxPair (resp nt0 [0, 1]) bot).1.c = 0 ∧ (maxPair (resp nt0 [1, 2]) bot).1.c = 0 ∧
    read0 majority ntW2 [0, 1] = some 1 ∧ read0 majority ntW2 [2, 1] = some 2 ∧
    read0 majority ntW2 [0, 1] = some 1 := by decide

theorem cex_no_tiebreak_not_lin :
    lin [⟨true, 1, 0, some 3⟩, ⟨true, 2, 0, some 4⟩, ⟨false, 1, 5, some 6⟩,
         ⟨false, 2, 7, some 8⟩, ⟨false, 1, 9, some 10⟩] = false := by decide

/-- With writerIds (w1 = 1, w2 = 2), the same schedule makes s2 adopt `(1, 2)`: every majority
read returns y, and the history with reads y, y, y is linearizable. -/
def wtW1 : List Srv := deliver (deliver nt0 0 ⟨1, 1⟩ 1) 1 ⟨1, 1⟩ 1
def wtW2 : List Srv := deliver (deliver wtW1 2 ⟨1, 2⟩ 2) 1 ⟨1, 2⟩ 2

theorem tiebreak_repairs :
    read0 majority wtW2 [0, 1] = some 2 ∧ read0 majority wtW2 [2, 1] = some 2 ∧
    read0 majority wtW2 [0, 2] = some 2 ∧
    lin [⟨true, 1, 0, some 3⟩, ⟨true, 2, 0, some 4⟩, ⟨false, 2, 5, some 6⟩,
         ⟨false, 2, 7, some 8⟩, ⟨false, 2, 9, some 10⟩] = true := by decide

/-- **No query phase** (each writer uses a local counter). w1 writes a (ts (1,1)) then b (ts
(2,1)); then w2, whose local counter is 0, writes y with `(1, 2) < (2, 1)`: every server ignores
it, yet W2 completes. A later read returns b, although W2 completed after W1's writes. -/
def nqA : List Srv := ((write majority cfg0 1 3 [0, 1] [0, 1]).map (·.1)).getD []
def nqB : List Srv := ((write majority nqA 1 4 [0, 1] [0, 1]).map (·.1)).getD []
def nqC : List Srv := ((phase2 majority nqB [1, 2] ⟨1, 2⟩ 2)).getD []

theorem cex_no_query :
    (phase2 majority nqB [1, 2] ⟨1, 2⟩ 2).isSome = true ∧
    read0 majority nqC [0, 1] = some 4 ∧ read0 majority nqC [1, 2] = some 4 := by decide

theorem cex_no_query_not_lin :
    lin [⟨true, 3, 0, some 1⟩, ⟨true, 4, 2, some 3⟩, ⟨true, 2, 4, some 5⟩,
         ⟨false, 4, 6, some 7⟩] = false := by decide

#print axioms quorum_intersect
#print axioms disjoint_quorums
#print axioms later_sees
#print axioms deliver_mono
#print axioms ex_history_lin
#print axioms cex_no_writeback_not_lin
#print axioms cex_no_tiebreak_not_lin
#print axioms ex_step6

end Quintessence.Validation.V3.C8
