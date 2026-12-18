/-!
# V3-C5: LSM-tree with merge operators, range tombstones, WAL and leveled compaction — S-level model

Status: **Machine-checked** (no `sorry`, no `native_decide`). Challenge-specific; does **not**
import the C-5 machine. It is the S-level semantics used by `validation/results/round3/V3-C5.md`:

* **Read path = replay** (obligation 1): `read_correct` (per key), `read_correct_global` (over a
  write log with range deletes): reading the items newest-first, stopping semantics included, is
  the denotation obtained by replaying writes in `seq` order.
* **Compaction/flush preserve the denotation** (obligation 2, invariants 3–5):
  `replace_block` (a block may be replaced by any block with the same effect), `collapse_base`
  (collapse onto a base: Put, Del or range tombstone), `collapse_merges` (operand collapsing
  under the PartialMerge law), `drop_bottom` (a tombstone may be dropped at the bottom),
  `pin_preserve` (snapshots pinned outside a collapsed block's seq range read the same).
  Counterexamples with concrete traces: `cex_drop_nonbottom` (dropping a tombstone that is not
  at the bottom resurrects an older value), `cex_straddle_pin` (collapsing across a pinned
  sequence number changes the pinned read).
* **Merge-operator laws** (obligation 3): `MergeLaw` states exactly the law used; integer
  addition satisfies it (`addLaw`).
* **Crash prefix, synced durability, batch atomicity** (obligation 4): `recover_prefix`,
  `recover_keeps_durable`, `recover_whole_calls`.
* **Example run** (steps 1–9), by `decide`: `ex_*`.
-/

namespace Quintessence.Validation.V3.C5

/-! ## Per-key semantics -/

/-- What an entry or a range tombstone does to one key. `rt` is a range tombstone covering the
key. -/
inductive Kind (V Δ : Type) where
  | put (v : V)
  | del
  | rt
  | merge (d : Δ)
  deriving DecidableEq, Repr

/-- A key's current value: a value, absent (⊥), or a merge-operator failure. -/
inductive Cell (V : Type) where
  | val (v : V)
  | bot
  | err
  deriving DecidableEq, Repr

variable {V Δ : Type}

/-- One step of the denotation: `fm c δ = FullMerge(c, [δ])` (`none` = `MergeOperatorFailure`). -/
def applyK (fm : Option V → Δ → Option V) : Kind V Δ → Cell V → Cell V
  | .put v, _ => .val v
  | .del, _ => .bot
  | .rt, _ => .bot
  | .merge _, .err => .err
  | .merge d, .bot => match fm none d with | some v => .val v | none => .err
  | .merge d, .val b => match fm (some b) d with | some v => .val v | none => .err

/-- Denotation: replay in `seq` order (oldest first). -/
def denoteK (fm : Option V → Δ → Option V) (asc : List (Kind V Δ)) : Cell V :=
  asc.foldl (fun c kd => applyK fm kd c) .bot

/-- The read path: items newest first; each item acts on the value of everything older. -/
def readKinds (fm : Option V → Δ → Option V) (desc : List (Kind V Δ)) : Cell V :=
  desc.foldr (fun kd c => applyK fm kd c) .bot

theorem read_correct (fm : Option V → Δ → Option V) (asc : List (Kind V Δ)) :
    readKinds fm asc.reverse = denoteK fm asc := by
  unfold readKinds denoteK; rw [List.foldr_reverse]

/-! ## Global writes (keys totally ordered) -/

inductive Op (K V Δ : Type) where
  | put (k : K) (v : V)
  | del (k : K)
  | delRange (lo hi : K)
  | merge (k : K) (d : Δ)
  deriving DecidableEq, Repr

variable {K : Type} [LT K] [DecidableRel (α := K) (· < ·)] [DecidableEq K]

/-- The projection of a write onto key `k`. `delRange lo hi` covers `[lo, hi)`. -/
def proj (k : K) : Op K V Δ → Option (Kind V Δ)
  | .put k' v => if k' = k then some (.put v) else none
  | .del k' => if k' = k then some .del else none
  | .delRange lo hi => if ¬ (k < lo) ∧ k < hi then some .rt else none
  | .merge k' d => if k' = k then some (.merge d) else none

def denote (fm : Option V → Δ → Option V) (ws : List (Op K V Δ)) (k : K) : Cell V :=
  denoteK fm (ws.filterMap (proj k))

/-- The read path over the items of all runs merged newest first (memtable, then L0 by age, then
lower levels: invariant 2 makes this the `seq`-descending order). -/
def getK (fm : Option V → Δ → Option V) (desc : List (Op K V Δ)) (k : K) : Cell V :=
  readKinds fm (desc.filterMap (proj k))

theorem read_correct_global (fm : Option V → Δ → Option V) (ws : List (Op K V Δ)) (k : K) :
    getK fm ws.reverse k = denote fm ws k := by
  unfold getK denote; rw [List.filterMap_reverse, read_correct]

/-! ## Compaction (per key, items carry `seq`) -/

abbrev It (V Δ : Type) := Nat × Kind V Δ

def eff (fm : Option V → Δ → Option V) (B : List (It V Δ)) (c : Cell V) : Cell V :=
  B.foldr (fun it c => applyK fm it.2 c) c

def readI (fm : Option V → Δ → Option V) (items : List (It V Δ)) : Cell V := eff fm items .bot

theorem readI_append (fm : Option V → Δ → Option V) (pre B post : List (It V Δ)) :
    readI fm (pre ++ B ++ post) = eff fm pre (eff fm B (readI fm post)) := by
  unfold readI eff; simp [List.foldr_append]

/-- A block may be replaced by any block with the same effect on every older value. -/
theorem replace_block (fm : Option V → Δ → Option V) (pre B B' post : List (It V Δ))
    (h : ∀ c, eff fm B c = eff fm B' c) :
    readI fm (pre ++ B ++ post) = readI fm (pre ++ B' ++ post) := by
  rw [readI_append, readI_append, h]

def isBase : Kind V Δ → Bool
  | .put _ | .del | .rt => true
  | .merge _ => false

/-- A block containing a base (Put, Del or range tombstone) ignores everything older. -/
theorem eff_base_const (fm : Option V → Δ → Option V) (B : List (It V Δ))
    (hB : B.any (fun it => isBase it.2) = true) (c c' : Cell V) : eff fm B c = eff fm B c' := by
  induction B with
  | nil => simp at hB
  | cons it B ih =>
    unfold eff at *
    simp only [List.foldr_cons]
    cases hk : it.2 with
    | put v => simp [applyK]
    | del => simp [applyK]
    | rt => simp [applyK]
    | merge d =>
      have : B.any (fun it => isBase it.2) = true := by
        simp only [List.any_cons, hk, isBase, Bool.false_or] at hB; exact hB
      rw [ih this]

/-- **Collapse onto a base**: a block with a base whose result is a value or ⊥ is replaced by one
Put or one Del at seq `s`. (If the result is a merge failure, the block is kept.) -/
def collapse (fm : Option V → Δ → Option V) (s : Nat) (B : List (It V Δ)) : List (It V Δ) :=
  match eff fm B .bot with
  | .val v => [(s, .put v)]
  | .bot => [(s, .del)]
  | .err => B

theorem collapse_base (fm : Option V → Δ → Option V) (s : Nat) (B : List (It V Δ))
    (hB : B.any (fun it => isBase it.2) = true) (c : Cell V) :
    eff fm B c = eff fm (collapse fm s B) c := by
  unfold collapse
  cases h : eff fm B .bot with
  | val v => rw [eff_base_const fm B hB c .bot, h]; simp [eff, applyK]
  | bot => rw [eff_base_const fm B hB c .bot, h]; simp [eff, applyK]
  | err => rfl

/-- **The merge-operator law the construction needs** (obligation 3): PartialMerge `pm` of an
older operand `d₂` and a newer `d₁` acts as applying `d₂` then `d₁`, on every older value
(including ⊥ and failure). Batch consistency of FullMerge is built into `applyK` (a batch is
applied one operand at a time). Collapsing into a **base** needs no law (`collapse_base`). -/
def MergeLaw (fm : Option V → Δ → Option V) (pm : Δ → Δ → Δ) : Prop :=
  ∀ (d₁ d₂ : Δ) (c : Cell V),
    applyK fm (.merge d₁) (applyK fm (.merge d₂) c) = applyK fm (.merge (pm d₂ d₁)) c

/-- Fold the operands of a block of merges (newest first) into one, oldest first. -/
def foldOps (pm : Δ → Δ → Δ) : Δ → List Δ → Δ
  | d, [] => d
  | d, d' :: ds => pm (foldOps pm d' ds) d

theorem collapse_merges (fm : Option V → Δ → Option V) (pm : Δ → Δ → Δ) (hL : MergeLaw fm pm)
    (s : Nat) (d : Δ) (ds : List (Nat × Δ)) (s0 : Nat) (c : Cell V) :
    eff fm ((s0, .merge d) :: ds.map (fun e => (e.1, .merge e.2))) c =
      eff fm [(s, .merge (foldOps pm d (ds.map Prod.snd)))] c := by
  induction ds generalizing d s0 with
  | nil => simp [eff, foldOps]
  | cons e ds ih =>
    have := ih e.2 e.1
    simp only [eff, List.map_cons, List.foldr_cons, List.foldr_nil] at this ⊢
    rw [this]; simp only [foldOps]; exact hL _ _ _

/-- Integer addition (the example's operator): `FullMerge(⊥, ds) = Σds`, `FullMerge(b, ds) = b + Σds`,
never fails; PartialMerge is addition. -/
def addFM : Option Int → Int → Option Int
  | none, d => some d
  | some b, d => some (b + d)

theorem addLaw : MergeLaw addFM (fun a b : Int => a + b) := by
  intro d₁ d₂ c
  cases c <;> simp [applyK, addFM, Int.add_assoc]

/-- A tombstone may be dropped when nothing older exists for the key (the bottommost level). -/
theorem drop_bottom (fm : Option V → Δ → Option V) (pre : List (It V Δ)) (s : Nat) :
    readI fm (pre ++ [(s, .del)]) = readI fm pre ∧ readI fm (pre ++ [(s, .rt)]) = readI fm pre := by
  unfold readI eff; simp [List.foldr_append, applyK]

/-- A snapshot pinned at `p` reads only items with `seq ≤ p`. -/
def readAt (fm : Option V → Δ → Option V) (p : Nat) (items : List (It V Δ)) : Cell V :=
  readI fm (items.filter (fun it => decide (it.1 ≤ p)))

/-- **Invariant 4, first clause.** If no pinned `p` falls inside the collapsed block's seq range
(the block is entirely at or below `p`, or entirely above it), and the replacement's items carry
seqs from the block, then the read at `p` is unchanged. -/
theorem pin_preserve (fm : Option V → Δ → Option V) (p : Nat) (pre B B' post : List (It V Δ))
    (hEff : ∀ c, eff fm B c = eff fm B' c)
    (hSide : (∀ it ∈ B, it.1 ≤ p) ∧ (∀ it ∈ B', it.1 ≤ p) ∨ (∀ it ∈ B, p < it.1) ∧ (∀ it ∈ B', p < it.1)) :
    readAt fm p (pre ++ B ++ post) = readAt fm p (pre ++ B' ++ post) := by
  unfold readAt
  simp only [List.filter_append]
  rcases hSide with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hB : B.filter (fun it => decide (it.1 ≤ p)) = B :=
      List.filter_eq_self.2 (fun it hit => by simp [h1 it hit])
    have hB' : B'.filter (fun it => decide (it.1 ≤ p)) = B' :=
      List.filter_eq_self.2 (fun it hit => by simp [h2 it hit])
    rw [hB, hB']
    exact replace_block fm _ _ _ _ hEff
  · have hB : B.filter (fun it => decide (it.1 ≤ p)) = [] :=
      List.filter_eq_nil_iff.2 (fun it hit => by have := h1 it hit; simp; omega)
    have hB' : B'.filter (fun it => decide (it.1 ≤ p)) = [] :=
      List.filter_eq_nil_iff.2 (fun it hit => by have := h2 it hit; simp; omega)
    rw [hB, hB']

/-- Counterexample (invariant 4, second clause): dropping a Del that is **not** at the bottom
resurrects the older Put. -/
theorem cex_drop_nonbottom :
    readI addFM ([(3, .del)] ++ [(1, .put (1 : Int))]) = (.bot : Cell Int) ∧
      readI addFM [((1 : Nat), Kind.put (1 : Int))] = .val 1 := by decide

/-- Counterexample (invariant 4, first clause): collapsing `merge +3 @5` onto `put 1 @1` into
`put 4 @5` while a snapshot is pinned at 3 changes that snapshot's read from 1 to ⊥. -/
theorem cex_straddle_pin :
    readAt addFM 3 [(5, .merge (3 : Int)), (1, .put (1 : Int))] = .val 1 ∧
      readAt addFM 3 [((5 : Nat), Kind.put (4 : Int))] = .bot := by decide

/-! ## Crash recovery (S-level): durable prefix, synced writes, batch atomicity

The S-state keeps the acknowledged write **calls** (each a batch of ops) and the number of calls
that are durable. A call with `sync = true` makes itself and every earlier call durable. A crash
resumes at **some** prefix of whole calls that contains every durable call. -/

structure WState (K V Δ : Type) where
  calls : List (List (Op K V Δ))
  durable : Nat

/-- Recovered op sequences after a crash: whole-call prefixes of length `p ∈ [durable, |calls|]`. -/
def Recovers (st : WState K V Δ) (ops : List (Op K V Δ)) : Prop :=
  ∃ p, st.durable ≤ p ∧ p ≤ st.calls.length ∧ ops = (st.calls.take p).flatten

theorem recover_prefix (st : WState K V Δ) (ops : List (Op K V Δ)) (h : Recovers st ops) :
    ops <+: st.calls.flatten := by
  obtain ⟨p, -, -, rfl⟩ := h
  conv => rhs; rw [← List.take_append_drop p st.calls]
  rw [List.flatten_append]; exact List.prefix_append _ _

theorem recover_keeps_durable (st : WState K V Δ) (ops : List (Op K V Δ)) (h : Recovers st ops) :
    (st.calls.take st.durable).flatten <+: ops := by
  obtain ⟨p, hd, -, rfl⟩ := h
  have e1 : (st.calls.take p).take st.durable = st.calls.take st.durable := by
    rw [List.take_take, Nat.min_eq_left hd]
  have h2 := List.take_append_drop st.durable (st.calls.take p)
  rw [e1] at h2
  rw [← h2, List.flatten_append]; exact List.prefix_append _ _

/-- A batch is never partially applied: every recovered sequence is a concatenation of whole
calls. -/
theorem recover_whole_calls (st : WState K V Δ) (ops : List (Op K V Δ)) (h : Recovers st ops) :
    ∃ cs : List (List (Op K V Δ)), cs <+: st.calls ∧ ops = cs.flatten := by
  obtain ⟨p, -, -, rfl⟩ := h
  exact ⟨st.calls.take p, List.take_prefix _ _, rfl⟩

/-! ## The example run (merge operator: integer addition). Keys `a = 0`, `b = 1`, `c = 2`. -/

abbrev O := Op Nat Int Int

def w1 : O := .put 0 1
def w2 : O := .merge 0 2
def w3 : O := .delRange 0 2
def w4 : O := .put 1 5
def w5 : O := .merge 0 3
def w6 : O := .put 0 100

def getAt (ws : List O) (k : Nat) : Cell Int := denote addFM ws k

/-- Steps 1, 3, 4, 5, 7: `get` after each write. -/
theorem ex_gets :
    getAt [w1, w2] 0 = .val 3 ∧ getAt [w1, w2, w3] 0 = .bot ∧ getAt [w1, w2, w3, w4] 1 = .val 5 ∧
      getAt [w1, w2, w3, w4, w5] 0 = .val 3 ∧ getAt [w1, w2, w3, w4, w5, w6] 0 = .val 100 := by
  decide

/-- The same values by the read path over the items newest first (any run layout that merges to
this order gives them). -/
theorem ex_readpath :
    getK addFM [w2, w1] 0 = .val 3 ∧ getK addFM [w6, w5, w4, w3, w2, w1] 0 = .val 100 ∧
      getK addFM [w6, w5, w4, w3, w2, w1] 1 = .val 5 := by decide

/-- Per-key items for key `a` and `b` after step 7 (seq, kind), newest first. -/
def itA : List (It Int Int) := [(6, .put 100), (5, .merge 3), (3, .rt), (2, .merge 2), (1, .put 1)]
def itB : List (It Int Int) := [(4, .put 5), (3, .rt)]

/-- Steps 6–7: iterator I pinned at seq 5 yields `a = 3`, `b = 5`; after `put(a, 100)` it still
yields `a = 3`, while `get(a) = 100`. -/
theorem ex_iterator :
    readAt addFM 5 itA = .val 3 ∧ readAt addFM 5 itB = .val 5 ∧ readI addFM itA = .val 100 := by
  decide

/-- Step 8: with I closed, full compaction to the bottom collapses each key to one Put, dropping
entries 1, 2, 3 and 5; the denotation is unchanged. -/
theorem ex_full_compaction :
    collapse addFM 6 itA = [(6, .put 100)] ∧ collapse addFM 4 itB = [(4, .put 5)] ∧
      readI addFM (collapse addFM 6 itA) = readI addFM itA ∧
      readI addFM (collapse addFM 4 itB) = readI addFM itB := by decide

/-- Step 9: calls 1–6, call 4 synced (`durable = 4`), crash after call 6. -/
def stEx : WState Nat Int Int := ⟨[[w1], [w2], [w3], [w4], [w5], [w6]], 4⟩

/-- The recoverable states are exactly the prefixes 1..4, 1..5 and 1..6. -/
theorem ex_crash_prefixes (ops : List O) :
    Recovers stEx ops ↔ ops = [w1, w2, w3, w4] ∨ ops = [w1, w2, w3, w4, w5] ∨ ops = [w1, w2, w3, w4, w5, w6] := by
  constructor
  · rintro ⟨p, hd, hl, rfl⟩
    simp only [stEx, List.length] at hd hl
    have : p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl <;> simp [stEx]
  · rintro (rfl | rfl | rfl)
    · exact ⟨4, by decide, by decide, rfl⟩
    · exact ⟨5, by decide, by decide, rfl⟩
    · exact ⟨6, by decide, by decide, rfl⟩

/-- In each: `b = 5` (never missing), `a ∈ {⊥, 3, 100}` (never 103). -/
theorem ex_crash_values :
    [[w1, w2, w3, w4], [w1, w2, w3, w4, w5], [w1, w2, w3, w4, w5, w6]].map (fun ws => (getAt ws 0, getAt ws 1)) =
      [(.bot, .val 5), (.val 3, .val 5), (.val 100, .val 5)] := by decide

#print axioms read_correct_global
#print axioms collapse_merges
#print axioms pin_preserve
#print axioms cex_drop_nonbottom
#print axioms recover_whole_calls
#print axioms ex_crash_prefixes

end Quintessence.Validation.V3.C5
