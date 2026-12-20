import Quintessence.Phase2.Memory

/-!
# Phase 2, WP6: cost essences — commutative merge (M) and commit stamp (S)

Status: machine-checked theorems. Lean 4 core only.

Established structures used:

* **M** is a *commutative action* `act : V → A → V` with
  `act (act v a) b = act (act v b) a` (`CommAct`). Every commutative monoid
  acting on itself (add on `ℕ`, `ℤ/2^64`) and every join-semilattice (max, min,
  bitwise or) is one; semilattices are moreover idempotent (`IdemAct`). These
  are the update algebras of op-based / state-based CRDT counters, used here
  inside one serializable store.
* **S** is an *order embedding* of commit order into `ℕ`: a strictly monotone
  `σ : ℕ → ℕ` (`StrictMonoN`), e.g. FoundationDB commit versions, which advance
  by arbitrary positive gaps (`versionStamp`). A pinned snapshot is the MVCC
  read rule "latest version with stamp ≤ s" (Bernstein–Goodman).

Results:

* Merges: `foldl_perm` (fold permutation invariance for right-commutative
  steps), `merges_perm`, `merge_txns_any_order`, `mergeM_perm` (L-M1, L-M2);
  `merge_eq_get_set` (transparency, L-M3 at the store level);
  `retry_idempotent` and `add_retry_not_idempotent` (L-M4);
  `faa_order_dependent`, `faa_snapshot_not_serializable` (L-M5: fetch-and-add
  with output cannot be conflict-free).
* Stamps: `stamp_injective`, `stamp_lt_iff`, `versionStamp_strictMono` (L-S1);
  `stamped_keys_distinct`, `appendAll_get` (L-S2: no stamped append is lost);
  `mv_snapshot` (L-S3: the stamp-bounded MVCC read is exactly the committed
  prefix); `rank_dense`, `rank_not_local` (L-S4: a dense rank is the count of
  earlier stamps, and no function of the stamp alone computes it).
* **Cost only** (`cost_only`, `expanded_commit_transparent`,
  `essence_valid_of_expanded_valid`, `merge_vs_expanded_abort`): an OCC store
  whose transactions may contain merges and stamped writes. Every committed
  log has the same final state as a serial, validated log of plain (set-only)
  transactions, obtained by expanding each merge to get-then-set at its commit
  point and each stamped write to a write at its commit counter value. At the
  OCC level, whenever the plain expanded transaction would commit, the essence
  transaction also commits and has the same effect; the converse fails. So the
  essences change only which transactions abort, never the committed meaning.
-/

namespace Quintessence.Phase2.Essences

open Quintessence.Phase2

/-! ## Fold permutation invariance -/

/-- A step function whose order of application does not matter. -/
def RightComm {α β : Type} (f : β → α → β) : Prop := ∀ b x y, f (f b x) y = f (f b y) x

/-- **Fold permutation invariance.** -/
theorem foldl_perm {α β : Type} {f : β → α → β} (hc : RightComm f) {l1 l2 : List α}
    (h : l1.Perm l2) (b : β) : l1.foldl f b = l2.foldl f b := by
  induction h generalizing b with
  | nil => rfl
  | cons x _ ih => exact ih (f b x)
  | swap x y l => exact congrArg (fun z => l.foldl f z) (hc b y x)
  | trans _ _ ih1 ih2 => exact (ih1 b).trans (ih2 b)

/-! ## Commutative merges on a store -/

/-- A store; absent keys carry the action's neutral value by convention. -/
abbrev Store (K V : Type) := K → V

/-- Commutative action (commutative monoid action / semilattice join). -/
def CommAct {V A : Type} (act : V → A → V) : Prop := ∀ v a b, act (act v a) b = act (act v b) a

/-- Idempotent action (the semilattice case). -/
def IdemAct {V A : Type} (act : V → A → V) : Prop := ∀ v a, act (act v a) a = act v a

section Merge

variable {K V A : Type} [DecidableEq K] (act : V → A → V)

/-- A blind merge of operand `a` into key `k`. -/
def mergeAt (s : Store K V) (m : K × A) : Store K V :=
  fun j => if j = m.1 then act (s j) m.2 else s j

/-- Plain set. -/
def setAt (s : Store K V) (k : K) (v : V) : Store K V := fun j => if j = k then v else s j

def applyMerges (s : Store K V) (l : List (K × A)) : Store K V := l.foldl (mergeAt act) s

variable {act}

theorem mergeAt_rightComm (hc : CommAct act) : RightComm (mergeAt (K := K) act) := by
  intro s m1 m2
  funext j
  show (if j = m2.1 then act (if j = m1.1 then act (s j) m1.2 else s j) m2.2
        else (if j = m1.1 then act (s j) m1.2 else s j)) =
      (if j = m1.1 then act (if j = m2.1 then act (s j) m2.2 else s j) m1.2
        else (if j = m2.1 then act (s j) m2.2 else s j))
  by_cases h1 : j = m1.1 <;> by_cases h2 : j = m2.1
  · simp only [if_pos h1, if_pos h2]; exact hc _ _ _
  · simp only [if_pos h1, if_neg h2]
  · simp only [if_neg h1, if_pos h2]
  · simp only [if_neg h1, if_neg h2]

/-- **L-M1.** Any permutation of a multiset of merges gives the same store. -/
theorem merges_perm (hc : CommAct act) {l1 l2 : List (K × A)} (h : l1.Perm l2)
    (s : Store K V) : applyMerges act s l1 = applyMerges act s l2 :=
  foldl_perm (mergeAt_rightComm hc) h s

/-- **L-M2.** Transactions consisting only of blind merges give the same final
store in every serialization order (any permutation of the transactions). -/
theorem merge_txns_any_order (hc : CommAct act) {ts ts' : List (List (K × A))}
    (h : ts.Perm ts') (s : Store K V) :
    ts.foldl (applyMerges act) s = ts'.foldl (applyMerges act) s := by
  apply foldl_perm _ h s
  intro b x y
  unfold applyMerges
  rw [← List.foldl_append, ← List.foldl_append]
  exact merges_perm hc List.perm_append_comm b

/-- The merge store as a memory machine. -/
def mergeM (act : V → A → V) (init : Store K V) : MemM where
  State := Store K V
  Op := K × A
  Obs := Store K V
  step m s := mergeAt act s m
  obs := id
  init := init

theorem mergeM_perm (hc : CommAct act) (init : Store K V) {l1 l2 : List (K × A)}
    (h : l1.Perm l2) (s : Store K V) : (mergeM act init).run l1 s = (mergeM act init).run l2 s := by
  have e1 := MemM.run_eq_foldl (M := mergeM act init) l1 s
  have e2 := MemM.run_eq_foldl (M := mergeM act init) l2 s
  exact e1.trans ((merges_perm hc h s).trans e2.symm)

/-- **L-M3 (store level).** In a serial execution a merge is get-then-set. -/
theorem merge_eq_get_set (s : Store K V) (k : K) (a : A) :
    mergeAt act s (k, a) = setAt s k (act (s k) a) := by
  funext j
  show (if j = k then act (s j) a else s j) = (if j = k then act (s k) a else s j)
  by_cases h : j = k
  · subst h; rfl
  · simp only [if_neg h]

theorem mergeAt_idem (hi : IdemAct act) (s : Store K V) (m : K × A) :
    mergeAt act (mergeAt act s m) m = mergeAt act s m := by
  funext j
  show (if j = m.1 then act (if j = m.1 then act (s j) m.2 else s j) m.2
      else (if j = m.1 then act (s j) m.2 else s j)) = (if j = m.1 then act (s j) m.2 else s j)
  by_cases h : j = m.1
  · simp only [if_pos h]; exact hi _ _
  · simp only [if_neg h]

/-- **L-M4.** For an idempotent commutative action (semilattice), re-running a
merge-only transaction after an unknown commit outcome is harmless. -/
theorem retry_idempotent (hc : CommAct act) (hi : IdemAct act) (T : List (K × A))
    (s : Store K V) : applyMerges act (applyMerges act s T) T = applyMerges act s T := by
  induction T generalizing s with
  | nil => rfl
  | cons m T ih =>
    unfold applyMerges at *
    rw [← List.foldl_append]
    have hp : ((m :: T) ++ (m :: T)).Perm (m :: m :: (T ++ T)) :=
      List.Perm.cons m List.perm_middle
    rw [foldl_perm (mergeAt_rightComm hc) hp]
    show List.foldl (mergeAt act) (mergeAt act (mergeAt act s m) m) (T ++ T) =
      List.foldl (mergeAt act) (mergeAt act s m) T
    rw [mergeAt_idem hi, List.foldl_append, ih]

end Merge

/-- Instances: addition on `ℕ` is a commutative action; `max` is a commutative,
idempotent one (a semilattice). -/
theorem add_comm_act : CommAct (fun v a : Nat => v + a) := fun v a b => by show v + a + b = v + b + a; omega

theorem max_comm_act : CommAct (fun v a : Nat => max v a) := fun v a b => by
  show max (max v a) b = max (max v b) a
  rw [Nat.max_assoc, Nat.max_comm a b, ← Nat.max_assoc]

theorem max_idem_act : IdemAct (fun v a : Nat => max v a) := fun v a => by
  show max (max v a) a = max v a
  rw [Nat.max_assoc, Nat.max_self]

/-- **L-M4, limit.** Addition is not idempotent: a retried add double-applies. -/
theorem add_retry_not_idempotent :
    applyMerges (fun v a : Nat => v + a) (applyMerges (fun v a : Nat => v + a)
      (fun _ : Unit => 0) [((), 1)]) [((), 1)] ≠
      applyMerges (fun v a : Nat => v + a) (fun _ : Unit => 0) [((), 1)] := by
  intro h
  have := congrFun h ()
  exact absurd this (by decide)

/-- Fetch-and-add: return the old value and merge (a merge with output). -/
def faa {K : Type} [DecidableEq K] (s : Store K Nat) (k : K) (a : Nat) : Nat × Store K Nat :=
  (s k, mergeAt (fun v a => v + a) s (k, a))

/-- **L-M5.** Fetch-and-add's outputs depend on the serialization order even
though its final state does not: with `T1 = faa 1`, `T2 = faa 2` from 0,
`T1`'s output is 0 if it is first and 2 if it is second. -/
theorem faa_order_dependent :
    let s0 : Store Unit Nat := fun _ => 0
    (faa s0 () 1).1 ≠ (faa (faa s0 () 2).2 () 1).1 ∧
    (faa (faa s0 () 1).2 () 2).2 = (faa (faa s0 () 2).2 () 1).2 := by
  refine ⟨by decide, ?_⟩
  funext u; cases u; rfl

/-- **L-M5, conflict-freedom fails.** If two concurrent fetch-and-adds were
evaluated at their shared snapshot without a conflict, their outputs `(0, 0)`
would match neither serial order (`(0, 1)` or `(2, 0)`); so the read of the
merged value must be validated (a conflict) or evaluated by the store at the
serialization point. -/
theorem faa_snapshot_not_serializable :
    let s0 : Store Unit Nat := fun _ => 0
    let snap := ((faa s0 () 1).1, (faa s0 () 2).1)
    let order12 := ((faa s0 () 1).1, (faa (faa s0 () 1).2 () 2).1)
    let order21 := ((faa (faa s0 () 2).2 () 1).1, (faa s0 () 2).1)
    snap ≠ order12 ∧ snap ≠ order21 := by
  refine ⟨by decide, by decide⟩

/-! ## Commit stamps -/

/-- Strictly monotone map `ℕ → ℕ` (an order embedding of commit positions). -/
def StrictMonoN (σ : Nat → Nat) : Prop := ∀ i j, i < j → σ i < σ j

section Stamp

variable {σ : Nat → Nat}

theorem stamp_lt_iff (hσ : StrictMonoN σ) (i j : Nat) : σ i < σ j ↔ i < j := by
  constructor
  · intro h
    rcases Nat.lt_or_ge i j with hij | hij
    · exact hij
    · rcases Nat.eq_or_lt_of_le hij with e | e
      · subst e; exact absurd h (Nat.lt_irrefl _)
      · exact absurd (hσ j i e) (Nat.lt_asymm h)
  · exact hσ i j

theorem stamp_le_iff (hσ : StrictMonoN σ) (i j : Nat) : σ i ≤ σ j ↔ i ≤ j := by
  constructor
  · intro h; exact Nat.not_lt.mp (fun hji => Nat.not_lt.mpr h (hσ j i hji))
  · intro h
    rcases Nat.eq_or_lt_of_le h with e | e
    · subst e; exact Nat.le_refl _
    · exact Nat.le_of_lt (hσ i j e)

/-- **L-S1.** Stamps are injective. -/
theorem stamp_injective (hσ : StrictMonoN σ) {i j : Nat} (h : σ i = σ j) : i = j := by
  rcases Nat.lt_or_ge i j with hij | hij
  · exact absurd h (Nat.ne_of_lt (hσ i j hij))
  · rcases Nat.eq_or_lt_of_le hij with e | e
    · exact e.symm
    · exact absurd h (Nat.ne_of_gt (hσ j i e))

/-- Commit versions that advance by arbitrary positive gaps (FoundationDB-style). -/
def versionStamp (gap : Nat → Nat) : Nat → Nat
  | 0 => gap 0 + 1
  | i + 1 => versionStamp gap i + gap (i + 1) + 1

theorem versionStamp_strictMono (gap : Nat → Nat) : StrictMonoN (versionStamp gap) := by
  intro i j hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    show versionStamp gap i < versionStamp gap j + gap (j + 1) + 1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e | e
    · subst e; omega
    · have := ih e; omega

/-- **L-S2.** Keys built from distinct transactions' stamps are distinct, for
any key constructor injective in the stamp. -/
theorem stamped_keys_distinct {K U : Type} (mk : Nat → U → K)
    (hmk : ∀ a b u u', mk a u = mk b u' → a = b) (hσ : StrictMonoN σ) {i j : Nat}
    (hij : i ≠ j) (u u' : U) : mk (σ i) u ≠ mk (σ j) u' :=
  fun e => hij (stamp_injective hσ (hmk _ _ _ _ e))

/-- Commit a list of stamped appends: entry `i` (from position `n`) writes key
`mk (σ (n+i)) u`. No reads are needed. -/
def appendAll {K U V : Type} [DecidableEq K] (mk : Nat → U → K) (σ : Nat → Nat) :
    Nat → (K → Option V) → List (U × V) → (K → Option V)
  | _, s, [] => s
  | i, s, e :: es => appendAll mk σ (i + 1) (fun k => if k = mk (σ i) e.1 then some e.2 else s k) es

theorem appendAll_unchanged {K U V : Type} [DecidableEq K] (mk : Nat → U → K) (σ : Nat → Nat)
    (k : K) : ∀ (es : List (U × V)) (n : Nat) (s : K → Option V),
    (∀ m, n ≤ m → ∀ u, k ≠ mk (σ m) u) → appendAll mk σ n s es k = s k
  | [], _, _, _ => rfl
  | e :: es, n, s, h => by
    show appendAll mk σ (n + 1) _ es k = s k
    rw [appendAll_unchanged mk σ k es (n + 1) _ (fun m hm u => h m (Nat.le_of_succ_le hm) u)]
    show (if k = mk (σ n) e.1 then some e.2 else s k) = s k
    rw [if_neg (h n (Nat.le_refl n) e.1)]

/-- **L-S2, no lost append.** After committing stamped appends in any number,
every entry is present under its own stamped key. -/
theorem appendAll_get {K U V : Type} [DecidableEq K] (mk : Nat → U → K)
    (hmk : ∀ a b u u', mk a u = mk b u' → a = b) (hσ : StrictMonoN σ) :
    ∀ (es : List (U × V)) (n : Nat) (s : K → Option V) (i : Nat) (u : U) (v : V),
    es[i]? = some (u, v) → appendAll mk σ n s es (mk (σ (n + i)) u) = some v
  | [], _, _, i, _, _, h => by simp at h
  | e :: es, n, s, 0, u, v, h => by
    have he : e = (u, v) := by simpa using h
    subst he
    show appendAll mk σ (n + 1) _ es (mk (σ (n + 0)) u) = some v
    rw [appendAll_unchanged]
    · show (if mk (σ (n + 0)) u = mk (σ n) u then some v else _) = some v
      rw [if_pos (show mk (σ (n + 0)) u = mk (σ n) u from rfl)]
    · intro m hm u' e
      have := stamp_injective hσ (hmk _ _ _ _ e)
      omega
  | e :: es, n, s, i + 1, u, v, h => by
    show appendAll mk σ (n + 1) _ es (mk (σ (n + (i + 1))) u) = some v
    rw [show n + (i + 1) = (n + 1) + i by omega]
    exact appendAll_get mk hmk hσ es (n + 1) _ i u v (by simpa using h)

/-- Apply one committed transaction's set-writes. -/
def setAll {K V : Type} [DecidableEq K] (s : Store K V) (ws : List (K × V)) : Store K V :=
  ws.foldl (fun s w => setAt s w.1 w.2) s

/-- Layered MVCC read: replay versions whose stamp is at most `b`. Entry `i`
of the log carries stamp `σ i`. -/
def mvRead {K V : Type} [DecidableEq K] (σ : Nat → Nat) (b : Nat) :
    Nat → Store K V → List (List (K × V)) → Store K V
  | _, s, [] => s
  | i, s, w :: ws => mvRead σ b (i + 1) (if σ i ≤ b then setAll s w else s) ws

theorem mvRead_skip {K V : Type} [DecidableEq K] (σ : Nat → Nat) (b : Nat) :
    ∀ (ws : List (List (K × V))) (i : Nat) (s : Store K V),
    (∀ m, i ≤ m → b < σ m) → mvRead σ b i s ws = s
  | [], _, _, _ => rfl
  | w :: ws, i, s, h => by
    show mvRead σ b (i + 1) (if σ i ≤ b then setAll s w else s) ws = s
    rw [if_neg (Nat.not_le.mpr (h i (Nat.le_refl i)))]
    exact mvRead_skip σ b ws (i + 1) s (fun m hm => h m (Nat.le_of_succ_le hm))

theorem mvRead_prefix {K V : Type} [DecidableEq K] (hσ : StrictMonoN σ) (j : Nat) :
    ∀ (log : List (List (K × V))) (i : Nat) (s : Store K V), i ≤ j + 1 →
    mvRead σ (σ j) i s log = (log.take (j + 1 - i)).foldl setAll s
  | [], i, s, _ => by simp [mvRead]
  | w :: ws, i, s, hi => by
    show mvRead σ (σ j) (i + 1) (if σ i ≤ σ j then setAll s w else s) ws = _
    by_cases h : i ≤ j
    · rw [if_pos ((stamp_le_iff hσ i j).mpr h), mvRead_prefix hσ j ws (i + 1) _ (by omega)]
      rw [show j + 1 - i = (j + 1 - (i + 1)) + 1 by omega]
      rfl
    · rw [if_neg (fun e => h ((stamp_le_iff hσ i j).mp e)),
        mvRead_skip σ (σ j) ws (i + 1) s (fun m hm => hσ j m (by omega)),
        show j + 1 - i = 0 by omega]
      rfl

/-- **L-S3 (pinned snapshot by stamp).** Reading every key at "latest version
with stamp ≤ σ j" gives exactly the state after the committed prefix ending at
transaction `j`. -/
theorem mv_snapshot {K V : Type} [DecidableEq K] (hσ : StrictMonoN σ)
    (log : List (List (K × V))) (j : Nat) (s : Store K V) :
    mvRead σ (σ j) 0 s log = (log.take (j + 1)).foldl setAll s :=
  mvRead_prefix hσ j log 0 s (Nat.zero_le _)

/-- Number of the first `n` stamps that are `≤ b`. -/
def countLe (σ : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countLe σ b n + if σ n ≤ b then 1 else 0

theorem countLe_all (σ : Nat → Nat) (b : Nat) :
    ∀ n, (∀ i, i < n → σ i ≤ b) → countLe σ b n = n
  | 0, _ => rfl
  | n + 1, h => by
    show countLe σ b n + (if σ n ≤ b then 1 else 0) = n + 1
    rw [countLe_all σ b n (fun i hi => h i (Nat.lt_succ_of_lt hi)), if_pos (h n (Nat.lt_succ_self n))]

/-- **L-S4.** The dense rank of stamp `σ j` among the first `n` committed
stamps is `j + 1`: it is computable from the stamps, but as a count over the
whole prefix. -/
theorem rank_dense (hσ : StrictMonoN σ) (j : Nat) : ∀ n, j < n → countLe σ (σ j) n = j + 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show countLe σ (σ j) n + (if σ n ≤ σ j then 1 else 0) = j + 1
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [rank_dense hσ j n hj, if_neg (fun e => Nat.not_lt.mpr e (hσ j n hj))]
    · have : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hj
      subst this
      rw [countLe_all σ (σ j) j (fun i hi => Nat.le_of_lt (hσ i j hi)), if_pos (Nat.le_refl _)]

/-- **L-S4, density gap.** No function of a stamp's value alone yields the
dense rank for every stamp assignment: the rank depends on the earlier
stamps, which are fixed only once the prefix has committed. -/
theorem rank_not_local : ¬ ∃ f : Nat → Nat, ∀ σ, StrictMonoN σ → ∀ j, f (σ j) = j + 1 := by
  intro ⟨f, hf⟩
  have h1 : f 5 = 1 := hf (fun i => i + 5) (fun i j h => by show i + 5 < j + 5; omega) 0
  have h2 : f 5 = 2 :=
    hf (fun i => 2 * i + 3) (fun i j h => by show 2 * i + 3 < 2 * j + 3; omega) 1
  rw [h1] at h2
  exact absurd h2 (by decide)

end Stamp

/-! ## Cost only: an OCC store with essences versus plain B -/

section CostOnly

variable {K V A : Type} [DecidableEq K]

/-- Operations: plain set, blind merge, and a set at a stamped key `f stamp`. -/
inductive EOp (K V A : Type) where
  | set (k : K) (v : V)
  | merge (k : K) (a : A)
  | stampSet (f : Nat → K) (v : V)

/-- The key an operation touches, given the transaction's commit stamp. -/
def EOp.keyAt : EOp K V A → Nat → K
  | .set k _, _ => k
  | .merge k _, _ => k
  | .stampSet f _, st => f st

def applyEOp (act : V → A → V) (st : Nat) (s : Store K V) : EOp K V A → Store K V
  | .set k v => fun j => if j = k then v else s j
  | .merge k a => fun j => if j = k then act (s j) a else s j
  | .stampSet f v => fun j => if j = f st then v else s j

/-- A transaction: read version, read set, operations. Merges and stamped sets
are blind: they register no read. -/
structure ETxn (K V A : Type) where
  rv : Nat
  reads : List K
  ops : List (EOp K V A)

def applyTxn (act : V → A → V) (st : Nat) (s : Store K V) (t : ETxn K V A) : Store K V :=
  t.ops.foldl (applyEOp act st) s

/-- Replay a committed log; entry `i` gets commit stamp `σ i`. -/
def runLog (act : V → A → V) (σ : Nat → Nat) : Nat → Store K V → List (ETxn K V A) → Store K V
  | _, s, [] => s
  | i, s, t :: ts => runLog act σ (i + 1) (applyTxn act (σ i) s t) ts

def writesKey (st : Nat) (t : ETxn K V A) (k : K) : Bool :=
  t.ops.any (fun o => decide (o.keyAt st = k))

/-- No transaction in `cs` (the first at position `i`) writes a key in `R`. -/
def conflictFree (σ : Nat → Nat) (R : List K) : Nat → List (ETxn K V A) → Bool
  | _, [] => true
  | i, c :: cs => !(R.any (fun k => writesKey (σ i) c k)) && conflictFree σ R (i + 1) cs

/-- Backward validation (no size limit here; see `OrderedKV`). -/
def valid (σ : Nat → Nat) (log : List (ETxn K V A)) (t : ETxn K V A) : Bool :=
  decide (t.rv ≤ log.length) && conflictFree σ t.reads t.rv (log.drop t.rv)

/-- Plain operations: sets only (the base store B). -/
def EOp.IsSet : EOp K V A → Prop
  | .set _ _ => True
  | _ => False

def IsPlain (t : ETxn K V A) : Prop := ∀ o ∈ t.ops, o.IsSet

/-- Keys merged by an op list. -/
def mergeKeys : List (EOp K V A) → List K
  | [] => []
  | .merge k _ :: os => k :: mergeKeys os
  | _ :: os => mergeKeys os

/-- Expand one op against the state it is applied to: a merge becomes
get-then-set, a stamped set becomes a set at the commit counter value. -/
def expandOp (act : V → A → V) (st : Nat) (s : Store K V) : EOp K V A → EOp K V A
  | .set k v => .set k v
  | .merge k a => .set k (act (s k) a)
  | .stampSet f v => .set (f st) v

def expandOps (act : V → A → V) (st : Nat) : Store K V → List (EOp K V A) → List (EOp K V A)
  | _, [] => []
  | s, o :: os => expandOp act st s o :: expandOps act st (applyEOp act st s o) os

/-- The plain (essence-free) transaction a client of B would run: merged keys
join the read set, and the ops are expanded against the snapshot `s`. -/
def expandTxn (act : V → A → V) (st : Nat) (s : Store K V) (t : ETxn K V A) : ETxn K V A :=
  { rv := t.rv, reads := t.reads ++ mergeKeys t.ops, ops := expandOps act st s t.ops }

variable {act : V → A → V}

theorem expandOps_plain (st : Nat) : ∀ (s : Store K V) (os : List (EOp K V A)),
    ∀ o ∈ expandOps act st s os, o.IsSet
  | _, [], o, h => absurd h List.not_mem_nil
  | s, o' :: os, o, h => by
    rcases List.mem_cons.mp h with e | e
    · subst e; cases o' <;> trivial
    · exact expandOps_plain st _ os o e

theorem agree_applyEOp (st : Nat) (R : List K) (s1 s2 : Store K V)
    (h : ∀ k ∈ R, s1 k = s2 k) (o : EOp K V A) :
    ∀ k ∈ R, applyEOp act st s1 o k = applyEOp act st s2 o k := by
  intro k hk
  cases o <;> simp only [applyEOp] <;> rw [h k hk]

theorem applyEOp_expand (st : Nat) (s1 s2 : Store K V) (o : EOp K V A)
    (h : ∀ k ∈ mergeKeys [o], s1 k = s2 k) :
    applyEOp act st s2 (expandOp act st s1 o) = applyEOp act st s2 o := by
  cases o with
  | set k v => rfl
  | stampSet f v => rfl
  | merge k a =>
    funext j
    show (if j = k then act (s1 k) a else s2 j) = (if j = k then act (s2 j) a else s2 j)
    by_cases hj : j = k
    · subst hj; rw [h j (List.mem_singleton_self _)]
    · simp only [if_neg hj]

theorem mergeKeys_cons (o : EOp K V A) (os : List (EOp K V A)) (k : K) :
    k ∈ mergeKeys (o :: os) ↔ k ∈ mergeKeys [o] ∨ k ∈ mergeKeys os := by
  cases o <;> simp [mergeKeys]

/-- Expanding against any state that agrees with the target on the merged keys
(and on a set `R` that contains them) has the same effect as the original ops. -/
theorem expandOps_agree (st : Nat) (R : List K) : ∀ (os : List (EOp K V A))
    (s1 s2 : Store K V), (∀ k ∈ mergeKeys os, k ∈ R) → (∀ k ∈ R, s1 k = s2 k) →
    (expandOps act st s1 os).foldl (applyEOp act st) s2 = os.foldl (applyEOp act st) s2
  | [], _, _, _, _ => rfl
  | o :: os, s1, s2, hR, hag => by
    show (expandOps act st (applyEOp act st s1 o) os).foldl (applyEOp act st)
        (applyEOp act st s2 (expandOp act st s1 o)) =
      os.foldl (applyEOp act st) (applyEOp act st s2 o)
    rw [applyEOp_expand st s1 s2 o (fun k hk =>
      hag k (hR k ((mergeKeys_cons o os k).mpr (Or.inl hk))))]
    exact expandOps_agree st R os _ _ (fun k hk => hR k ((mergeKeys_cons o os k).mpr (Or.inr hk)))
      (agree_applyEOp st R s1 s2 hag o)

/-- **L-M3 (serial transparency).** Expanding a transaction against the state
it is applied to does not change its effect. -/
theorem expandTxn_same (st : Nat) (s : Store K V) (t : ETxn K V A) :
    applyTxn act st s (expandTxn act st s t) = applyTxn act st s t :=
  expandOps_agree st (mergeKeys t.ops) t.ops s s (fun _ h => h) (fun _ _ => rfl)

theorem foldOps_unchanged (st : Nat) (k : K) : ∀ (os : List (EOp K V A)) (s : Store K V),
    (∀ o ∈ os, o.keyAt st ≠ k) → os.foldl (applyEOp act st) s k = s k
  | [], _, _ => rfl
  | o :: os, s, h => by
    show os.foldl (applyEOp act st) (applyEOp act st s o) k = s k
    rw [foldOps_unchanged st k os _ (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    have ho := h o List.mem_cons_self
    cases o <;> simp only [applyEOp, EOp.keyAt] at ho ⊢ <;> rw [if_neg (fun e => ho e.symm)]

theorem applyTxn_unchanged (st : Nat) (s : Store K V) (c : ETxn K V A) (k : K)
    (h : writesKey st c k = false) : applyTxn act st s c k = s k :=
  foldOps_unchanged st k c.ops s (fun o ho e => (List.any_eq_false.mp h) o ho (decide_eq_true e))

theorem runLog_conflictFree (σ : Nat → Nat) (R : List K) : ∀ (cs : List (ETxn K V A))
    (i : Nat) (s : Store K V), conflictFree σ R i cs = true → ∀ k ∈ R, runLog act σ i s cs k = s k
  | [], _, _, _, _, _ => rfl
  | c :: cs, i, s, h, k, hk => by
    simp only [conflictFree, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    show runLog act σ (i + 1) (applyTxn act (σ i) s c) cs k = s k
    rw [runLog_conflictFree σ R cs (i + 1) _ h2 k hk]
    apply applyTxn_unchanged
    cases hw : writesKey (σ i) c k
    · rfl
    · have : R.any (fun k => writesKey (σ i) c k) = true := List.any_eq_true.mpr ⟨k, hk, hw⟩
      rw [this] at h1; exact absurd h1 (by decide)

theorem runLog_append (σ : Nat → Nat) : ∀ (l1 l2 : List (ETxn K V A)) (i : Nat) (s : Store K V),
    runLog act σ i s (l1 ++ l2) = runLog act σ (i + l1.length) (runLog act σ i s l1) l2
  | [], _, i, _ => by simp [runLog]
  | t :: l1, l2, i, s => by
    show runLog act σ (i + 1) (applyTxn act (σ i) s t) (l1 ++ l2) = _
    rw [runLog_append σ l1 l2 (i + 1)]
    rw [show i + 1 + l1.length = i + (t :: l1).length by simp; omega]
    rfl

/-- State at version `v` and current state of a committed log. -/
def stateAt (act : V → A → V) (σ : Nat → Nat) (init : Store K V) (log : List (ETxn K V A))
    (v : Nat) : Store K V := runLog act σ 0 init (log.take v)

def current (act : V → A → V) (σ : Nat → Nat) (init : Store K V) (log : List (ETxn K V A)) :
    Store K V := runLog act σ 0 init log

/-- A validated transaction's read set (here: any key set `R` it validates)
reads the same at its read version and at its commit point. -/
theorem valid_agree (σ : Nat → Nat) (init : Store K V) (log : List (ETxn K V A))
    (t : ETxn K V A) (hv : valid σ log t = true) :
    ∀ k ∈ t.reads, stateAt act σ init log t.rv k = current act σ init log k := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hrv, hcf⟩ := hv
  intro k hk
  unfold current stateAt
  conv => rhs; rw [← List.take_append_drop t.rv log]
  rw [runLog_append, List.length_take, Nat.min_eq_left hrv, Nat.zero_add,
    runLog_conflictFree σ t.reads _ t.rv _ hcf k hk]

theorem conflictFree_append_left (σ : Nat → Nat) (R1 R2 : List K) :
    ∀ (cs : List (ETxn K V A)) (i : Nat),
    conflictFree σ (R1 ++ R2) i cs = true → conflictFree σ R1 i cs = true
  | [], _, _ => rfl
  | c :: cs, i, h => by
    simp only [conflictFree, Bool.and_eq_true, List.any_append, Bool.not_or] at h ⊢
    exact ⟨h.1.1, conflictFree_append_left σ R1 R2 cs (i + 1) h.2⟩

/-- **Essences only remove aborts.** If the plain expansion of a transaction
validates, the essence transaction validates too. -/
theorem essence_valid_of_expanded_valid (σ : Nat → Nat) (log : List (ETxn K V A))
    (st : Nat) (s : Store K V) (t : ETxn K V A) (hv : valid σ log (expandTxn act st s t) = true) :
    valid σ log t = true := by
  unfold valid at hv ⊢
  rw [Bool.and_eq_true] at hv ⊢
  exact ⟨hv.1, conflictFree_append_left σ t.reads (mergeKeys t.ops) _ _ hv.2⟩

/-- **OCC transparency.** If the plain client transaction (merges expanded
against its read snapshot, stamped keys at the commit counter value `st`)
validates, then the essence transaction validates and both have the same
effect at the commit point. -/
theorem expanded_commit_transparent (σ : Nat → Nat) (init : Store K V)
    (log : List (ETxn K V A)) (st : Nat) (t : ETxn K V A)
    (hv : valid σ log (expandTxn act st (stateAt act σ init log t.rv) t) = true) :
    valid σ log t = true ∧
    applyTxn act st (current act σ init log) (expandTxn act st (stateAt act σ init log t.rv) t) =
      applyTxn act st (current act σ init log) t := by
  refine ⟨essence_valid_of_expanded_valid σ log st _ t hv, ?_⟩
  have hag := valid_agree (act := act) σ init log _ hv
  exact expandOps_agree st (t.reads ++ mergeKeys t.ops) t.ops _ _
    (fun k hk => List.mem_append_right _ hk) hag

/-- Expand a committed essence log into a serial plain log: entry `i` is
expanded against the state at its commit point, with read version `i`. -/
def expandLog (act : V → A → V) (σ : Nat → Nat) : Nat → Store K V → List (ETxn K V A) →
    List (ETxn K V A)
  | _, _, [] => []
  | i, s, t :: ts =>
    { expandTxn act (σ i) s t with rv := i } :: expandLog act σ (i + 1) (applyTxn act (σ i) s t) ts

/-- Serially validated: each transaction validates against the log before it. -/
def SerialOK (σ : Nat → Nat) : List (ETxn K V A) → List (ETxn K V A) → Prop
  | _, [] => True
  | pre, t :: ts => valid σ pre t = true ∧ SerialOK σ (pre ++ [t]) ts

theorem expandLog_same (σ : Nat → Nat) : ∀ (log : List (ETxn K V A)) (i : Nat) (s : Store K V),
    runLog act σ i s (expandLog act σ i s log) = runLog act σ i s log
  | [], _, _ => rfl
  | t :: ts, i, s => by
    show runLog act σ (i + 1) (applyTxn act (σ i) s (expandTxn act (σ i) s t)) _ =
      runLog act σ (i + 1) (applyTxn act (σ i) s t) ts
    rw [expandTxn_same]
    exact expandLog_same σ ts (i + 1) _

theorem expandLog_plain (σ : Nat → Nat) : ∀ (log : List (ETxn K V A)) (i : Nat) (s : Store K V),
    ∀ t ∈ expandLog act σ i s log, IsPlain t
  | [], _, _, _, h => absurd h List.not_mem_nil
  | t :: ts, i, s, t', h => by
    rcases List.mem_cons.mp h with e | e
    · subst e; exact expandOps_plain (σ i) s t.ops
    · exact expandLog_plain σ ts (i + 1) _ t' e

theorem expandLog_serial (σ : Nat → Nat) : ∀ (log : List (ETxn K V A))
    (pre : List (ETxn K V A)) (s : Store K V), SerialOK σ pre (expandLog act σ pre.length s log)
  | [], _, _ => trivial
  | t :: ts, pre, s => by
    refine ⟨?_, ?_⟩
    · simp [valid, conflictFree]
    · have := expandLog_serial σ ts (pre ++ [{ expandTxn act (σ pre.length) s t with
          rv := pre.length }]) (applyTxn act (σ pre.length) s t)
      rw [List.length_append, List.length_singleton] at this
      exact this

/-- **Cost-only theorem.** For every committed log of transactions with
essences (merges, stamped writes), there is a log of **plain** set-only
transactions that (i) is a valid serial execution of the base store, each
transaction validating against its predecessors, and (ii) has the same final
state. Combined with `expanded_commit_transparent` and
`essence_valid_of_expanded_valid`: the essences never change committed
meaning; they change only which transactions must abort
(`merge_vs_expanded_abort` shows the change is real). -/
theorem cost_only (σ : Nat → Nat) (init : Store K V) (log : List (ETxn K V A)) :
    let plain := expandLog act σ 0 init log
    (∀ t ∈ plain, IsPlain t) ∧ SerialOK σ [] plain ∧
      current act σ init plain = current act σ init log :=
  ⟨expandLog_plain σ log 0 init, expandLog_serial σ log [] init, expandLog_same σ log 0 init⟩

/-- **The abort sets differ.** Two concurrent blind merges on one key (same
read version) both commit with essences; the plain expansion of the second
aborts, because its get conflicts with the first. -/
theorem merge_vs_expanded_abort :
    let t1 : ETxn Unit Nat Nat := { rv := 0, reads := [], ops := [.merge () 1] }
    let t2 : ETxn Unit Nat Nat := { rv := 0, reads := [], ops := [.merge () 2] }
    let s0 : Store Unit Nat := fun _ => 0
    valid (fun i => i) [] t1 = true ∧ valid (fun i => i) [t1] t2 = true ∧
    valid (fun i => i) [t1] (expandTxn (fun v a => v + a) 1 s0 t2) = false := by
  refine ⟨rfl, rfl, rfl⟩

end CostOnly

end Quintessence.Phase2.Essences
