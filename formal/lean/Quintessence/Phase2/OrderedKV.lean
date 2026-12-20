import Quintessence.Phase2.Memory

/-!
# Phase 2, WP5: an ordered transactional key-value store (FoundationDB's core, abstractly)

Status: machine-checked theorems. Lean 4 core only.

The model is the textbook **optimistic concurrency control** (OCC) scheme of
Kung–Robinson (1981) over a **multiversion** store (MVCC, Bernstein–Goodman):

* A `Store K V` is a map `K → Option V` (absent = `none`). Keys only need
  decidable equality for the theorems here; an ordered range read is an
  instance of reading a key set, so no order is needed for any statement.
* A transaction `Txn` has a read version `rv`, a read set `reads` and a write
  set `writes` (a list of `(key, some v | none)`).
* The database `DB` is the **committed log** in commit order. Version `v` is the
  committed prefix of length `v`; `stateAt v` is the fold of its write sets
  (event sourcing), `current` the fold of all of them.
* `commit cap db t`: a read-only transaction (no writes) succeeds and changes
  nothing (as in FoundationDB, where a read-only commit is local). Otherwise it
  commits iff its write set has at most `cap` entries (the size limit), its
  read version is not in the future, and **no transaction committed after
  `rv` wrote a key in its read set** (backward validation).

Theorems (WP5 §4 targets L-B1 … L-B3 plus the refinement):

1. `kv_serial`, `stateOf_eq_run`: the store is a memory machine (`kvM`); any run
   only appends to the log, and the current state is the store machine
   `storeM` run on the committed write sets in commit order.
   `commit_reads_current`: a committed writer's reads equal the values at its
   commit point (so the log order is a serialization order).
2. `paged_refines`: flat memory `Nat → Val` implemented as pages (key = page id,
   value = page) refines the flat memory machine `flatM` (reads return the
   last committed write), for any page size.
3. `publish_atomic` (L-B1): **indirection plus one small commit** publishes a
   state of any size atomically using transactions of one write each: readers
   that resolve through the root see the old state at every intermediate
   version and the new state at the end, never a mix. `stage_invisible` is the
   store-level form, valid for any interleaving with other writers that do not
   touch the root or the staged version's keys. This classifies the size limit
   as an **implementation** limit.
4. `readonly_commit`, `stateAt_stable`, `snapshot_is_prefix` (L-B2): a read-only
   transaction never aborts and changes nothing; what it reads at `rv` is the
   committed prefix of length `rv`, and later commits never change it.
5. `abort_witness` (L-B3): if an in-limit transaction aborts, some transaction
   committed after its read version wrote a key it read (every abort witnesses
   a commit: lock-freedom at transaction granularity, not wait-freedom).
-/

namespace Quintessence.Phase2.OrderedKV

open Quintessence.Phase2

/-! ## Stores and writes -/

/-- A store: keys to optional values (absent = `none`). -/
abbrev Store (K V : Type) := K → Option V

/-- The empty store. -/
def Store.empty {K V : Type} : Store K V := fun _ => none

/-- A write: set a key to `some v`, or clear it with `none`. -/
abbrev Write (K V : Type) := K × Option V

section Core

variable {K V : Type} [DecidableEq K]

def applyW (s : Store K V) (w : Write K V) : Store K V :=
  fun k => if k = w.1 then w.2 else s k

def applyWs (s : Store K V) (ws : List (Write K V)) : Store K V := ws.foldl applyW s

/-- Writes that do not touch `k` leave `k` unchanged. -/
theorem applyWs_unchanged (ws : List (Write K V)) (s : Store K V) (k : K)
    (h : ∀ w ∈ ws, w.1 ≠ k) : applyWs s ws k = s k := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    show applyWs (applyW s w) ws k = s k
    rw [ih (applyW s w) (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))]
    show (if k = w.1 then w.2 else s k) = s k
    rw [if_neg (fun e => h w (List.mem_cons_self) e.symm)]

/-- The store as a memory machine: an operation is a write set (a committed
transaction's effect). -/
def storeM (K V : Type) [DecidableEq K] : MemM where
  State := Store K V
  Op := List (Write K V)
  Obs := Store K V
  step ws s := applyWs s ws
  obs := id
  init := Store.empty

/-! ## Transactions and the committed log -/

/-- A transaction: read version, read set, write set. -/
structure Txn (K V : Type) where
  rv : Nat
  reads : List K
  writes : List (Write K V)

/-- The database is its committed log, in commit order. -/
structure DB (K V : Type) where
  log : List (Txn K V)

/-- Fold one committed transaction's writes. -/
def applyTxn (s : Store K V) (t : Txn K V) : Store K V := applyWs s t.writes

/-- State after a list of committed transactions, from the empty store. -/
def stateOf (l : List (Txn K V)) : Store K V := l.foldl applyTxn Store.empty

def DB.current (db : DB K V) : Store K V := stateOf db.log

/-- The state at version `v`: the committed prefix of length `v`. -/
def DB.stateAt (db : DB K V) (v : Nat) : Store K V := stateOf (db.log.take v)

def writesKey (t : Txn K V) (k : K) : Bool := t.writes.any (fun w => decide (w.1 = k))

/-- `c` writes a key in `t`'s read set. -/
def conflictsWith (t c : Txn K V) : Bool := t.reads.any (fun k => writesKey c k)

/-- Backward validation with the size limit `cap`. -/
def valid (cap : Nat) (db : DB K V) (t : Txn K V) : Bool :=
  decide (t.writes.length ≤ cap) && decide (t.rv ≤ db.log.length) &&
    !((db.log.drop t.rv).any (conflictsWith t))

/-- Commit. Read-only transactions succeed without touching the log. -/
def commit (cap : Nat) (db : DB K V) (t : Txn K V) : DB K V × Bool :=
  if t.writes.isEmpty then (db, true)
  else if valid cap db t then (⟨db.log ++ [t]⟩, true) else (db, false)

/-- The transactional store as a memory machine: an operation is a transaction
submitted for commit; the observation is the current state. -/
def kvM (K V : Type) [DecidableEq K] (cap : Nat) : MemM where
  State := DB K V
  Op := Txn K V
  Obs := Store K V
  step t db := (commit cap db t).1
  obs := DB.current
  init := ⟨[]⟩

/-! ## 1. Serial semantics -/

theorem foldTxns_eq_run (l : List (Txn K V)) (s : Store K V) :
    l.foldl applyTxn s = (storeM K V).run (l.map Txn.writes) s := by
  induction l generalizing s with
  | nil => rfl
  | cons t l ih => exact ih (applyTxn s t)

/-- A state of the log is the store machine run on the committed write sets. -/
theorem stateOf_eq_run (l : List (Txn K V)) :
    stateOf l = (storeM K V).run (l.map Txn.writes) Store.empty :=
  foldTxns_eq_run l Store.empty

theorem stateOf_snoc (l : List (Txn K V)) (t : Txn K V) :
    stateOf (l ++ [t]) = applyWs (stateOf l) t.writes := by
  unfold stateOf; rw [List.foldl_append]; rfl

theorem stateOf_append (l1 l2 : List (Txn K V)) :
    stateOf (l1 ++ l2) = l2.foldl applyTxn (stateOf l1) := by
  unfold stateOf; rw [List.foldl_append]

theorem commit_cases (cap : Nat) (db : DB K V) (t : Txn K V) :
    (commit cap db t).1 = db ∨ (commit cap db t).1 = ⟨db.log ++ [t]⟩ := by
  unfold commit
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- **Serial semantics.** Any run of the transactional store only appends to
the committed log, and the current state is the plain store machine run on the
appended write sets in commit order. -/
theorem kv_serial (cap : Nat) (ops : List (Txn K V)) (db : DB K V) :
    ∃ r, ((kvM K V cap).run ops db).log = db.log ++ r ∧
      ((kvM K V cap).run ops db).current = (storeM K V).run (r.map Txn.writes) db.current := by
  induction ops generalizing db with
  | nil => exact ⟨[], (List.append_nil _).symm, rfl⟩
  | cons t os ih =>
    show ∃ r, ((kvM K V cap).run os (commit cap db t).1).log = db.log ++ r ∧
      ((kvM K V cap).run os (commit cap db t).1).current =
        (storeM K V).run (r.map Txn.writes) db.current
    rcases commit_cases cap db t with h | h <;> rw [h]
    · exact ih db
    · obtain ⟨r, h1, h2⟩ := ih ⟨db.log ++ [t]⟩
      refine ⟨t :: r, ?_, ?_⟩
      · rw [h1]; simp
      · rw [h2]
        show (storeM K V).run (r.map Txn.writes) (stateOf (db.log ++ [t])) =
          (storeM K V).run (r.map Txn.writes) (applyWs (stateOf db.log) t.writes)
        rw [stateOf_snoc]

/-- From the initial database: the observation after any run is the store
machine run on the committed write sets. -/
theorem kv_serial_init (cap : Nat) (ops : List (Txn K V)) :
    ((kvM K V cap).run ops (kvM K V cap).init).current =
      (storeM K V).run (((kvM K V cap).run ops (kvM K V cap).init).log.map Txn.writes)
        Store.empty := by
  rw [← stateOf_eq_run]; rfl

theorem valid_spec {cap : Nat} {db : DB K V} {t : Txn K V} (h : valid cap db t = true) :
    t.writes.length ≤ cap ∧ t.rv ≤ db.log.length ∧
      (db.log.drop t.rv).any (conflictsWith t) = false := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases hc : (db.log.drop t.rv).any (conflictsWith t)
  · rfl
  · rw [hc] at h3; exact absurd h3 (by decide)

theorem foldTxns_unchanged (ts : List (Txn K V)) (s : Store K V) (k : K)
    (h : ∀ c ∈ ts, writesKey c k = false) : ts.foldl applyTxn s k = s k := by
  induction ts generalizing s with
  | nil => rfl
  | cons c ts ih =>
    show ts.foldl applyTxn (applyTxn s c) k = s k
    rw [ih _ (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    apply applyWs_unchanged
    intro w hw heq
    exact (List.any_eq_false.mp (h c List.mem_cons_self)) w hw (decide_eq_true heq)

theorem stateOf_take_drop (l : List (Txn K V)) (n : Nat) :
    stateOf l = (l.drop n).foldl applyTxn (stateOf (l.take n)) := by
  conv => lhs; rw [← List.take_append_drop n l]
  exact stateOf_append _ _

/-- **Serializability at the commit point.** A validated transaction's reads
(taken at its read version) equal the values at its commit point. -/
theorem commit_reads_current {cap : Nat} {db : DB K V} {t : Txn K V}
    (hv : valid cap db t = true) : ∀ k ∈ t.reads, db.stateAt t.rv k = db.current k := by
  intro k hk
  obtain ⟨_, _, h3⟩ := valid_spec hv
  show stateOf (db.log.take t.rv) k = stateOf db.log k
  rw [stateOf_take_drop db.log t.rv, foldTxns_unchanged]
  intro c hc
  cases hw : writesKey c k
  · rfl
  · have hct : conflictsWith t c = true := List.any_eq_true.mpr ⟨k, hk, hw⟩
    exact absurd hct ((List.any_eq_false.mp h3) c hc)

/-! ## 4. Read-only snapshots -/

/-- A read-only transaction never aborts and changes nothing (so it aborts no
other transaction). -/
theorem readonly_commit (cap : Nat) (db : DB K V) (t : Txn K V) (h : t.writes = []) :
    commit cap db t = (db, true) := by
  unfold commit; rw [h]; rfl

/-- What a read-only transaction reads at `rv` is the committed prefix of
length `rv`: the store machine's state after those write sets. -/
theorem snapshot_is_prefix (db : DB K V) (v : Nat) :
    db.stateAt v = (storeM K V).run ((db.log.take v).map Txn.writes) Store.empty :=
  stateOf_eq_run _

/-- The snapshot is a reachable state of the serial store machine
(consistency). -/
theorem snapshot_reachable (db : DB K V) (v : Nat) : (storeM K V).Reachable (db.stateAt v) :=
  ⟨_, (snapshot_is_prefix db v).symm⟩

/-- **Snapshot stability (MVCC).** No later run changes the state at an
already committed version. -/
theorem stateAt_stable (cap : Nat) (ops : List (Txn K V)) (db : DB K V) (v : Nat)
    (hv : v ≤ db.log.length) : ((kvM K V cap).run ops db).stateAt v = db.stateAt v := by
  obtain ⟨r, h1, _⟩ := kv_serial cap ops db
  show stateOf (((kvM K V cap).run ops db).log.take v) = stateOf (db.log.take v)
  rw [h1, List.take_append_of_le_length hv]

/-! ## 5. Optimistic validation progress -/

/-- **Every abort witnesses a commit.** If an in-limit transaction with a
non-future read version aborts, some transaction committed after its read
version wrote a key it read. -/
theorem abort_witness {cap : Nat} {db : DB K V} {t : Txn K V}
    (h : (commit cap db t).2 = false) (hcap : t.writes.length ≤ cap)
    (hrv : t.rv ≤ db.log.length) :
    ∃ c ∈ db.log.drop t.rv, ∃ k ∈ t.reads, writesKey c k = true := by
  unfold commit at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hv
      cases hc : (db.log.drop t.rv).any (conflictsWith t)
      · exact absurd (by simp [valid, hc, hcap, hrv]) hv
      · obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hc
        obtain ⟨k, hk1, hk2⟩ := List.any_eq_true.mp hc2
        exact ⟨c, hc1, k, hk1, hk2⟩

/-! ## Blind transactions (no reads) always commit -/

/-- A blind, in-limit, non-empty write transaction. -/
def Blind (cap : Nat) (t : Txn K V) : Prop :=
  t.reads = [] ∧ t.writes ≠ [] ∧ t.writes.length ≤ cap ∧ t.rv = 0

theorem commit_blind (cap : Nat) (db : DB K V) (t : Txn K V) (h : Blind cap t) :
    commit cap db t = (⟨db.log ++ [t]⟩, true) := by
  obtain ⟨hr, hne, hl, hrv⟩ := h
  have he : t.writes.isEmpty = false := by
    cases hw : t.writes with
    | nil => exact absurd hw hne
    | cons _ _ => rfl
  have hc : (db.log.drop t.rv).any (conflictsWith t) = false := by
    rw [List.any_eq_false]; intro c _; unfold conflictsWith; rw [hr]; simp
  have hv : valid cap db t = true := by
    unfold valid; rw [hc, hrv]; simp [hl]
  unfold commit; rw [he, hv]; rfl

theorem run_blind (cap : Nat) (ts : List (Txn K V)) (h : ∀ t ∈ ts, Blind cap t)
    (db : DB K V) : (kvM K V cap).run ts db = ⟨db.log ++ ts⟩ := by
  induction ts generalizing db with
  | nil => cases db; exact congrArg DB.mk (List.append_nil _).symm
  | cons t ts ih =>
    show (kvM K V cap).run ts (commit cap db t).1 = _
    rw [commit_blind cap db t (h t (by simp)), ih (fun t' ht' => h t' (by simp [ht']))]
    exact congrArg DB.mk (List.append_assoc _ _ _)

end Core

/-! ## 2. Paged memory on the KV store refines flat memory -/

section Paged

variable {Val : Type}

/-- Flat memory: `Nat → Val`, an operation writes one address. -/
def flatM (Val : Type) (d : Val) : MemM where
  State := Nat → Val
  Op := Nat × Val
  Obs := Nat → Val
  step o m := fun b => if b = o.1 then o.2 else m b
  obs := id
  init := fun _ => d

/-- A page is a block of words indexed by offset. -/
abbrev Page (Val : Type) := Nat → Val

/-- Read address `a` through pages of size `P`: key `a / P`, offset `a % P`. -/
def readMem (P : Nat) (d : Val) (s : Store Nat (Page Val)) (a : Nat) : Val :=
  ((s (a / P)).getD (fun _ => d)) (a % P)

/-- The page write for one word write (read-modify-write of one page). -/
def pageWrite (P : Nat) (d : Val) (s : Store Nat (Page Val)) (o : Nat × Val) :
    Write Nat (Page Val) :=
  (o.1 / P, some (fun j => if j = o.1 % P then o.2 else ((s (o.1 / P)).getD (fun _ => d)) j))

/-- The transaction for one word write, issued at the current version. -/
def pagedTxn (P : Nat) (d : Val) (db : DB Nat (Page Val)) (o : Nat × Val) :
    Txn Nat (Page Val) :=
  { rv := db.log.length, reads := [o.1 / P], writes := [pageWrite P d db.current o] }

/-- Paged memory implemented on the transactional store. -/
def pagedM (P : Nat) (d : Val) (cap : Nat) : MemM where
  State := DB Nat (Page Val)
  Op := Nat × Val
  Obs := Nat → Val
  step o db := (commit cap db (pagedTxn P d db o)).1
  obs db := readMem P d db.current
  init := ⟨[]⟩

theorem readMem_after (P : Nat) (d : Val) (s : Store Nat (Page Val)) (o : Nat × Val) :
    readMem P d (applyWs s [pageWrite P d s o]) = fun b => if b = o.1 then o.2 else readMem P d s b := by
  funext b
  show ((if b / P = o.1 / P then some _ else s (b / P)).getD (fun _ => d)) (b % P) = _
  by_cases h1 : b / P = o.1 / P
  · rw [if_pos h1]
    show (if b % P = o.1 % P then o.2 else ((s (o.1 / P)).getD (fun _ => d)) (b % P)) = _
    by_cases h2 : b % P = o.1 % P
    · have e1 := Nat.div_add_mod b P
      have e2 := Nat.div_add_mod o.1 P
      rw [h1, h2] at e1
      rw [if_pos h2, if_pos (e1.symm.trans e2)]
    · have hne : b ≠ o.1 := fun e => h2 (by rw [e])
      rw [if_neg h2, if_neg hne]
      unfold readMem; rw [h1]
  · have hne : b ≠ o.1 := fun e => h1 (by rw [e])
    rw [if_neg h1, if_neg hne]
    rfl

theorem paged_commits (P : Nat) (d : Val) (cap : Nat) (hcap : 1 ≤ cap)
    (db : DB Nat (Page Val)) (o : Nat × Val) :
    commit cap db (pagedTxn P d db o) = (⟨db.log ++ [pagedTxn P d db o]⟩, true) := by
  have hv : valid cap db (pagedTxn P d db o) = true := by
    simp [valid, pagedTxn, hcap]
  unfold commit; rw [hv]; rfl

/-- **Refinement.** Paged memory on the transactional store (any page size,
any `cap ≥ 1`) observes exactly what flat memory observes, after every op list,
from any database whose decoded memory is the flat memory. -/
theorem paged_refines (P : Nat) (d : Val) (cap : Nat) (hcap : 1 ≤ cap)
    (ops : List (Nat × Val)) (db : DB Nat (Page Val)) (m : Nat → Val)
    (hm : readMem P d db.current = m) :
    readMem P d ((pagedM P d cap).run ops db).current = (flatM Val d).run ops m := by
  induction ops generalizing db m with
  | nil => exact hm
  | cons o os ih =>
    show readMem P d ((pagedM P d cap).run os (commit cap db (pagedTxn P d db o)).1).current =
      (flatM Val d).run os (fun b => if b = o.1 then o.2 else m b)
    apply ih
    rw [paged_commits P d cap hcap]
    show readMem P d (stateOf (db.log ++ [pagedTxn P d db o])) = _
    rw [stateOf_snoc, ← hm]
    exact readMem_after P d db.current o

theorem paged_refines_init (P : Nat) (d : Val) (cap : Nat) (hcap : 1 ≤ cap)
    (ops : List (Nat × Val)) :
    (pagedM P d cap).obs ((pagedM P d cap).run ops (pagedM P d cap).init) =
      (flatM Val d).obs ((flatM Val d).run ops (flatM Val d).init) :=
  paged_refines P d cap hcap ops ⟨[]⟩ _ (funext fun _ => rfl)

end Paged

/-! ## 3. Indirection publication (shadow paging with a root pointer) -/

section Publish

/-- Keys: one root pointer, and pages indexed by (version, index). -/
inductive IKey where
  | root
  | page (ver idx : Nat)
  deriving DecidableEq

/-- Cells: a pointer to a version, or data. -/
inductive Cell (D : Type) where
  | ptr (ver : Nat)
  | data (x : D)

variable {D : Type}

def cellPtr : Option (Cell D) → Option Nat
  | some (.ptr v) => some v
  | _ => none

def cellData : Option (Cell D) → Option D
  | some (.data x) => some x
  | _ => none

/-- The logical state stored under version `v`. -/
def resolveAt (s : Store IKey (Cell D)) (v : Nat) : Nat → Option D :=
  fun i => cellData (s (.page v i))

/-- What a reader sees: follow the root to a version, then read its pages. -/
def resolve (s : Store IKey (Cell D)) : Nat → Option D :=
  match cellPtr (s .root) with
  | some v => resolveAt s v
  | none => fun _ => none

theorem resolve_congr (s t : Store IKey (Cell D)) (hr : s .root = t .root)
    (hp : ∀ v, cellPtr (s .root) = some v → ∀ j, s (.page v j) = t (.page v j)) :
    resolve s = resolve t := by
  unfold resolve
  rw [← hr]
  cases h : cellPtr (s .root) with
  | none => rfl
  | some v => funext j; exact congrArg cellData (hp v h j)

/-- **Staging is invisible (store level, any interleaving).** If the root does
not point to `v'`, writes that only touch pages of version `v'` do not change
what readers see, whatever store they are applied to. -/
theorem stage_invisible (s : Store IKey (Cell D)) (v' : Nat)
    (ws : List (Write IKey (Cell D))) (hws : ∀ w ∈ ws, ∃ i, w.1 = .page v' i)
    (hr : cellPtr (s .root) ≠ some v') : resolve (applyWs s ws) = resolve s := by
  have hroot : applyWs s ws .root = s .root := by
    apply applyWs_unchanged; intro w hw e
    obtain ⟨i, hi⟩ := hws w hw; rw [hi] at e; exact IKey.noConfusion e
  apply resolve_congr _ _ hroot
  intro v hv j
  rw [hroot] at hv
  apply applyWs_unchanged; intro w hw e
  obtain ⟨i, hi⟩ := hws w hw; rw [hi] at e
  injection e with e1 _
  exact hr (e1 ▸ hv)

/-- Staging writes for the new version: page `i` of `v'` holds element `i`. -/
def stageFrom (v' : Nat) : Nat → List D → List (Write IKey (Cell D))
  | _, [] => []
  | i, x :: xs => (.page v' i, some (.data x)) :: stageFrom v' (i + 1) xs

def stageWrites (v' : Nat) (xs : List D) : List (Write IKey (Cell D)) := stageFrom v' 0 xs

theorem stageFrom_keys (v' : Nat) : ∀ (n : Nat) (xs : List D),
    ∀ w ∈ stageFrom v' n xs, ∃ i, n ≤ i ∧ w.1 = .page v' i
  | _, [], w, hw => absurd hw (List.not_mem_nil)
  | n, x :: xs, w, hw => by
    rcases List.mem_cons.mp hw with h | h
    · exact ⟨n, Nat.le_refl n, by rw [h]⟩
    · obtain ⟨i, hi, he⟩ := stageFrom_keys v' (n + 1) xs w h
      exact ⟨i, Nat.le_of_succ_le hi, he⟩

theorem stage_get (v' : Nat) : ∀ (n : Nat) (xs : List D) (s : Store IKey (Cell D)) (i : Nat),
    (∀ j, n ≤ j → s (.page v' j) = none) →
    cellData (applyWs s (stageFrom v' n xs) (.page v' (n + i))) = xs[i]?
  | n, [], s, i, hf => by
    show cellData (s (.page v' (n + i))) = none
    rw [hf (n + i) (Nat.le_add_right n i)]; rfl
  | n, x :: xs, s, 0, _ => by
    show cellData (applyWs (applyW s (.page v' n, some (.data x))) (stageFrom v' (n + 1) xs)
      (.page v' (n + 0))) = some x
    rw [applyWs_unchanged]
    · show cellData (if IKey.page v' (n + 0) = IKey.page v' n then some (Cell.data x) else _) = _
      rw [if_pos (show IKey.page v' (n + 0) = IKey.page v' n from rfl)]; rfl
    · intro w hw e
      obtain ⟨i, hi, he⟩ := stageFrom_keys v' (n + 1) xs w hw
      rw [he] at e; injection e with _ e2; omega
  | n, x :: xs, s, i + 1, hf => by
    show cellData (applyWs (applyW s (.page v' n, some (.data x))) (stageFrom v' (n + 1) xs)
      (.page v' (n + (i + 1)))) = xs[i]?
    rw [show n + (i + 1) = (n + 1) + i by omega]
    apply stage_get v' (n + 1) xs
    intro j hj
    show (if IKey.page v' j = IKey.page v' n then _ else s (.page v' j)) = none
    rw [if_neg (fun e => by injection e with _ e2; omega)]
    exact hf j (Nat.le_of_succ_le hj)

/-- The root flip: one write. -/
def flipWrite (v' : Nat) : Write IKey (Cell D) := (.root, some (.ptr v'))

/-- After staging all pages of `v'` (fresh) and flipping the root, readers see
exactly the new state. -/
theorem publish_new (s : Store IKey (Cell D)) (v' : Nat) (xs : List D)
    (hf : ∀ j, s (.page v' j) = none) :
    resolve (applyWs (applyWs s (stageWrites v' xs)) [flipWrite v']) = fun i => xs[i]? := by
  funext i
  have hroot : applyWs (applyWs s (stageWrites v' xs)) [flipWrite v'] IKey.root =
      some (Cell.ptr v') := by
    simp [applyWs, applyW, flipWrite]
  have hpage : applyWs (applyWs s (stageWrites v' xs)) [flipWrite v'] (IKey.page v' i) =
      applyWs s (stageWrites v' xs) (IKey.page v' i) := by
    apply applyWs_unchanged; intro w hw e
    rw [List.mem_singleton] at hw; subst hw; simp [flipWrite] at e
  unfold resolve; rw [hroot]
  show cellData (applyWs (applyWs s (stageWrites v' xs)) [flipWrite v'] (IKey.page v' i)) = _
  rw [hpage]
  have := stage_get v' 0 xs s i (fun j _ => hf j)
  rw [Nat.zero_add] at this
  exact this

/-- One blind transaction per staged page (size 1). -/
def stageTxns (v' : Nat) (xs : List D) : List (Txn IKey (Cell D)) :=
  (stageWrites v' xs).map (fun w => { rv := 0, reads := [], writes := [w] })

/-- The root flip as a transaction (size 1). -/
def flipTxn (v' : Nat) : Txn IKey (Cell D) := { rv := 0, reads := [], writes := [flipWrite v'] }

theorem foldl_single (ws : List (Write IKey (Cell D))) (s : Store IKey (Cell D)) :
    (ws.map (fun w => ({ rv := 0, reads := [], writes := [w] } : Txn IKey (Cell D)))).foldl
      applyTxn s = applyWs s ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => exact ih _

theorem take_len_add_append {α : Type} (l1 l2 : List α) (k : Nat) :
    (l1 ++ l2).take (l1.length + k) = l1 ++ l2.take k := by
  induction l1 with
  | nil => simp
  | cons a l ih =>
    show List.take (l.length + 1 + k) (a :: (l ++ l2)) = a :: (l ++ List.take k l2)
    rw [Nat.add_right_comm, List.take_succ_cons, ih]

/-- **Indirection publication (L-B1).** From any database whose root does not
point to `v'` and whose version-`v'` pages are fresh, committing one blind
transaction per page of an arbitrary-size state `xs` and then one root-flip
transaction:

* every transaction has exactly one write, so every one fits any `cap ≥ 1`;
* all of them commit (the log grows by exactly these transactions);
* a reader at any intermediate version (any interleaving point of the staging
  transactions) sees the **old** state;
* a reader at the final version sees the **new** state `xs`, and no version in
  between shows a mix. -/
theorem publish_atomic (cap : Nat) (hcap : 1 ≤ cap) (db : DB IKey (Cell D)) (v' : Nat)
    (xs : List D) (hr : cellPtr (db.current .root) ≠ some v')
    (hf : ∀ j, db.current (.page v' j) = none) :
    let ts : List (Txn IKey (Cell D)) := stageTxns v' xs ++ [flipTxn v']
    let db' := (kvM IKey (Cell D) cap).run ts db
    (∀ t ∈ ts, t.writes.length = 1) ∧
    db'.log = db.log ++ ts ∧
    (∀ k, k < ts.length → resolve (db'.stateAt (db.log.length + k)) = resolve db.current) ∧
    resolve (db'.stateAt (db.log.length + ts.length)) = (fun i => xs[i]?) ∧
    resolve db'.current = (fun i => xs[i]?) := by
  intro ts db'
  have hlen : ∀ t ∈ ts, t.writes.length = 1 := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp h; rfl
    · rw [List.mem_singleton] at h; rw [h]; rfl
  have hblind : ∀ t ∈ ts, Blind cap t := by
    intro t ht
    have h1 := hlen t ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
      exact ⟨rfl, List.cons_ne_nil _ _, by rw [h1]; exact hcap, rfl⟩
    · rw [List.mem_singleton] at h; subst h
      exact ⟨rfl, List.cons_ne_nil _ _, by rw [h1]; exact hcap, rfl⟩
  have hlog : db'.log = db.log ++ ts := by
    show ((kvM IKey (Cell D) cap).run ts db).log = _
    rw [run_blind cap ts hblind db]
  have hAt : ∀ k, db'.stateAt (db.log.length + k) = (ts.take k).foldl applyTxn db.current := by
    intro k
    show stateOf (db'.log.take (db.log.length + k)) = _
    rw [hlog, take_len_add_append, stateOf_append]; rfl
  have hsl : (stageTxns v' xs).length = xs.length := by
    unfold stageTxns stageWrites
    rw [List.length_map]
    clear hr hf hlen hblind hlog hAt
    suffices ∀ n (ys : List D), (stageFrom v' n ys).length = ys.length from this 0 xs
    intro n ys
    induction ys generalizing n with
    | nil => rfl
    | cons y ys ih => exact congrArg (· + 1) (ih (n + 1))
  have htsl : ts.length = xs.length + 1 := by
    show (stageTxns v' xs ++ [flipTxn v']).length = _
    rw [List.length_append, hsl]; rfl
  have hnew : resolve (db'.stateAt (db.log.length + ts.length)) = (fun i => xs[i]?) := by
    rw [hAt, List.take_length]
    show resolve ((stageTxns v' xs ++ [flipTxn v']).foldl applyTxn db.current) = _
    rw [List.foldl_append]
    show resolve (applyWs ((stageTxns v' xs).foldl applyTxn db.current) [flipWrite v']) = _
    unfold stageTxns
    rw [foldl_single]
    exact publish_new _ v' xs hf
  refine ⟨hlen, hlog, ?_, hnew, ?_⟩
  · intro k hk
    have hk' : k ≤ (stageTxns v' xs).length := by rw [hsl]; omega
    rw [hAt]
    show resolve (((stageTxns v' xs ++ [flipTxn v']).take k).foldl applyTxn db.current) = _
    rw [List.take_append_of_le_length hk']
    unfold stageTxns
    rw [← List.map_take, foldl_single]
    apply stage_invisible _ v' _ _ hr
    intro w hw
    obtain ⟨i, _, he⟩ := stageFrom_keys v' 0 xs w (List.mem_of_mem_take hw)
    exact ⟨i, he⟩
  · have : db'.current = db'.stateAt (db.log.length + ts.length) := by
      show stateOf db'.log = stateOf (db'.log.take (db.log.length + ts.length))
      rw [List.take_of_length_le (Nat.le_of_eq (by rw [hlog, List.length_append]))]
    rw [this, hnew]

/-- Corollary: **never a mix.** At every version a reader can choose from the
start of publication to its end, it sees the old state or the new one. -/
theorem publish_no_mix (cap : Nat) (hcap : 1 ≤ cap) (db : DB IKey (Cell D)) (v' : Nat)
    (xs : List D) (hr : cellPtr (db.current .root) ≠ some v')
    (hf : ∀ j, db.current (.page v' j) = none) :
    let ts : List (Txn IKey (Cell D)) := stageTxns v' xs ++ [flipTxn v']
    let db' := (kvM IKey (Cell D) cap).run ts db
    ∀ k, k ≤ ts.length →
      resolve (db'.stateAt (db.log.length + k)) = resolve db.current ∨
      resolve (db'.stateAt (db.log.length + k)) = (fun i => xs[i]?) := by
  intro ts db' k hk
  obtain ⟨_, _, hold, hnew, _⟩ := publish_atomic cap hcap db v' xs hr hf
  rcases Nat.lt_or_ge k ts.length with h | h
  · exact Or.inl (hold k h)
  · have : k = ts.length := Nat.le_antisymm hk h
    subst this; exact Or.inr hnew

end Publish

end Quintessence.Phase2.OrderedKV
