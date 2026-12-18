/-!
# V3-C7: ARIES-recoverable B+-tree with transactions, savepoints and nested top actions — S-level model

Status: **Machine-checked** (no `sorry`, no `native_decide`). Challenge-specific; does **not**
import the C-5 machine. It is the S-level (FS-13) semantics of the construction in
`validation/results/round3/V3-C7.md`.

* **A. Redo with `pageLSN`** (obligation 2, invariant 3, the redo half of obligation 1), generic
  in the page type and the redo functions: `redo_lsn_mono` (pageLSN monotone), `redo_idem`
  (replaying any log twice is harmless), `redo_stolen` (**repeating history**: a page stolen at
  any point whose records are all in the durable log — the WAL rule — redoes to the same state
  as a page never written), `cex_wal` (a page stolen in violation of the WAL rule keeps an effect
  whose log record is lost).
* **B. Leaves and logical keys** (obligations 3 and 4): a key's identity is its value, not its
  (leaf, slot). `content_splitAt` (a split moves entries between leaves and changes no key's
  value), `get_setK` (a logical write/delete acts on the key wherever it lives),
  `undo_after_splits` (logical undo is correct after any number of splits between do and undo).
* **C. The transaction machine** (obligations 1, 4, 5): per-transaction undo chains (`lg` =
  logical undo, `ph` = physical undo of an open nested top action), exclusive key locks, a ghost
  committed map. `inv_step`: every step keeps `Inv`. `restart_correct`: for **every** valid run,
  **every** crash point (durable prefix) and **every** valid restart sequence of CLR steps that
  ends with no active transaction, the recovered content equals the committed map of the durable
  prefix (exactly the transactions whose commit record is durable). `rollback_restores`
  (partial rollback restores the savepoint's content). `smo_complete_survives`: once the dummy
  CLR is logged, no undo step can restore the pre-split image.
* **D. The ARIES log with LSNs, prevLSN and undoNextLSN** for a run, and the restart chain walk;
  on the example the walk undoes exactly the inserts of 20 and 10 and skips 12 (`ex_chain`).
* **E. Locks**: next-key locking (phantom), waits-for deadlock detection, on instances.
* **F. The example run** (steps 1–8) by `decide`, including **every crash point** of the run.
-/

namespace Quintessence.Validation.V3.C7

/-! ## A. Redo with pageLSN (generic) -/

section Redo
variable {P S : Type} [DecidableEq P]

/-- A redo record: its LSN, its page, and its (physical or physiological) redo function. -/
structure Rec (P S : Type) where
  lsn : Nat
  page : P
  f : S → S

/-- One redo step on page `pg` (page state, pageLSN): apply iff `pageLSN < LSN`. -/
def redoStep (pg : P) (st : S × Nat) (r : Rec P S) : S × Nat :=
  if r.page = pg ∧ st.2 < r.lsn then (r.f st.1, r.lsn) else st

def redo (pg : P) (rs : List (Rec P S)) (st : S × Nat) : S × Nat :=
  rs.foldl (redoStep pg) st

theorem redo_cons (pg : P) (r : Rec P S) (rs : List (Rec P S)) (st : S × Nat) :
    redo pg (r :: rs) st = redo pg rs (redoStep pg st r) := rfl

theorem redo_append (pg : P) (a b : List (Rec P S)) (x : S × Nat) :
    redo pg (a ++ b) x = redo pg b (redo pg a x) := by
  simp [redo, List.foldl_append]

theorem redoStep_lsn_mono (pg : P) (st : S × Nat) (r : Rec P S) :
    st.2 ≤ (redoStep pg st r).2 := by
  unfold redoStep
  split
  · rename_i h; exact Nat.le_of_lt h.2
  · exact Nat.le_refl _

/-- Invariant 3: `pageLSN` is monotone under redo. -/
theorem redo_lsn_mono (pg : P) (rs : List (Rec P S)) (st : S × Nat) :
    st.2 ≤ (redo pg rs st).2 := by
  induction rs generalizing st with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [redo_cons]; exact Nat.le_trans (redoStep_lsn_mono pg st r) (ih _)

theorem redo_covers (pg : P) (rs : List (Rec P S)) (st : S × Nat) :
    ∀ r ∈ rs, r.page = pg → r.lsn ≤ (redo pg rs st).2 := by
  induction rs generalizing st with
  | nil => intro r h; cases h
  | cons r0 rs ih =>
    intro r hr hp
    rw [redo_cons]
    cases hr with
    | head =>
      have h0 : r0.lsn ≤ (redoStep pg st r0).2 := by
        unfold redoStep
        split
        · exact Nat.le_refl _
        · rename_i h
          exact Nat.le_of_not_lt (fun hlt => h ⟨hp, hlt⟩)
      exact Nat.le_trans h0 (redo_lsn_mono _ _ _)
    | tail _ h => exact ih _ r h hp

theorem redo_skip (pg : P) (rs : List (Rec P S)) (st : S × Nat)
    (h : ∀ r ∈ rs, r.page = pg → r.lsn ≤ st.2) : redo pg rs st = st := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [redo_cons]
    have hs : redoStep pg st r = st := by
      unfold redoStep
      split
      · rename_i h'
        exact absurd (h r (List.Mem.head _) h'.1) (Nat.not_le.mpr h'.2)
      · rfl
    rw [hs]; exact ih (fun r' hr' => h r' (List.Mem.tail _ hr'))

/-- **Obligation 2**: replaying any log twice is harmless. -/
theorem redo_idem (pg : P) (rs : List (Rec P S)) (st : S × Nat) :
    redo pg rs (redo pg rs st) = redo pg rs st :=
  redo_skip pg rs _ (redo_covers pg rs st)

/-- **Repeating history from any stolen page.** The durable log is `pre ++ post`. A page that
was written to disk after exactly the records `pre` (the WAL rule: its pageLSN is covered by the
durable log) redoes to the same page as one that was never written. Taking `pre = []` covers
unwritten pages; every set of stolen and unwritten pages is covered page by page. -/
theorem redo_stolen (pg : P) (pre post : List (Rec P S)) (x : S × Nat) :
    redo pg (pre ++ post) (redo pg pre x) = redo pg (pre ++ post) x := by
  rw [redo_append, redo_append, redo_idem]

end Redo

/-- **WAL rule is needed (counterexample).** Page 0 starts at value 0, pageLSN 0. Record
`(lsn 1, page 0, +1)` is in the log tail, not flushed. Stealing the page breaks the WAL rule; a
crash loses the record. Redo over the durable log (empty) keeps the stolen value 1, while the
state determined by the durable log is 0, and no record remains to undo it. -/
def r1 : Rec Nat Nat := ⟨1, 0, (· + 1)⟩
theorem cex_wal :
    redo 0 ([] : List (Rec Nat Nat)) (redo 0 [r1] (0, 0)) = (1, 1) ∧
    redo 0 ([] : List (Rec Nat Nat)) (0, 0) = (0, 0) := by decide

/-! ## B. Leaves, logical keys and splits -/

abbrev Ent := Nat × Nat         -- (key, value)
abbrev Leaf := Nat × List Ent   -- (low fence = separator, entries)
abbrev Tree := List Leaf        -- the leaf level, in key order; the root holds the fences

def content (t : Tree) : List Ent := t.flatMap (·.2)

def lk (k : Nat) : List Ent → Option Nat
  | [] => none
  | (a, v) :: l => if a = k then some v else lk k l

/-- The abstract map: a key's value, wherever it lives. -/
def get (t : Tree) (k : Nat) : Option Nat := lk k (content t)

theorem content_cons (lo : Nat) (l : List Ent) (t : Tree) :
    content ((lo, l) :: t) = l ++ content t := by simp [content]

/-- Split leaf `i` at separator `sep`: entries `< sep` stay, the rest move to a new leaf with
fence `sep` (a nested top action's physical effect). -/
def splitAt (i sep : Nat) : Tree → Tree
  | [] => []
  | (lo, l) :: rest =>
    match i with
    | 0 => (lo, l.takeWhile (fun e => e.1 < sep)) :: (sep, l.dropWhile (fun e => e.1 < sep)) :: rest
    | i + 1 => (lo, l) :: splitAt i sep rest

/-- A split changes no key's value (it moves entries between leaves). -/
theorem content_splitAt (i sep : Nat) (t : Tree) : content (splitAt i sep t) = content t := by
  induction t generalizing i with
  | nil => simp [splitAt]
  | cons hd rest ih =>
    obtain ⟨lo, l⟩ := hd
    cases i with
    | zero =>
      simp only [splitAt, content_cons]
      rw [← List.append_assoc, List.takeWhile_append_dropWhile]
    | succ i => simp only [splitAt, content_cons, ih]

theorem get_splitAt (i sep : Nat) (t : Tree) (k : Nat) : get (splitAt i sep t) k = get t k := by
  simp [get, content_splitAt]

/-- Logical delete: remove `k` from whichever leaf holds it. -/
def delK (k : Nat) (t : Tree) : Tree := t.map (fun x => (x.1, x.2.filter (fun e => e.1 != k)))

def insSorted (e : Ent) : List Ent → List Ent
  | [] => [e]
  | x :: xs => if e.1 < x.1 then e :: x :: xs else x :: insSorted e xs

/-- Logical insert: into the last leaf whose fence is `≤ k` (descent by separators). -/
def insT (e : Ent) : Tree → Tree
  | [] => [(0, [e])]
  | [(lo, l)] => [(lo, insSorted e l)]
  | (lo, l) :: (lo2, l2) :: rest =>
    if e.1 < lo2 then (lo, insSorted e l) :: (lo2, l2) :: rest
    else (lo, l) :: insT e ((lo2, l2) :: rest)

def setK (k : Nat) (b : Option Nat) (t : Tree) : Tree :=
  match b with
  | none => delK k t
  | some v => insT (k, v) (delK k t)

theorem content_delK (k : Nat) (t : Tree) :
    content (delK k t) = (content t).filter (fun e => e.1 != k) := by
  induction t with
  | nil => rfl
  | cons hd rest ih =>
    obtain ⟨lo, l⟩ := hd
    simp only [delK, List.map_cons] at *
    rw [content_cons, content_cons, ih, List.filter_append]

theorem insSorted_split (e : Ent) (l : List Ent) :
    ∃ pre post, l = pre ++ post ∧ insSorted e l = pre ++ e :: post := by
  induction l with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons x xs ih =>
    unfold insSorted
    split
    · exact ⟨[], x :: xs, rfl, rfl⟩
    · obtain ⟨pre, post, h1, h2⟩ := ih
      exact ⟨x :: pre, post, by simp [h1], by simp [h2]⟩

theorem insT_split (e : Ent) (t : Tree) :
    ∃ pre post, content t = pre ++ post ∧ content (insT e t) = pre ++ e :: post := by
  induction t with
  | nil => exact ⟨[], [], rfl, by simp [insT, content]⟩
  | cons hd rest ih =>
    obtain ⟨lo, l⟩ := hd
    match rest, ih with
    | [], _ =>
      obtain ⟨pre, post, h1, h2⟩ := insSorted_split e l
      exact ⟨pre, post, by simp [content, h1], by simp [insT, content, h2]⟩
    | (lo2, l2) :: rest', ih =>
      by_cases hlt : e.1 < lo2
      · obtain ⟨pre, post, h1, h2⟩ := insSorted_split e l
        refine ⟨pre, post ++ content ((lo2, l2) :: rest'), ?_, ?_⟩
        · rw [content_cons, h1, List.append_assoc]
        · simp only [insT, hlt, if_true]
          rw [content_cons, h2]; simp
      · obtain ⟨pre, post, h1, h2⟩ := ih
        refine ⟨l ++ pre, post, ?_, ?_⟩
        · rw [content_cons, h1, List.append_assoc]
        · simp only [insT, hlt, if_false]
          rw [content_cons, h2, List.append_assoc]

theorem lk_filter_self (k : Nat) (l : List Ent) : lk k (l.filter (fun e => e.1 != k)) = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, v⟩ := x
    by_cases h : a = k
    · subst h; simp [ih]
    · simp [List.filter_cons, h, lk, ih]

theorem lk_filter_ne (k k' : Nat) (hne : k' ≠ k) (l : List Ent) :
    lk k' (l.filter (fun e => e.1 != k)) = lk k' l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, v⟩ := x
    by_cases h : a = k
    · subst h
      have : (a = k') = False := propext ⟨fun h' => hne h'.symm, False.elim⟩
      simp [lk, this, ih]
    · simp [List.filter_cons, h, lk, ih]

theorem lk_ins_self (k v : Nat) (pre post : List Ent) (h : lk k pre = none) :
    lk k (pre ++ (k, v) :: post) = some v := by
  induction pre with
  | nil => simp [lk]
  | cons x xs ih =>
    obtain ⟨a, w⟩ := x
    simp only [lk] at h
    split at h
    · cases h
    · rename_i hak; simp [lk, hak, ih h]

theorem lk_ins_ne (k v k' : Nat) (hne : k' ≠ k) (pre post : List Ent) :
    lk k' (pre ++ (k, v) :: post) = lk k' (pre ++ post) := by
  induction pre with
  | nil =>
    have : (k = k') = False := propext ⟨fun h' => hne h'.symm, False.elim⟩
    simp [lk, this]
  | cons x xs ih =>
    obtain ⟨a, w⟩ := x
    simp only [List.cons_append, lk, ih]

/-- **A logical write acts on the key, wherever it lives** (no page or slot is named). -/
theorem get_setK (k : Nat) (b : Option Nat) (t : Tree) (k' : Nat) :
    get (setK k b t) k' = if k' = k then b else get t k' := by
  cases b with
  | none =>
    simp only [setK, get, content_delK]
    by_cases h : k' = k
    · subst h; simp [lk_filter_self]
    · simp [h, lk_filter_ne k k' h]
  | some v =>
    simp only [setK, get]
    obtain ⟨pre, post, h1, h2⟩ := insT_split (k, v) (delK k t)
    rw [h2]
    rw [content_delK] at h1
    by_cases h : k' = k
    · subst h
      have hpre : lk k' pre = none := by
        have h0 := lk_filter_self k' (content t)
        rw [h1] at h0
        -- `pre` is a prefix of a list with no `k'`
        clear h1 h2
        induction pre with
        | nil => rfl
        | cons x xs ih =>
          obtain ⟨a, w⟩ := x
          simp only [List.cons_append, lk] at h0 ⊢
          split at h0
          · cases h0
          · rename_i hak; simp only [hak, if_false]; exact ih h0
      simp [lk_ins_self k' v pre post hpre]
    · simp only [h, if_false]
      rw [lk_ins_ne k v k' h, ← h1, lk_filter_ne k k' h]

/-- **Obligation 3 (logical undo after splits).** Insert `k` (absent before), then any number of
splits by anyone, then the logical undo (delete `k` wherever it now lives): every key has its
value from before the insert. -/
def splits : List (Nat × Nat) → Tree → Tree
  | [], t => t
  | (i, s) :: ss, t => splits ss (splitAt i s t)

theorem get_splits (ss : List (Nat × Nat)) (t : Tree) (k : Nat) :
    get (splits ss t) k = get t k := by
  induction ss generalizing t with
  | nil => rfl
  | cons p ss ih => obtain ⟨i, s⟩ := p; simp only [splits, ih, get_splitAt]

theorem undo_after_splits (t : Tree) (k v : Nat) (ss : List (Nat × Nat)) (b : Option Nat)
    (hb : get t k = b) (k' : Nat) :
    get (setK k b (splits ss (setK k (some v) t))) k' = get t k' := by
  rw [get_setK, get_splits, get_setK]
  by_cases h : k' = k
  · subst h; simp [hb]
  · simp [h]

/-- Invariant 4 on a two-level tree (root of fences over leaves), checked on instances: first
fence 0, fences strictly increasing, keys sorted, keys within their fences, leaves `≤ c`.
Underflow is lazy: empty or small leaves are allowed (declared). -/
def sortedE : List Ent → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => decide (x.1 < y.1) && sortedE (y :: r)

def leavesOK (c : Nat) : Tree → Bool
  | [] => true
  | [(lo, l)] => sortedE l && l.all (fun e => decide (lo ≤ e.1)) && decide (l.length ≤ c)
  | (lo, l) :: (lo2, l2) :: rest =>
    sortedE l && l.all (fun e => decide (lo ≤ e.1) && decide (e.1 < lo2)) &&
      decide (l.length ≤ c) && decide (lo < lo2) && leavesOK c ((lo2, l2) :: rest)

def wf (c : Nat) (t : Tree) : Bool :=
  match t with
  | [] => false
  | (lo, _) :: _ => decide (lo = 0) && leavesOK c t

/-! ## C. The transaction machine -/

/-- Undo-chain entries, newest first. `lg k b`: logical undo of an update of key `k` (restore
`b`). `ph img`: physical undo of an **open** nested top action (restore the leaf images). The
chain is the abstract content of ARIES's prevLSN/undoNextLSN links (part D). -/
inductive UE where
  | lg (k : Nat) (b : Option Nat)
  | ph (img : Tree)
  deriving DecidableEq, Repr

structure St where
  t : Tree
  act : List Nat                -- active transactions
  stk : Nat → List UE           -- undo chain per transaction
  lks : Nat → List Nat          -- exclusive key locks (strict 2PL: held to the end)
  com : Nat → Option Nat        -- ghost: the committed map
  smo : Option Nat              -- the transaction with an open nested top action, if any

inductive Op where
  | begin (T : Nat)
  | upd (T k : Nat) (b : Option Nat)   -- insert / update (`some v`) or delete (`none`)
  | smoB (T i sep : Nat)               -- nested top action: split (physical, redo-undo records)
  | smoE (T : Nat)                     -- dummy CLR: the split now survives any rollback
  | undo1 (T : Nat)                    -- one undo step; writes one CLR (redo-only)
  | commit (T : Nat)                   -- commit record, log forced
  | finish (T : Nat)                   -- end record after a complete rollback
  deriving DecidableEq, Repr

def upd' (f : Nat → α) (T : Nat) (a : α) : Nat → α := fun x => if x = T then a else f x

def step (s : St) : Op → Option St
  | .begin T =>
    if T ∉ s.act ∧ s.smo = none ∧ s.stk T = [] ∧ s.lks T = [] then
      some { s with act := T :: s.act } else none
  | .upd T k b =>
    if T ∈ s.act ∧ s.smo = none ∧ (∀ T' ∈ s.act, T' ≠ T → k ∉ s.lks T') then
      some { s with t := setK k b s.t, stk := upd' s.stk T (.lg k (get s.t k) :: s.stk T),
                    lks := upd' s.lks T (k :: s.lks T) }
    else none
  | .smoB T i sep =>
    if T ∈ s.act ∧ s.smo = none then
      some { s with t := splitAt i sep s.t, stk := upd' s.stk T (.ph s.t :: s.stk T),
                    smo := some T }
    else none
  | .smoE T =>
    match s.stk T with
    | .ph _ :: rest => if s.smo = some T then some { s with stk := upd' s.stk T rest, smo := none }
                       else none
    | _ => none
  | .undo1 T =>
    if T ∈ s.act then
      match s.stk T with
      | .ph img :: rest =>
        if s.smo = some T then some { s with t := img, stk := upd' s.stk T rest, smo := none }
        else none
      | .lg k b :: rest =>
        if s.smo = none then some { s with t := setK k b s.t, stk := upd' s.stk T rest } else none
      | [] => none
    else none
  | .commit T =>
    if T ∈ s.act ∧ s.smo = none then
      some { s with com := fun k => if k ∈ s.lks T then get s.t k else s.com k,
                    act := s.act.erase T, stk := upd' s.stk T [], lks := upd' s.lks T [] }
    else none
  | .finish T =>
    if T ∈ s.act ∧ s.stk T = [] ∧ s.smo = none then
      some { s with act := s.act.erase T, lks := upd' s.lks T [] }
    else none

def run (s : St) : List Op → Option St
  | [] => some s
  | o :: os => match step s o with
    | some s' => run s' os
    | none => none

/-! ### The invariant -/

def hasK (k : Nat) : List UE → Bool
  | [] => false
  | .lg k' _ :: r => decide (k' = k) || hasK k r
  | .ph _ :: r => hasK k r

/-- The before-value of the **deepest** (oldest) logical entry for `k`. -/
def deep (k : Nat) : List UE → Option Nat
  | [] => none
  | .lg k' b :: r => if hasK k r then deep k r else if k' = k then b else none
  | .ph _ :: r => deep k r

def noPh : List UE → Prop
  | [] => True
  | .lg _ _ :: r => noPh r
  | .ph _ :: _ => False

structure Inv (s : St) : Prop where
  free : ∀ k, (∀ T ∈ s.act, ¬ hasK k (s.stk T)) → get s.t k = s.com k
  held : ∀ T ∈ s.act, ∀ k, hasK k (s.stk T) → deep k (s.stk T) = s.com k ∧ k ∈ s.lks T
  excl : ∀ T ∈ s.act, ∀ T' ∈ s.act, T ≠ T' → ∀ k, k ∈ s.lks T → k ∉ s.lks T'
  idle : ∀ T, T ∉ s.act → s.stk T = [] ∧ s.lks T = []
  nosmo : s.smo = none → ∀ T, noPh (s.stk T)
  open_ : ∀ T0, s.smo = some T0 → T0 ∈ s.act ∧ (∀ T, T ≠ T0 → noPh (s.stk T)) ∧
    ∃ img rest, s.stk T0 = .ph img :: rest ∧ noPh rest ∧ ∀ k, get img k = get s.t k
  nd : s.act.Nodup

def init (t : Tree) : St :=
  { t := t, act := [], stk := fun _ => [], lks := fun _ => [], com := get t, smo := none }

theorem inv_init (t : Tree) : Inv (init t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _; rfl
  · intro T h; cases h
  · intro T h; cases h
  · intro T _; exact ⟨rfl, rfl⟩
  · intro _ T; trivial
  · intro T0 h; cases h
  · exact List.nodup_nil

theorem upd'_same (f : Nat → α) (T : Nat) (a : α) : upd' f T a T = a := by simp [upd']
theorem upd'_other (f : Nat → α) (T T' : Nat) (a : α) (h : T' ≠ T) : upd' f T a T' = f T' := by
  simp [upd', h]

theorem hasK_lg (k k' : Nat) (b : Option Nat) (r : List UE) :
    hasK k (.lg k' b :: r) ↔ k' = k ∨ hasK k r := by simp [hasK]

theorem deep_lg_old (k k' : Nat) (b : Option Nat) (r : List UE) (h : hasK k r) :
    deep k (.lg k' b :: r) = deep k r := by simp [deep, h]

theorem deep_lg_new (k : Nat) (b : Option Nat) (r : List UE) (h : ¬ hasK k r) :
    deep k (.lg k b :: r) = b := by simp [deep, h]

theorem noPh_lg (k : Nat) (b : Option Nat) (r : List UE) : noPh (.lg k b :: r) ↔ noPh r := Iff.rfl

/-- `Inv` is preserved by every step. -/
theorem inv_step (s s' : St) (o : Op) (hi : Inv s) (hs : step s o = some s') : Inv s' := by
  cases o with
  | begin T =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      obtain ⟨hT, hsmo, hst, hlk⟩ := hc
      cases hs
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try dsimp only)
      · intro k hk; exact hi.free k (fun T' h => hk T' (List.mem_cons_of_mem _ h))
      · intro T' hT' k hk
        rcases List.mem_cons.mp hT' with rfl | h
        · rw [hst] at hk; simp [hasK] at hk
        · exact hi.held T' h k hk
      · intro T1 h1 T2 h2 hne k hk1
        rcases List.mem_cons.mp h1 with rfl | h1'
        · simp [hlk] at hk1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · simp [hlk]
          · exact hi.excl T1 h1' T2 h2' hne k hk1
      · intro T' hT'
        exact hi.idle T' (fun h => hT' (List.mem_cons_of_mem _ h))
      · intro _ T'; exact hi.nosmo hsmo T'
      · intro T0 h; simp [hsmo] at h
      · exact List.nodup_cons.mpr ⟨hT, hi.nd⟩
    · cases hs
  | upd T k b =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      obtain ⟨hT, hsmo, hfree⟩ := hc
      cases hs
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try dsimp only)
      · intro k' hk'
        have hk'T := hk' T hT
        simp only [upd'_same, hasK_lg, not_or] at hk'T
        rw [get_setK]
        rw [if_neg (fun h => hk'T.1 h.symm)]
        refine hi.free k' (fun T' hT' => ?_)
        by_cases hTT : T' = T
        · subst hTT; exact hk'T.2
        · have := hk' T' hT'; rwa [upd'_other _ _ _ _ hTT] at this
      · intro T' hT' k' hk'
        by_cases hTT : T' = T
        · subst hTT
          rw [upd'_same] at hk' ⊢
          rw [upd'_same]
          by_cases hold : hasK k' (s.stk T')
          · rw [deep_lg_old _ _ _ _ hold]
            exact ⟨(hi.held T' hT' k' hold).1, List.mem_cons_of_mem _ (hi.held T' hT' k' hold).2⟩
          · rcases (hasK_lg _ _ _ _).mp hk' with heq | hh
            · subst heq
              rw [deep_lg_new _ _ _ hold]
              refine ⟨?_, List.mem_cons_self⟩
              refine hi.free _ (fun T2 hT2 hk2 => ?_)
              by_cases h2 : T2 = T'
              · subst h2; exact hold hk2
              · exact hfree T2 hT2 h2 (hi.held T2 hT2 _ hk2).2
            · exact absurd hh hold
        · rw [upd'_other _ _ _ _ hTT] at hk' ⊢
          rw [upd'_other _ _ _ _ hTT]
          exact hi.held T' hT' k' hk'
      · intro T1 h1 T2 h2 hne k' hk1
        by_cases e1 : T1 = T
        · subst e1
          rw [upd'_other _ _ _ _ (Ne.symm hne)]
          rw [upd'_same] at hk1
          rcases List.mem_cons.mp hk1 with rfl | hk1'
          · exact hfree T2 h2 (Ne.symm hne)
          · exact hi.excl T1 h1 T2 h2 hne k' hk1'
        · rw [upd'_other _ _ _ _ e1] at hk1
          by_cases e2 : T2 = T
          · subst e2
            rw [upd'_same]
            intro hk2
            rcases List.mem_cons.mp hk2 with rfl | hk2'
            · exact hfree T1 h1 e1 hk1
            · exact hi.excl T1 h1 T2 h2 hne k' hk1 hk2'
          · rw [upd'_other _ _ _ _ e2]; exact hi.excl T1 h1 T2 h2 hne k' hk1
      · intro T' hT'
        have hne : T' ≠ T := fun h => hT' (h ▸ hT)
        rw [upd'_other _ _ _ _ hne, upd'_other _ _ _ _ hne]; exact hi.idle T' hT'
      · intro _ T'
        by_cases hTT : T' = T
        · subst hTT; rw [upd'_same]; exact hi.nosmo hsmo T'
        · rw [upd'_other _ _ _ _ hTT]; exact hi.nosmo hsmo T'
      · intro T0 h; simp [hsmo] at h
      · exact hi.nd
    · cases hs
  | smoB T i sep =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      obtain ⟨hT, hsmo⟩ := hc
      cases hs
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try dsimp only)
      · intro k hk
        rw [get_splitAt]
        refine hi.free k (fun T' hT' => ?_)
        have := hk T' hT'
        by_cases hTT : T' = T
        · subst hTT; rw [upd'_same] at this; exact this
        · rwa [upd'_other _ _ _ _ hTT] at this
      · intro T' hT' k hk
        by_cases hTT : T' = T
        · subst hTT; rw [upd'_same] at hk ⊢; exact hi.held T' hT' k hk
        · rw [upd'_other _ _ _ _ hTT] at hk ⊢; exact hi.held T' hT' k hk
      · exact hi.excl
      · intro T' hT'
        have hne : T' ≠ T := fun h => hT' (h ▸ hT)
        rw [upd'_other _ _ _ _ hne]; exact hi.idle T' hT'
      · intro h; cases h
      · intro T0 h
        cases h
        refine ⟨hT, ?_, s.t, s.stk T, upd'_same _ _ _, hi.nosmo hsmo T, ?_⟩
        · intro T' hne; rw [upd'_other _ _ _ _ hne]; exact hi.nosmo hsmo T'
        · intro k; rw [get_splitAt]
      · exact hi.nd
    · cases hs
  | smoE T =>
    simp only [step] at hs
    split at hs
    · rename_i img rest hst
      split at hs
      · rename_i hsmo
        cases hs
        obtain ⟨hT, hoth, img', rest', hst', hnp, _⟩ := hi.open_ T hsmo
        rw [hst] at hst'
        cases hst'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals (try dsimp only)
        · intro k hk
          refine hi.free k (fun T' hT' => ?_)
          have := hk T' hT'
          by_cases hTT : T' = T
          · subst hTT; rw [upd'_same] at this; rw [hst]; exact this
          · rwa [upd'_other _ _ _ _ hTT] at this
        · intro T' hT' k hk
          by_cases hTT : T' = T
          · subst hTT
            rw [upd'_same] at hk ⊢
            have h := hi.held T' hT' k (by rw [hst]; exact hk)
            rw [hst] at h; exact h
          · rw [upd'_other _ _ _ _ hTT] at hk ⊢; exact hi.held T' hT' k hk
        · exact hi.excl
        · intro T' hT'
          have hne : T' ≠ T := fun h => hT' (h ▸ hT)
          rw [upd'_other _ _ _ _ hne]; exact hi.idle T' hT'
        · intro _ T'
          by_cases hTT : T' = T
          · subst hTT; rw [upd'_same]; exact hnp
          · rw [upd'_other _ _ _ _ hTT]; exact hoth T' hTT
        · intro T0 h; cases h
        · exact hi.nd
      · cases hs
    · cases hs
  | undo1 T =>
    simp only [step] at hs
    split at hs
    · rename_i hT
      split at hs
      · -- physical undo of the open nested top action
        rename_i img rest hst
        split at hs
        · rename_i hsmo
          cases hs
          obtain ⟨_, hoth, img', rest', hst', hnp, himg⟩ := hi.open_ T hsmo
          rw [hst] at hst'
          cases hst'
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (try dsimp only)
          · intro k hk
            rw [himg]
            refine hi.free k (fun T' hT' => ?_)
            have := hk T' hT'
            by_cases hTT : T' = T
            · subst hTT; rw [upd'_same] at this; rw [hst]; exact this
            · rwa [upd'_other _ _ _ _ hTT] at this
          · intro T' hT' k hk
            by_cases hTT : T' = T
            · subst hTT
              rw [upd'_same] at hk ⊢
              have h := hi.held T' hT' k (by rw [hst]; exact hk)
              rw [hst] at h; exact h
            · rw [upd'_other _ _ _ _ hTT] at hk ⊢; exact hi.held T' hT' k hk
          · exact hi.excl
          · intro T' hT'
            have hne : T' ≠ T := fun h => hT' (h ▸ hT)
            rw [upd'_other _ _ _ _ hne]; exact hi.idle T' hT'
          · intro _ T'
            by_cases hTT : T' = T
            · subst hTT; rw [upd'_same]; exact hnp
            · rw [upd'_other _ _ _ _ hTT]; exact hoth T' hTT
          · intro T0 h; cases h
          · exact hi.nd
        · cases hs
      · -- logical undo (writes a CLR)
        rename_i k b rest hst
        split at hs
        · rename_i hsmo
          cases hs
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (try dsimp only)
          · intro k' hk'
            have hk'T := hk' T hT
            rw [upd'_same] at hk'T
            rw [get_setK]
            by_cases hkk : k' = k
            · subst hkk
              rw [if_pos rfl]
              -- `k'` was held by `T`; the popped entry was its deepest one
              have hh : hasK k' (s.stk T) := by rw [hst]; exact (hasK_lg _ _ _ _).mpr (Or.inl rfl)
              have h1 := (hi.held T hT k' hh).1
              rw [hst, deep] at h1
              simp only [hk'T, if_false, if_true] at h1
              exact h1
            · rw [if_neg hkk]
              refine hi.free k' (fun T' hT' => ?_)
              by_cases hTT : T' = T
              · subst hTT; rw [hst]
                intro h; rcases (hasK_lg _ _ _ _).mp h with h | h
                · exact hkk h.symm
                · exact hk'T h
              · have := hk' T' hT'; rwa [upd'_other _ _ _ _ hTT] at this
          · intro T' hT' k' hk'
            by_cases hTT : T' = T
            · subst hTT
              rw [upd'_same] at hk' ⊢
              have hh : hasK k' (s.stk T') := by rw [hst]; exact (hasK_lg _ _ _ _).mpr (Or.inr hk')
              have h := hi.held T' hT' k' hh
              rw [hst, deep_lg_old _ _ _ _ hk'] at h
              exact h
            · rw [upd'_other _ _ _ _ hTT] at hk' ⊢; exact hi.held T' hT' k' hk'
          · exact hi.excl
          · intro T' hT'
            have hne : T' ≠ T := fun h => hT' (h ▸ hT)
            rw [upd'_other _ _ _ _ hne]; exact hi.idle T' hT'
          · intro _ T'
            by_cases hTT : T' = T
            · subst hTT; rw [upd'_same]
              have := hi.nosmo hsmo T'; rw [hst] at this; exact this
            · rw [upd'_other _ _ _ _ hTT]; exact hi.nosmo hsmo T'
          · intro T0 h; simp [hsmo] at h
          · exact hi.nd
        · cases hs
      · cases hs
    · cases hs
  | commit T =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      obtain ⟨hT, hsmo⟩ := hc
      cases hs
      have hact : ∀ T', T' ∈ s.act.erase T ↔ T' ∈ s.act ∧ T' ≠ T := fun T' => by
        rw [List.Nodup.mem_erase_iff hi.nd]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try dsimp only)
      · intro k hk
        show get s.t k = (if k ∈ s.lks T then get s.t k else s.com k)
        split
        · rfl
        · rename_i hkT
          refine hi.free k (fun T' hT' hk' => ?_)
          by_cases e : T' = T
          · subst e; exact hkT (hi.held T' hT' k hk').2
          · have := hk T' ((hact T').mpr ⟨hT', e⟩)
            rw [upd'_other _ _ _ _ e] at this; exact this hk'
      · intro T' hT' k hk
        obtain ⟨hT'a, e⟩ := (hact T').mp hT'
        rw [upd'_other _ _ _ _ e] at hk ⊢
        have h := hi.held T' hT'a k hk
        refine ⟨?_, by rw [upd'_other _ _ _ _ e]; exact h.2⟩
        show deep k (s.stk T') = (if k ∈ s.lks T then get s.t k else s.com k)
        rw [if_neg (hi.excl T' hT'a T hT e k h.2)]; exact h.1
      · intro T1 h1 T2 h2 hne k hk1
        obtain ⟨h1a, e1⟩ := (hact T1).mp h1
        obtain ⟨h2a, e2⟩ := (hact T2).mp h2
        rw [upd'_other _ _ _ _ e1] at hk1
        rw [upd'_other _ _ _ _ e2]
        exact hi.excl T1 h1a T2 h2a hne k hk1
      · intro T' hT'
        by_cases e : T' = T
        · subst e; exact ⟨upd'_same _ _ _, upd'_same _ _ _⟩
        · rw [upd'_other _ _ _ _ e, upd'_other _ _ _ _ e]
          exact hi.idle T' (fun h => hT' ((hact T').mpr ⟨h, e⟩))
      · intro _ T'
        by_cases e : T' = T
        · subst e; rw [upd'_same]; trivial
        · rw [upd'_other _ _ _ _ e]; exact hi.nosmo hsmo T'
      · intro T0 h; simp [hsmo] at h
      · exact hi.nd.erase T
    · cases hs
  | finish T =>
    simp only [step] at hs
    split at hs
    · rename_i hc
      obtain ⟨hT, hst, hsmo⟩ := hc
      cases hs
      have hact : ∀ T', T' ∈ s.act.erase T ↔ T' ∈ s.act ∧ T' ≠ T := fun T' => by
        rw [List.Nodup.mem_erase_iff hi.nd]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try dsimp only)
      · intro k hk
        refine hi.free k (fun T' hT' hk' => ?_)
        by_cases e : T' = T
        · subst e; rw [hst] at hk'; simp [hasK] at hk'
        · exact hk T' ((hact T').mpr ⟨hT', e⟩) hk'
      · intro T' hT' k hk
        obtain ⟨hT'a, e⟩ := (hact T').mp hT'
        rw [upd'_other _ _ _ _ e]
        exact hi.held T' hT'a k hk
      · intro T1 h1 T2 h2 hne k hk1
        obtain ⟨h1a, e1⟩ := (hact T1).mp h1
        obtain ⟨h2a, e2⟩ := (hact T2).mp h2
        rw [upd'_other _ _ _ _ e1] at hk1
        rw [upd'_other _ _ _ _ e2]
        exact hi.excl T1 h1a T2 h2a hne k hk1
      · intro T' hT'
        by_cases e : T' = T
        · subst e; exact ⟨hst, upd'_same _ _ _⟩
        · rw [upd'_other _ _ _ _ e]
          exact hi.idle T' (fun h => hT' ((hact T').mpr ⟨h, e⟩))
      · exact hi.nosmo
      · intro T0 h; simp [hsmo] at h
      · exact hi.nd.erase T
    · cases hs

/-! ### Runs, crash points and restart -/

theorem run_inv (s s' : St) (os : List Op) (hi : Inv s) (h : run s os = some s') : Inv s' := by
  induction os generalizing s with
  | nil => simp [run] at h; exact h ▸ hi
  | cons o os ih =>
    simp only [run] at h
    split at h
    · rename_i s1 hs1; exact ih s1 (inv_step s s1 o hi hs1) h
    · cases h

/-- A crash keeps a prefix of the log: the replayed prefix of a valid run is a valid run. -/
theorem run_take (s s' : St) (os : List Op) (h : run s os = some s') (n : Nat) :
    ∃ m, run s (os.take n) = some m := by
  induction os generalizing s n with
  | nil => exact ⟨s, by simp [run]⟩
  | cons o os ih =>
    cases n with
    | zero => exact ⟨s, by simp [run]⟩
    | succ n =>
      simp only [run] at h
      split at h
      · rename_i s1 hs1
        obtain ⟨m, hm⟩ := ih s1 h n
        exact ⟨m, by simp only [List.take_succ_cons, run, hs1]; exact hm⟩
      · cases h

/-- Restart steps: CLRs (`undo1`) and end records (`finish`). -/
def isClr : Op → Bool
  | .undo1 _ => true
  | .finish _ => true
  | _ => false

theorem com_clr (s s' : St) (o : Op) (hc : isClr o = true) (h : step s o = some s') :
    s'.com = s.com := by
  cases o with
  | undo1 T =>
    simp only [step] at h
    split at h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
    · cases h
  | finish T =>
    simp only [step] at h
    split at h
    · cases h; rfl
    · cases h
  | _ => simp [isClr] at hc

theorem com_clrs (s s' : St) (rs : List Op) (hc : rs.all isClr = true)
    (h : run s rs = some s') : s'.com = s.com := by
  induction rs generalizing s with
  | nil => simp [run] at h; rw [h]
  | cons o os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hc
    simp only [run] at h
    split at h
    · rename_i s1 hs1; rw [ih s1 hc.2 h, com_clr s s1 o hc.1 hs1]
    · cases h

/-- With no active transaction, the content is the committed map. -/
theorem quiescent (s : St) (hi : Inv s) (h : s.act = []) (k : Nat) : get s.t k = s.com k :=
  hi.free k (fun T hT => by rw [h] at hT; cases hT)

/-- **Obligation 1 (atomicity and durability), crash semantics.** For every valid run from an
initial tree, every crash point `n` (the durable log is the first `n` records; commit forces the
log, so every acknowledged commit is in it), and **every** valid restart sequence of CLR and end
records that leaves no active transaction, the recovered content equals the committed map of the
durable prefix: the effects of exactly the transactions whose commit record is durable. Pages
stolen or unwritten in any combination redo to the prefix's state (`redo_stolen`), so the
machine's tree is the post-redo state. A crash during restart is a crash point of the extended
run (prefix ++ CLRs), so repeated crashes are covered by the same statement. -/
theorem restart_correct (t0 : Tree) (os : List Op) (sfin : St) (hrun : run (init t0) os = some sfin)
    (n : Nat) : ∃ m, run (init t0) (os.take n) = some m ∧
      ∀ rs r, rs.all isClr = true → run m rs = some r → r.act = [] →
        ∀ k, get r.t k = m.com k := by
  obtain ⟨m, hm⟩ := run_take _ _ _ hrun n
  refine ⟨m, hm, fun rs r hc hr ha k => ?_⟩
  have him := run_inv _ _ _ (inv_init t0) hm
  have hir := run_inv _ _ _ him hr
  rw [quiescent r hir ha k, com_clrs m r rs hc hr]

/-! ### Partial rollback (obligation 5) and nested top actions (obligation 4) -/

/-- During a rollback segment of `T`: `T`'s chain is `above ++` its chain at the savepoint `s0`;
keys with no entry above have their savepoint value; the deepest entry above holds it. -/
def SegP (s0 s : St) (T : Nat) (above : List UE) : Prop :=
  s.stk T = above ++ s0.stk T ∧ (∀ k, ¬ hasK k above → get s.t k = get s0.t k) ∧
    (∀ k, hasK k above → deep k above = get s0.t k)

def isWork (T : Nat) : Op → Bool
  | .upd T' _ _ => T' == T
  | .smoB T' _ _ => T' == T
  | .smoE T' => T' == T
  | _ => false

theorem hasK_ph (k : Nat) (img : Tree) (r : List UE) : hasK k (.ph img :: r) = hasK k r := rfl
theorem deep_ph (k : Nat) (img : Tree) (r : List UE) : deep k (.ph img :: r) = deep k r := rfl

theorem noPh_append_ph (a r : List UE) (img : Tree) (hr : noPh r) (h : a ++ r = .ph img :: x) :
    ∃ a', a = .ph img :: a' := by
  cases a with
  | nil => simp at h; rw [h] at hr; exact hr.elim
  | cons e a' => simp at h; exact ⟨a', by rw [h.1]⟩

theorem seg_work (s0 s s' : St) (T : Nat) (above : List UE) (o : Op) (hi : Inv s)
    (hnp : noPh (s0.stk T)) (hseg : SegP s0 s T above) (hw : isWork T o = true)
    (h : step s o = some s') : ∃ above', SegP s0 s' T above' := by
  obtain ⟨hst, hfree, hdeep⟩ := hseg
  cases o with
  | upd T' k b =>
    simp [isWork] at hw; subst hw
    simp only [step] at h
    split at h
    · cases h
      refine ⟨.lg k (get s.t k) :: above, ?_, ?_, ?_⟩
      · show upd' s.stk T' _ T' = _; rw [upd'_same, hst]; rfl
      · intro k' hk'
        show get (setK k b s.t) k' = _
        rw [hasK_lg, not_or] at hk'
        rw [get_setK, if_neg (fun h => hk'.1 h.symm)]; exact hfree k' hk'.2
      · intro k' hk'
        by_cases hold : hasK k' above
        · rw [deep_lg_old _ _ _ _ hold]; exact hdeep k' hold
        · rcases (hasK_lg _ _ _ _).mp hk' with heq | hh
          · subst heq; rw [deep_lg_new _ _ _ hold]; exact hfree _ hold
          · exact absurd hh hold
    · cases h
  | smoB T' i sep =>
    simp [isWork] at hw; subst hw
    simp only [step] at h
    split at h
    · cases h
      refine ⟨.ph s.t :: above, ?_, ?_, ?_⟩
      · show upd' s.stk T' _ T' = _; rw [upd'_same, hst]; rfl
      · intro k' hk'; show get (splitAt i sep s.t) k' = _
        rw [get_splitAt]; exact hfree k' hk'
      · intro k' hk'; exact hdeep k' hk'
    · cases h
  | smoE T' =>
    simp [isWork] at hw; subst hw
    simp only [step] at h
    split at h
    · rename_i img rest hst2
      split at h
      · cases h
        rw [hst] at hst2
        obtain ⟨a', ha'⟩ := noPh_append_ph above (s0.stk T') img hnp hst2
        subst ha'
        refine ⟨a', ?_, ?_, ?_⟩
        · show upd' s.stk T' rest T' = _
          rw [upd'_same]; simp at hst2; rw [← hst2]
        · intro k' hk'; exact hfree k' hk'
        · intro k' hk'; exact hdeep k' hk'
      · cases h
    · cases h
  | _ => simp [isWork] at hw

theorem seg_pop (s0 s s' : St) (T : Nat) (e : UE) (rest : List UE) (hi : Inv s)
    (hseg : SegP s0 s T (e :: rest)) (h : step s (.undo1 T) = some s') : SegP s0 s' T rest := by
  obtain ⟨hst, hfree, hdeep⟩ := hseg
  simp only [step] at h
  split at h
  · rename_i hT
    split at h
    · rename_i img rest' hst2
      split at h
      · rename_i hsmo
        cases h
        obtain ⟨_, _, img', rest'', hst', _, himg⟩ := hi.open_ T hsmo
        rw [hst2] at hst'; cases hst'
        rw [hst] at hst2; simp at hst2; obtain ⟨he, hr⟩ := hst2; subst he
        refine ⟨?_, ?_, ?_⟩
        · show upd' s.stk T rest' T = _; rw [upd'_same, ← hr]
        · intro k hk; show get img k = _; rw [himg]; exact hfree k hk
        · intro k hk; exact hdeep k hk
      · cases h
    · rename_i k b rest' hst2
      split at h
      · cases h
        rw [hst] at hst2; simp at hst2; obtain ⟨he, hr⟩ := hst2; subst he
        refine ⟨?_, ?_, ?_⟩
        · show upd' s.stk T rest' T = _; rw [upd'_same, ← hr]
        · intro k' hk'
          show get (setK k b s.t) k' = _
          rw [get_setK]
          by_cases hkk : k' = k
          · subst hkk; rw [if_pos rfl]
            have := hdeep k' ((hasK_lg _ _ _ _).mpr (Or.inl rfl))
            rw [deep_lg_new _ _ _ hk'] at this; exact this
          · rw [if_neg hkk]
            exact hfree k' (fun h => by
              rcases (hasK_lg _ _ _ _).mp h with h | h
              · exact hkk h.symm
              · exact hk' h)
        · intro k' hk'
          have := hdeep k' ((hasK_lg _ _ _ _).mpr (Or.inr hk'))
          rw [deep_lg_old _ _ _ _ hk'] at this; exact this
      · cases h
    · cases h
  · cases h

theorem seg_work_run (s0 s s' : St) (T : Nat) (above : List UE) (os : List Op) (hi : Inv s)
    (hnp : noPh (s0.stk T)) (hseg : SegP s0 s T above) (hw : os.all (isWork T) = true)
    (h : run s os = some s') : ∃ above', SegP s0 s' T above' := by
  induction os generalizing s above with
  | nil => simp [run] at h; subst h; exact ⟨above, hseg⟩
  | cons o os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hw
    simp only [run] at h
    split at h
    · rename_i s1 hs1
      obtain ⟨a1, h1⟩ := seg_work s0 s s1 T above o hi hnp hseg hw.1 hs1
      exact ih s1 a1 (inv_step s s1 o hi hs1) h1 hw.2 h
    · cases h

theorem seg_pops (s0 s s' : St) (T : Nat) (above : List UE) (hi : Inv s)
    (hseg : SegP s0 s T above)
    (h : run s (List.replicate above.length (.undo1 T)) = some s') : ∀ k, get s'.t k = get s0.t k := by
  induction above generalizing s with
  | nil =>
    simp [run] at h; subst h
    intro k; exact hseg.2.1 k (by simp [hasK])
  | cons e rest ih =>
    simp only [List.length_cons, List.replicate_succ, run] at h
    split at h
    · rename_i s1 hs1
      exact ih s1 (inv_step s s1 _ hi hs1) (seg_pop s0 s s1 T e rest hi hseg hs1) h
    · cases h

/-- **Obligation 5 (partial rollback).** From a savepoint state `s0` (no open nested top
action), any work of `T` (writes, deletes, completed or open splits), followed by `rollback_to`
(one CLR per undone entry, as many as were added), restores every key's value at the savepoint.
Splits made in between are kept or physically undone, but no key's value depends on them. -/
theorem rollback_restores (s0 s1 s2 : St) (T : Nat) (work : List Op) (hi : Inv s0)
    (hsmo : s0.smo = none) (hw : work.all (isWork T) = true) (h1 : run s0 work = some s1)
    (h2 : run s1 (List.replicate ((s1.stk T).length - (s0.stk T).length) (.undo1 T)) = some s2) :
    ∀ k, get s2.t k = get s0.t k := by
  have hseg0 : SegP s0 s0 T [] := ⟨rfl, fun _ _ => rfl, fun k h => by simp [hasK] at h⟩
  obtain ⟨above, hseg⟩ := seg_work_run s0 s0 s1 T [] work hi (hi.nosmo hsmo T) hseg0 hw h1
  have hlen : (s1.stk T).length - (s0.stk T).length = above.length := by
    rw [hseg.1]; simp
  rw [hlen] at h2
  exact seg_pops s0 s1 s2 T above (run_inv _ _ _ hi h1) hseg h2

/-- **Obligation 4 (nested top actions).** With no open nested top action (after the dummy
CLR), every undo step is logical: it changes one key's value and restores no page image, so a
completed split is never undone by a later rollback. -/
theorem smo_complete_survives (s s' : St) (T : Nat) (hi : Inv s) (hsmo : s.smo = none)
    (h : step s (.undo1 T) = some s') : ∃ k b, s'.t = setK k b s.t := by
  simp only [step] at h
  split at h
  · split at h
    · rename_i img rest hst
      have := hi.nosmo hsmo T; rw [hst] at this; exact this.elim
    · rename_i k b rest _
      first
        | (cases h; exact ⟨k, b, rfl⟩)
        | (split at h
           · cases h; exact ⟨k, b, rfl⟩
           · cases h)
    · cases h
  · cases h

/-- An **incomplete** split is undone physically: the first undo step of its transaction restores
the leaf image saved when the nested top action began. -/
theorem smo_incomplete_undone (s s' : St) (T : Nat) (hi : Inv s) (hsmo : s.smo = some T)
    (h : step s (.undo1 T) = some s') : ∃ img rest, s.stk T = .ph img :: rest ∧ s'.t = img := by
  obtain ⟨hT, _, img, rest, hst, _, _⟩ := hi.open_ T hsmo
  refine ⟨img, rest, hst, ?_⟩
  simp only [step, hT, if_true, hst, hsmo] at h
  cases h; rfl

/-! ## D. The ARIES log: LSN, prevLSN, undoNextLSN, and the restart chain walk -/

inductive LKind where
  | begin | upd (k : Nat) | smo | dummy | clr | commit | fin
  deriving DecidableEq, Repr

/-- `(LSN, txid, prevLSN, type, undoNextLSN)`; LSNs start at 1, `0` means none. -/
structure LR where
  lsn : Nat
  tx : Nat
  prev : Nat
  kind : LKind
  undoNext : Nat
  deriving DecidableEq, Repr

structure LB where
  log : List LR
  n : Nat
  last : Nat → Nat
  pend : Nat → List Nat   -- LSNs whose undo is pending, newest first (the chain as a stack)

def findLR (log : List LR) (l : Nat) : Option LR := log.find? (fun r => r.lsn == l)

def emit (b : LB) (T : Nat) (k : LKind) (un : Nat) : LB :=
  { b with log := b.log ++ [⟨b.n + 1, T, b.last T, k, un⟩], n := b.n + 1,
           last := upd' b.last T (b.n + 1) }

/-- The log written by a run (ARIES rules: a CLR's undoNextLSN is the compensated record's
prevLSN; a dummy CLR's undoNextLSN is the LSN before the nested top action began). -/
def logStep (b : LB) : Op → LB
  | .begin T => emit b T .begin 0
  | .upd T k _ => let b' := emit b T (.upd k) 0; { b' with pend := upd' b.pend T (b'.n :: b.pend T) }
  | .smoB T _ _ => let b' := emit b T .smo 0; { b' with pend := upd' b.pend T (b'.n :: b.pend T) }
  | .smoE T =>
    match b.pend T with
    | u :: rest =>
      let un := ((findLR b.log u).map (·.prev)).getD 0
      { emit b T .dummy un with pend := upd' b.pend T rest }
    | [] => b
  | .undo1 T =>
    match b.pend T with
    | u :: rest =>
      let un := ((findLR b.log u).map (·.prev)).getD 0
      { emit b T .clr un with pend := upd' b.pend T rest }
    | [] => b
  | .commit T => emit b T .commit 0
  | .finish T => emit b T .fin 0

def logOf (os : List Op) : LB :=
  os.foldl logStep { log := [], n := 0, last := fun _ => 0, pend := fun _ => [] }

/-- The restart undo pass for one loser, reading only the durable log: from its last LSN, undo
updates and open-split records and follow prevLSN; at a CLR or dummy CLR jump to undoNextLSN. -/
def walk (log : List LR) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, l =>
    match findLR log l with
    | none => []
    | some r =>
      match r.kind with
      | .upd _ => r.lsn :: walk log fuel r.prev
      | .smo => r.lsn :: walk log fuel r.prev
      | .dummy => walk log fuel r.undoNext
      | .clr => walk log fuel r.undoNext
      | _ => []

/-- The last LSN of `T` in a log. -/
def lastOf (log : List LR) (T : Nat) : Nat :=
  log.foldl (fun a r => if r.tx = T then r.lsn else a) 0

/-! ## E. Locks: next-key locking (phantoms) and deadlock detection, on instances -/

inductive Md where
  | sh | ex
  deriving DecidableEq, Repr

def eof : Nat := 1000000

def compat : Md → Md → Bool
  | .sh, .sh => true
  | _, _ => false

/-- The next key present after `k` (or the end-of-file sentinel). -/
def nextKey (keys : List Nat) (k : Nat) : Nat := (keys.filter (fun x => k < x)).foldl min eof

/-- `range(T, lo, hi)`: shared locks on every key in `[lo, hi]` and on the next key after `hi`. -/
def rangeNeeds (keys : List Nat) (lo hi : Nat) : List (Nat × Md) :=
  (keys.filter (fun x => lo ≤ x ∧ x ≤ hi)).map (fun x => (x, .sh)) ++ [(nextKey keys hi, .sh)]

/-- `insert(T, k)`: exclusive on `k` and (instant duration) on the next key. -/
def insertNeeds (keys : List Nat) (k : Nat) : List (Nat × Md) := [(k, .ex), (nextKey keys k, .ex)]

/-- Holders of a lock that conflicts with `(k, m)` requested by `T`. -/
def conflicting (lt : List (Nat × Nat × Md)) (T : Nat) (need : Nat × Md) : List Nat :=
  (lt.filter (fun x => x.1 != T && x.2.1 == need.1 && !compat need.2 x.2.2)).map (·.1)

def reaches (wf : List (Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, a, b => wf.any (fun e => e.1 == a && (e.2 == b || reaches wf fuel e.2 b))

inductive LRes where
  | granted | wait (holder : Nat) | deadlock
  deriving DecidableEq, Repr

/-- A request waits for the first conflicting holder, or is a deadlock (and its requester the
victim) if that holder already waits, transitively, for the requester. -/
def request (lt : List (Nat × Nat × Md)) (wf : List (Nat × Nat)) (T : Nat)
    (needs : List (Nat × Md)) : LRes :=
  match needs.flatMap (conflicting lt T) with
  | [] => .granted
  | h :: _ => if reaches wf (wf.length + 1) h T then .deadlock else .wait h

def grantAll (T : Nat) (needs : List (Nat × Md)) : List (Nat × Nat × Md) :=
  needs.map (fun x => (T, x.1, x.2))

def rangeRes (keys : List Nat) (lo hi : Nat) : List Nat := keys.filter (fun x => lo ≤ x ∧ x ≤ hi)

-- committed keys after the example: {5, 15, 25, 30}
def kx : List Nat := [5, 15, 25, 30]
def lt4 : List (Nat × Nat × Md) := grantAll 4 (rangeNeeds kx 10 20)

/-- Phantom protection: T4's `range(10, 20)` locks 15 and the next key 25. T5's `insert(18)`
needs the next key 25 exclusively, so it waits for T4; the repeated range gives the same
result. An insert outside the range (40, next key EOF) is granted. -/
theorem ex_phantom :
    rangeRes kx 10 20 = [15] ∧ rangeNeeds kx 10 20 = [(15, .sh), (25, .sh)] ∧
    request lt4 [] 5 (insertNeeds kx 18) = .wait 4 ∧
    request lt4 [] 5 (insertNeeds kx 40) = .granted ∧
    rangeRes kx 10 20 = [15] := by decide

/-- Deadlock: T6 holds 5, T7 holds 30, T6 waits for T7; T7's request for 5 closes the cycle. -/
theorem ex_deadlock :
    request [(6, 5, .ex), (7, 30, .ex)] [] 6 [(30, .ex)] = .wait 7 ∧
    request [(6, 5, .ex), (7, 30, .ex)] [(6, 7)] 7 [(5, .ex)] = .deadlock := by decide

/-! ## F. The example run (c = 4) -/

def leaf0 : Tree := [(0, [(5, 5), (15, 15), (30, 30)])]
def s0 : St := init leaf0

/-- Steps 1–4. Step 2's savepoint is T1's chain depth 1; `insert(12)` overflows, so a nested top
action splits the leaf at 12 (`smoB`), the dummy CLR is logged (`smoE`), then 12 is inserted;
`rollback_to(S)` is one CLR. -/
def exOps : List Op :=
  [.begin 1, .upd 1 10 (some 10),                                    -- 1
   .smoB 1 0 12, .smoE 1, .upd 1 12 (some 12), .undo1 1,              -- 2
   .upd 1 20 (some 20),                                               -- 3
   .begin 2, .upd 2 25 (some 25), .commit 2]                          -- 4

def stAt (n : Nat) : Option St := run s0 (exOps.take n)

def treeAt (n : Nat) : Option Tree := (stAt n).map (·.t)

theorem ex_step1 : treeAt 2 = some [(0, [(5, 5), (10, 10), (15, 15), (30, 30)])] := by decide
theorem ex_step2_split : treeAt 5 = some [(0, [(5, 5), (10, 10)]), (12, [(12, 12), (15, 15), (30, 30)])] := by decide
theorem ex_step2_rollback : treeAt 6 = some [(0, [(5, 5), (10, 10)]), (12, [(15, 15), (30, 30)])] := by decide
theorem ex_step3 : treeAt 7 = some [(0, [(5, 5), (10, 10)]), (12, [(15, 15), (20, 20), (30, 30)])] := by decide
theorem ex_step4 : treeAt 10 = some [(0, [(5, 5), (10, 10)]), (12, [(15, 15), (20, 20), (25, 25), (30, 30)])] := by decide

/-- Every intermediate tree satisfies invariant 4 (except inside the open nested top action,
where it also holds here). -/
theorem ex_wf : (List.range 11).all (fun n => ((treeAt n).map (wf 4)).getD false) = true := by decide

/-- The restart sequence: undo an open split first, then each loser's chain, then its end record. -/
def restartOps (s : St) : List Op :=
  (match s.smo with | some T0 => [.undo1 T0] | none => []) ++
  s.act.flatMap (fun T =>
    List.replicate ((s.stk T).length - (if s.smo = some T then 1 else 0)) (.undo1 T) ++ [.finish T])

def keysX : List Nat := [5, 10, 12, 15, 20, 25, 30]

/-- After `crash()` at crash point `n` and `restart()`: the restart is a valid CLR sequence that
leaves no active transaction, the tree is well formed, and every key has its committed value. -/
def crashOK (n : Nat) : Bool :=
  match stAt n with
  | none => false
  | some m =>
    match run m (restartOps m) with
    | none => false
    | some r => r.act.isEmpty && (restartOps m).all isClr && wf 4 r.t &&
        keysX.all (fun k => get r.t k == m.com k)

/-- **Every crash point** of the example run (0 to 10 durable records), including a crash inside
the nested top action (n = 3), recovers to the committed state. -/
theorem ex_all_crash_points : (List.range 11).all crashOK = true := by decide

def recovered : Option St := (stAt 10).bind (fun m => run m (restartOps m))

/-- Steps 5–7: the crash after T2's commit; restart undoes T1 logically (20, then 10); the
committed map is {5, 15, 25, 30}; the two-leaf structure remains. -/
theorem ex_step6_7 :
    (stAt 10).map (fun m => restartOps m) = some [.undo1 1, .undo1 1, .finish 1] ∧
    recovered.map (·.t) = some [(0, [(5, 5)]), (12, [(15, 15), (25, 25), (30, 30)])] ∧
    recovered.map (fun r => keysX.map (get r.t)) =
      some [some 5, none, none, some 15, none, some 25, some 30] := by decide

/-- Inside the open nested top action (crash point 3), restart restores the single leaf. -/
theorem ex_crash_in_smo :
    ((stAt 3).bind (fun m => run m (restartOps m))).map (·.t) = some [(0, [(5, 5), (15, 15), (30, 30)])] := by
  decide

/-- Step 8: `insert(T3, 25)` fails with `DuplicateKey` (25 is present in T3's view, and T3 can
lock it: no active transaction holds it). -/
theorem ex_step8 : recovered.map (fun r => (get r.t 25).isSome && r.act.isEmpty) = some true := by decide

/-- The ARIES log of the run, and the restart walk for loser T1 from its last LSN: it undoes
exactly the inserts of 20 (LSN 7) and 10 (LSN 2); the insert of 12 (LSN 5) is skipped via the
CLR's undoNextLSN, and the split (LSN 3) via the dummy CLR's. -/
theorem ex_chain :
    ((logOf exOps).log.map (fun r => (r.lsn, r.tx, r.prev, r.kind, r.undoNext))) =
      [(1, 1, 0, .begin, 0), (2, 1, 1, .upd 10, 0), (3, 1, 2, .smo, 0), (4, 1, 3, .dummy, 2),
       (5, 1, 4, .upd 12, 0), (6, 1, 5, .clr, 4), (7, 1, 6, .upd 20, 0),
       (8, 2, 0, .begin, 0), (9, 2, 8, .upd 25, 0), (10, 2, 9, .commit, 0)] ∧
    walk (logOf exOps).log 20 (lastOf (logOf exOps).log 1) = [7, 2] := by decide

#print axioms redo_idem
#print axioms redo_stolen
#print axioms undo_after_splits
#print axioms inv_step
#print axioms restart_correct
#print axioms rollback_restores
#print axioms smo_complete_survives
#print axioms ex_all_crash_points
#print axioms ex_chain

end Quintessence.Validation.V3.C7
