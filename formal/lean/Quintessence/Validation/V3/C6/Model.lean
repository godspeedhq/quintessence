/-!
# V3-C6: segmented inverted index (Lucene-style) — S-level model of the hit-set fragment

Status: **Machine-checked** (no `sorry`, no `native_decide`). Challenge-specific; does **not**
import the C-5 machine. It models the S-level semantics used by
`validation/results/round3/V3-C6.md` for the parts of C6 that the construction accommodates:
documents are **already tokenised** (one field `body`; `id` is the external key) — see V3-C6.md
§1 for why in-core tokenisation is impossible on C-5.6 — and scores are represented only by the
layout-dependent statistics they read (`df`), not by BM25 values.

* The physical view is a list of entries `(addSeq, doc, deleted)` in docID order (segments
  concatenated). Deletes and updates are **buffered** with sequence numbers and applied at
  `refresh`.
* `refresh_deferred_eq_serial`: applying buffered deletes with the "lower sequence number" rule
  gives exactly the live set of the serial semantics (obligation 7, and the deferral argument).
* `merge_hits`, `merge_ids`: a merge (expunge deleted entries, renumber docIDs) preserves every
  hit set, by external id (obligation 3; the hit-set half of obligation 6).
* `update_exactly_one`: an update applied at one refresh leaves exactly one live document with
  that id when at most one was live before (obligation 2, with inv. 3).
* `phrase_iff_infix`: the positional phrase test is contiguous-subsequence matching
  (obligation 5).
* The example run, by `decide`: `ex_*` (including `df("quick")` 2 vs 1 with equal hit sets:
  scores depend on layout, obligation 6).
-/

namespace Quintessence.Validation.V3.C6

/-- A tokenised document: external id and the token sequence of field `body`. -/
structure Doc where
  id : Nat
  body : List Nat
  deriving DecidableEq, Repr

/-- A physical entry: sequence number of its add, the document, and its live-docs bit. -/
structure Ent where
  addSeq : Nat
  doc : Doc
  deleted : Bool
  deriving DecidableEq, Repr

/-- Queries (flat here; nested Boolean queries are presented as term graphs in the template). -/
inductive Q where
  | term (t : Nat)
  | phrase (ts : List Nat)
  | and (a b : Q)
  | or (a b : Q)
  | not (a : Q)
  deriving DecidableEq, Repr

/-- Positional phrase test, as the postings give it: some start position `p` with
`body[p + j] = ts[j]` for every `j < |ts|`. -/
def phraseAt (body ts : List Nat) : Bool :=
  (List.range (body.length + 1)).any fun p =>
    (List.range ts.length).all fun j => body[p + j]? == ts[j]?

def sat (d : Doc) : Q → Bool
  | .term t => d.body.contains t
  | .phrase ts => phraseAt d.body ts
  | .and a b => sat d a && sat d b
  | .or a b => sat d a || sat d b
  | .not a => !sat d a

/-- Live entries and hit sets (by external id, in docID order). -/
def live (P : List Ent) : List Ent := P.filter (fun e => !e.deleted)
def hits (P : List Ent) (q : Q) : List Nat := ((live P).filter (fun e => sat e.doc q)).map (·.doc.id)
def liveIds (P : List Ent) : List Nat := (live P).map (·.doc.id)

/-- `docFreq(t)` as BM25 reads it: entries still physically present, deleted or not. -/
def df (P : List Ent) (t : Nat) : Nat := (P.filter (fun e => e.doc.body.contains t)).length
def docCount (P : List Ent) : Nat := P.length

/-- `merge`/`force_merge`: rewrite the entries without deleted ones (docIDs are renumbered:
they are positions). -/
def merge (P : List Ent) : List Ent := live P

theorem live_live (P : List Ent) : live (live P) = live P := by
  unfold live; rw [List.filter_filter]; congr 1; funext e; simp

theorem merge_hits (P : List Ent) (q : Q) : hits (merge P) q = hits P q := by
  unfold hits merge; rw [live_live]

theorem merge_ids (P : List Ent) : liveIds (merge P) = liveIds P := by
  unfold liveIds merge; rw [live_live]

/-! ## Buffered operations and `refresh` -/

/-- Writer-side buffered operations, with their sequence numbers. -/
inductive BOp where
  | add (s : Nat) (d : Doc)
  | delId (s : Nat) (id : Nat)
  | update (s : Nat) (d : Doc)
  deriving DecidableEq, Repr

/-- Deletes by id-term carried by a buffer: `(seq, id)`. -/
def bdels : List BOp → List (Nat × Nat)
  | [] => []
  | .add _ _ :: r => bdels r
  | .delId s i :: r => (s, i) :: bdels r
  | .update s d :: r => (s, d.id) :: bdels r

/-- Adds carried by a buffer, as new entries. -/
def badds : List BOp → List Ent
  | [] => []
  | .add s d :: r => ⟨s, d, false⟩ :: badds r
  | .delId _ _ :: r => badds r
  | .update s d :: r => ⟨s, d, false⟩ :: badds r

/-- A delete `(s, id)` kills an entry with that id added at a **lower** sequence number. -/
def killed (D : List (Nat × Nat)) (e : Ent) : Bool := D.any fun x => e.doc.id == x.2 && decide (e.addSeq < x.1)

/-- `refresh`: apply the buffered deletes to every entry (old and newly added), then publish. -/
def refresh (P : List Ent) (B : List BOp) : List Ent :=
  (P ++ badds B).map fun e => { e with deleted := e.deleted || killed (bdels B) e }

/-- Serial semantics of the same buffer: apply each operation at once, in order. -/
def serialStep (L : List Ent) : BOp → List Ent
  | .add s d => L ++ [⟨s, d, false⟩]
  | .delId _ i => L.filter (fun e => e.doc.id != i)
  | .update s d => L.filter (fun e => e.doc.id != d.id) ++ [⟨s, d, false⟩]

def bseq : BOp → Nat
  | .add s _ | .delId s _ | .update s _ => s

/-- Sequence numbers increase strictly along the buffer, from `n`. -/
def Ordered : List BOp → Nat → Prop
  | [], _ => True
  | o :: r, n => n < bseq o ∧ Ordered r (bseq o)

theorem badds_seq : ∀ (r : List BOp) (s : Nat), Ordered r s → ∀ e ∈ badds r, s < e.addSeq
  | [], _, _, e, he => by simp [badds] at he
  | o :: r, s, ⟨h1, h2⟩, e, he => by
    have ih := badds_seq r (bseq o) h2
    cases o with
    | add s' d =>
      simp only [badds, List.mem_cons] at he
      rcases he with rfl | he
      · exact h1
      · exact Nat.lt_trans h1 (ih e he)
    | delId s' i => exact Nat.lt_trans h1 (ih e he)
    | update s' d =>
      simp only [badds, List.mem_cons] at he
      rcases he with rfl | he
      · exact h1
      · exact Nat.lt_trans h1 (ih e he)

/-- The deferred live set. -/
def liveD (P : List Ent) (B : List BOp) : List Ent :=
  (P ++ badds B).filter (fun e => !e.deleted && !killed (bdels B) e)

theorem live_refresh (P : List Ent) (B : List BOp) : live (refresh P B) = liveD P B := by
  unfold live refresh liveD
  rw [List.filter_map]
  have : ∀ e ∈ (P ++ badds B).filter ((fun e : Ent => !e.deleted) ∘
      fun e => { e with deleted := e.deleted || killed (bdels B) e }),
      ({ e with deleted := e.deleted || killed (bdels B) e } : Ent) = e := by
    intro e he
    have h : (e.deleted || killed (bdels B) e) = false := by
      have := (List.mem_filter.1 he).2; simpa [Function.comp] using this
    have hd : e.deleted = false := by
      cases hx : e.deleted
      · rfl
      · rw [hx] at h; simp at h
    show ({ addSeq := e.addSeq, doc := e.doc, deleted := e.deleted || killed (bdels B) e } : Ent) = e
    rw [h, ← hd]
  rw [List.map_congr_left this]; simp only [List.map_id']
  congr 1; funext e; simp [Function.comp, Bool.not_or]

theorem killed_cons (s i : Nat) (D : List (Nat × Nat)) (e : Ent) :
    killed ((s, i) :: D) e = ((e.doc.id == i && decide (e.addSeq < s)) || killed D e) := by
  simp [killed, List.any_cons]

/-- **Deferred = serial** (obligation 7 and the deferral of deletes to `refresh`). With
sequence numbers increasing along the buffer and above every existing entry, applying the
buffered deletes with the rule "only entries added at a lower sequence number" yields exactly the
live set of applying every operation at once, in order. -/
theorem deferred_eq_serial : ∀ (B : List BOp) (n : Nat) (P : List Ent), Ordered B n →
    (∀ e ∈ P, e.addSeq ≤ n) → liveD P B = B.foldl serialStep (live P)
  | [], _, P, _, _ => by simp [liveD, badds, bdels, killed, live]
  | o :: r, n, P, ⟨h1, h2⟩, hP => by
    have hr := badds_seq r (bseq o) h2
    rw [List.foldl_cons]
    cases o with
    | add s d =>
      have ih := deferred_eq_serial r s (live P ++ [⟨s, d, false⟩]) h2 (by
        intro e he; simp only [live, List.mem_append, List.mem_filter, List.mem_singleton] at he
        rcases he with ⟨he, _⟩ | rfl
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hP e he) h1)
        · exact Nat.le_refl _)
      have hl : live (live P ++ [⟨s, d, false⟩]) = live P ++ [⟨s, d, false⟩] := by
        simp [live, List.filter_append, List.filter_filter]
      rw [hl] at ih
      rw [show serialStep (live P) (.add s d) = live P ++ [⟨s, d, false⟩] from rfl, ← ih]
      simp only [liveD, badds, bdels, live, List.filter_append, List.filter_cons,
        List.filter_filter, List.append_assoc, List.singleton_append]
      congr 1; apply List.filter_congr; intro e _; cases e.deleted <;> simp
    | delId s i =>
      have ih := deferred_eq_serial r s ((live P).filter (fun e => e.doc.id != i)) h2 (by
        intro e he; simp only [live, List.mem_filter] at he
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hP e he.1.1) h1))
      have hl : live ((live P).filter (fun e => e.doc.id != i)) = (live P).filter (fun e => e.doc.id != i) := by
        simp only [live, List.filter_filter]; apply List.filter_congr; intro e _; cases e.deleted <;> simp
      rw [hl] at ih
      rw [show serialStep (live P) (.delId s i) = (live P).filter (fun e => e.doc.id != i) from rfl, ← ih]
      simp only [bseq] at h1 hr
      simp only [liveD, badds, bdels, live, List.filter_append, List.filter_filter]
      congr 1
      · apply List.filter_congr; intro e he
        have : e.addSeq < s := Nat.lt_of_le_of_lt (hP e he) h1
        rw [killed_cons]
        cases hd : e.deleted <;> by_cases hx : e.doc.id = i
        all_goals
          first
          | (have hb : (e.doc.id == i) = false := by simp [hx]
             simp [this, hb, bne, Bool.and_comm])
          | simp [this, hx, hd]
      · apply List.filter_congr; intro e he
        have : ¬ e.addSeq < s := Nat.not_lt.2 (Nat.le_of_lt (hr e he))
        rw [killed_cons]; simp [this]
    | update s d =>
      have ih := deferred_eq_serial r s ((live P).filter (fun e => e.doc.id != d.id) ++ [⟨s, d, false⟩]) h2 (by
        intro e he; simp only [live, List.mem_append, List.mem_filter, List.mem_singleton] at he
        rcases he with ⟨⟨he, _⟩, _⟩ | rfl
        · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hP e he) h1)
        · exact Nat.le_refl _)
      have hl : live ((live P).filter (fun e => e.doc.id != d.id) ++ [⟨s, d, false⟩]) =
          (live P).filter (fun e => e.doc.id != d.id) ++ [⟨s, d, false⟩] := by
        simp only [live, List.filter_append, List.filter_filter, List.filter_cons]
        congr 1; apply List.filter_congr; intro e _; cases e.deleted <;> simp
      rw [hl] at ih
      rw [show serialStep (live P) (.update s d) =
        (live P).filter (fun e => e.doc.id != d.id) ++ [⟨s, d, false⟩] from rfl, ← ih]
      simp only [bseq] at h1 hr
      simp only [liveD, badds, bdels, live, List.filter_append, List.filter_filter,
        List.filter_cons, List.append_assoc, List.singleton_append]
      congr 1
      · apply List.filter_congr; intro e he
        have : e.addSeq < s := Nat.lt_of_le_of_lt (hP e he) h1
        rw [killed_cons]
        cases hd : e.deleted <;> by_cases hx : e.doc.id = d.id
        all_goals
          first
          | (have hb : (e.doc.id == d.id) = false := by simp [hx]
             simp [this, hb, bne, Bool.and_comm])
          | simp [this, hx, hd]
      · have hhead : killed ((s, d.id) :: bdels r) ⟨s, d, false⟩ = killed (bdels r) ⟨s, d, false⟩ := by
          rw [killed_cons]; simp
        have htail : (badds r).filter (fun e => !e.deleted && !killed ((s, d.id) :: bdels r) e) =
            (badds r).filter (fun e => !e.deleted && !killed (bdels r) e) := by
          apply List.filter_congr; intro e he
          have : ¬ e.addSeq < s := Nat.not_lt.2 (Nat.le_of_lt (hr e he))
          rw [killed_cons]; simp [this]
        rw [htail, hhead]

theorem refresh_deferred_eq_serial (B : List BOp) (n : Nat) (P : List Ent) (hB : Ordered B n)
    (hP : ∀ e ∈ P, e.addSeq ≤ n) : live (refresh P B) = B.foldl serialStep (live P) := by
  rw [live_refresh]; exact deferred_eq_serial B n P hB hP

/-- **Update atomicity** (obligation 2, inv. 3). If at most one live document has id `i` and an
update of `i` (sequence `s` above every entry) is applied at one refresh, then exactly one live
document has id `i` afterwards. Searchers see only refreshed views, so no searcher sees 0 or 2. -/
theorem update_exactly_one (P : List Ent) (n s : Nat) (d : Doc) (hn : n < s)
    (hP : ∀ e ∈ P, e.addSeq ≤ n) :
    ((live (refresh P [.update s d])).filter (fun e => e.doc.id == d.id)).length = 1 := by
  rw [refresh_deferred_eq_serial [.update s d] n P ⟨hn, trivial⟩ hP]
  simp [serialStep, List.filter_append, List.filter_filter]

/-! ## Phrase queries -/

theorem phraseAt_iff (body ts : List Nat) :
    phraseAt body ts = true ↔ ∃ p, p ≤ body.length ∧ ∀ j, j < ts.length → body[p + j]? = ts[j]? := by
  simp [phraseAt, List.any_eq_true, List.all_eq_true, Nat.lt_succ_iff]

/-- **Obligation 5.** The positional phrase test is exactly "`ts` occurs contiguously in the
field". -/
theorem phrase_iff_infix (body ts : List Nat) : phraseAt body ts = true ↔ ts <:+: body := by
  rw [phraseAt_iff]
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨body.take p, body.drop (p + ts.length), ?_⟩
    have hts : (body.drop p).take ts.length = ts := by
      apply List.ext_getElem?; intro j
      by_cases hj : j < ts.length
      · rw [List.getElem?_take_of_lt hj, List.getElem?_drop, h j hj]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    calc body.take p ++ ts ++ body.drop (p + ts.length)
        = body.take p ++ ((body.drop p).take ts.length ++ (body.drop p).drop ts.length) := by
          rw [hts, List.drop_drop, List.append_assoc]
      _ = body := by rw [List.take_append_drop, List.take_append_drop]
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp, fun j hj => ?_⟩
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hj]

/-! ## The example run (tokens: the 1, quick 2, brown 3, fox 4, dogs 5, lazy 6, x 7) -/

def d1 : Doc := ⟨1, [1, 2, 3, 4]⟩
def d2 : Doc := ⟨2, [2, 3, 5]⟩
def d1' : Doc := ⟨1, [6, 4]⟩
def d5 : Doc := ⟨5, []⟩
def d5' : Doc := ⟨5, [7]⟩
def d3 : Doc := ⟨3, []⟩

def qQuick : Q := .term 2
def qFox : Q := .term 4
def qBrownFox : Q := .phrase [3, 4]

/-- Step 1: add d1 (seq 1), d2 (seq 2); refresh → S1. -/
def S1 : List Ent := refresh [] [.add 1 d1, .add 2 d2]
/-- Step 2: update(1) at seq 3, buffered. Step 3: refresh → S2. -/
def S2 : List Ent := refresh S1 [.update 3 d1']
/-- Step 4: force_merge(1) and refresh → S3. -/
def S3 : List Ent := merge S2

theorem ex_step2_S1 : hits S1 qQuick = [1, 2] ∧ hits S1 qBrownFox = [1] := by decide
theorem ex_step3_S2 :
    hits S2 qQuick = [2] ∧ hits S2 qFox = [1] ∧ hits S2 qBrownFox = [] ∧
      hits S1 qQuick = [1, 2] := by decide
/-- Step 4: `docFreq("quick")` is 2 on S2 (old d1 deleted, not merged) and 1 on S3; every hit set
is equal. Scores read `df` and `docCount`, so they depend on layout; hit sets do not. -/
theorem ex_step4_layout :
    df S2 2 = 2 ∧ df S3 2 = 1 ∧ docCount S2 = 3 ∧ docCount S3 = 2 ∧
      hits S2 qQuick = hits S3 qQuick ∧ hits S2 qFox = hits S3 qFox ∧
      hits S2 qBrownFox = hits S3 qBrownFox := by decide
/-- Step 5: add d5 (seq 4), delete_by_term(id, 5) (seq 5), add d5' (seq 6), refresh: exactly d5'
is live. -/
def S4 : List Ent := refresh S3 [.add 4 d5, .delId 5 5, .add 6 d5']
theorem ex_step5 : (live S4).filter (fun e => e.doc.id == 5) = [⟨6, d5', false⟩] := by decide
/-- Step 6: `commit()` publishes S4's segments as the commit point; add d3 and refresh (d3
visible); crash; reopening yields the last commit: d3 absent, d5' and the updated d1 present. -/
def C1 : List Ent := S4
def S5 : List Ent := refresh S4 [.add 7 d3]
theorem ex_step6 :
    liveIds S5 = [2, 1, 5, 3] ∧ liveIds C1 = [2, 1, 5] ∧
      (live C1).any (fun e => e.doc == d1') = true ∧ (live C1).any (fun e => e.doc == d5') = true := by
  decide

#print axioms merge_hits
#print axioms refresh_deferred_eq_serial
#print axioms update_exactly_one
#print axioms phrase_iff_infix
#print axioms ex_step4_layout
#print axioms ex_step6

end Quintessence.Validation.V3.C6
