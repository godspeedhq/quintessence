import Quintessence.C44.Accommodation2.GRDefs

/-!
# `K_gr`: symbolic L₀ evaluation of its guards, queries and constraints (F-015)

Status: **Machine-checked.** On every structure and parameter tuple (no `decide`
on concrete states). The constraints are characterised by `iff` lemmas against
the semantic predicates `Fn1` (functional labels) and `EndsOK` (edge endpoints
are vertices), so the same lemma serves `η(I)` (plain heads) and `C` (post heads).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.AccGR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc (mem_dom_of_row tuples_one tuples_two domS_str srt_str)
open Quintessence.C44.Acc2

theorem domOK_srt {v : Val} {s : Srt} (h : v.srt? = some s) (hs : s ≠ .num) : domOK v = true := by
  cases v <;> simp_all [Val.srt?, domOK]

theorem isBot_srt {v : Val} {s : Srt} (h : v.srt? = some s) : v.isBot = false := by
  cases v <;> simp_all [Val.srt?, Val.isBot]

theorem domS_id {D : List Val} {N : Nat} {v : Val} : v ∈ domS D N .ident ↔ v ∈ D ∧ v.srt? = some .ident :=
  domS_s (by decide)

/-! ## Semantic predicates -/

def Fn1 (R : List (List Val)) : Prop :=
  ∀ a b b', a.srt? = some .ident → b.srt? = some .str → b'.srt? = some .str → [a, b] ∈ R → [a, b'] ∈ R → b = b'

def EndsOK (RV RE : List (List Val)) : Prop :=
  ∀ u l w, u.srt? = some .ident → l.srt? = some .str → w.srt? = some .ident → [u, l, w] ∈ RE →
    (∃ a, a.srt? = some .str ∧ [u, a] ∈ RV) ∧ (∃ a, a.srt? = some .str ∧ [w, a] ∈ RV)

theorem eval_c1 {r : Ref} {S : Struct} {P : Params} : eval (c1F r) S P = true ↔ Fn1 (S r) := by
  have hr : r ∈ (c1F r).refs := by simp [c1F, Formula.refs]
  unfold eval
  simp only [c1F, evalD, List.all_eq_true]
  constructor
  · intro h a b b' ha hb hb' h1 h2
    have da := mem_dom_of_row (ts := []) (P := P) hr h1 (v := a) (by simp) (domOK_srt ha (by decide))
    have db := mem_dom_of_row (ts := []) (P := P) hr h1 (v := b) (by simp) (domOK_srt hb (by decide))
    have db' := mem_dom_of_row (ts := []) (P := P) hr h2 (v := b') (by simp) (domOK_srt hb' (by decide))
    have := h a (domS_id.2 ⟨da, ha⟩) b (domS_str.2 ⟨db, hb⟩) b' (domS_str.2 ⟨db', hb'⟩)
    simp [atomIn, evalT, setE, noBot, isBot_srt ha, isBot_srt hb, isBot_srt hb', h1, h2] at this
    exact this
  · intro hf x hx y hy z hz
    have sx := (domS_id.1 hx).2
    have sy := (domS_str.1 hy).2
    have sz := (domS_str.1 hz).2
    by_cases h1 : [x, y] ∈ S r
    · by_cases h2 : [x, z] ∈ S r
      · have := hf x y z sx sy sz h1 h2; subst this
        simp [atomIn, evalT, setE, noBot, isBot_srt sx, isBot_srt sy]
      · simp [atomIn, evalT, setE, h2]
    · simp [atomIn, evalT, setE, h1]

theorem eval_c2 {rv re : Ref} {S : Struct} {P : Params} :
    eval (c2F rv re) S P = true ↔ EndsOK (S rv) (S re) := by
  have hrv : rv ∈ (c2F rv re).refs := by simp [c2F, Formula.refs]
  have hre : re ∈ (c2F rv re).refs := by simp [c2F, Formula.refs]
  unfold eval
  simp only [c2F, evalD, List.all_eq_true]
  constructor
  · intro h u l w hu hl hw h1
    have du := mem_dom_of_row (ts := []) (P := P) hre h1 (v := u) (by simp) (domOK_srt hu (by decide))
    have dl := mem_dom_of_row (ts := []) (P := P) hre h1 (v := l) (by simp) (domOK_srt hl (by decide))
    have dw := mem_dom_of_row (ts := []) (P := P) hre h1 (v := w) (by simp) (domOK_srt hw (by decide))
    have := h u (domS_id.2 ⟨du, hu⟩) l (domS_str.2 ⟨dl, hl⟩) w (domS_id.2 ⟨dw, hw⟩)
    simp [atomIn, evalT, setE, noBot, isBot_srt hu, isBot_srt hl, isBot_srt hw, h1, List.any_eq_true] at this
    obtain ⟨⟨a, ha, h2⟩, ⟨b, hb, h3⟩⟩ := this
    exact ⟨⟨a, (domS_str.1 ha).2, h2.2⟩, ⟨b, (domS_str.1 hb).2, h3.2⟩⟩
  · intro hf x hx y hy z hz
    have sx := (domS_id.1 hx).2
    have sy := (domS_str.1 hy).2
    have sz := (domS_id.1 hz).2
    by_cases h1 : [x, y, z] ∈ S re
    · obtain ⟨⟨a, ha, h2⟩, ⟨b, hb, h3⟩⟩ := hf x y z sx sy sz h1
      have da := mem_dom_of_row (ts := []) (P := P) hrv h2 (v := a) (by simp) (domOK_srt ha (by decide))
      have db := mem_dom_of_row (ts := []) (P := P) hrv h3 (v := b) (by simp) (domOK_srt hb (by decide))
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      refine Or.inr ⟨⟨a, domS_str.2 ⟨da, ha⟩, ?_⟩, ⟨b, domS_str.2 ⟨db, hb⟩, ?_⟩⟩
      · simp [atomIn, evalT, setE, noBot, isBot_srt sx, isBot_srt ha, h2]
      · simp [atomIn, evalT, setE, noBot, isBot_srt sz, isBot_srt hb, h3]
    · simp [atomIn, evalT, setE, h1]

/-! ## Guards -/

theorem eval_gV {v i : Nat} {S : Struct} {P : Params} (hb : (P.args.getD i .bot).isBot = false) :
    eval (gV v i) S P = true ↔ ∃ l, l.srt? = some .str ∧ [P.args.getD i .bot, l] ∈ S (.pre v) := by
  have hr : Ref.pre v ∈ (gV v i).refs := by simp [gV, Formula.refs]
  unfold eval
  simp only [gV, evalD, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    simp [atomIn, evalT, setE] at h
    exact ⟨l, (domS_str.1 hl).2, h.2⟩
  · rintro ⟨l, hl, h⟩
    have dl := mem_dom_of_row (ts := []) (P := P) hr h (v := l) (by simp) (domOK_srt hl (by decide))
    refine ⟨l, domS_str.2 ⟨dl, hl⟩, ?_⟩
    simpa [atomIn, evalT, setE, noBot, isBot_srt hl, List.getD_eq_getElem?_getD] using And.intro hb h

theorem eval_gAddE {v : Nat} {S : Struct} {P : Params} (hb0 : (P.args.getD 0 .bot).isBot = false)
    (hb2 : (P.args.getD 2 .bot).isBot = false) :
    eval (.conj (gV v 0) (gV v 2)) S P = true ↔
      (∃ l, l.srt? = some .str ∧ [P.args.getD 0 .bot, l] ∈ S (.pre v)) ∧
      (∃ l, l.srt? = some .str ∧ [P.args.getD 2 .bot, l] ∈ S (.pre v)) := by
  have hr : Ref.pre v ∈ (Formula.conj (gV v 0) (gV v 2)).refs := by simp [gV, Formula.refs]
  unfold eval
  simp only [gV, evalD, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨l, hl, h⟩, ⟨l', hl', h'⟩⟩
    simp [atomIn, evalT, setE] at h h'
    exact ⟨⟨l, (domS_str.1 hl).2, h.2⟩, ⟨l', (domS_str.1 hl').2, h'.2⟩⟩
  · rintro ⟨⟨l, hl, h⟩, ⟨l', hl', h'⟩⟩
    have dl := mem_dom_of_row (ts := []) (P := P) hr h (v := l) (by simp) (domOK_srt hl (by decide))
    have dl' := mem_dom_of_row (ts := []) (P := P) hr h' (v := l') (by simp) (domOK_srt hl' (by decide))
    refine ⟨⟨l, domS_str.2 ⟨dl, hl⟩, ?_⟩, ⟨l', domS_str.2 ⟨dl', hl'⟩, ?_⟩⟩
    · simpa [atomIn, evalT, setE, noBot, isBot_srt hl, List.getD_eq_getElem?_getD] using And.intro hb0 h
    · simpa [atomIn, evalT, setE, noBot, isBot_srt hl', List.getD_eq_getElem?_getD] using And.intro hb2 h'

theorem eval_gEdge {e : Nat} {S : Struct} {P : Params} {u l w : Val} (hP : P.args = [u, l, w])
    (hu : u.isBot = false) (hl : l.isBot = false) (hw : w.isBot = false) :
    eval (.rel (.pre e) [.arg 0, .arg 1, .arg 2]) S P = true ↔ [u, l, w] ∈ S (.pre e) := by
  unfold eval
  simp [evalD, atomIn, evalT, hP, noBot, hu, hl, hw]

/-! ## Queries without variables -/

theorem evalQ_closed {q : Query} (hx : q.xs = []) {S : Struct} {P : Params} :
    evalQ q S P = ([q.out.map (evalT P env0)].filter
      (fun _ => evalD (dom q.φ q.out S P) (numBound (dom q.φ q.out S P) q.φ) S P q.φ env0 ρ0)).filter noBot := by
  unfold evalQ
  rw [hx]
  simp only [List.map_nil, tuples, bindL, List.filter_cons, List.filter_nil, List.map_cons]
  split <;> simp_all

theorem evalQ_qNew {S : Struct} {P : Params} (hb : (P.args.getD 0 .bot).isBot = false) :
    evalQ qNew S P = [[]] := by
  rw [List.getD_eq_getElem?_getD] at hb
  rw [evalQ_closed rfl]
  simp [qNew, evalD, evalT, hb, noBot]

theorem mintLookup0 {P : Params} {z : Nat} (hm : P.minted = [(0, [], z)]) : mintLookup P 0 [] = .id z := by
  simp [mintLookup, hm]

theorem evalQ_qInsV {S : Struct} {P : Params} {l : Str} {z : Nat} (hP : P.args = [.str l])
    (hm : P.minted = [(0, [], z)]) : evalQ qInsV S P = [[.id z, .str l]] := by
  rw [evalQ_closed rfl]
  simp [qInsV, evalD, evalT, hP, noBot, mintLookup0 hm, Val.isBot]

theorem evalQ_qOutZ {S : Struct} {P : Params} {l : Str} {z : Nat} (hP : P.args = [.str l])
    (hm : P.minted = [(0, [], z)]) : evalQ qOutZ S P = [[.id z]] := by
  rw [evalQ_closed rfl]
  simp [qOutZ, evalD, evalT, hP, noBot, mintLookup0 hm, Val.isBot]

theorem evalQ_qInsE {S : Struct} {P : Params} {u l w : Val} (hP : P.args = [u, l, w])
    (hu : u.isBot = false) (hl : l.isBot = false) (hw : w.isBot = false) :
    evalQ qInsE S P = [[u, l, w]] := by
  rw [evalQ_closed rfl]
  simp [qInsE, evalD, evalT, hP, noBot, hu, hl, hw]

theorem mem_qDelE1 {e : Nat} {S : Struct} {P : Params} {u l w : Val} (hP : P.args = [u, l, w])
    (hu : u.isBot = false) (hl : l.isBot = false) (hw : w.isBot = false) {t : List Val} :
    t ∈ evalQ (qDelE1 e) S P ↔ t = [u, l, w] ∧ [u, l, w] ∈ S (.pre e) := by
  rw [evalQ_closed rfl]
  by_cases h : [u, l, w] ∈ S (.pre e) <;> simp [qDelE1, evalD, evalT, atomIn, hP, noBot, hu, hl, hw, h]

/-! ## Queries with variables -/

theorem mem_qDelV {v : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qDelV v) S P ↔ ∃ l, l.srt? = some .str ∧ [P.args.getD 0 .bot, l] ∈ S (.pre v) ∧
      t = [P.args.getD 0 .bot, l] ∧ noBot t = true := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨l, hl, rfl⟩ := tuples_one.1 ha
    have hl' := (domS_str.1 hl).2
    simp [qDelV, evalD, atomIn, bindL, setE, evalT] at he
    exact ⟨l, hl', he.2, by simp [qDelV, bindL, setE, evalT], by simpa [qDelV, bindL, setE, evalT] using hn⟩
  · rintro ⟨l, hl, hm, rfl, hn⟩
    have hr : Ref.pre v ∈ (qDelV v).φ.refs := by simp [qDelV, Formula.refs]
    have dl := mem_dom_of_row (ts := (qDelV v).out) (P := P) hr hm (v := l) (by simp) (domOK_srt hl (by decide))
    refine ⟨[l], tuples_one.2 ⟨l, domS_str.2 ⟨dl, hl⟩, rfl⟩, ?_, by simp [qDelV, bindL, setE, evalT], hn⟩
    simp only [qDelV, evalD, atomIn, bindL, setE, evalT, List.map, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by simpa using hn, by simpa using hm⟩

theorem mem_qDelEinc {e : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qDelEinc e) S P ↔ ∃ u l w, u.srt? = some .ident ∧ l.srt? = some .str ∧ w.srt? = some .ident ∧
      [u, l, w] ∈ S (.pre e) ∧ (u = P.args.getD 0 .bot ∨ w = P.args.getD 0 .bot) ∧ t = [u, l, w] := by
  rw [mem_evalQ]
  have hr : Ref.pre e ∈ (qDelEinc e).φ.refs := by simp [qDelEinc, Formula.refs]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨u, hu, l, hl, w, hw, rfl⟩ := tuples_three.1 ha
    have su := (domS_id.1 hu).2
    have sl := (domS_str.1 hl).2
    have sw := (domS_id.1 hw).2
    simp [qDelEinc, evalD, atomIn, bindL, setE, evalT] at he
    refine ⟨u, l, w, su, sl, sw, he.1.2, ?_, by simp [qDelEinc, bindL, setE, evalT]⟩
    rcases he.2 with h | h
    · exact Or.inl (by rw [List.getD_eq_getElem?_getD]; exact h.2)
    · exact Or.inr (by rw [List.getD_eq_getElem?_getD]; exact h.2)
  · rintro ⟨u, l, w, su, sl, sw, hm, hor, rfl⟩
    have du := mem_dom_of_row (ts := (qDelEinc e).out) (P := P) hr hm (v := u) (by simp) (domOK_srt su (by decide))
    have dl := mem_dom_of_row (ts := (qDelEinc e).out) (P := P) hr hm (v := l) (by simp) (domOK_srt sl (by decide))
    have dw := mem_dom_of_row (ts := (qDelEinc e).out) (P := P) hr hm (v := w) (by simp) (domOK_srt sw (by decide))
    refine ⟨[u, l, w], tuples_three.2 ⟨u, domS_id.2 ⟨du, su⟩, l, domS_str.2 ⟨dl, sl⟩, w, domS_id.2 ⟨dw, sw⟩, rfl⟩,
      ?_, by simp [qDelEinc, bindL, setE, evalT], by simp [noBot, isBot_srt su, isBot_srt sl, isBot_srt sw]⟩
    rw [List.getD_eq_getElem?_getD] at hor
    simp [qDelEinc, evalD, atomIn, bindL, setE, evalT, noBot, isBot_srt su, isBot_srt sl, isBot_srt sw, hm]
    rcases hor with h | h
    · exact Or.inl ⟨by rw [← h]; exact isBot_srt su, h⟩
    · exact Or.inr ⟨by rw [← h]; exact isBot_srt sw, h⟩

/-! ## Observer queries -/

/-- `Q_vertices := {v : ∃l. Vtx(v, l)}` -/
def qVerts (v : Nat) : Query := ⟨[(0, .ident), (1, .str)], [.var 0], .rel (.pre v) [.var 0, .var 1]⟩
/-- `Q_label := {l : Vtx($1, l)}` -/
def qLabel (v : Nat) : Query := ⟨[(1, .str)], [.var 1], .rel (.pre v) [.arg 0, .var 1]⟩
/-- `Q_outEdges := {(l, w) : Edge($1, l, w)}` -/
def qOutE (e : Nat) : Query := ⟨[(1, .str), (2, .ident)], [.var 1, .var 2], .rel (.pre e) [.arg 0, .var 1, .var 2]⟩

theorem mem_qVerts {v : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qVerts v) S P ↔ ∃ x l, x.srt? = some .ident ∧ l.srt? = some .str ∧ [x, l] ∈ S (.pre v) ∧
      t = [x] := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨x, hx, l, hl, rfl⟩ := tuples_two.1 ha
    simp [qVerts, evalD, atomIn, bindL, setE, evalT] at he
    exact ⟨x, l, (domS_id.1 hx).2, (domS_str.1 hl).2, he.2, by simp [qVerts, bindL, setE, evalT]⟩
  · rintro ⟨x, l, hx, hl, hm, rfl⟩
    have hr : Ref.pre v ∈ (qVerts v).φ.refs := by simp [qVerts, Formula.refs]
    have dx := mem_dom_of_row (ts := (qVerts v).out) (P := P) hr hm (v := x) (by simp) (domOK_srt hx (by decide))
    have dl := mem_dom_of_row (ts := (qVerts v).out) (P := P) hr hm (v := l) (by simp) (domOK_srt hl (by decide))
    refine ⟨[x, l], tuples_two.2 ⟨x, domS_id.2 ⟨dx, hx⟩, l, domS_str.2 ⟨dl, hl⟩, rfl⟩, ?_,
      by simp [qVerts, bindL, setE, evalT], by simp [noBot, isBot_srt hx]⟩
    simp [qVerts, evalD, atomIn, bindL, setE, evalT, noBot, isBot_srt hx, isBot_srt hl, hm]

theorem mem_qLabel {v : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qLabel v) S P ↔ ∃ l, l.srt? = some .str ∧ [P.args.getD 0 .bot, l] ∈ S (.pre v) ∧
      t = [l] ∧ (P.args.getD 0 .bot).isBot = false := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨l, hl, rfl⟩ := tuples_one.1 ha
    simp [qLabel, evalD, atomIn, bindL, setE, evalT, noBot] at he
    refine ⟨l, (domS_str.1 hl).2, he.2, by simp [qLabel, bindL, setE, evalT], ?_⟩
    have := he.1.1
    rw [List.getD_eq_getElem?_getD]
    simpa using this
  · rintro ⟨l, hl, hm, rfl, hk⟩
    have hr : Ref.pre v ∈ (qLabel v).φ.refs := by simp [qLabel, Formula.refs]
    have dl := mem_dom_of_row (ts := (qLabel v).out) (P := P) hr hm (v := l) (by simp) (domOK_srt hl (by decide))
    refine ⟨[l], tuples_one.2 ⟨l, domS_str.2 ⟨dl, hl⟩, rfl⟩, ?_, by simp [qLabel, bindL, setE, evalT],
      by simp [noBot, isBot_srt hl]⟩
    simp only [qLabel, evalD, atomIn, bindL, setE, evalT, List.map, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, by simpa using hm⟩
    simpa [noBot, isBot_srt hl, List.getD_eq_getElem?_getD] using hk

theorem mem_qOutE {e : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qOutE e) S P ↔ ∃ l w, l.srt? = some .str ∧ w.srt? = some .ident ∧
      [P.args.getD 0 .bot, l, w] ∈ S (.pre e) ∧ t = [l, w] ∧ (P.args.getD 0 .bot).isBot = false := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨l, hl, w, hw, rfl⟩ := tuples_two.1 ha
    simp [qOutE, evalD, atomIn, bindL, setE, evalT, noBot] at he
    refine ⟨l, w, (domS_str.1 hl).2, (domS_id.1 hw).2, he.2, by simp [qOutE, bindL, setE, evalT], ?_⟩
    have := he.1.1
    rw [List.getD_eq_getElem?_getD]
    simpa using this
  · rintro ⟨l, w, hl, hw, hm, rfl, hk⟩
    have hr : Ref.pre e ∈ (qOutE e).φ.refs := by simp [qOutE, Formula.refs]
    have dl := mem_dom_of_row (ts := (qOutE e).out) (P := P) hr hm (v := l) (by simp) (domOK_srt hl (by decide))
    have dw := mem_dom_of_row (ts := (qOutE e).out) (P := P) hr hm (v := w) (by simp) (domOK_srt hw (by decide))
    refine ⟨[l, w], tuples_two.2 ⟨l, domS_str.2 ⟨dl, hl⟩, w, domS_id.2 ⟨dw, hw⟩, rfl⟩, ?_,
      by simp [qOutE, bindL, setE, evalT], by simp [noBot, isBot_srt hl, isBot_srt hw]⟩
    simp only [qOutE, evalD, atomIn, bindL, setE, evalT, List.map, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, by simpa using hm⟩
    simpa [noBot, isBot_srt hl, isBot_srt hw, List.getD_eq_getElem?_getD] using hk

end Quintessence.C44.AccGR
