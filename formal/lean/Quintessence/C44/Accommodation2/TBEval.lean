import Quintessence.C44.Accommodation2.TBDefs

/-!
# `K_tb`: L₀ evaluation of its queries, guards and constraints on arbitrary structures (F-015)

Status: **Machine-checked**, symbolic (every structure, every parameter tuple).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc2

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc

theorem domOK_of_srt {v : Val} {s : Srt} (h : v.srt? = some s) (hs : s ≠ .num) : domOK v = true := by
  cases v <;> simp_all [Val.srt?, domOK] <;> (subst h; simp_all)

theorem domS_int {D : List Val} {N : Nat} {v : Val} : v ∈ domS D N .int ↔ v ∈ D ∧ v.srt? = some .int :=
  domS_s (by decide)
theorem domS_id {D : List Val} {N : Nat} {v : Val} : v ∈ domS D N .ident ↔ v ∈ D ∧ v.srt? = some .ident :=
  domS_s (by decide)

/-! ## Queries over `Total` -/

theorem mem_qTotAll {T : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qTotAll T) S P ↔ ∃ x, x.srt? = some .int ∧ [x] ∈ S (.pre T) ∧ t = [x] := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨x, hx, rfl⟩ := tuples_one.1 ha
    have hx' := (domS_int.1 hx).2
    simp [qTotAll, at1, evalD, atomIn, bindL, setE, evalT] at he
    exact ⟨x, hx', he.2, by simp [qTotAll, bindL, setE, evalT]⟩
  · rintro ⟨x, hx, hm, rfl⟩
    obtain ⟨z, rfl⟩ := srt_int hx
    refine ⟨[.int z], tuples_one.2 ⟨.int z, domS_int.2 ⟨?_, rfl⟩, rfl⟩, ?_, by simp [qTotAll, bindL, setE, evalT],
      by simp [noBot, Val.isBot]⟩
    · exact mem_dom_of_row (r := .pre T) (by simp [qTotAll, at1, Formula.refs]) hm (by simp) rfl
    · simp [qTotAll, at1, evalD, atomIn, bindL, setE, evalT, noBot, Val.isBot, hm]

/-! ## Guards -/

theorem eval_gAbs_iff {R : Nat} {S : Struct} {P : Params} {x : Nat} (hx : P.args.getD 0 .bot = .id x) :
    eval (gAbsF R) S P = true ↔ ∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ S (.pre R) := by
  unfold eval
  simp only [gAbsF, at3, evalD, List.any_eq_true, atomIn, List.map, evalT, setE, Bool.and_eq_true,
    decide_eq_true_eq, hx]
  constructor
  · rintro ⟨k, hk, v, hv, _, hm⟩
    exact ⟨k, v, (domS_str.1 hk).2, (domS_int.1 hv).2, by simpa using hm⟩
  · rintro ⟨k, v, hk, hv, hm⟩
    have hr : Ref.pre R ∈ (gAbsF R).refs := by simp [gAbsF, at3, Formula.refs]
    refine ⟨k, domS_str.2 ⟨mem_dom_of_row hr hm (by simp) (domOK_of_srt hk (by decide)), hk⟩,
      v, domS_int.2 ⟨mem_dom_of_row hr hm (by simp) (domOK_of_srt hv (by decide)), hv⟩, ?_, by simpa using hm⟩
    obtain ⟨s, rfl⟩ := srt_str hk
    obtain ⟨z, rfl⟩ := srt_int hv
    simp [noBot, Val.isBot]

theorem eval_gDup_iff {R : Nat} {S : Struct} {P : Params} {k : Str} (hk : P.args.getD 0 .bot = .str k) :
    eval (gDupF R) S P = true ↔ ¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ S (.pre R) := by
  unfold eval
  simp only [gDupF, at3, evalD, Bool.not_eq_true']
  rw [← Bool.not_eq_true, List.any_eq_true]
  simp only [List.any_eq_true, atomIn, List.map, evalT, setE, Bool.and_eq_true, decide_eq_true_eq, hk]
  apply not_congr
  constructor
  · rintro ⟨r, hr, v, hv, _, hm⟩
    exact ⟨r, v, (domS_id.1 hr).2, (domS_int.1 hv).2, by simpa using hm⟩
  · rintro ⟨r, v, hr, hv, hm⟩
    have hrf : Ref.pre R ∈ (gDupF R).refs := by simp [gDupF, at3, Formula.refs]
    refine ⟨r, domS_id.2 ⟨mem_dom_of_row hrf hm (by simp) (domOK_of_srt hr (by decide)), hr⟩,
      v, domS_int.2 ⟨mem_dom_of_row hrf hm (by simp) (domOK_of_srt hv (by decide)), hv⟩, ?_, by simpa using hm⟩
    obtain ⟨i, rfl⟩ := srt_id hr
    obtain ⟨z, rfl⟩ := srt_int hv
    simp [noBot, Val.isBot]


/-! ## Queries with no bound variables (`{ū : $1 = $1}`) -/

theorem evalQ_trueA {out : List Term} {S : Struct} {P : Params} {k : Str} (h0 : P.args.getD 0 .bot = .str k) :
    evalQ ⟨[], out, trueA⟩ S P = [out.map (evalT P env0)].filter noBot := by
  rw [List.getD_eq_getElem?_getD] at h0
  simp [evalQ, tuples, trueA, evalD, evalT, h0, Val.isBot, bindL]

theorem mintLookup_one {P : Params} {z : Nat} (h : P.minted = [(0, [], z)]) : mintLookup P 0 [] = .id z := by
  simp [mintLookup, h]

/-! ## `Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))` -/

theorem evalD_totOr0 {D : List Val} {N : Nat} {S : Struct} {P : Params} {T : Nat} {x : Val}
    (hD : ∀ y, y.srt? = some .int → [y] ∈ S (.pre T) → y ∈ D) (hx : x.srt? = some .int) :
    evalD D N S P (totOr0 T) (bindL env0 [3] [x]) ρ0 = true ↔
      ([x] ∈ S (.pre T) ∨ (x = .int 0 ∧ ¬ ∃ y, y.srt? = some .int ∧ [y] ∈ S (.pre T))) := by
  obtain ⟨z, rfl⟩ := srt_int hx
  simp only [totOr0, at1, evalD, atomIn, bindL, setE, List.map, evalT, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false, ite_true]
  simp only [noBot, Val.isBot, List.all_cons, List.all_nil, Bool.not_false, Bool.and_true, true_and,
    Bool.true_and, decide_eq_true_eq]
  apply or_congr Iff.rfl
  apply and_congr (by simp)
  constructor
  · intro h ⟨y, hy, hm⟩
    have := h y (domS_int.2 ⟨hD y hy hm, hy⟩)
    obtain ⟨w, rfl⟩ := srt_int hy
    simp [noBot, Val.isBot, hm] at this
  · intro h y hy hm
    apply h
    refine ⟨y, (domS_int.1 hy).2, ?_⟩
    simp at hm
    exact hm.2

theorem dom_T_of {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {T : Nat}
    (hr : Ref.pre T ∈ φ.refs) : ∀ y, y.srt? = some .int → [y] ∈ S (.pre T) → y ∈ dom φ ts S P :=
  fun y hy hm => mem_dom_of_row hr hm (by simp) (domOK_of_srt hy (by decide))

theorem mem_qTotIns {T : Nat} {S : Struct} {P : Params} {d : Int} (h1 : P.args.getD 1 .bot = .int d)
    {t : List Val} :
    t ∈ evalQ (qTotIns T) S P ↔ ∃ z, ([.int z] ∈ S (.pre T) ∨ (z = 0 ∧ ¬ ∃ y, y.srt? = some .int ∧ [y] ∈ S (.pre T))) ∧
      t = [.int (z + d)] := by
  rw [mem_evalQ]
  rw [List.getD_eq_getElem?_getD] at h1
  have hD := dom_T_of (φ := totOr0 T) (ts := [.add (.var 3) (.arg 1)]) (S := S) (P := P) (T := T)
    (by simp [totOr0, at1, Formula.refs])
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨x, hx, rfl⟩ := tuples_one.1 ha
    have hx' := (domS_int.1 hx).2
    obtain ⟨z, rfl⟩ := srt_int hx'
    refine ⟨z, ?_, by simp [qTotIns, bindL, setE, evalT, h1, addV]⟩
    have := (evalD_totOr0 hD hx').1 he
    rcases this with h | ⟨e, h⟩
    · exact Or.inl h
    · cases e; exact Or.inr ⟨rfl, h⟩
  · rintro ⟨z, hz, rfl⟩
    have hmem : Val.int z ∈ dom (qTotIns T).φ (qTotIns T).out S P := by
      rcases hz with h | ⟨rfl, _⟩
      · exact hD _ rfl h
      · exact mem_dom_const (by simp [qTotIns, totOr0, Formula.consts, Terms.consts, Term.consts]) rfl
    refine ⟨[.int z], tuples_one.2 ⟨.int z, domS_int.2 ⟨hmem, rfl⟩, rfl⟩, (evalD_totOr0 hD rfl).2 ?_,
      by simp [qTotIns, bindL, setE, evalT, h1, addV], by simp [noBot, Val.isBot]⟩
    rcases hz with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩

theorem mem_qTotal {T : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qTotal T) S P ↔ ∃ z, ([.int z] ∈ S (.pre T) ∨ (z = 0 ∧ ¬ ∃ y, y.srt? = some .int ∧ [y] ∈ S (.pre T))) ∧
      t = [.int z] := by
  rw [mem_evalQ]
  have hD := dom_T_of (φ := totOr0 T) (ts := [.var 3]) (S := S) (P := P) (T := T)
    (by simp [totOr0, at1, Formula.refs])
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨x, hx, rfl⟩ := tuples_one.1 ha
    have hx' := (domS_int.1 hx).2
    obtain ⟨z, rfl⟩ := srt_int hx'
    refine ⟨z, ?_, by simp [qTotal, bindL, setE, evalT]⟩
    have := (evalD_totOr0 hD hx').1 he
    rcases this with h | ⟨e, h⟩
    · exact Or.inl h
    · cases e; exact Or.inr ⟨rfl, h⟩
  · rintro ⟨z, hz, rfl⟩
    have hmem : Val.int z ∈ dom (qTotal T).φ (qTotal T).out S P := by
      rcases hz with h | ⟨rfl, _⟩
      · exact hD _ rfl h
      · exact mem_dom_const (by simp [qTotal, totOr0, Formula.consts, Terms.consts, Term.consts]) rfl
    refine ⟨[.int z], tuples_one.2 ⟨.int z, domS_int.2 ⟨hmem, rfl⟩, rfl⟩, (evalD_totOr0 hD rfl).2 ?_,
      by simp [qTotal, bindL, setE, evalT], by simp [noBot, Val.isBot]⟩
    rcases hz with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩

/-! ## Queries over `Row` -/

theorem mem_qRowGen {R : Nat} {S : Struct} {P : Params} {x : Nat} (h0 : P.args.getD 0 .bot = .id x)
    {last : Term} {t : List Val} :
    t ∈ evalQ ⟨[(1, .str), (2, .int)], [.arg 0, .var 1, last], at3 .pre R (.arg 0) (.var 1) (.var 2)⟩ S P ↔
      ∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ S (.pre R) ∧
        t = [.id x, k, evalT P (setE (setE env0 1 k) 2 v) last] ∧ noBot t = true := by
  rw [mem_evalQ]
  rw [List.getD_eq_getElem?_getD] at h0
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨k, hk, v, hv, rfl⟩ := tuples_two.1 ha
    have hk' := (domS_str.1 hk).2
    have hv' := (domS_int.1 hv).2
    simp [at3, evalD, atomIn, bindL, setE, evalT, h0] at he
    exact ⟨k, v, hk', hv', he.2, by simp [bindL, setE, evalT, h0], hn⟩
  · rintro ⟨k, v, hk, hv, hm, rfl, hn⟩
    have hr : Ref.pre R ∈ (at3 .pre R (.arg 0) (.var 1) (.var 2)).refs := by simp [at3, Formula.refs]
    refine ⟨[k, v], tuples_two.2 ⟨k, domS_str.2 ⟨mem_dom_of_row hr hm (by simp) (domOK_of_srt hk (by decide)), hk⟩,
      v, domS_int.2 ⟨mem_dom_of_row hr hm (by simp) (domOK_of_srt hv (by decide)), hv⟩, rfl⟩, ?_,
      by simp [bindL, setE, evalT, h0], hn⟩
    obtain ⟨s, rfl⟩ := srt_str hk
    obtain ⟨z, rfl⟩ := srt_int hv
    simp [at3, evalD, atomIn, bindL, setE, evalT, h0, noBot, Val.isBot, hm]

theorem mem_qRowOf {R : Nat} {S : Struct} {P : Params} {x : Nat} (h0 : P.args.getD 0 .bot = .id x)
    {t : List Val} :
    t ∈ evalQ (qRowOf R) S P ↔
      ∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ S (.pre R) ∧ t = [.id x, k, v] := by
  unfold qRowOf
  rw [mem_qRowGen h0]
  constructor
  · rintro ⟨k, v, hk, hv, hm, rfl, _⟩; exact ⟨k, v, hk, hv, hm, by simp [evalT, setE]⟩
  · rintro ⟨k, v, hk, hv, hm, rfl⟩
    obtain ⟨s, rfl⟩ := srt_str hk
    obtain ⟨z, rfl⟩ := srt_int hv
    exact ⟨_, _, hk, hv, hm, by simp [evalT, setE], by simp [noBot, Val.isBot]⟩

theorem mem_qRowUpd {R : Nat} {S : Struct} {P : Params} {x : Nat} {d : Int} (h0 : P.args.getD 0 .bot = .id x)
    (h1 : P.args.getD 1 .bot = .int d) {t : List Val} :
    t ∈ evalQ (qRowUpd R) S P ↔
      ∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ S (.pre R) ∧ t = [.id x, k, .int d] := by
  unfold qRowUpd
  rw [mem_qRowGen h0]
  rw [List.getD_eq_getElem?_getD] at h1
  constructor
  · rintro ⟨k, v, hk, hv, hm, rfl, _⟩; exact ⟨k, v, hk, hv, hm, by simp [evalT, h1]⟩
  · rintro ⟨k, v, hk, hv, hm, rfl⟩
    obtain ⟨s, rfl⟩ := srt_str hk
    exact ⟨_, v, hk, hv, hm, by simp [evalT, h1], by simp [noBot, Val.isBot]⟩

theorem mem_qTotGen {R T : Nat} {S : Struct} {P : Params} {x : Nat} (h0 : P.args.getD 0 .bot = .id x)
    {o : Term} {t : List Val} :
    t ∈ evalQ ⟨[(3, .int), (1, .str), (2, .int)], [o], .conj (at1 .pre T (.var 3)) (at3 .pre R (.arg 0) (.var 1) (.var 2))⟩ S P ↔
      ∃ z k v, k.srt? = some .str ∧ [.int z] ∈ S (.pre T) ∧ [.id x, k, .int v] ∈ S (.pre R) ∧
        t = [evalT P (setE (setE (setE env0 3 (.int z)) 1 k) 2 (.int v)) o] ∧ noBot t = true := by
  rw [mem_evalQ]
  rw [List.getD_eq_getElem?_getD] at h0
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨z, hz, k, hk, v, hv, rfl⟩ := tuples_three.1 ha
    obtain ⟨z', rfl⟩ := srt_int (domS_int.1 hz).2
    obtain ⟨v', rfl⟩ := srt_int (domS_int.1 hv).2
    have hk' := (domS_str.1 hk).2
    simp [at1, at3, evalD, atomIn, bindL, setE, evalT, h0] at he
    exact ⟨z', k, v', hk', he.1.2, he.2.2, by simp [bindL, setE], hn⟩
  · rintro ⟨z, k, v, hk, hzm, hm, rfl, hn⟩
    have hr1 : Ref.pre T ∈ (Formula.conj (at1 .pre T (.var 3)) (at3 .pre R (.arg 0) (.var 1) (.var 2))).refs := by
      simp [at1, at3, Formula.refs]
    have hr2 : Ref.pre R ∈ (Formula.conj (at1 .pre T (.var 3)) (at3 .pre R (.arg 0) (.var 1) (.var 2))).refs := by
      simp [at1, at3, Formula.refs]
    refine ⟨[.int z, k, .int v], tuples_three.2 ⟨.int z, domS_int.2 ⟨mem_dom_of_row hr1 hzm (by simp) rfl, rfl⟩,
      k, domS_str.2 ⟨mem_dom_of_row hr2 hm (by simp) (domOK_of_srt hk (by decide)), hk⟩,
      .int v, domS_int.2 ⟨mem_dom_of_row hr2 hm (by simp) rfl, rfl⟩, rfl⟩, ?_, by simp [bindL, setE], hn⟩
    obtain ⟨s, rfl⟩ := srt_str hk
    simp [at1, at3, evalD, atomIn, bindL, setE, evalT, h0, noBot, Val.isBot, hzm, hm]

theorem mem_qTotUpd {R T : Nat} {S : Struct} {P : Params} {x : Nat} {d : Int} (h0 : P.args.getD 0 .bot = .id x)
    (h1 : P.args.getD 1 .bot = .int d) {t : List Val} :
    t ∈ evalQ (qTotUpd R T) S P ↔
      ∃ z k v, k.srt? = some .str ∧ [.int z] ∈ S (.pre T) ∧ [.id x, k, .int v] ∈ S (.pre R) ∧ t = [.int (z - v + d)] := by
  unfold qTotUpd
  rw [mem_qTotGen h0]
  rw [List.getD_eq_getElem?_getD] at h1
  constructor
  · rintro ⟨z, k, v, hk, hz, hm, rfl, _⟩; exact ⟨z, k, v, hk, hz, hm, by simp [evalT, setE, h1, addV, subV]⟩
  · rintro ⟨z, k, v, hk, hz, hm, rfl⟩
    exact ⟨z, k, v, hk, hz, hm, by simp [evalT, setE, h1, addV, subV], by simp [noBot, Val.isBot]⟩

theorem mem_qTotDel {R T : Nat} {S : Struct} {P : Params} {x : Nat} (h0 : P.args.getD 0 .bot = .id x)
    {t : List Val} :
    t ∈ evalQ (qTotDel R T) S P ↔
      ∃ z k v, k.srt? = some .str ∧ [.int z] ∈ S (.pre T) ∧ [.id x, k, .int v] ∈ S (.pre R) ∧ t = [.int (z - v)] := by
  unfold qTotDel
  rw [mem_qTotGen h0]
  constructor
  · rintro ⟨z, k, v, hk, hz, hm, rfl, _⟩; exact ⟨z, k, v, hk, hz, hm, by simp [evalT, setE, subV]⟩
  · rintro ⟨z, k, v, hk, hz, hm, rfl⟩
    exact ⟨z, k, v, hk, hz, hm, by simp [evalT, setE, subV], by simp [noBot, Val.isBot]⟩

theorem mem_qLookup {R : Nat} {S : Struct} {P : Params} {k : Str} (h0 : P.args.getD 0 .bot = .str k)
    {t : List Val} :
    t ∈ evalQ (qLookup R) S P ↔
      ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ S (.pre R) ∧ t = [r, v] := by
  rw [mem_evalQ]
  rw [List.getD_eq_getElem?_getD] at h0
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨r, hr, v, hv, rfl⟩ := tuples_two.1 ha
    simp [qLookup, at3, evalD, atomIn, bindL, setE, evalT, h0] at he
    exact ⟨r, v, (domS_id.1 hr).2, (domS_int.1 hv).2, he.2, by simp [qLookup, bindL, setE, evalT]⟩
  · rintro ⟨r, v, hr, hv, hm, rfl⟩
    have hrf : Ref.pre R ∈ (qLookup R).φ.refs := by simp [qLookup, at3, Formula.refs]
    obtain ⟨i, rfl⟩ := srt_id hr
    obtain ⟨z, rfl⟩ := srt_int hv
    refine ⟨[.id i, .int z], tuples_two.2 ⟨.id i, domS_id.2 ⟨mem_dom_of_row hrf hm (by simp) rfl, rfl⟩,
      .int z, domS_int.2 ⟨mem_dom_of_row hrf hm (by simp) rfl, rfl⟩, rfl⟩, ?_,
      by simp [qLookup, bindL, setE, evalT], by simp [noBot, Val.isBot]⟩
    simp [qLookup, at3, evalD, atomIn, bindL, setE, evalT, h0, noBot, Val.isBot, hm]

/-! ## `Inv_TB(1)`, `Inv_TB(2)` read at any reference -/

/-- Rows functional on sorted values. -/
def Fn1s (X : List (List Val)) : Prop :=
  ∀ r k v k' v', r.srt? = some .ident → k.srt? = some .str → v.srt? = some .int → k'.srt? = some .str →
    v'.srt? = some .int → [r, k, v] ∈ X → [r, k', v'] ∈ X → k = k' ∧ v = v'

/-- Keys unique on sorted values. -/
def Key2s (X : List (List Val)) : Prop :=
  ∀ r r' k v v', r.srt? = some .ident → r'.srt? = some .ident → k.srt? = some .str → v.srt? = some .int →
    v'.srt? = some .int → [r, k, v] ∈ X → [r', k, v'] ∈ X → r = r'

theorem eval_inv1F_iff {mk : Nat → Ref} {h : Nat} {S : Struct} {P : Params} :
    eval (inv1F mk h) S P = true ↔ Fn1s (S (mk h)) := by
  have hr : mk h ∈ (inv1F mk h).refs := by simp [inv1F, at3, Formula.refs]
  unfold eval
  simp only [inv1F, at3, evalD, List.all_eq_true]
  constructor
  · intro H r k v k' v' sr sk sv sk' sv' h1 h2
    have := H r (domS_id.2 ⟨mem_dom_of_row hr h1 (by simp) (domOK_of_srt sr (by decide)), sr⟩)
      k (domS_str.2 ⟨mem_dom_of_row hr h1 (by simp) (domOK_of_srt sk (by decide)), sk⟩)
      v (domS_int.2 ⟨mem_dom_of_row hr h1 (by simp) (domOK_of_srt sv (by decide)), sv⟩)
      k' (domS_str.2 ⟨mem_dom_of_row hr h2 (by simp) (domOK_of_srt sk' (by decide)), sk'⟩)
      v' (domS_int.2 ⟨mem_dom_of_row hr h2 (by simp) (domOK_of_srt sv' (by decide)), sv'⟩)
    obtain ⟨i, rfl⟩ := srt_id sr
    obtain ⟨s1, rfl⟩ := srt_str sk
    obtain ⟨s2, rfl⟩ := srt_str sk'
    obtain ⟨z1, rfl⟩ := srt_int sv
    obtain ⟨z2, rfl⟩ := srt_int sv'
    simpa [atomIn, evalT, setE, noBot, Val.isBot, h1, h2] using this
  · intro H x hx y hy z hz y' hy' z' hz'
    have sx := (domS_id.1 hx).2
    have sy := (domS_str.1 hy).2
    have sz := (domS_int.1 hz).2
    have sy' := (domS_str.1 hy').2
    have sz' := (domS_int.1 hz').2
    obtain ⟨i, rfl⟩ := srt_id sx
    obtain ⟨s1, rfl⟩ := srt_str sy
    obtain ⟨s2, rfl⟩ := srt_str sy'
    obtain ⟨z1, rfl⟩ := srt_int sz
    obtain ⟨z2, rfl⟩ := srt_int sz'
    by_cases h1 : [Val.id i, .str s1, .int z1] ∈ S (mk h)
    · by_cases h2 : [Val.id i, .str s2, .int z2] ∈ S (mk h)
      · obtain ⟨e1, e2⟩ := H _ _ _ _ _ rfl rfl rfl rfl rfl h1 h2
        simp [atomIn, evalT, setE, noBot, Val.isBot, e1, e2]
      · simp [atomIn, evalT, setE, noBot, Val.isBot, h2]
    · simp [atomIn, evalT, setE, noBot, Val.isBot, h1]

theorem eval_inv2F_iff {mk : Nat → Ref} {h : Nat} {S : Struct} {P : Params} :
    eval (inv2F mk h) S P = true ↔ Key2s (S (mk h)) := by
  have hr : mk h ∈ (inv2F mk h).refs := by simp [inv2F, at3, Formula.refs]
  unfold eval
  simp only [inv2F, at3, evalD, List.all_eq_true]
  constructor
  · intro H r r' k v v' sr sr' sk sv sv' h1 h2
    have := H r (domS_id.2 ⟨mem_dom_of_row hr h1 (by simp) (domOK_of_srt sr (by decide)), sr⟩)
      r' (domS_id.2 ⟨mem_dom_of_row hr h2 (by simp) (domOK_of_srt sr' (by decide)), sr'⟩)
      k (domS_str.2 ⟨mem_dom_of_row hr h1 (by simp) (domOK_of_srt sk (by decide)), sk⟩)
      v (domS_int.2 ⟨mem_dom_of_row hr h1 (by simp) (domOK_of_srt sv (by decide)), sv⟩)
      v' (domS_int.2 ⟨mem_dom_of_row hr h2 (by simp) (domOK_of_srt sv' (by decide)), sv'⟩)
    obtain ⟨i, rfl⟩ := srt_id sr
    obtain ⟨i', rfl⟩ := srt_id sr'
    obtain ⟨s1, rfl⟩ := srt_str sk
    obtain ⟨z1, rfl⟩ := srt_int sv
    obtain ⟨z2, rfl⟩ := srt_int sv'
    simpa [atomIn, evalT, setE, noBot, Val.isBot, h1, h2] using this
  · intro H x hx x' hx' y hy z hz z' hz'
    obtain ⟨i, rfl⟩ := srt_id (domS_id.1 hx).2
    obtain ⟨i', rfl⟩ := srt_id (domS_id.1 hx').2
    obtain ⟨s1, rfl⟩ := srt_str (domS_str.1 hy).2
    obtain ⟨z1, rfl⟩ := srt_int (domS_int.1 hz).2
    obtain ⟨z2, rfl⟩ := srt_int (domS_int.1 hz').2
    by_cases h1 : [Val.id i, .str s1, .int z1] ∈ S (mk h)
    · by_cases h2 : [Val.id i', .str s1, .int z2] ∈ S (mk h)
      · have e := H _ _ _ _ _ rfl rfl rfl rfl rfl h1 h2
        simp [atomIn, evalT, setE, noBot, Val.isBot, e]
      · simp [atomIn, evalT, setE, noBot, Val.isBot, h2]
    · simp [atomIn, evalT, setE, noBot, Val.isBot, h1]

end Quintessence.C44.Acc2
