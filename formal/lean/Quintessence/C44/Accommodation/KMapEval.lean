import Quintessence.C44.Accommodation.KMapDefs

/-!
# `K_map`: L₀ evaluation of its queries and constraints on arbitrary structures (F-013)

Status: **Machine-checked.** Symbolic evaluation (no `decide` on concrete states):
the point-delete query `qDlM`, the insert query `qIn`, the `absent` guard, `T_KV`,
`Inv_KV` (renamed to any head) and the observer queries `Q_get`, `Q_keys`, on every
structure and parameter tuple.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

theorem srt_str {v : Val} (h : v.srt? = some .str) : ∃ s, v = .str s := by
  cases v <;> simp [Val.srt?] at h ⊢

theorem domOK_str (s : Str) : domOK (.str s) = true := rfl

/-- A value of a row of a referenced head is in the local domain. -/
theorem mem_dom_of_row {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {r : Ref}
    (hr : r ∈ φ.refs) {t : List Val} (ht : t ∈ S r) {v : Val} (hv : v ∈ t) (hok : domOK v = true) :
    v ∈ dom φ ts S P := by
  unfold dom
  rw [mem_dedup, List.mem_filter]
  refine ⟨?_, hok⟩
  apply List.mem_append_left; apply List.mem_append_left
  unfold headVals
  exact List.mem_flatMap.2 ⟨r, hr, List.mem_flatten.2 ⟨t, ht, hv⟩⟩

theorem domS_str {D : List Val} {N : Nat} {v : Val} : v ∈ domS D N .str ↔ v ∈ D ∧ v.srt? = some .str := by
  simp [domS, List.mem_filter]

theorem tuples_one {D : List Val} {N : Nat} {s : Srt} {a : List Val} :
    a ∈ tuples D N [s] ↔ ∃ v ∈ domS D N s, a = [v] := by
  simp [tuples, List.mem_flatMap, eq_comm]

theorem tuples_two {D : List Val} {N : Nat} {s s' : Srt} {a : List Val} :
    a ∈ tuples D N [s, s'] ↔ ∃ v ∈ domS D N s, ∃ v' ∈ domS D N s', a = [v, v'] := by
  simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨v, hv, b, ⟨v', hv', c, rfl, rfl⟩, rfl⟩; exact ⟨v, hv, v', hv', rfl⟩
  · rintro ⟨v, hv, v', hv', rfl⟩; exact ⟨v, hv, [v'], ⟨v', hv', [], rfl, rfl⟩, rfl⟩

/-! ## The point-delete query -/

theorem mem_qDl {m : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qDlM m) S P ↔ ∃ v, v.srt? = some .str ∧ [P.args.getD 0 .bot, v] ∈ S (.pre m) ∧
      t = [P.args.getD 0 .bot, v] ∧ noBot t = true := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨v, hv, rfl⟩ := tuples_one.1 ha
    have hv' := (domS_str.1 hv).2
    simp [qDlM, evalD, atomIn, bindL, setE, evalT] at he
    exact ⟨v, hv', he.2, by simp [qDlM, bindL, setE, evalT], by simpa [qDlM, bindL, setE, evalT] using hn⟩
  · rintro ⟨v, hv, hm, rfl, hn⟩
    refine ⟨[v], tuples_one.2 ⟨v, domS_str.2 ⟨?_, hv⟩, rfl⟩, ?_, by simp [qDlM, bindL, setE, evalT], hn⟩
    · obtain ⟨s, rfl⟩ := srt_str hv
      exact mem_dom_of_row (r := .pre m) (by simp [qDlM, Formula.refs]) hm (by simp) rfl
    · simp only [qDlM, evalD, atomIn, bindL, setE, evalT, List.map, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by simpa using hn, by simpa using hm⟩

/-! ## The insert query `{($1, $2) : $1 = $1}` -/

theorem mem_qIn {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ KMapRun.qIn S P ↔ t = [P.args.getD 0 .bot, P.args.getD 1 .bot] ∧ noBot t = true := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    exact ⟨by simp [KMapRun.qIn, evalT], hn⟩
  · rintro ⟨rfl, hn⟩
    refine ⟨[], by simp [KMapRun.qIn, tuples], ?_, by simp [KMapRun.qIn, evalT, bindL], hn⟩
    simp only [noBot, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hn
    have h1 := hn.1
    simp at h1
    simp [KMapRun.qIn, evalD, evalT, h1]

/-! ## The `absent` guard `∃v. Map($1, v)` -/

theorem eval_gAbs {m : Nat} {S : Struct} {P : Params} :
    eval (gAbsM m) S P = true ↔ ∃ v, v.srt? = some .str ∧ [P.args.getD 0 .bot, v] ∈ S (.pre m) ∧
      P.args.getD 0 .bot ≠ .bot := by
  unfold eval
  simp only [gAbsM, evalD, List.any_eq_true, atomIn, List.map, evalT, setE, ite_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, hn, hm⟩
    have hv' := (domS_str.1 hv).2
    refine ⟨v, hv', hm, ?_⟩
    simp only [noBot, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hn
    intro h; rw [h] at hn; simp [Val.isBot] at hn
  · rintro ⟨v, hv, hm, hk⟩
    refine ⟨v, domS_str.2 ⟨?_, hv⟩, ?_, hm⟩
    · obtain ⟨s, rfl⟩ := srt_str hv
      exact mem_dom_of_row (r := .pre m) (by simp [gAbsM, Formula.refs]) hm (by simp) rfl
    · obtain ⟨s, rfl⟩ := srt_str hv
      cases h : P.args.getD 0 .bot <;> simp_all [noBot, Val.isBot]

/-! ## `T_KV` -/

theorem eval_TKV_of {m : Nat} {S : Struct} {P : Params}
    (h : ∀ a b b', [a, b] ∈ S (.ins m) → [a, b'] ∈ S (.post m) → b = b') : eval (TKVM m) S P = true := by
  unfold eval
  simp [TKVM, evalD, atomIn, evalT, setE, noBot]
  intro x _ y _ z _ _ hy h1 _ hz h2
  exact ⟨⟨hy, hz⟩, h x y z h1 h2⟩

theorem eval_TKV_imp {m : Nat} {S : Struct} {P : Params} (he : eval (TKVM m) S P = true)
    {a b b' : Val} (ha : a.srt? = some .str) (hb : b.srt? = some .str) (hb' : b'.srt? = some .str)
    (h1 : [a, b] ∈ S (.ins m)) (h2 : [a, b'] ∈ S (.post m)) : b = b' := by
  obtain ⟨sa, rfl⟩ := srt_str ha
  obtain ⟨sb, rfl⟩ := srt_str hb
  obtain ⟨sb', rfl⟩ := srt_str hb'
  have hr1 : Ref.ins m ∈ (TKVM m).refs := by simp [TKVM, Formula.refs]
  have hr2 : Ref.post m ∈ (TKVM m).refs := by simp [TKVM, Formula.refs]
  have da := mem_dom_of_row (ts := []) (P := P) hr1 h1 (v := .str sa) (by simp) rfl
  have db := mem_dom_of_row (ts := []) (P := P) hr1 h1 (v := .str sb) (by simp) rfl
  have db' := mem_dom_of_row (ts := []) (P := P) hr2 h2 (v := .str sb') (by simp) rfl
  unfold eval at he
  simp [TKVM, evalD, atomIn, evalT, setE, noBot] at he
  exact (he _ (domS_str.2 ⟨da, rfl⟩) _ (domS_str.2 ⟨db, rfl⟩) _ (domS_str.2 ⟨db', rfl⟩)
    rfl rfl h1 rfl rfl h2).2

/-! ## `Inv_KV` with `Map` read at head `h` -/

/-- `Inv_KV` translated along η (`Map ↦ h`). -/
def invKVh (h : Nat) : Formula :=
  .all 0 .str (.all 1 .str (.all 2 .str
    (.disj (.neg (.conj (.rel (.pre h) [.var 0, .var 1]) (.rel (.pre h) [.var 0, .var 2])))
      (.eq (.var 1) (.var 2)))))

theorem invKV_ren (f : Nat → Nat) : Formula.ren f invKV = invKVh (f MAPR) := rfl

theorem eval_invKV_of {h : Nat} {S : Struct} {P : Params}
    (hf : ∀ a b b', [a, b] ∈ S (.pre h) → [a, b'] ∈ S (.pre h) → b = b') : eval (invKVh h) S P = true := by
  unfold eval
  simp [invKVh, evalD, atomIn, evalT, setE, noBot]
  intro x _ y _ z _
  by_cases h1 : [x, y] ∈ S (.pre h)
  · by_cases h2 : [x, z] ∈ S (.pre h)
    · have := hf x y z h1 h2; subst this
      cases hb : y.isBot <;> simp [hb]
    · simp [h2]
  · simp [h1]

/-- `Inv_KV` holds if the rows of `h` are functional on string values (the
quantifiers range over `D_Str` only). -/
theorem eval_invKV_of' {h : Nat} {S : Struct} {P : Params}
    (hf : ∀ a b b', a.srt? = some .str → b.srt? = some .str → b'.srt? = some .str →
      [a, b] ∈ S (.pre h) → [a, b'] ∈ S (.pre h) → b = b') : eval (invKVh h) S P = true := by
  unfold eval
  simp only [invKVh, evalD, List.all_eq_true]
  intro x hx y hy z hz
  have sx := (domS_str.1 hx).2
  have sy := (domS_str.1 hy).2
  have sz := (domS_str.1 hz).2
  simp [atomIn, evalT, setE, noBot]
  by_cases h1 : [x, y] ∈ S (.pre h)
  · by_cases h2 : [x, z] ∈ S (.pre h)
    · have := hf x y z sx sy sz h1 h2; subst this
      cases hb : y.isBot <;> simp [hb]
    · simp [h2]
  · simp [h1]

theorem eval_invKV_imp {h : Nat} {S : Struct} {P : Params} (he : eval (invKVh h) S P = true)
    {a b b' : Val} (ha : a.srt? = some .str) (hb : b.srt? = some .str) (hb' : b'.srt? = some .str)
    (h1 : [a, b] ∈ S (.pre h)) (h2 : [a, b'] ∈ S (.pre h)) : b = b' := by
  obtain ⟨sa, rfl⟩ := srt_str ha
  obtain ⟨sb, rfl⟩ := srt_str hb
  obtain ⟨sb', rfl⟩ := srt_str hb'
  have hr : Ref.pre h ∈ (invKVh h).refs := by simp [invKVh, Formula.refs]
  have da := mem_dom_of_row (ts := []) (P := P) hr h1 (v := .str sa) (by simp) rfl
  have db := mem_dom_of_row (ts := []) (P := P) hr h1 (v := .str sb) (by simp) rfl
  have db' := mem_dom_of_row (ts := []) (P := P) hr h2 (v := .str sb') (by simp) rfl
  unfold eval at he
  simp [invKVh, evalD, atomIn, evalT, setE, noBot] at he
  simpa [Val.isBot, h1, h2] using he _ (domS_str.2 ⟨da, rfl⟩) _ (domS_str.2 ⟨db, rfl⟩) _ (domS_str.2 ⟨db', rfl⟩)

/-! ## Observer queries -/

/-- `Q_get := {v : Map($1, v)}`. -/
def qGetM (m : Nat) : Query := ⟨[(0, .str)], [.var 0], .rel (.pre m) [.arg 0, .var 0]⟩
/-- `Q_keys := {k : ∃v. Map(k, v)}` (`v` as a query variable). -/
def qKeysM (m : Nat) : Query := ⟨[(0, .str), (1, .str)], [.var 0], .rel (.pre m) [.var 0, .var 1]⟩

theorem mem_qGet {m : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qGetM m) S P ↔ ∃ v, v.srt? = some .str ∧ [P.args.getD 0 .bot, v] ∈ S (.pre m) ∧
      t = [v] ∧ P.args.getD 0 .bot ≠ .bot := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨v, hv, rfl⟩ := tuples_one.1 ha
    have hv' := (domS_str.1 hv).2
    simp [qGetM, evalD, atomIn, bindL, setE, evalT, noBot] at he
    refine ⟨v, hv', he.2, by simp [qGetM, bindL, setE, evalT], ?_⟩
    intro hb
    have := he.1.1
    rw [List.getD_eq_getElem?_getD] at hb
    simp [hb, Val.isBot] at this
  · rintro ⟨v, hv, hm, rfl, hk⟩
    obtain ⟨s, rfl⟩ := srt_str hv
    refine ⟨[.str s], tuples_one.2 ⟨.str s, domS_str.2 ⟨?_, rfl⟩, rfl⟩, ?_, by simp [qGetM, bindL, setE, evalT],
      by simp [noBot, Val.isBot]⟩
    · exact mem_dom_of_row (r := .pre m) (by simp [qGetM, Formula.refs]) hm (by simp) rfl
    · simp only [qGetM, evalD, atomIn, bindL, setE, evalT, List.map, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, by simpa using hm⟩
      simp only [noBot, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
      have hb : (P.args.getD 0 .bot).isBot = false := by
        cases h' : P.args.getD 0 .bot <;> simp_all [Val.isBot]
      rw [List.getD_eq_getElem?_getD] at hb
      simpa [Val.isBot] using hb

theorem mem_qKeys {m : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qKeysM m) S P ↔ ∃ k v, k.srt? = some .str ∧ v.srt? = some .str ∧ [k, v] ∈ S (.pre m) ∧
      t = [k] := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨k, hk, v, hv, rfl⟩ := tuples_two.1 ha
    simp [qKeysM, evalD, atomIn, bindL, setE, evalT, noBot] at he
    exact ⟨k, v, (domS_str.1 hk).2, (domS_str.1 hv).2, he.2, by simp [qKeysM, bindL, setE, evalT]⟩
  · rintro ⟨k, v, hk, hv, hm, rfl⟩
    obtain ⟨s, rfl⟩ := srt_str hk
    obtain ⟨s', rfl⟩ := srt_str hv
    have hr : Ref.pre m ∈ (qKeysM m).φ.refs := by simp [qKeysM, Formula.refs]
    refine ⟨[.str s, .str s'], tuples_two.2 ⟨.str s, domS_str.2 ⟨?_, rfl⟩, .str s', domS_str.2 ⟨?_, rfl⟩, rfl⟩,
      ?_, by simp [qKeysM, bindL, setE, evalT], by simp [noBot, Val.isBot]⟩
    · exact mem_dom_of_row hr hm (by simp) rfl
    · exact mem_dom_of_row hr hm (by simp) rfl
    · simp [qKeysM, evalD, atomIn, bindL, setE, evalT, noBot, Val.isBot, hm]

end Quintessence.C44.Acc
