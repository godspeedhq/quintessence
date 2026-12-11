import Quintessence.C44.Accommodation.KMapEval

/-!
# `K_map`: `invoke` of `code_put` and `code_remove` on every state satisfying `KF` (F-013)

Status: **Machine-checked**, symbolic (every state, every principal, every allocator
choice `zf`). `KF m o₁ o₂ F` says: `OP[o₁] = code_put`, `OP[o₂] = code_remove`, both
sealed on `m`, the rows of `m` are pairs of strings, and every guard whose scope
contains `m` is an own guard with constraint `T_KV`. Under `KF`:

* `invoke_put`: `put(k, v)` with `w = []` returns `ok` with post-state
  `FpOf (codePutM m) …` (= `(F \ {m(k, ·)}) ∪ {m(k, v)}`, `mem_put`);
* `invoke_remove_present` / `invoke_remove_absent`: `remove(k)` returns `ok`
  (post-state without `m(k, ·)`, `mem_remove`) or `fail("absent")`;
* `invoke_put_ok_inv` / `invoke_remove_ok_inv`: every admitted invocation of `o₁`
  / `o₂` (any `args`, any `w`) is of that form.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

structure KF (m o1 o2 : Nat) (F : List FactL) : Prop where
  op1 : findOp F o1 = some (codePutM m)
  op2 : findOp F o2 = some (codeRemoveM m)
  s1 : Fact.seal m o1 ∈ F
  s2 : Fact.seal m o2 ∈ F
  typed : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]
  guards : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∈ scope L0 κ → g = SELF ∧ κ = TKVM m

/-! ## Generic facts about `FpOf`, `dmOf`, `dpOf` -/

section Gen
variable (code : Code Formula Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf : Nat × List Val → Nat) (F : List FactL)

theorem dmdp_sub {f : FactL} (h : f ∈ dmOf code p args w zf F ++ dpOf code p args w zf F) :
    f ∈ delOf code p args w zf F ∨ f ∈ insOf code p args w zf F := by
  simp only [dmOf, dpOf, FpOf, List.mem_append, List.mem_filter, mem_applyΔ, decide_eq_true_eq] at h
  by_cases hd : f ∈ delOf code p args w zf F
  · exact Or.inl hd
  · by_cases hi : f ∈ insOf code p args w zf F
    · exact Or.inr hi
    · exfalso
      rcases h with ⟨hf, hn⟩ | ⟨h1, h2⟩
      · exact hn (Or.inl ⟨hf, hd⟩)
      · rcases h1 with ⟨hf, _⟩ | hi'
        · exact h2 hf
        · exact hi hi'

theorem dp_sub {f : FactL} (h : f ∈ dpOf code p args w zf F) : f ∈ insOf code p args w zf F := by
  simp only [dpOf, FpOf, List.mem_filter, mem_applyΔ, decide_eq_true_eq] at h
  rcases h with ⟨⟨hf, _⟩ | hi, hn⟩
  · exact absurd hf hn
  · exact hi

theorem HOf_nil (hh : ∀ f ∈ dmOf code p args w zf F ++ dpOf code p args w zf F, sealedBy F f.head o = true) :
    HOf code p o args w zf F = [] := by
  unfold HOf
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro h hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hm
    simp [hh f hf]

theorem IOf_nil (hh : ∀ f ∈ dpOf code p args w zf F, f.vals = []) : IOf code p args w zf F = [] := by
  unfold IOf
  rw [List.flatMap_eq_nil_iff.2 hh]; rfl

end Gen

theorem trig_self {m : Nat} {F dm dp : List FactL} (hg : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∈ scope L0 κ → g = SELF ∧ κ = TKVM m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m) : ∀ x ∈ trig L0 F dm dp, x.2.1 = SELF ∧ x.2.2 = TKVM m := by
  intro x hx
  obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
  obtain ⟨f, hf, hsc⟩ := List.any_eq_true.1 ht
  rw [hd f hf] at hsc
  exact hg _ _ _ _ hm (by simpa using hsc)

theorem vetoB_nil {m : Nat} {F F' dm dp : List FactL} {p o : Nat}
    (hg : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∈ scope L0 κ → g = SELF ∧ κ = TKVM m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m) : vetoB L0 F F' dm dp p o = [] := by
  unfold vetoB
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro x hx
    simp [budgetHit, (trig_self hg hd x hx).1]

theorem vetoV_nil {m : Nat} {F F' dm dp : List FactL} {p o : Nat}
    (hg : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∈ scope L0 κ → g = SELF ∧ κ = TKVM m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m)
    (hT : ∀ a b b', [a, b] ∈ rows dp m → [a, b'] ∈ rows F' m → b = b') : vetoV L0 F F' dm dp p o = [] := by
  unfold vetoV
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro x hx
    obtain ⟨_, h2⟩ := trig_self hg hd x hx
    rw [h2]
    have : eval (TKVM m) (conS F F' dm dp) (conParams p o) = true := eval_TKV_of hT
    simp [violHit, L0, this]

/-! ## `code_put` -/

section Put
variable {m : Nat} (p : Nat) (k v : Str) (zf : Nat × List Val → Nat) (F : List FactL)

theorem mem_delPut {f : FactL} : f ∈ delOf (codePutM m) p [.str k, .str v] [] zf F ↔
    ∃ x, x.srt? = some .str ∧ [.str k, x] ∈ rows F m ∧ f = .user m [.str k, x] := by
  unfold delOf
  rw [mem_deltaFacts]
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codePutM, List.mem_singleton] at he; subst he
    obtain ⟨x, hx, hm, rfl, _⟩ := mem_qDl.1 hvs
    exact ⟨x, hx, by simpa [progS, P1of, P0of, codePutM] using hm, by simp [P1of, P0of]⟩
  · rintro ⟨x, hx, hm, rfl⟩
    refine ⟨(m, qDlM m), by simp [codePutM], by simp [codePutM], by simp [codePutM], [.str k, x], ?_, rfl⟩
    obtain ⟨s, rfl⟩ := srt_str hx
    exact mem_qDl.2 ⟨.str s, hx, by simpa [progS, P1of, P0of, codePutM] using hm, by simp [P1of, P0of],
      by simp [noBot, Val.isBot]⟩

theorem mem_insPut {f : FactL} : f ∈ insOf (codePutM m) p [.str k, .str v] [] zf F ↔
    f = .user m [.str k, .str v] := by
  unfold insOf
  rw [mem_deltaFacts]
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codePutM, List.mem_singleton] at he; subst he
    obtain ⟨rfl, _⟩ := mem_qIn.1 hvs
    simp [P1of, P0of]
  · rintro rfl
    refine ⟨(m, KMapRun.qIn), by simp [codePutM], by simp [codePutM], by simp [codePutM], [.str k, .str v],
      mem_qIn.2 ⟨by simp [P1of, P0of], by simp [noBot, Val.isBot]⟩, rfl⟩

variable {o1 o2 : Nat}

theorem del_of_typed (hK : KF m o1 o2 F) {x : Val} (hm : [.str k, x] ∈ rows F m) :
    Fact.user m [.str k, x] ∈ delOf (codePutM m) p [.str k, .str v] [] zf F := by
  obtain ⟨a, b, he⟩ := hK.typed _ hm
  simp only [List.cons.injEq] at he
  obtain ⟨_, rfl, _⟩ := he
  exact (mem_delPut p k v zf F).2 ⟨.str b, rfl, hm, rfl⟩

/-- **The post-state of `put(k, v)`**: `(F \ {m(k, ·)}) ∪ {m(k, v)}`. -/
theorem mem_put (hK : KF m o1 o2 F) {f : FactL} :
    f ∈ FpOf (codePutM m) p [.str k, .str v] [] zf F ↔
      (f ∈ F ∧ ¬ ∃ x, f = .user m [.str k, x]) ∨ f = .user m [.str k, .str v] := by
  unfold FpOf
  rw [mem_applyΔ, mem_insPut]
  constructor
  · rintro (⟨hf, hd⟩ | h)
    · refine Or.inl ⟨hf, ?_⟩
      rintro ⟨x, rfl⟩
      exact hd (del_of_typed p k v zf F hK (mem_rows.2 hf))
    · exact Or.inr h
  · rintro (⟨hf, hn⟩ | h)
    · refine Or.inl ⟨hf, fun hd => hn ?_⟩
      obtain ⟨x, _, _, rfl⟩ := (mem_delPut p k v zf F).1 hd
      exact ⟨x, rfl⟩
    · exact Or.inr h

theorem put_heads (f : FactL)
    (hf : f ∈ dmOf (codePutM m) p [.str k, .str v] [] zf F ++ dpOf (codePutM m) p [.str k, .str v] [] zf F) :
    f.head = m := by
  rcases dmdp_sub _ _ _ _ _ _ hf with h | h
  · obtain ⟨_, _, _, rfl⟩ := (mem_delPut p k v zf F).1 h; rfl
  · rw [(mem_insPut p k v zf F).1 h]; rfl

theorem invoke_put (hK : KF m o1 o2 F) (alloc : List Nat) :
    invoke L0 ⟨F, alloc⟩ p o1 [.str k, .str v] [] zf =
      .ok ⟨FpOf (codePutM m) p [.str k, .str v] [] zf F, alloc ++ []⟩ [] [] := by
  rw [invoke_core (codePutM m) p o1 [.str k, .str v] [] zf ⟨F, alloc⟩ hK.op1]
  have hd := put_heads (m := m) p k v zf F
  rw [HOf_nil _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simpa [sealedBy] using hK.s1),
    IOf_nil _ _ _ _ _ _ (fun f hf => by rw [(mem_insPut p k v zf F).1 (dp_sub _ _ _ _ _ _ hf)]; rfl)]
  unfold BOf VOf
  rw [vetoB_nil hK.guards hd, vetoV_nil hK.guards hd]
  · simp [core9, wellShaped, sortsMatch, tooBig, wCells, dedup, argIdents, firstFail, admissible, fresh,
      zsOf, Zof, Tof, mintReqs, codePutM, outsOf, Val.srt?, Val.ident?]
  · intro a b b' h1 h2
    have e1 := (mem_insPut p k v zf F).1 (dp_sub _ _ _ _ _ _ (mem_rows.1 h1))
    simp only [Fact.user.injEq, true_and, List.cons.injEq, and_true] at e1
    obtain ⟨rfl, rfl⟩ := e1
    rcases (mem_put p k v zf F hK).1 (mem_rows.1 h2) with ⟨_, hn⟩ | h
    · exact absurd ⟨b', rfl⟩ hn
    · simp at h; exact h.symm

end Put

/-! ## `code_remove` -/

section Remove
variable {m : Nat} (p : Nat) (k : Str) (zf : Nat × List Val → Nat) (F : List FactL)

theorem mem_delRem {f : FactL} : f ∈ delOf (codeRemoveM m) p [.str k] [] zf F ↔
    ∃ x, x.srt? = some .str ∧ [.str k, x] ∈ rows F m ∧ f = .user m [.str k, x] := by
  unfold delOf
  rw [mem_deltaFacts]
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codeRemoveM, List.mem_singleton] at he; subst he
    obtain ⟨x, hx, hm, rfl, _⟩ := mem_qDl.1 hvs
    exact ⟨x, hx, by simpa [progS, P1of, P0of, codeRemoveM] using hm, by simp [P1of, P0of]⟩
  · rintro ⟨x, hx, hm, rfl⟩
    refine ⟨(m, qDlM m), by simp [codeRemoveM], by simp [codeRemoveM], by simp [codeRemoveM], [.str k, x], ?_, rfl⟩
    obtain ⟨s, rfl⟩ := srt_str hx
    exact mem_qDl.2 ⟨.str s, hx, by simpa [progS, P1of, P0of, codeRemoveM] using hm, by simp [P1of, P0of],
      by simp [noBot, Val.isBot]⟩

theorem insRem_nil : insOf (codeRemoveM m) p [.str k] [] zf F = [] := rfl

variable {o1 o2 : Nat}

/-- **The post-state of `remove(k)`**: `F \ {m(k, ·)}`. -/
theorem mem_remove (hK : KF m o1 o2 F) {f : FactL} :
    f ∈ FpOf (codeRemoveM m) p [.str k] [] zf F ↔ f ∈ F ∧ ¬ ∃ x, f = .user m [.str k, x] := by
  unfold FpOf
  rw [mem_applyΔ, insRem_nil]
  simp only [List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hf, hd⟩
    refine ⟨hf, ?_⟩
    rintro ⟨x, rfl⟩
    apply hd
    obtain ⟨a, b, he⟩ := hK.typed _ (mem_rows.2 hf)
    simp only [List.cons.injEq] at he
    obtain ⟨_, rfl, _⟩ := he
    exact (mem_delRem p k zf F).2 ⟨.str b, rfl, mem_rows.2 hf, rfl⟩
  · rintro ⟨hf, hn⟩
    refine ⟨hf, fun hd => hn ?_⟩
    obtain ⟨x, _, _, rfl⟩ := (mem_delRem p k zf F).1 hd
    exact ⟨x, rfl⟩

theorem rem_heads (f : FactL)
    (hf : f ∈ dmOf (codeRemoveM m) p [.str k] [] zf F ++ dpOf (codeRemoveM m) p [.str k] [] zf F) :
    f.head = m := by
  rcases dmdp_sub _ _ _ _ _ _ hf with h | h
  · obtain ⟨_, _, _, rfl⟩ := (mem_delRem p k zf F).1 h; rfl
  · rw [insRem_nil] at h; cases h

theorem eval_gAbs_iff (hK : KF m o1 o2 F) :
    eval (gAbsM m) (progS F [m]) (P0of p [.str k] []) = true ↔ ∃ x, [.str k, x] ∈ rows F m := by
  rw [eval_gAbs]
  constructor
  · rintro ⟨x, _, hm, _⟩; exact ⟨x, by simpa [progS, P0of] using hm⟩
  · rintro ⟨x, hm⟩
    obtain ⟨a, b, hab⟩ := hK.typed _ hm
    simp only [List.cons.injEq] at hab
    obtain ⟨_, rfl, _⟩ := hab
    exact ⟨.str b, rfl, by simpa [progS, P0of] using hm, by simp [P0of]⟩

theorem firstFail_rem_present (hK : KF m o1 o2 F) (hp : ∃ x, [.str k, x] ∈ rows F m) :
    firstFail L0 (codeRemoveM m).G (progS F (codeRemoveM m).Rd) (P0of p [.str k] []) = none := by
  simp only [firstFail, codeRemoveM, List.findSome?, L0]
  simp [(eval_gAbs_iff p k F hK).2 hp]

theorem firstFail_rem_absent (hK : KF m o1 o2 F) (hp : ¬ ∃ x, [.str k, x] ∈ rows F m) :
    firstFail L0 (codeRemoveM m).G (progS F (codeRemoveM m).Rd) (P0of p [.str k] []) =
      some KMapRun.absentL := by
  have : eval (gAbsM m) (progS F [m]) (P0of p [.str k] []) = false := by
    cases e : eval (gAbsM m) (progS F [m]) (P0of p [.str k] []) with
    | false => rfl
    | true => exact absurd ((eval_gAbs_iff p k F hK).1 e) hp
  simp only [firstFail, codeRemoveM, List.findSome?, L0]
  simp [this]

theorem invoke_remove_present (hK : KF m o1 o2 F) (alloc : List Nat) (hp : ∃ x, [.str k, x] ∈ rows F m) :
    invoke L0 ⟨F, alloc⟩ p o2 [.str k] [] zf =
      .ok ⟨FpOf (codeRemoveM m) p [.str k] [] zf F, alloc ++ []⟩ [] [] := by
  rw [invoke_core (codeRemoveM m) p o2 [.str k] [] zf ⟨F, alloc⟩ hK.op2]
  have hd := rem_heads (m := m) p k zf F
  rw [HOf_nil _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simpa [sealedBy] using hK.s2),
    IOf_nil _ _ _ _ _ _ (fun f hf => by have := dp_sub _ _ _ _ _ _ hf; rw [insRem_nil] at this; cases this)]
  unfold BOf VOf
  rw [vetoB_nil hK.guards hd, vetoV_nil hK.guards hd]
  · rw [show (⟨F, alloc⟩ : St).F = F from rfl, firstFail_rem_present p k F hK hp]
    simp [core9, wellShaped, sortsMatch, tooBig, wCells, dedup, argIdents, admissible, fresh,
      zsOf, Zof, Tof, mintReqs, codeRemoveM, outsOf, Val.srt?, Val.ident?]
  · intro a b b' h1 _
    have := dp_sub _ _ _ _ _ _ (mem_rows.1 h1); rw [insRem_nil] at this; cases this

theorem invoke_remove_absent (hK : KF m o1 o2 F) (alloc : List Nat) (hp : ¬ ∃ x, [.str k, x] ∈ rows F m) :
    invoke L0 ⟨F, alloc⟩ p o2 [.str k] [] zf = .fail KMapRun.absentL := by
  rw [invoke_core (codeRemoveM m) p o2 [.str k] [] zf ⟨F, alloc⟩ hK.op2]
  rw [show (⟨F, alloc⟩ : St).F = F from rfl, firstFail_rem_absent p k F hK hp]
  simp [core9, wellShaped, sortsMatch, tooBig, wCells, dedup, argIdents, codeRemoveM, Val.srt?, Val.ident?]

end Remove

/-! ## Inversion: admitted invocations of `o₁`, `o₂` -/

theorem wellShaped_of_ok {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
    wellShaped code args w = true := by
  rw [invoke_core code p o args w zf σ hop] at h
  cases e : wellShaped code args w
  · rw [e] at h; simp [core9] at h
  · rfl

theorem shape_put {m : Nat} {args : List Val} {w : List (Nat × List Val)}
    (h : wellShaped (codePutM m) args w = true) : (∃ k v, args = [.str k, .str v]) ∧ w = [] := by
  simp only [wellShaped, codePutM, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ := kvArgs2 h1
    simp [sortsMatch] at h1
    obtain ⟨ha, hb⟩ := h1
    obtain ⟨k, rfl⟩ := srt_str ha
    obtain ⟨v, rfl⟩ := srt_str hb
    exact ⟨k, v, rfl⟩
  · cases w with
    | nil => rfl
    | cons e _ => have := h2 e (by simp); simp at this

theorem shape_remove {m : Nat} {args : List Val} {w : List (Nat × List Val)}
    (h : wellShaped (codeRemoveM m) args w = true) : (∃ k, args = [.str k]) ∧ w = [] := by
  simp only [wellShaped, codeRemoveM, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨a, rfl⟩ := kvArgs1 h1
    simp [sortsMatch] at h1
    obtain ⟨k, rfl⟩ := srt_str h1
    exact ⟨k, rfl⟩
  · cases w with
    | nil => rfl
    | cons e _ => have := h2 e (by simp); simp at this

theorem invoke_malformed {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : wellShaped code args w = false) :
    invoke L0 σ p o args w zf = .malformed := by
  rw [invoke_core code p o args w zf σ hop, h]; rfl

end Quintessence.C44.Acc
