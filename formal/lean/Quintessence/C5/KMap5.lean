import Quintessence.C5.Slot5
import Quintessence.C5.MetaUpR
import Quintessence.C412.AccEKMap

/-!
# RC-23 (1/2): `K_map` on C-5's machine — codes, evaluation transfer, symbolic `invoke`

Status: **Machine-checked** (phase 12). Spec: `foundations/candidates/C-5.4.md` §3.3 RC-23; C-4.12
originals `C44/Accommodation/KMapDefs.lean`, `KMapEval.lean`, `KMapInvoke.lean` (as re-run on L0E
by `C412/AccEKMap.lean`).

* `codePut5 m`, `codeRemove5 m`, `TKV5 m`: §3.6's codes and constraint on C-5 (`Asig` of atom
  sorts; every formula and query is `Formula.up`/`Query.up` of the C-4.12 one, so it is the
  embedding of C-4.12's code, `codePut5_up`, `codeRemove5_up`);
* `evalQ_tf`, `eval_tf`: on atom arguments, L₅'s evaluator on `up φ` is C-4.12's L0 evaluator on
  `φ` for every TC-free φ (`evalQ_atomArgs` + `evalQC_eq_of_tcFree`), so C-4.12's symbolic
  evaluation lemmas (`C44.Acc.mem_qDl`, `mem_qIn`, `eval_gAbs`, `eval_TKV_of`, …) apply verbatim;
* `KF5` (C-4.12 `KF` on C-5 facts) and, on every state satisfying it, **`invoke_put5`**,
  **`invoke_remove_present5`**, `invoke_remove_absent5`, `invoke_malformed5`, `shape_put5`,
  `shape_remove5` — symbolic: every state, principal and allocator choice `zf`, on `L5 H E₅`
  for every `H`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5.KM

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds Mode SELF mem_dedup)

abbrev LK (H : Str → Str) : Logic5 Formula Query := L5 H (cost5 H)

/-! ## The codes -/

def qDl5 (m : Nat) : Query := Query.up (C44.Acc.qDlM m)
def qIn5 : Query := Query.up C43.P2.KMapRun.qIn
def gAbs5 (m : Nat) : Formula := Formula.up (C44.Acc.gAbsM m)
def TKV5 (m : Nat) : Formula := Formula.up (C44.Acc.TKVM m)

def codePut5 (m : Nat) : Code Formula Query :=
  { Asig := [.atom .str, .atom .str], W := [m], Rd := [m], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(m, qDl5 m)], In := [(m, qIn5)], Out := [] }

def codeRemove5 (m : Nat) : Code Formula Query :=
  { Asig := [.atom .str], W := [m], Rd := [m], Wsig := [], β := (0, 0, 0),
    G := [(C43.P2.KMapRun.absentL, gAbs5 m)], N := [], Dl := [(m, qDl5 m)], In := [], Out := [] }

theorem codePut5_up (H : Str → Str) (m : Nat) :
    (embL0E H (cost5 H) (cost5_up H)).codeUp (C44.Acc.codePutM m) = codePut5 m := rfl

theorem codeRemove5_up (H : Str → Str) (m : Nat) :
    (embL0E H (cost5 H) (cost5_up H)).codeUp (C44.Acc.codeRemoveM m) = codeRemove5 m := rfl

/-! ## Evaluation transfer (atom arguments, TC-free) -/

theorem evalQ_tf (H : Str → Str) {q : C43.Query} (htc : C48.tcFree q.φ = true) (S : Struct) {P : Params}
    (hP : ∀ a ∈ P.args, a.isAtom = true) : evalQ H (Query.up q) S P = C43.evalQ q S P.down := by
  rw [evalQ_atomArgs H q S P hP, C412.L0E_evalQ, C48.evalQC_eq_of_tcFree htc]

theorem eval_tf (H : Str → Str) {φ : C43.Formula} (htc : C48.tcFree φ = true) (S : Struct) {P : Params}
    (hP : ∀ a ∈ P.args, a.isAtom = true) : eval H (Formula.up φ) S P = C43.eval φ S P.down := by
  rw [eval_atomArgs H φ S P hP, C412.L0E_eval, C48.evalC_eq_of_tcFree htc]

theorem srt_str5 {v : Val} (h : v.srt? = some .str) : ∃ s, v = .str s := C44.Acc.srt_str h

theorem mem_qDl5 (H : Str → Str) {m : Nat} {S : Struct} {P : Params} (hP : ∀ a ∈ P.args, a.isAtom = true)
    {t : List Val} :
    t ∈ evalQ H (qDl5 m) S P ↔ ∃ v, v.srt? = some .str ∧ [P.down.args.getD 0 .bot, v] ∈ S (.pre m) ∧
      t = [P.down.args.getD 0 .bot, v] ∧ C43.noBot t = true := by
  rw [qDl5, evalQ_tf H rfl S hP]; exact C44.Acc.mem_qDl

theorem mem_qIn5 (H : Str → Str) {S : Struct} {P : Params} (hP : ∀ a ∈ P.args, a.isAtom = true) {t : List Val} :
    t ∈ evalQ H qIn5 S P ↔ t = [P.down.args.getD 0 .bot, P.down.args.getD 1 .bot] ∧ C43.noBot t = true := by
  rw [qIn5, evalQ_tf H rfl S hP]; exact C44.Acc.mem_qIn

theorem eval_gAbs5 (H : Str → Str) {m : Nat} {S : Struct} {P : Params} (hP : ∀ a ∈ P.args, a.isAtom = true) :
    eval H (gAbs5 m) S P = true ↔ ∃ v, v.srt? = some .str ∧ [P.down.args.getD 0 .bot, v] ∈ S (.pre m) ∧
      P.down.args.getD 0 .bot ≠ .bot := by
  rw [gAbs5, eval_tf H rfl S hP]; exact C44.Acc.eval_gAbs

theorem eval_TKV5_of (H : Str → Str) {m : Nat} {S : Struct} {P : Params} (hP : ∀ a ∈ P.args, a.isAtom = true)
    (h : ∀ a b b', [a, b] ∈ S (.ins m) → [a, b'] ∈ S (.post m) → b = b') : eval H (TKV5 m) S P = true := by
  rw [TKV5, eval_tf H rfl S hP]; exact C44.Acc.eval_TKV_of h

theorem eval_TKV5_imp (H : Str → Str) {m : Nat} {S : Struct} {P : Params} (hP : ∀ a ∈ P.args, a.isAtom = true)
    (he : eval H (TKV5 m) S P = true)
    {a b b' : Val} (ha : a.srt? = some .str) (hb : b.srt? = some .str) (hb' : b'.srt? = some .str)
    (h1 : [a, b] ∈ S (.ins m)) (h2 : [a, b'] ∈ S (.post m)) : b = b' := by
  rw [TKV5, eval_tf H rfl S hP] at he; exact C44.Acc.eval_TKV_imp he ha hb hb' h1 h2

/-! ## The state invariant `KF` on C-5 facts -/

structure KF5 (H : Str → Str) (m o1 o2 : Nat) (F : List (Fact Formula Query)) : Prop where
  op1 : findOp F o1 = some (codePut5 m)
  op2 : findOp F o2 = some (codeRemove5 m)
  s1 : Fact.seal m o1 ∈ F
  s2 : Fact.seal m o2 ∈ F
  typed : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]
  guards : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∈ scope (LK H) κ → g = SELF ∧ κ = TKV5 m

/-! ## Generic facts about `FpOf`, `dmOf`, `dpOf` -/

section Gen
variable (L : Logic5 Formula Query) (code : Code Formula Query) (p o : Nat) (args : List AVal)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (F : List (Fact Formula Query))

theorem dmdp_sub5 {f : Fact Formula Query} (h : f ∈ dmOf L code p args w zf F ++ dpOf L code p args w zf F) :
    f ∈ delOf L code p args w zf F ∨ f ∈ insOf L code p args w zf F := by
  simp only [dmOf, dpOf, FpOf, List.mem_append, List.mem_filter, G.mem_applyΔ, decide_eq_true_eq] at h
  by_cases hd : f ∈ delOf L code p args w zf F
  · exact Or.inl hd
  · by_cases hi : f ∈ insOf L code p args w zf F
    · exact Or.inr hi
    · exfalso
      rcases h with ⟨hf, hn⟩ | ⟨h1, h2⟩
      · exact hn (Or.inl ⟨hf, hd⟩)
      · rcases h1 with ⟨hf, _⟩ | hi'
        · exact h2 hf
        · exact hi hi'

theorem dp_sub5 {f : Fact Formula Query} (h : f ∈ dpOf L code p args w zf F) : f ∈ insOf L code p args w zf F := by
  simp only [dpOf, FpOf, List.mem_filter, G.mem_applyΔ, decide_eq_true_eq] at h
  rcases h with ⟨⟨hf, _⟩ | hi, hn⟩
  · exact absurd hf hn
  · exact hi

theorem HOf_nil5 (hh : ∀ f ∈ dmOf L code p args w zf F ++ dpOf L code p args w zf F, sealedBy F f.head o = true) :
    HOf L code p o args w zf F = [] := by
  unfold HOf
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro h hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hm
    simp [hh f hf]

theorem IOf_nil5 (hh : ∀ f ∈ dpOf L code p args w zf F, f.vals = []) : IOf L code p args w zf F = [] := by
  unfold IOf
  rw [List.flatMap_eq_nil_iff.2 hh]; rfl

end Gen

section Veto
variable (H : Str → Str)

theorem trig_self5 {m : Nat} {F dm dp : List (Fact Formula Query)}
    (hg : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∈ scope (LK H) κ → g = SELF ∧ κ = TKV5 m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m) : ∀ x ∈ trig (LK H) F dm dp, x.2.1 = SELF ∧ x.2.2 = TKV5 m := by
  intro x hx
  obtain ⟨q, hm, ht⟩ := G.mem_trig.1 hx
  obtain ⟨f, hf, hsc⟩ := List.any_eq_true.1 ht
  rw [hd f hf] at hsc
  exact hg _ _ _ _ hm (by simpa using hsc)

theorem vetoB_nil5 {m : Nat} {F F' dm dp : List (Fact Formula Query)} {p o : Nat}
    (hg : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∈ scope (LK H) κ → g = SELF ∧ κ = TKV5 m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m) : vetoB (LK H) F F' dm dp p o = [] := by
  unfold vetoB
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro x hx
    simp [budgetHit, (trig_self5 H hg hd x hx).1]

theorem vetoV_nil5 {m : Nat} {F F' dm dp : List (Fact Formula Query)} {p o : Nat}
    (hg : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∈ scope (LK H) κ → g = SELF ∧ κ = TKV5 m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m)
    (hT : ∀ a b b', [a, b] ∈ rows dp m → [a, b'] ∈ rows F' m → b = b') : vetoV (LK H) F F' dm dp p o = [] := by
  unfold vetoV
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro x hx
    obtain ⟨h1, h2⟩ := trig_self5 H hg hd x hx
    rw [h2]
    have : eval H (TKV5 m) (conS F F' dm dp) (conParams p o) = true :=
      eval_TKV5_of H (by simp [conParams]) hT
    simp [violHit, budgetHit, h1, LK, L5, this]

end Veto

/-! ## `code_put` -/

theorem atomP_P1 (code : Code Formula Query) (L : Logic5 Formula Query) (p : Nat) (as : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (F : List (Fact Formula Query)) :
    ∀ a ∈ (P1of L code p (as.map AVal.atom) w zf F).args, a.isAtom = true := by
  intro a ha
  simp only [P1of, P0of, List.mem_map] at ha
  obtain ⟨v, _, rfl⟩ := ha
  rfl

theorem atomP_P0 (p : Nat) (as : List Val) (w : List (Nat × List Val)) :
    ∀ a ∈ (P0of p (as.map AVal.atom) w).args, a.isAtom = true := by
  intro a ha
  simp only [P0of, List.mem_map] at ha
  obtain ⟨v, _, rfl⟩ := ha
  rfl

section Put
variable (H : Str → Str) {m : Nat} (p : Nat) (k v : Str) (zf : Nat × List Val → Nat) (F : List (Fact Formula Query))

def argsPut (k v : Str) : List AVal := [.atom (.str k), .atom (.str v)]

theorem mem_delPut5 {f : Fact Formula Query} : f ∈ delOf (LK H) (codePut5 m) p (argsPut k v) [] zf F ↔
    ∃ x, x.srt? = some .str ∧ [.str k, x] ∈ rows F m ∧ f = .user m [.str k, x] := by
  unfold delOf
  rw [G.mem_deltaFacts]
  have hP := atomP_P1 (codePut5 m) (LK H) p [.str k, .str v] [] zf F
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codePut5, List.mem_singleton] at he; subst he
    obtain ⟨x, hx, hm, rfl, _⟩ := (mem_qDl5 H hP).1 hvs
    exact ⟨x, hx, by simpa [progS, P1of, P0of, codePut5, Params.down, AVal.atomOr] using hm,
      by simp [P1of, P0of, Params.down, AVal.atomOr]⟩
  · rintro ⟨x, hx, hm, rfl⟩
    refine ⟨(m, qDl5 m), by simp [codePut5], by simp [codePut5], by simp [codePut5], [.str k, x], ?_,
      by simp [P1of, P0of, Params.down, AVal.atomOr]⟩
    obtain ⟨s, rfl⟩ := srt_str5 hx
    exact (mem_qDl5 H hP).2 ⟨.str s, hx, by simpa [progS, P1of, P0of, codePut5, Params.down, AVal.atomOr] using hm,
      by simp [P1of, P0of, Params.down, AVal.atomOr], by simp [C43.noBot, C43.Val.isBot]⟩

theorem mem_insPut5 {f : Fact Formula Query} : f ∈ insOf (LK H) (codePut5 m) p (argsPut k v) [] zf F ↔
    f = .user m [.str k, .str v] := by
  unfold insOf
  rw [G.mem_deltaFacts]
  have hP := atomP_P1 (codePut5 m) (LK H) p [.str k, .str v] [] zf F
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codePut5, List.mem_singleton] at he; subst he
    obtain ⟨rfl, _⟩ := (mem_qIn5 H hP).1 hvs
    simp [P1of, P0of, Params.down, AVal.atomOr]
  · rintro rfl
    refine ⟨(m, qIn5), by simp [codePut5], by simp [codePut5], by simp [codePut5], [.str k, .str v],
      (mem_qIn5 H hP).2 ⟨by simp [P1of, P0of, Params.down, AVal.atomOr], by simp [C43.noBot, C43.Val.isBot]⟩, rfl⟩

variable {o1 o2 : Nat}

/-- **The post-state of `put(k, v)`**: `(F \ {m(k, ·)}) ∪ {m(k, v)}`. -/
theorem mem_put5 (hK : KF5 H m o1 o2 F) {f : Fact Formula Query} :
    f ∈ FpOf (LK H) (codePut5 m) p (argsPut k v) [] zf F ↔
      (f ∈ F ∧ ¬ ∃ x, f = .user m [.str k, x]) ∨ f = .user m [.str k, .str v] := by
  unfold FpOf
  rw [G.mem_applyΔ, mem_insPut5]
  constructor
  · rintro (⟨hf, hd⟩ | h)
    · refine Or.inl ⟨hf, ?_⟩
      rintro ⟨x, rfl⟩
      obtain ⟨a, b, he⟩ := hK.typed _ (mem_rows5.2 hf)
      simp only [List.cons.injEq] at he
      obtain ⟨_, rfl, _⟩ := he
      exact hd ((mem_delPut5 H p k v zf F).2 ⟨.str b, rfl, mem_rows5.2 hf, rfl⟩)
    · exact Or.inr h
  · rintro (⟨hf, hn⟩ | h)
    · refine Or.inl ⟨hf, fun hd => hn ?_⟩
      obtain ⟨x, _, _, rfl⟩ := (mem_delPut5 H p k v zf F).1 hd
      exact ⟨x, rfl⟩
    · exact Or.inr h

theorem put_heads5 (f : Fact Formula Query)
    (hf : f ∈ dmOf (LK H) (codePut5 m) p (argsPut k v) [] zf F ++ dpOf (LK H) (codePut5 m) p (argsPut k v) [] zf F) :
    f.head = m := by
  rcases dmdp_sub5 _ _ _ _ _ _ _ hf with h | h
  · obtain ⟨_, _, _, rfl⟩ := (mem_delPut5 H p k v zf F).1 h; rfl
  · rw [(mem_insPut5 H p k v zf F).1 h]; rfl

/-- **`put(k, v)` on every `KF5` state** (every principal, every allocator choice). -/
theorem invoke_put5 (hK : KF5 H m o1 o2 F) (alloc : List Nat) :
    invoke (LK H) ⟨F, alloc⟩ p o1 (argsPut k v) [] zf =
      .ok ⟨FpOf (LK H) (codePut5 m) p (argsPut k v) [] zf F, alloc ++ []⟩ [] [] := by
  rw [invoke_core (LK H) (codePut5 m) p o1 (argsPut k v) [] zf ⟨F, alloc⟩ hK.op1]
  have hd := put_heads5 H (m := m) p k v zf F
  rw [HOf_nil5 _ _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simpa [sealedBy] using hK.s1),
    IOf_nil5 _ _ _ _ _ _ _ (fun f hf => by rw [(mem_insPut5 H p k v zf F).1 (dp_sub5 _ _ _ _ _ _ _ hf)]; rfl)]
  unfold BOf VOf
  rw [vetoB_nil5 H hK.guards hd, vetoV_nil5 H hK.guards hd]
  · simp [core9, wellShaped, argsPut, AVal.matches, tooBig, wCells, dedup, argIdents, AVal.idents, firstFail,
      admissible, fresh, zsOf, Zof, Tof, mintReqs, codePut5, outsOf, C43.Val.srt?, C43.Val.ident?]
  · intro a b b' h1 h2
    have e1 := (mem_insPut5 H p k v zf F).1 (dp_sub5 _ _ _ _ _ _ _ (mem_rows5.1 h1))
    simp only [Fact.user.injEq, true_and, List.cons.injEq, and_true] at e1
    obtain ⟨rfl, rfl⟩ := e1
    rcases (mem_put5 H p k v zf F hK).1 (mem_rows5.1 h2) with ⟨_, hn⟩ | h
    · exact absurd ⟨b', rfl⟩ hn
    · simp at h; exact h.symm

end Put

/-! ## `code_remove` -/

section Remove
variable (H : Str → Str) {m : Nat} (p : Nat) (k : Str) (zf : Nat × List Val → Nat) (F : List (Fact Formula Query))

def argsRem (k : Str) : List AVal := [.atom (.str k)]

theorem mem_delRem5 {f : Fact Formula Query} : f ∈ delOf (LK H) (codeRemove5 m) p (argsRem k) [] zf F ↔
    ∃ x, x.srt? = some .str ∧ [.str k, x] ∈ rows F m ∧ f = .user m [.str k, x] := by
  unfold delOf
  rw [G.mem_deltaFacts]
  have hP := atomP_P1 (codeRemove5 m) (LK H) p [.str k] [] zf F
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codeRemove5, List.mem_singleton] at he; subst he
    obtain ⟨x, hx, hm, rfl, _⟩ := (mem_qDl5 H hP).1 hvs
    exact ⟨x, hx, by simpa [progS, P1of, P0of, codeRemove5, Params.down, AVal.atomOr] using hm,
      by simp [P1of, P0of, Params.down, AVal.atomOr]⟩
  · rintro ⟨x, hx, hm, rfl⟩
    refine ⟨(m, qDl5 m), by simp [codeRemove5], by simp [codeRemove5], by simp [codeRemove5], [.str k, x], ?_,
      by simp [P1of, P0of, Params.down, AVal.atomOr]⟩
    obtain ⟨s, rfl⟩ := srt_str5 hx
    exact (mem_qDl5 H hP).2 ⟨.str s, hx,
      by simpa [progS, P1of, P0of, codeRemove5, Params.down, AVal.atomOr] using hm,
      by simp [P1of, P0of, Params.down, AVal.atomOr], by simp [C43.noBot, C43.Val.isBot]⟩

theorem insRem_nil5 : insOf (LK H) (codeRemove5 m) p (argsRem k) [] zf F = [] := rfl

variable {o1 o2 : Nat}

/-- **The post-state of `remove(k)`**: `F \ {m(k, ·)}`. -/
theorem mem_remove5 (hK : KF5 H m o1 o2 F) {f : Fact Formula Query} :
    f ∈ FpOf (LK H) (codeRemove5 m) p (argsRem k) [] zf F ↔ f ∈ F ∧ ¬ ∃ x, f = .user m [.str k, x] := by
  unfold FpOf
  rw [G.mem_applyΔ, insRem_nil5]
  simp only [List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hf, hd⟩
    refine ⟨hf, ?_⟩
    rintro ⟨x, rfl⟩
    apply hd
    obtain ⟨a, b, he⟩ := hK.typed _ (mem_rows5.2 hf)
    simp only [List.cons.injEq] at he
    obtain ⟨_, rfl, _⟩ := he
    exact (mem_delRem5 H p k zf F).2 ⟨.str b, rfl, mem_rows5.2 hf, rfl⟩
  · rintro ⟨hf, hn⟩
    refine ⟨hf, fun hd => hn ?_⟩
    obtain ⟨x, _, _, rfl⟩ := (mem_delRem5 H p k zf F).1 hd
    exact ⟨x, rfl⟩

theorem rem_heads5 (f : Fact Formula Query)
    (hf : f ∈ dmOf (LK H) (codeRemove5 m) p (argsRem k) [] zf F ++ dpOf (LK H) (codeRemove5 m) p (argsRem k) [] zf F) :
    f.head = m := by
  rcases dmdp_sub5 _ _ _ _ _ _ _ hf with h | h
  · obtain ⟨_, _, _, rfl⟩ := (mem_delRem5 H p k zf F).1 h; rfl
  · rw [insRem_nil5] at h; cases h

theorem eval_gAbs_iff5 (hK : KF5 H m o1 o2 F) :
    eval H (gAbs5 m) (progS F [m]) (P0of p (argsRem k) []) = true ↔ ∃ x, [.str k, x] ∈ rows F m := by
  rw [show argsRem k = [Val.str k].map AVal.atom from rfl, eval_gAbs5 H (atomP_P0 p [.str k] [])]
  constructor
  · rintro ⟨x, _, hm, _⟩; exact ⟨x, by simpa [progS, P0of, Params.down, AVal.atomOr] using hm⟩
  · rintro ⟨x, hm⟩
    obtain ⟨a, b, hab⟩ := hK.typed _ hm
    simp only [List.cons.injEq] at hab
    obtain ⟨_, rfl, _⟩ := hab
    exact ⟨.str b, rfl, by simpa [progS, P0of, Params.down, AVal.atomOr] using hm,
      by simp [P0of, Params.down, AVal.atomOr]⟩

theorem firstFail_rem_present5 (hK : KF5 H m o1 o2 F) (hp : ∃ x, [.str k, x] ∈ rows F m) :
    firstFail (LK H) (codeRemove5 m).G (progS F (codeRemove5 m).Rd) (P0of p (argsRem k) []) = none := by
  simp only [firstFail, codeRemove5, List.findSome?, LK, L5]
  simp [(eval_gAbs_iff5 H p k F hK).2 hp]

theorem firstFail_rem_absent5 (hK : KF5 H m o1 o2 F) (hp : ¬ ∃ x, [.str k, x] ∈ rows F m) :
    firstFail (LK H) (codeRemove5 m).G (progS F (codeRemove5 m).Rd) (P0of p (argsRem k) []) =
      some C43.P2.KMapRun.absentL := by
  have : eval H (gAbs5 m) (progS F [m]) (P0of p (argsRem k) []) = false := by
    cases e : eval H (gAbs5 m) (progS F [m]) (P0of p (argsRem k) []) with
    | false => rfl
    | true => exact absurd ((eval_gAbs_iff5 H p k F hK).1 e) hp
  simp only [firstFail, codeRemove5, List.findSome?, LK, L5]
  simp [this]

theorem invoke_remove_present5 (hK : KF5 H m o1 o2 F) (alloc : List Nat) (hp : ∃ x, [.str k, x] ∈ rows F m) :
    invoke (LK H) ⟨F, alloc⟩ p o2 (argsRem k) [] zf =
      .ok ⟨FpOf (LK H) (codeRemove5 m) p (argsRem k) [] zf F, alloc ++ []⟩ [] [] := by
  rw [invoke_core (LK H) (codeRemove5 m) p o2 (argsRem k) [] zf ⟨F, alloc⟩ hK.op2]
  have hd := rem_heads5 H (m := m) p k zf F
  rw [HOf_nil5 _ _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simpa [sealedBy] using hK.s2),
    IOf_nil5 _ _ _ _ _ _ _ (fun f hf => by
      have := dp_sub5 _ _ _ _ _ _ _ hf; rw [insRem_nil5] at this; cases this)]
  unfold BOf VOf
  rw [vetoB_nil5 H hK.guards hd, vetoV_nil5 H hK.guards hd]
  · rw [show (⟨F, alloc⟩ : State Formula Query).F = F from rfl, firstFail_rem_present5 H p k F hK hp]
    simp [core9, wellShaped, argsRem, AVal.matches, tooBig, wCells, dedup, argIdents, AVal.idents, admissible, fresh,
      zsOf, Zof, Tof, mintReqs, codeRemove5, outsOf, C43.Val.srt?, C43.Val.ident?]
  · intro a b b' h1 _
    have := dp_sub5 _ _ _ _ _ _ _ (mem_rows5.1 h1); rw [insRem_nil5] at this; cases this

theorem invoke_remove_absent5 (hK : KF5 H m o1 o2 F) (alloc : List Nat) (hp : ¬ ∃ x, [.str k, x] ∈ rows F m) :
    invoke (LK H) ⟨F, alloc⟩ p o2 (argsRem k) [] zf = .fail C43.P2.KMapRun.absentL := by
  rw [invoke_core (LK H) (codeRemove5 m) p o2 (argsRem k) [] zf ⟨F, alloc⟩ hK.op2]
  rw [show (⟨F, alloc⟩ : State Formula Query).F = F from rfl, firstFail_rem_absent5 H p k F hK hp]
  simp [core9, wellShaped, argsRem, AVal.matches, tooBig, wCells, dedup, argIdents, AVal.idents, codeRemove5,
    C43.Val.srt?, C43.Val.ident?]

end Remove

/-! ## Inversion: admitted invocations of `o₁`, `o₂` -/

theorem wellShaped_of_ok5 {L : Logic5 Formula Query} {σ σ' : State Formula Query} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    wellShaped code args w = true := by
  rw [invoke_core L code p o args w zf σ hop] at h
  cases e : wellShaped code args w
  · rw [e] at h; simp [core9] at h
  · rfl

theorem matches_str {a : AVal} (h : a.matches (.atom .str) = true) : ∃ k, a = .atom (.str k) := by
  cases a with
  | atom v =>
    simp only [AVal.matches, decide_eq_true_eq] at h
    obtain ⟨k, rfl⟩ := srt_str5 h
    exact ⟨k, rfl⟩
  | rel R => simp [AVal.matches] at h

theorem shape_put5 {m : Nat} {args : List AVal} {w : List (Nat × List Val)}
    (h : wellShaped (codePut5 m) args w = true) : (∃ k v, args = argsPut k v) ∧ w = [] := by
  simp only [wellShaped, codePut5, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hz⟩, hw⟩ := h
  refine ⟨?_, ?_⟩
  · match args, hl, hz with
    | [a, b], _, hz =>
      obtain ⟨k, rfl⟩ := matches_str (hz (.atom .str, a) (by simp))
      obtain ⟨v, rfl⟩ := matches_str (hz (.atom .str, b) (by simp))
      exact ⟨k, v, rfl⟩
  · cases w with
    | nil => rfl
    | cons e _ => have := hw e (by simp); simp at this

theorem shape_remove5 {m : Nat} {args : List AVal} {w : List (Nat × List Val)}
    (h : wellShaped (codeRemove5 m) args w = true) : (∃ k, args = argsRem k) ∧ w = [] := by
  simp only [wellShaped, codeRemove5, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hz⟩, hw⟩ := h
  refine ⟨?_, ?_⟩
  · match args, hl, hz with
    | [a], _, hz =>
      obtain ⟨k, rfl⟩ := matches_str (hz (.atom .str, a) (by simp))
      exact ⟨k, rfl⟩
  · cases w with
    | nil => rfl
    | cons e _ => have := hw e (by simp); simp at this

theorem invoke_malformed5 {L : Logic5 Formula Query} {σ : State Formula Query} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : wellShaped code args w = false) :
    invoke L σ p o args w zf = .malformed := by
  rw [invoke_core L code p o args w zf σ hop, h]; rfl

end Quintessence.C5.KM
