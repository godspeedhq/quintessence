import Quintessence.C5.KMapAcc5

/-!
# RC-19 (partial): a state-carrying register — `RegF (· + 1)`'s `step` on C-5's machine

Status: **Machine-checked, partial** (phase 13). Spec: `foundations/candidates/C-5.4.md` §3.3
RC-19, FS-14.

`Kid` (`ThGW5`) accommodates `RegF id` with α constant and the empty program. This module builds
the operational core of a witness with `f ≠ id`: the register is **stored** on a head `m` of sort
`[Int]`, and `τ(step)` (`codeStepR5 m`) deletes `{x : Reg(x)}` and inserts
`{x + 1 : Reg(x)} ∪ {1 : ¬∃x Reg(x)}` (the empty head is `init = {Reg(0)}`).

* C-4.3-level queries `qAllM`, `qIncM`, `qOneM`, `qGetRM` with their symbolic evaluation
  (`mem_qAll`, `mem_qInc`, `mem_qOne`, `mem_qGetR`), lifted to L₅ (`mem_qAll5` … `mem_qGetR5`,
  via `KM.evalQ_tf`);
* the invariant `KR5` and **`invoke_step5`**: on every `KR5` state, every principal, allocator
  choice and `H`, `step` commits with post-state `FpOf …`; **`rows_step5`**, **`regVal_step5`**
  (the stored value goes `z ↦ z + 1`, still a single row), `getR5` (`get()` reads it).

**Missing** (for `AccKFull5`): the template (`Reg` frozen, `step` installed and sealing `Reg`), its
batch run for every `Adm5` allocator, `KR5` over `Steps` (via `frozen_steps` /
`frozen_noninterference`), α and A2–A5, T1/T2, and the Th-NV instance.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! ## C-4.3 level: the queries and their evaluation -/

namespace Quintessence.C5X.RegEval

open Quintessence.C43 hiding Step Steps Reachable

def qAllM (m : Nat) : Query := ⟨[(0, .int)], [.var 0], .rel (.pre m) [.var 0]⟩
def qIncM (m : Nat) : Query := ⟨[(0, .int)], [.add (.var 0) (.const (.int 1))], .rel (.pre m) [.var 0]⟩
def qOneM (m : Nat) : Query := ⟨[], [.const (.int 1)], .neg (.ex 0 .int (.rel (.pre m) [.var 0]))⟩
def qGetRM (m : Nat) : Query :=
  ⟨[(0, .int)], [.var 0], .disj (.rel (.pre m) [.var 0])
    (.conj (.eq (.var 0) (.const (.int 0))) (.neg (.ex 1 .int (.rel (.pre m) [.var 1]))))⟩

theorem domS_int {D : List Val} {N : Nat} {v : Val} : v ∈ domS D N .int ↔ v ∈ D ∧ v.srt? = some .int := by
  simp [domS, List.mem_filter]

theorem srt_int {v : Val} (h : v.srt? = some .int) : ∃ z, v = .int z := by
  cases v <;> simp [Val.srt?] at h ⊢

theorem mem_qAll {m : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qAllM m) S P ↔ ∃ z : Int, [Val.int z] ∈ S (.pre m) ∧ t = [.int z] := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨v, hv, rfl⟩ := C44.Acc.tuples_one.1 ha
    obtain ⟨z, rfl⟩ := srt_int (domS_int.1 hv).2
    simp [qAllM, evalD, atomIn, bindL, setE, evalT] at he
    exact ⟨z, he.2, by simp [qAllM, bindL, setE, evalT]⟩
  · rintro ⟨z, hm, rfl⟩
    refine ⟨[.int z], C44.Acc.tuples_one.2 ⟨.int z, domS_int.2 ⟨?_, rfl⟩, rfl⟩, ?_,
      by simp [qAllM, bindL, setE, evalT], by simp [noBot, Val.isBot]⟩
    · exact C44.Acc.mem_dom_of_row (r := .pre m) (by simp [qAllM, Formula.refs]) hm (by simp) rfl
    · simp [qAllM, evalD, atomIn, bindL, setE, evalT, noBot, Val.isBot, hm]

theorem mem_qInc {m : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qIncM m) S P ↔ ∃ z : Int, [Val.int z] ∈ S (.pre m) ∧ t = [.int (z + 1)] := by
  rw [mem_evalQ]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨v, hv, rfl⟩ := C44.Acc.tuples_one.1 ha
    obtain ⟨z, rfl⟩ := srt_int (domS_int.1 hv).2
    simp [qIncM, evalD, atomIn, bindL, setE, evalT] at he
    exact ⟨z, he.2, by simp [qIncM, bindL, setE, evalT, addV]⟩
  · rintro ⟨z, hm, rfl⟩
    refine ⟨[.int z], C44.Acc.tuples_one.2 ⟨.int z, domS_int.2 ⟨?_, rfl⟩, rfl⟩, ?_,
      by simp [qIncM, bindL, setE, evalT, addV], by simp [noBot, Val.isBot]⟩
    · exact C44.Acc.mem_dom_of_row (r := .pre m) (by simp [qIncM, Formula.refs]) hm (by simp) rfl
    · simp [qIncM, evalD, atomIn, bindL, setE, evalT, noBot, Val.isBot, hm]

theorem ex_row_iff {m : Nat} {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {N : Nat}
    (hr : Ref.pre m ∈ φ.refs) (x : Nat) (env : Nat → Val) :
    (domS (dom φ ts S P) N .int).any (fun v => atomIn [v] (S (.pre m))) = true ↔
      ∃ z : Int, [Val.int z] ∈ S (.pre m) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨z, rfl⟩ := srt_int (domS_int.1 hv).2
    simp [atomIn] at he
    exact ⟨z, he.2⟩
  · rintro ⟨z, hz⟩
    refine ⟨.int z, domS_int.2 ⟨C44.Acc.mem_dom_of_row hr hz (by simp) rfl, rfl⟩, ?_⟩
    simp [atomIn, noBot, Val.isBot, hz]

theorem mem_qOne {m : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qOneM m) S P ↔ t = [.int 1] ∧ ¬ ∃ z : Int, [Val.int z] ∈ S (.pre m) := by
  rw [mem_evalQ]
  have hx := ex_row_iff (φ := (qOneM m).φ) (ts := (qOneM m).out) (S := S) (P := P)
    (N := numBound (dom (qOneM m).φ (qOneM m).out S P) (qOneM m).φ) (m := m) (by simp [qOneM, Formula.refs]) 0 env0
  have hev : ∀ a : List Val, evalD (dom (qOneM m).φ (qOneM m).out S P)
      (numBound (dom (qOneM m).φ (qOneM m).out S P) (qOneM m).φ) S P (qOneM m).φ (bindL env0 [] a) ρ0 =
      !((domS (dom (qOneM m).φ (qOneM m).out S P) (numBound (dom (qOneM m).φ (qOneM m).out S P) (qOneM m).φ)
        Srt.int).any fun v => atomIn [v] (S (Ref.pre m))) := by
    intro a
    show (!(domS _ _ Srt.int).any (fun v => atomIn [setE (bindL env0 [] a) 0 v 0] (S (Ref.pre m)))) = _
    simp only [setE, ↓reduceIte]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    have ha' : a = [] := by simpa [qOneM, tuples] using ha
    subst ha'
    refine ⟨by simp [qOneM, evalT], fun h => ?_⟩
    have h2 := hx.2 h
    have he' := he
    rw [show (qOneM m).xs.map Prod.fst = [] from rfl, hev, h2] at he'
    simp at he'
  · rintro ⟨rfl, hn⟩
    refine ⟨[], by simp [qOneM, tuples], ?_, by simp [qOneM, evalT], by simp [noBot, Val.isBot]⟩
    rw [show (qOneM m).xs.map Prod.fst = [] from rfl, hev]
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.2 (fun h => hn (hx.1 h))

theorem mem_dom_const {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {v : Val}
    (hv : v ∈ φ.consts) (hok : domOK v = true) : v ∈ dom φ ts S P := by
  unfold dom
  rw [mem_dedup, List.mem_filter]
  exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hv)), hok⟩

theorem mem_qGetR {m : Nat} {S : Struct} {P : Params} {t : List Val} :
    t ∈ evalQ (qGetRM m) S P ↔ ∃ z : Int, t = [.int z] ∧
      ([Val.int z] ∈ S (.pre m) ∨ (z = 0 ∧ ¬ ∃ w : Int, [Val.int w] ∈ S (.pre m))) := by
  rw [mem_evalQ]
  have hx := ex_row_iff (φ := (qGetRM m).φ) (ts := (qGetRM m).out) (S := S) (P := P)
    (N := numBound (dom (qGetRM m).φ (qGetRM m).out S P) (qGetRM m).φ) (m := m) (by simp [qGetRM, Formula.refs]) 0 env0
  have hev : ∀ v : Val, evalD (dom (qGetRM m).φ (qGetRM m).out S P)
      (numBound (dom (qGetRM m).φ (qGetRM m).out S P) (qGetRM m).φ) S P (qGetRM m).φ (bindL env0 [0] [v]) ρ0 =
      (atomIn [v] (S (.pre m)) || (!v.isBot && decide (v = .int 0) &&
        !((domS (dom (qGetRM m).φ (qGetRM m).out S P) (numBound (dom (qGetRM m).φ (qGetRM m).out S P) (qGetRM m).φ)
          Srt.int).any fun v => atomIn [v] (S (Ref.pre m))))) := by
    intro v
    show (atomIn [bindL env0 [0] [v] 0] (S (Ref.pre m)) ||
      ((!(bindL env0 [0] [v] 0).isBot && !(Val.int 0).isBot && decide (bindL env0 [0] [v] 0 = Val.int 0)) &&
        !(domS _ _ Srt.int).any (fun w => atomIn [setE (bindL env0 [0] [v]) 1 w 1] (S (Ref.pre m))))) = _
    simp only [setE, ↓reduceIte, bindL, Val.isBot, Bool.not_false, Bool.and_true]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨v, hv, rfl⟩ := C44.Acc.tuples_one.1 ha
    obtain ⟨z, rfl⟩ := srt_int (domS_int.1 hv).2
    rw [show (qGetRM m).xs.map Prod.fst = [0] from rfl, hev] at he
    refine ⟨z, by simp [qGetRM, bindL, setE, evalT], ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at he
    rcases he with h | ⟨⟨_, hz⟩, hn'⟩
    · simp [atomIn] at h; exact Or.inl h.2
    · refine Or.inr ⟨by simpa using hz, fun h => ?_⟩
      rw [hx.2 h] at hn'; cases hn'
  · rintro ⟨z, rfl, h⟩
    have hD : Val.int z ∈ dom (qGetRM m).φ (qGetRM m).out S P := by
      rcases h with h | ⟨rfl, _⟩
      · exact C44.Acc.mem_dom_of_row (r := .pre m) (by simp [qGetRM, Formula.refs]) h (by simp) rfl
      · exact mem_dom_const (by simp [qGetRM, Formula.consts, Term.consts]) rfl
    refine ⟨[.int z], C44.Acc.tuples_one.2 ⟨.int z, domS_int.2 ⟨hD, rfl⟩, rfl⟩, ?_,
      by simp [qGetRM, bindL, setE, evalT], by simp [noBot, Val.isBot]⟩
    rw [show (qGetRM m).xs.map Prod.fst = [0] from rfl, hev]
    rcases h with h | ⟨rfl, hn⟩
    · simp [atomIn, noBot, Val.isBot, h]
    · have : ((domS (dom (qGetRM m).φ (qGetRM m).out S P) (numBound (dom (qGetRM m).φ (qGetRM m).out S P) (qGetRM m).φ)
          Srt.int).any fun v => atomIn [v] (S (Ref.pre m))) = false := Bool.eq_false_iff.2 (fun h => hn (hx.1 h))
      simp [this, Val.isBot]

end Quintessence.C5X.RegEval

/-! ## C-5: the code `step` and its symbolic invocation -/

namespace Quintessence.C5.Reg

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq SELF mem_dedup)
open Quintessence.C5.KM (LK evalQ_tf dmdp_sub5 dp_sub5 HOf_nil5 IOf_nil5)
open Quintessence.C5X.RegEval

def qAll5 (m : Nat) : Query := Query.up (qAllM m)
def qInc5 (m : Nat) : Query := Query.up (qIncM m)
def qOne5 (m : Nat) : Query := Query.up (qOneM m)
def qGetR5 (m : Nat) : Query := Query.up (qGetRM m)

/-- `τ(step)`: `Dl = {x : Reg(x)}`, `In = {x + 1 : Reg(x)} ∪ {1 : ¬∃x Reg(x)}`. -/
def codeStepR5 (m : Nat) : Code Formula Query :=
  { Asig := [], W := [m], Rd := [m], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(m, qAll5 m)], In := [(m, qInc5 m), (m, qOne5 m)], Out := [] }

section Ev
variable (H : Str → Str) {m : Nat} {S : Struct} {P : Params} (hP : ∀ a ∈ P.args, a.isAtom = true) {t : List Val}
include hP

theorem mem_qAll5 : t ∈ evalQ H (qAll5 m) S P ↔ ∃ z : Int, [Val.int z] ∈ S (.pre m) ∧ t = [.int z] := by
  rw [qAll5, evalQ_tf H rfl S hP]; exact mem_qAll
theorem mem_qInc5 : t ∈ evalQ H (qInc5 m) S P ↔ ∃ z : Int, [Val.int z] ∈ S (.pre m) ∧ t = [.int (z + 1)] := by
  rw [qInc5, evalQ_tf H rfl S hP]; exact mem_qInc
theorem mem_qOne5 : t ∈ evalQ H (qOne5 m) S P ↔ t = [.int 1] ∧ ¬ ∃ z : Int, [Val.int z] ∈ S (.pre m) := by
  rw [qOne5, evalQ_tf H rfl S hP]; exact mem_qOne
theorem mem_qGetR5 : t ∈ evalQ H (qGetR5 m) S P ↔ ∃ z : Int, t = [.int z] ∧
    ([Val.int z] ∈ S (.pre m) ∨ (z = 0 ∧ ¬ ∃ w : Int, [Val.int w] ∈ S (.pre m))) := by
  rw [qGetR5, evalQ_tf H rfl S hP]; exact mem_qGetR

end Ev

/-- The register invariant: the code is installed under `o`, `m` is sealed by `o`, the head holds
at most one value, all `Int`, and no guard's constraint scope contains `m`. -/
structure KR5 (H : Str → Str) (m o : Nat) (F : List (Fact Formula Query)) : Prop where
  op : findOp F o = some (codeStepR5 m)
  sl : Fact.seal m o ∈ F
  typed : ∀ t ∈ rows F m, ∃ z : Int, t = [Val.int z]
  single : ∀ t ∈ rows F m, ∀ t' ∈ rows F m, t = t'
  noGuard : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∉ scope (LK H) κ

section Step
variable (H : Str → Str) {m : Nat} (p : Nat) (zf : Nat × List Val → Nat) (F : List (Fact Formula Query))

theorem hP1 : ∀ a ∈ (P1of (LK H) (codeStepR5 m) p ([] : List AVal) [] zf F).args, a.isAtom = true := by
  intro a ha; simp [P1of, P0of] at ha

theorem progS_m : progS F (codeStepR5 m).Rd (.pre m) = rows F m := by simp [progS, codeStepR5]

theorem mem_delStep5 {f : Fact Formula Query} : f ∈ delOf (LK H) (codeStepR5 m) p [] [] zf F ↔
    ∃ z : Int, [Val.int z] ∈ rows F m ∧ f = .user m [.int z] := by
  unfold delOf
  rw [G.mem_deltaFacts]
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codeStepR5, List.mem_singleton] at he; subst he
    obtain ⟨z, hz, rfl⟩ := (mem_qAll5 H (hP1 H (m := m) p zf F)).1 hvs
    exact ⟨z, by rwa [progS_m] at hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(m, qAll5 m), by simp [codeStepR5], by simp [codeStepR5], by simp [codeStepR5], [.int z],
      (mem_qAll5 H (hP1 H (m := m) p zf F)).2 ⟨z, by rwa [progS_m], rfl⟩, rfl⟩

theorem mem_insStep5 {f : Fact Formula Query} : f ∈ insOf (LK H) (codeStepR5 m) p [] [] zf F ↔
    (∃ z : Int, [Val.int z] ∈ rows F m ∧ f = .user m [.int (z + 1)]) ∨
      ((¬ ∃ z : Int, [Val.int z] ∈ rows F m) ∧ f = .user m [.int 1]) := by
  unfold insOf
  rw [G.mem_deltaFacts]
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    have he' : e = (m, qInc5 m) ∨ e = (m, qOne5 m) := by
      change e ∈ [(m, qInc5 m), (m, qOne5 m)] at he
      rcases List.mem_cons.1 he with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.1 h)
    rcases he' with rfl | rfl
    · obtain ⟨z, hz, rfl⟩ := (mem_qInc5 H (hP1 H (m := m) p zf F)).1 hvs
      exact Or.inl ⟨z, by rwa [progS_m] at hz, rfl⟩
    · obtain ⟨rfl, hn⟩ := (mem_qOne5 H (hP1 H (m := m) p zf F)).1 hvs
      exact Or.inr ⟨by rwa [progS_m] at hn, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨hn, rfl⟩)
    · have hv : [Val.int (z + 1)] ∈ (LK H).evalQ (qInc5 m) (progS F (codeStepR5 m).Rd)
          (P1of (LK H) (codeStepR5 m) p [] [] zf F) := by
        have hz' : [Val.int z] ∈ progS F (codeStepR5 m).Rd (.pre m) := by rw [progS_m]; exact hz
        have h1 := (mem_qInc5 (S := progS F (codeStepR5 m).Rd) (t := [Val.int (z + 1)]) (m := m) H
          (hP1 H (m := m) p zf F)).2 ⟨z, hz', rfl⟩
        exact h1
      exact ⟨(m, qInc5 m), List.mem_cons_self .., List.mem_singleton_self _, List.mem_singleton_self _, _, hv, rfl⟩
    · have hv : [Val.int 1] ∈ (LK H).evalQ (qOne5 m) (progS F (codeStepR5 m).Rd)
          (P1of (LK H) (codeStepR5 m) p [] [] zf F) := by
        have hn' : ¬ ∃ z : Int, [Val.int z] ∈ progS F (codeStepR5 m).Rd (.pre m) := by rw [progS_m]; exact hn
        have h1 := (mem_qOne5 (S := progS F (codeStepR5 m).Rd) (t := [Val.int 1]) (m := m) H
          (hP1 H (m := m) p zf F)).2 ⟨rfl, hn'⟩
        exact h1
      exact ⟨(m, qOne5 m), List.mem_cons_of_mem _ (List.mem_singleton_self _), List.mem_singleton_self _,
        List.mem_singleton_self _, _, hv, rfl⟩

theorem step_heads5 (f : Fact Formula Query)
    (hf : f ∈ dmOf (LK H) (codeStepR5 m) p [] [] zf F ++ dpOf (LK H) (codeStepR5 m) p [] [] zf F) :
    f.head = m := by
  rcases dmdp_sub5 _ _ _ _ _ _ _ hf with h | h
  · obtain ⟨_, _, rfl⟩ := (mem_delStep5 H p zf F).1 h; rfl
  · rcases (mem_insStep5 H p zf F).1 h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem trig_nil5 {F dm dp : List (Fact Formula Query)}
    (hg : ∀ c q g κ, Fact.guard c q g κ ∈ F → m ∉ scope (LK H) κ)
    (hd : ∀ f ∈ dm ++ dp, f.head = m) : trig (LK H) F dm dp = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨q, hm, ht⟩ := G.mem_trig.1 hx
  obtain ⟨f, hf, hsc⟩ := List.any_eq_true.1 ht
  rw [hd f hf] at hsc
  exact hg _ _ _ _ hm (by simpa using hsc)

/-- **`step` on every `KR5` state** (every principal, every allocator choice). -/
theorem invoke_step5 (hK : KR5 H m o F) (alloc : List Nat) :
    invoke (LK H) ⟨F, alloc⟩ p o [] [] zf =
      .ok ⟨FpOf (LK H) (codeStepR5 m) p [] [] zf F, alloc ++ []⟩ [] [] := by
  rw [invoke_core (LK H) (codeStepR5 m) p o [] [] zf ⟨F, alloc⟩ hK.op]
  have hd := step_heads5 H (m := m) p zf F
  rw [HOf_nil5 _ _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simpa [sealedBy] using hK.sl),
    IOf_nil5 _ _ _ _ _ _ _ (fun f hf => by
      rcases (mem_insStep5 H p zf F).1 (dp_sub5 _ _ _ _ _ _ _ hf) with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl)]
  unfold BOf VOf vetoB vetoV
  rw [trig_nil5 H hK.noGuard hd]
  simp [core9, wellShaped, tooBig, wCells, dedup, argIdents, firstFail,
    admissible, fresh, zsOf, Zof, Tof, mintReqs, codeStepR5, outsOf]

/-- `F|m` stores the register value `z` (`init = {Reg(0)}` read off an empty head). -/
def RegVal (F : List (Fact Formula Query)) (m : Nat) (z : Int) : Prop :=
  (∀ t ∈ rows F m, t = [Val.int z]) ∧ (z ≠ 0 → [Val.int z] ∈ rows F m)

/-- **The post-state of `step`** on the head: `{x + 1 : Reg(x)} ∪ {1 : F|m = ∅}`. -/
theorem rows_step5 (hK : KR5 H m o F) (t : List Val) :
    t ∈ rows (FpOf (LK H) (codeStepR5 m) p [] [] zf F) m ↔
      (∃ z : Int, [Val.int z] ∈ rows F m ∧ t = [.int (z + 1)]) ∨
        ((¬ ∃ z : Int, [Val.int z] ∈ rows F m) ∧ t = [.int 1]) := by
  rw [mem_rows5]
  unfold FpOf
  rw [G.mem_applyΔ, mem_insStep5, mem_delStep5]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨z, hz, he⟩ | ⟨hn, he⟩)
    · obtain ⟨z, rfl⟩ := hK.typed _ (mem_rows5.2 h1)
      exact absurd ⟨z, mem_rows5.2 h1, rfl⟩ h2
    · injection he with _ he; exact Or.inl ⟨z, hz, he⟩
    · injection he with _ he; exact Or.inr ⟨hn, he⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨hn, rfl⟩)
    · exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inr (Or.inr ⟨hn, rfl⟩)

/-- **`step` adds one to the stored register** (`RegF (· + 1)`'s `step`, on the head). -/
theorem regVal_step5 (hK : KR5 H m o F) {z : Int} (hz : RegVal F m z) :
    RegVal (FpOf (LK H) (codeStepR5 m) p [] [] zf F) m (z + 1) ∧
      ∀ t ∈ rows (FpOf (LK H) (codeStepR5 m) p [] [] zf F) m,
        ∀ t' ∈ rows (FpOf (LK H) (codeStepR5 m) p [] [] zf F) m, t = t' := by
  have key : ∀ t, t ∈ rows (FpOf (LK H) (codeStepR5 m) p [] [] zf F) m ↔ t = [.int (z + 1)] := by
    intro t
    rw [rows_step5 H p zf F hK]
    by_cases hx : ∃ w : Int, [Val.int w] ∈ rows F m
    · obtain ⟨w, hw⟩ := hx
      have e := hz.1 _ hw
      simp only [List.cons.injEq, Val.int.injEq, and_true] at e
      subst e
      constructor
      · rintro (⟨w', hw', rfl⟩ | ⟨hn, _⟩)
        · have e := hz.1 _ hw'
          simp only [List.cons.injEq, Val.int.injEq, and_true] at e
          rw [e]
        · exact absurd ⟨w, hw⟩ hn
      · rintro rfl; exact Or.inl ⟨w, hw, rfl⟩
    · have h0 : z = 0 := Classical.byContradiction fun h => hx ⟨z, hz.2 h⟩
      subst h0
      constructor
      · rintro (⟨w', hw', _⟩ | ⟨_, rfl⟩)
        · exact absurd ⟨w', hw'⟩ hx
        · rfl
      · rintro rfl; exact Or.inr ⟨hx, rfl⟩
  refine ⟨⟨fun t ht => (key t).1 ht, fun _ => (key _).2 rfl⟩, fun t ht t' ht' => ?_⟩
  rw [(key t).1 ht, (key t').1 ht']

/-- `get()` on a stored register: the observer `qGetR` answers `{(z)}`. -/
theorem getR5 {S : Struct} {P : Params} (hP : ∀ a ∈ P.args, a.isAtom = true) {z : Int}
    (hz : ∀ t, t ∈ S (.pre m) → t = [Val.int z]) (hz0 : z ≠ 0 → [Val.int z] ∈ S (.pre m)) (t : List Val) :
    t ∈ evalQ H (qGetR5 m) S P ↔ t = [.int z] := by
  rw [mem_qGetR5 H hP]
  constructor
  · rintro ⟨w, rfl, h | ⟨rfl, hn⟩⟩
    · exact hz _ h
    · by_cases h0 : z = 0
      · rw [h0]
      · exact absurd ⟨z, hz0 h0⟩ hn
  · rintro rfl
    by_cases h0 : z = 0
    · by_cases hx : ∃ w : Int, [Val.int w] ∈ S (.pre m)
      · obtain ⟨w, hw⟩ := hx
        have e := hz _ hw
        simp only [List.cons.injEq, Val.int.injEq, and_true] at e
        subst e
        exact ⟨w, rfl, Or.inl hw⟩
      · exact ⟨z, rfl, Or.inr ⟨h0, hx⟩⟩
    · exact ⟨z, rfl, Or.inl (hz0 h0)⟩

end Step

end Quintessence.C5.Reg
