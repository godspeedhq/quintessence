import Quintessence.C6.NcQS6

/-!
# C6-K3 (positive half), piece 1b: `K_map`'s codes on Core6 — symbolic `invoke` on every state

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3) §3.3 RC-22/RC-23,
Δ-K3. C-5 originals: `C5/KMap5.lean`, `C5/KMapAcc5.lean` (`inv_effect5`, `rows_put5`, …), which are
stated for C-5's own facts. Here the state is an **arbitrary Core6 state** (any L₆ formulas and
queries in it, written by any principal), so the C-5 lemmas cannot be transferred by the
embedding; they are re-proved. The evaluation steps go through the **row projection**
`projF F m = rows(F, m) ↦ m(…)`: `put`/`remove` read only `progS F [m]`, which the projection keeps,
and their queries are embedded C-5 queries (`mor56.evalQ`), so C-5's symbolic lemmas
(`mem_delPut5`, `mem_insPut5`, `mem_delRem5`) apply to the projection.

* `KF6` — `K_map`'s state invariant on Core6 facts: `OP(o₁) = code_put`, `OP(o₂) = code_remove`,
  both seals, typed rows, and every guard whose scope meets `Map` is `K`'s own `T_KV` guard `c`.
* `mem_put6`, `mem_remove6`, `rows_put6`, `rows_remove6` — the post-states of `put`/`remove`;
* **`invoke_put6`**, **`invoke_remove_present6`**, `invoke_remove_absent6` — every `KF6` state,
  every principal, every allocator choice;
* **`inv_effect6`** — every admitted invocation on a `KF6` state is `put(k, v)` by `o₁`,
  `remove(k)` of a present key by `o₂`, or leaves `Map`'s rows unchanged.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq SELF mem_dedup)
open Quintessence.C5
open Quintessence.C5.KM (codePut5 codeRemove5 TKV5 gAbs5 qDl5 qIn5 argsPut argsRem mem_delPut5 mem_insPut5
  mem_delRem5 insRem_nil5 eval_TKV5_of eval_gAbs5 srt_str5 matches_str)

/-! ## The codes on Core6 -/

def codePut6 (H : Str → Str) (m : Nat) : Code Formula6 Query6 := (M6 H).codeUp (codePut5 m)
def codeRemove6 (H : Str → Str) (m : Nat) : Code Formula6 Query6 := (M6 H).codeUp (codeRemove5 m)
def TKV6 (m : Nat) : Formula6 := Formula6.up (TKV5 m)

/-- **`K_map`'s state invariant on Core6 facts.** -/
structure KF6 (H : Str → Str) (m o1 o2 c : Nat) (F : List (Fact Formula6 Query6)) : Prop where
  op1 : findOp F o1 = some (codePut6 H m)
  op2 : findOp F o2 = some (codeRemove6 H m)
  s1 : Fact.seal m o1 ∈ F
  s2 : Fact.seal m o2 ∈ F
  typed : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]
  guards : ∀ c' q g κ, Fact.guard c' q g κ ∈ F → m ∈ scope (L6K H) κ →
    c' = c ∧ q = C44.Acc.pK ∧ g = SELF ∧ κ = TKV6 m

/-! ## Generic facts about `FpOf`, `dmOf`, `dpOf` (every logic) -/

section Gen
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] (L : Logic5 Fm Qm) (code : Code Fm Qm)
  (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
  (F : List (Fact Fm Qm))

theorem dmdp_sub {f : Fact Fm Qm} (h : f ∈ dmOf L code p args w zf F ++ dpOf L code p args w zf F) :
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

theorem dp_sub {f : Fact Fm Qm} (h : f ∈ dpOf L code p args w zf F) : f ∈ insOf L code p args w zf F := by
  simp only [dpOf, FpOf, List.mem_filter, G.mem_applyΔ, decide_eq_true_eq] at h
  rcases h with ⟨⟨hf, _⟩ | hi, hn⟩
  · exact absurd hf hn
  · exact hi

theorem HOf_nil (hh : ∀ f ∈ dmOf L code p args w zf F ++ dpOf L code p args w zf F, sealedBy F f.head o = true) :
    HOf L code p o args w zf F = [] := by
  unfold HOf
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro h hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hm
    simp [hh f hf]

theorem IOf_nil (hh : ∀ f ∈ dpOf L code p args w zf F, f.vals = []) : IOf L code p args w zf F = [] := by
  unfold IOf
  rw [List.flatMap_eq_nil_iff.2 hh]; rfl

end Gen

/-! ## The row projection -/

section Proj
variable (H : Str → Str)

/-- The C-5 facts carrying exactly the rows of `m`. -/
def projF (F : List (Fact Formula6 Query6)) (m : Nat) : List (Fact Formula Query) :=
  (rows F m).map (Fact.user m)

theorem rows_map_user (m : Nat) : ∀ l : List (List Val),
    rows ((l.map (Fact.user m)) : List (Fact Formula Query)) m = l
  | [] => rfl
  | t :: l => by
    have ih := rows_map_user m l
    unfold rows at ih ⊢
    simp [ih]

theorem rows_projF (F : List (Fact Formula6 Query6)) (m : Nat) : rows (projF F m) m = rows F m :=
  rows_map_user m _

theorem progS_projF (F : List (Fact Formula6 Query6)) (m : Nat) : progS (projF F m) [m] = progS F [m] := by
  funext r
  cases r with
  | pre h =>
    simp only [progS, List.mem_singleton]
    split
    · next he => subst he; exact rows_projF F h
    · rfl
  | _ => rfl

variable {m : Nat} (p : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
  (F : List (Fact Formula6 Query6))

theorem delOf_put6 : delOf (L6K H) (codePut6 H m) p args w zf F =
    (delOf (KM.LK H) (codePut5 m) p args w zf (projF F m)).map (M6 H).factUp := by
  unfold delOf
  show deltaFacts (L6K H) ((M6 H).codeUp (codePut5 m)) ((codePut5 m).Dl.map (fun d => (d.1, (M6 H).uQ d.2)))
    (progS F [m]) _ = _
  rw [(M6 H).deltaFacts_up]
  show List.map _ (deltaFacts _ _ _ (progS F [m]) _) = List.map _ (deltaFacts _ _ _ (progS (projF F m) [m]) _)
  rw [progS_projF]; rfl

theorem insOf_put6 : insOf (L6K H) (codePut6 H m) p args w zf F =
    (insOf (KM.LK H) (codePut5 m) p args w zf (projF F m)).map (M6 H).factUp := by
  unfold insOf
  show deltaFacts (L6K H) ((M6 H).codeUp (codePut5 m)) ((codePut5 m).In.map (fun d => (d.1, (M6 H).uQ d.2)))
    (progS F [m]) _ = _
  rw [(M6 H).deltaFacts_up]
  show List.map _ (deltaFacts _ _ _ (progS F [m]) _) = List.map _ (deltaFacts _ _ _ (progS (projF F m) [m]) _)
  rw [progS_projF]; rfl

theorem delOf_rem6 : delOf (L6K H) (codeRemove6 H m) p args w zf F =
    (delOf (KM.LK H) (codeRemove5 m) p args w zf (projF F m)).map (M6 H).factUp := by
  unfold delOf
  show deltaFacts (L6K H) ((M6 H).codeUp (codeRemove5 m)) ((codeRemove5 m).Dl.map (fun d => (d.1, (M6 H).uQ d.2)))
    (progS F [m]) _ = _
  rw [(M6 H).deltaFacts_up]
  show List.map _ (deltaFacts _ _ _ (progS F [m]) _) = List.map _ (deltaFacts _ _ _ (progS (projF F m) [m]) _)
  rw [progS_projF]; rfl

theorem insOf_rem6 : insOf (L6K H) (codeRemove6 H m) p args w zf F = [] := rfl

end Proj

/-! ## `put` and `remove` on every Core6 state -/

section PutRem
variable (H : Str → Str) {m : Nat} (p : Nat) (zf : Nat × List Val → Nat) (F : List (Fact Formula6 Query6))

theorem mem_map_user {l : List (Fact Formula Query)} {h : Nat} {t : List Val} :
    Fact.user h t ∈ l.map (M6 H).factUp ↔ Fact.user h t ∈ l := by
  constructor
  · intro hm
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hm
    cases g <;> simp [Mor.factUp] at he
    obtain ⟨rfl, rfl⟩ := he; exact hg
  · intro hm; exact List.mem_map.2 ⟨_, hm, rfl⟩

theorem mem_delPut6 (k v : Str) {f : Fact Formula6 Query6} :
    f ∈ delOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F ↔
      ∃ x, x.srt? = some .str ∧ [.str k, x] ∈ rows F m ∧ f = .user m [.str k, x] := by
  rw [delOf_put6, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, hx, hm, rfl⟩ := (mem_delPut5 H p k v zf (projF F m)).1 hg
    exact ⟨x, hx, by rwa [rows_projF] at hm, rfl⟩
  · rintro ⟨x, hx, hm, rfl⟩
    exact ⟨_, (mem_delPut5 H p k v zf (projF F m)).2 ⟨x, hx, by rwa [rows_projF], rfl⟩, rfl⟩

theorem mem_insPut6 (k v : Str) {f : Fact Formula6 Query6} :
    f ∈ insOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F ↔ f = .user m [.str k, .str v] := by
  rw [insOf_put6, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [(mem_insPut5 H p k v zf (projF F m)).1 hg]; rfl
  · rintro rfl
    exact ⟨_, (mem_insPut5 H p k v zf (projF F m)).2 rfl, rfl⟩

theorem mem_delRem6 (k : Str) {f : Fact Formula6 Query6} :
    f ∈ delOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf F ↔
      ∃ x, x.srt? = some .str ∧ [.str k, x] ∈ rows F m ∧ f = .user m [.str k, x] := by
  rw [delOf_rem6, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, hx, hm, rfl⟩ := (mem_delRem5 H p k zf (projF F m)).1 hg
    exact ⟨x, hx, by rwa [rows_projF] at hm, rfl⟩
  · rintro ⟨x, hx, hm, rfl⟩
    exact ⟨_, (mem_delRem5 H p k zf (projF F m)).2 ⟨x, hx, by rwa [rows_projF], rfl⟩, rfl⟩

variable {F}

/-- **The post-state of `put(k, v)`** on every Core6 state with typed rows. -/
theorem mem_put6 (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]) (k v : Str) {f : Fact Formula6 Query6} :
    f ∈ FpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F ↔
      (f ∈ F ∧ ¬ ∃ x, f = .user m [.str k, x]) ∨ f = .user m [.str k, .str v] := by
  unfold FpOf
  rw [G.mem_applyΔ, mem_insPut6]
  constructor
  · rintro (⟨hf, hd⟩ | h)
    · refine Or.inl ⟨hf, ?_⟩
      rintro ⟨x, rfl⟩
      obtain ⟨a, b, he⟩ := hT _ (mem_rows5.2 hf)
      simp only [List.cons.injEq] at he
      obtain ⟨_, rfl, _⟩ := he
      exact hd ((mem_delPut6 H p zf F k v).2 ⟨.str b, rfl, mem_rows5.2 hf, rfl⟩)
    · exact Or.inr h
  · rintro (⟨hf, hn⟩ | h)
    · refine Or.inl ⟨hf, fun hd => hn ?_⟩
      obtain ⟨x, _, _, rfl⟩ := (mem_delPut6 H p zf F k v).1 hd
      exact ⟨x, rfl⟩
    · exact Or.inr h

/-- **The post-state of `remove(k)`** on every Core6 state with typed rows. -/
theorem mem_remove6 (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]) (k : Str) {f : Fact Formula6 Query6} :
    f ∈ FpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf F ↔ f ∈ F ∧ ¬ ∃ x, f = .user m [.str k, x] := by
  unfold FpOf
  rw [G.mem_applyΔ, insOf_rem6]
  simp only [List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hf, hd⟩
    refine ⟨hf, ?_⟩
    rintro ⟨x, rfl⟩
    apply hd
    obtain ⟨a, b, he⟩ := hT _ (mem_rows5.2 hf)
    simp only [List.cons.injEq] at he
    obtain ⟨_, rfl, _⟩ := he
    exact (mem_delRem6 H p zf F k).2 ⟨.str b, rfl, mem_rows5.2 hf, rfl⟩
  · rintro ⟨hf, hn⟩
    refine ⟨hf, fun hd => hn ?_⟩
    obtain ⟨x, _, _, rfl⟩ := (mem_delRem6 H p zf F k).1 hd
    exact ⟨x, rfl⟩

theorem rows_put6 (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]) (k v : Str) (t : List Val) :
    t ∈ rows (FpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F) m ↔
      (t ∈ rows F m ∧ t.head? ≠ some (.str k)) ∨ t = [.str k, .str v] := by
  rw [mem_rows5, mem_put6 H p zf hT k v, mem_rows5]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · refine Or.inl ⟨h1, ?_⟩
      obtain ⟨a, b, rfl⟩ := hT _ (mem_rows5.2 h1)
      intro hh
      simp at hh; subst hh
      exact h2 ⟨.str b, rfl⟩
    · simp at h; exact Or.inr h
  · rintro (⟨h1, h2⟩ | rfl)
    · refine Or.inl ⟨h1, ?_⟩
      rintro ⟨x, hx⟩
      simp at hx; subst hx; simp at h2
    · exact Or.inr rfl

theorem rows_remove6 (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]) (k : Str) (t : List Val) :
    t ∈ rows (FpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf F) m ↔ t ∈ rows F m ∧ t.head? ≠ some (.str k) := by
  rw [mem_rows5, mem_remove6 H p zf hT k, mem_rows5]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨a, b, rfl⟩ := hT _ (mem_rows5.2 h1)
    intro hh
    simp at hh; subst hh
    exact h2 ⟨.str b, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨x, hx⟩
    simp at hx; subst hx; simp at h2

variable (F)

theorem put_heads6 (k v : Str) (f : Fact Formula6 Query6)
    (hf : f ∈ dmOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F ++ dpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F) :
    f.head = m := by
  rcases dmdp_sub _ _ _ _ _ _ _ hf with h | h
  · obtain ⟨_, _, _, rfl⟩ := (mem_delPut6 H p zf F k v).1 h; rfl
  · rw [(mem_insPut6 H p zf F k v).1 h]; rfl

theorem rem_heads6 (k : Str) (f : Fact Formula6 Query6)
    (hf : f ∈ dmOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf F ++ dpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf F) :
    f.head = m := by
  rcases dmdp_sub _ _ _ _ _ _ _ hf with h | h
  · obtain ⟨_, _, _, rfl⟩ := (mem_delRem6 H p zf F k).1 h; rfl
  · rw [insOf_rem6] at h; cases h

end PutRem

/-! ## Vetoes -/

section Veto
variable (H : Str → Str)

theorem scope_TKV6 (m : Nat) : scope (L6K H) (TKV6 m) = scope (KM.LK H) (TKV5 m) :=
  show scope (L6K H) ((M6 H).uF (TKV5 m)) = _ from (M6 H).scope_up _

theorem trig_self6 {m c : Nat} {F dm dp : List (Fact Formula6 Query6)}
    (hg : ∀ c' q g κ, Fact.guard c' q g κ ∈ F → m ∈ scope (L6K H) κ → c' = c ∧ q = C44.Acc.pK ∧ g = SELF ∧ κ = TKV6 m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m) : ∀ x ∈ trig (L6K H) F dm dp, x.1 = c ∧ x.2.1 = SELF ∧ x.2.2 = TKV6 m := by
  intro x hx
  obtain ⟨q, hm, ht⟩ := G.mem_trig.1 hx
  obtain ⟨f, hf, hsc⟩ := List.any_eq_true.1 ht
  rw [hd f hf] at hsc
  obtain ⟨h1, -, h2, h3⟩ := hg _ _ _ _ hm (by simpa using hsc)
  exact ⟨h1, h2, h3⟩

theorem vetoB_nil6 {m c : Nat} {F F' dm dp : List (Fact Formula6 Query6)} {p o : Nat}
    (hg : ∀ c' q g κ, Fact.guard c' q g κ ∈ F → m ∈ scope (L6K H) κ → c' = c ∧ q = C44.Acc.pK ∧ g = SELF ∧ κ = TKV6 m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m) : vetoB (L6K H) F F' dm dp p o = [] := by
  unfold vetoB
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro x hx
    simp [budgetHit, (trig_self6 H hg hd x hx).2.1]

theorem eval_TKV6_of {m : Nat} {S : Struct} {P : Params} (hP : ∀ a ∈ P.args, a.isAtom = true)
    (h : ∀ a b b', [a, b] ∈ S (.ins m) → [a, b'] ∈ S (.post m) → b = b') : (L6K H).eval (TKV6 m) S P = true := by
  rw [show TKV6 m = (M6 H).uF (TKV5 m) from rfl, (M6 H).eval]; exact eval_TKV5_of H hP h

theorem vetoV_nil6 {m c : Nat} {F F' dm dp : List (Fact Formula6 Query6)} {p o : Nat}
    (hg : ∀ c' q g κ, Fact.guard c' q g κ ∈ F → m ∈ scope (L6K H) κ → c' = c ∧ q = C44.Acc.pK ∧ g = SELF ∧ κ = TKV6 m)
    (hd : ∀ f ∈ dm ++ dp, f.head = m)
    (hT : ∀ a b b', [a, b] ∈ rows dp m → [a, b'] ∈ rows F' m → b = b') : vetoV (L6K H) F F' dm dp p o = [] := by
  unfold vetoV
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro x hx
    obtain ⟨-, h1, h2⟩ := trig_self6 H hg hd x hx
    rw [h2]
    have : (L6K H).eval (TKV6 m) (conS F F' dm dp) (conParams p o) = true :=
      eval_TKV6_of H (by simp [conParams]) hT
    simp [violHit, budgetHit, h1, this]

end Veto

/-! ## `invoke` of `put` and `remove` -/

section Invoke
variable (H : Str → Str) {m o1 o2 c : Nat} (p : Nat) (zf : Nat × List Val → Nat) (F : List (Fact Formula6 Query6))

/-- **`put(k, v)` on every `KF6` state** (every principal, every allocator choice). -/
theorem invoke_put6 (hK : KF6 H m o1 o2 c F) (alloc : List Nat) (k v : Str) :
    invoke (L6K H) ⟨F, alloc⟩ p o1 (argsPut k v) [] zf =
      .ok ⟨FpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F, alloc ++ []⟩ [] [] := by
  rw [invoke_core (L6K H) (codePut6 H m) p o1 (argsPut k v) [] zf ⟨F, alloc⟩ hK.op1]
  have hd := put_heads6 H (m := m) p zf F k v
  rw [HOf_nil _ _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simpa [sealedBy] using hK.s1),
    IOf_nil _ _ _ _ _ _ _ (fun f hf => by rw [(mem_insPut6 H p zf F k v).1 (dp_sub _ _ _ _ _ _ _ hf)]; rfl)]
  unfold BOf VOf
  rw [vetoB_nil6 H hK.guards hd, vetoV_nil6 H hK.guards hd]
  · simp [core9, wellShaped, argsPut, AVal.matches, tooBig, wCells, dedup, argIdents, AVal.idents, firstFail,
      admissible, fresh, zsOf, Zof, Tof, mintReqs, codePut6, codePut5, Mor.codeUp, outsOf, C43.Val.srt?,
      C43.Val.ident?]
  · intro a b b' h1 h2
    have e1 := (mem_insPut6 H p zf F k v).1 (dp_sub _ _ _ _ _ _ _ (mem_rows5.1 h1))
    simp only [Fact.user.injEq, true_and, List.cons.injEq, and_true] at e1
    obtain ⟨rfl, rfl⟩ := e1
    rcases (mem_put6 H p zf hK.typed k v).1 (mem_rows5.1 h2) with ⟨_, hn⟩ | h
    · exact absurd ⟨b', rfl⟩ hn
    · simp at h; exact h.symm

theorem eval_gAbs_iff6 (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]) (k : Str) :
    (L6K H).eval (Formula6.up (gAbs5 m)) (progS F [m]) (P0of p (argsRem k) []) = true ↔
      ∃ x, [.str k, x] ∈ rows F m := by
  rw [show Formula6.up (gAbs5 m) = (M6 H).uF (gAbs5 m) from rfl, (M6 H).eval]
  show C5.eval H (gAbs5 m) _ _ = true ↔ _
  rw [show argsRem k = [Val.str k].map AVal.atom from rfl, eval_gAbs5 H (KM.atomP_P0 p [.str k] [])]
  constructor
  · rintro ⟨x, _, hm, _⟩; exact ⟨x, by simpa [progS, P0of, Params.down, AVal.atomOr] using hm⟩
  · rintro ⟨x, hm⟩
    obtain ⟨a, b, hab⟩ := hT _ hm
    simp only [List.cons.injEq] at hab
    obtain ⟨_, rfl, _⟩ := hab
    exact ⟨.str b, rfl, by simpa [progS, P0of, Params.down, AVal.atomOr] using hm,
      by simp [P0of, Params.down, AVal.atomOr]⟩

theorem firstFail_rem_present6 (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]) (k : Str)
    (hp : ∃ x, [.str k, x] ∈ rows F m) :
    firstFail (L6K H) (codeRemove6 H m).G (progS F (codeRemove6 H m).Rd) (P0of p (argsRem k) []) = none := by
  have := (eval_gAbs_iff6 H p F hT k).2 hp
  simp only [firstFail, codeRemove6, codeRemove5, Mor.codeUp, List.map, List.findSome?]
  simp only [M6, mor56] at this ⊢
  simp [this]

theorem firstFail_rem_absent6 (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b]) (k : Str)
    (hp : ¬ ∃ x, [.str k, x] ∈ rows F m) :
    firstFail (L6K H) (codeRemove6 H m).G (progS F (codeRemove6 H m).Rd) (P0of p (argsRem k) []) =
      some C43.P2.KMapRun.absentL := by
  have : (L6K H).eval (Formula6.up (gAbs5 m)) (progS F [m]) (P0of p (argsRem k) []) = false := by
    cases e : (L6K H).eval (Formula6.up (gAbs5 m)) (progS F [m]) (P0of p (argsRem k) []) with
    | false => rfl
    | true => exact absurd ((eval_gAbs_iff6 H p F hT k).1 e) hp
  simp only [firstFail, codeRemove6, codeRemove5, Mor.codeUp, List.map, List.findSome?]
  simp only [M6, mor56] at this ⊢
  simp [this]

theorem invoke_remove_present6 (hK : KF6 H m o1 o2 c F) (alloc : List Nat) (k : Str)
    (hp : ∃ x, [.str k, x] ∈ rows F m) :
    invoke (L6K H) ⟨F, alloc⟩ p o2 (argsRem k) [] zf =
      .ok ⟨FpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf F, alloc ++ []⟩ [] [] := by
  rw [invoke_core (L6K H) (codeRemove6 H m) p o2 (argsRem k) [] zf ⟨F, alloc⟩ hK.op2]
  have hd := rem_heads6 H (m := m) p zf F k
  rw [HOf_nil _ _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simpa [sealedBy] using hK.s2),
    IOf_nil _ _ _ _ _ _ _ (fun f hf => by
      have := dp_sub _ _ _ _ _ _ _ hf; rw [insOf_rem6] at this; cases this)]
  unfold BOf VOf
  rw [vetoB_nil6 H hK.guards hd, vetoV_nil6 H hK.guards hd]
  · rw [show (⟨F, alloc⟩ : State Formula6 Query6).F = F from rfl, firstFail_rem_present6 H p F hK.typed k hp]
    simp [core9, wellShaped, argsRem, AVal.matches, tooBig, wCells, dedup, argIdents, AVal.idents, admissible, fresh,
      zsOf, Zof, Tof, mintReqs, codeRemove6, codeRemove5, Mor.codeUp, outsOf, C43.Val.srt?, C43.Val.ident?]
  · intro a b b' h1 _
    have := dp_sub _ _ _ _ _ _ _ (mem_rows5.1 h1); rw [insOf_rem6] at this; cases this

theorem invoke_remove_absent6 (hK : KF6 H m o1 o2 c F) (alloc : List Nat) (k : Str)
    (hp : ¬ ∃ x, [.str k, x] ∈ rows F m) :
    invoke (L6K H) ⟨F, alloc⟩ p o2 (argsRem k) [] zf = .fail C43.P2.KMapRun.absentL := by
  rw [invoke_core (L6K H) (codeRemove6 H m) p o2 (argsRem k) [] zf ⟨F, alloc⟩ hK.op2]
  rw [show (⟨F, alloc⟩ : State Formula6 Query6).F = F from rfl, firstFail_rem_absent6 H p F hK.typed k hp]
  simp [core9, wellShaped, argsRem, AVal.matches, tooBig, wCells, dedup, argIdents, AVal.idents, codeRemove6,
    codeRemove5, Mor.codeUp, C43.Val.srt?, C43.Val.ident?]

end Invoke

/-! ## Inversion -/

theorem wellShaped_put6 (H : Str → Str) (m : Nat) (args : List AVal) (w : List (Nat × List Val)) :
    wellShaped (codePut6 H m) args w = wellShaped (codePut5 m) args w := rfl

theorem wellShaped_rem6 (H : Str → Str) (m : Nat) (args : List AVal) (w : List (Nat × List Val)) :
    wellShaped (codeRemove6 H m) args w = wellShaped (codeRemove5 m) args w := rfl

theorem wellShaped_of_ok6 {L : Logic5 Formula6 Query6} {σ σ' : State Formula6 Query6} {p o : Nat}
    {args : List AVal} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))} {code : Code Formula6 Query6}
    (hop : findOp σ.F o = some code) (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    wellShaped code args w = true := by
  rw [invoke_core L code p o args w zf σ hop] at h
  cases e : wellShaped code args w
  · rw [e] at h; simp [core9] at h
  · rfl

/-- **Effect of an admitted invocation** on a Core6 state satisfying `KF6`. -/
theorem inv_effect6 (H : Str → Str) {m o1 o2 c : Nat} {σ σ' : State Formula6 Query6} (hK : KF6 H m o1 o2 c σ.F)
    (hso : ∀ o, Fact.seal m o ∈ σ.F → o = o1 ∨ o = o2) (h12 : o1 ≠ o2)
    {p o : Nat} {args : List AVal} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : invoke (L6K H) σ p o args w zf = .ok σ' Z outs) :
    (o = o1 ∧ ∃ k v, args = argsPut k v ∧ w = [] ∧
        σ' = ⟨FpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf σ.F, σ.alloc ++ []⟩) ∨
    (o = o2 ∧ ∃ k, args = argsRem k ∧ w = [] ∧ (∃ x, [.str k, x] ∈ rows σ.F m) ∧
        σ' = ⟨FpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf σ.F, σ.alloc ++ []⟩) ∨
    (o ≠ o1 ∧ o ≠ o2 ∧ ∀ t, Fact.user m t ∈ σ'.F ↔ Fact.user m t ∈ σ.F) := by
  obtain ⟨F, alloc⟩ := σ
  by_cases e1 : o = o1
  · subst e1
    have hw := wellShaped_of_ok6 hK.op1 h
    rw [wellShaped_put6] at hw
    obtain ⟨⟨k, v, rfl⟩, rfl⟩ := KM.shape_put5 hw
    rw [invoke_put6 H p zf F hK alloc k v] at h
    injection h with h1 _ h3
    exact Or.inl ⟨rfl, k, v, rfl, rfl, h1.symm⟩
  by_cases e2 : o = o2
  · subst e2
    have hw := wellShaped_of_ok6 hK.op2 h
    rw [wellShaped_rem6] at hw
    obtain ⟨⟨k, rfl⟩, rfl⟩ := KM.shape_remove5 hw
    by_cases hp : ∃ x, [.str k, x] ∈ rows F m
    · rw [invoke_remove_present6 H p zf F hK alloc k hp] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inl ⟨rfl, k, rfl, rfl, hp, h1.symm⟩)
    · rw [invoke_remove_absent6 H p zf F hK alloc k hp] at h; cases h
  refine Or.inr (Or.inr ⟨e1, e2, fun t => ?_⟩)
  obtain ⟨code, del, ins, hI⟩ := G.invoke_ok h
  refine Classical.byContradiction fun hc => ?_
  have hmem : Fact.user m t ∈ F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ F)) := by
    by_cases h1 : Fact.user m t ∈ F
    · have h2 : Fact.user m t ∉ σ'.F := fun h2 => hc ⟨fun _ => h1, fun _ => h2⟩
      exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
    · have h2 : Fact.user m t ∈ σ'.F := Classical.byContradiction fun h2 =>
        hc ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 h1⟩
      exact List.mem_append_right _ (List.mem_filter.2 ⟨h2, by simpa using h1⟩)
  have := hI.hsealed _ hmem
  simp only [sealedBy, decide_eq_true_eq] at this
  rcases hso o this with h | h
  · exact e1 h
  · exact e2 h

end Quintessence.C6.Coop
