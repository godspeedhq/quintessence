import Quintessence.C6.NcWork6
import Quintessence.C6.Cost6Gen

/-!
# C6-K3 (positive half), piece 2b: charge congruence for `put` and `remove`

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3) FS-12.6 (`work_H`,
`wbits_H`), FS-4.4 locality and 𝓛6′ set-extensionality of E₆ (`costU6_congr`, `costQU6_congr`).

Two Core6 states `F_a`, `F_b` that both satisfy `KF6` with **one** `T_KV` guard fact, and that
agree on the rows of `Map` **as sets** (`AgreeM`), get the **same** host charges for `put(k, v)`
and `remove(k)`, for every principal, `u`, ν and allocator choice, and the post-states agree on
`Map` again. Nothing else of the two states is compared: other heads, foreign ops, foreign guards
(whose scope cannot meet `Map`: `KF6.guards`) and `Alloc` may differ arbitrarily.

* `workOk_put_cong`, `workOk_rem_cong`, `w5_rem_cong`; `wbits_put_cong`, `wbits_rem_cong`;
* `post_put_agree`, `post_rem_agree`; `trig_K6` (the trigger list is `[(c, self, T_KV)]` or `[]`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq SELF cellsT mem_dedup)
open Quintessence.C5
open Quintessence.C5.KM (codePut5 codeRemove5 TKV5 gAbs5 argsPut argsRem)

/-- Two fact lists agree on the rows of `m`. -/
def AgreeM (m : Nat) (Fa Fb : List (Fact Formula6 Query6)) : Prop :=
  ∀ t, Fact.user m t ∈ Fa ↔ Fact.user m t ∈ Fb

section Basic

theorem AgreeM.symm {m : Nat} {Fa Fb : List (Fact Formula6 Query6)} (h : AgreeM m Fa Fb) : AgreeM m Fb Fa :=
  fun t => (h t).symm

theorem AgreeM.trans {m : Nat} {Fa Fb Fc : List (Fact Formula6 Query6)} (h1 : AgreeM m Fa Fb)
    (h2 : AgreeM m Fb Fc) : AgreeM m Fa Fc := fun t => (h1 t).trans (h2 t)

theorem agree_rows {m : Nat} {Fa Fb : List (Fact Formula6 Query6)} (h : AgreeM m Fa Fb) :
    SetEq (rows Fa m) (rows Fb m) := fun t => by rw [mem_rows5, mem_rows5]; exact h t

theorem agree_of_rows {m : Nat} {Fa Fb : List (Fact Formula6 Query6)} (h : SetEq (rows Fa m) (rows Fb m)) :
    AgreeM m Fa Fb := fun t => by rw [← mem_rows5, ← mem_rows5]; exact h t

theorem rows_of_mem {m : Nat} {X Y : List (Fact Formula6 Query6)} (h : ∀ f, f ∈ X ↔ f ∈ Y) :
    SetEq (rows X m) (rows Y m) := fun t => by rw [mem_rows5, mem_rows5]; exact h _

theorem sum_dedup_congr {α : Type} [DecidableEq α] (g : α → Nat) {l l' : List α} (h : SetEq l l') :
    ((dedup l).map g).sum = ((dedup l').map g).sum :=
  List.Perm.sum_nat ((C43.dedup_perm h).map g)

theorem progS_agree {m : Nat} {Fa Fb : List (Fact Formula6 Query6)} (h : AgreeM m Fa Fb) :
    ∀ r, SetEq (progS Fa [m] r) (progS Fb [m] r)
  | .pre x => by
    simp only [progS, List.mem_singleton]
    split
    · next he => subst he; exact agree_rows h
    · exact SetEq.refl _
  | .post _ => SetEq.refl _
  | .ins _ => SetEq.refl _
  | .del _ => SetEq.refl _

theorem nil_iff_of_setEq {α : Type} {l l' : List α} (h : SetEq l l') : l = [] ↔ l' = [] := by
  constructor
  · intro e; rw [List.eq_nil_iff_forall_not_mem]; intro x hx; rw [← h x, e] at hx; cases hx
  · intro e; rw [List.eq_nil_iff_forall_not_mem]; intro x hx; rw [h x, e] at hx; cases hx

theorem filterMap_single {α β : Type} [DecidableEq α] (f : α → Option β) (a : α) (b : β)
    (ha : f a = some b) : ∀ l : List α, (∀ x ∈ l, ∀ y, f x = some y → x = a) →
      l.filterMap f = List.replicate (l.count a) b
  | [], _ => rfl
  | x :: l, hx => by
    have hl : ∀ x ∈ l, ∀ y, f x = some y → x = a := fun x' hx' => hx x' (List.mem_cons_of_mem _ hx')
    by_cases hxa : x = a
    · subst hxa
      rw [List.filterMap_cons, ha, List.count_cons_self, filterMap_single f x b ha l hl, List.replicate_succ]
    · have hn : f x = none := by
        cases h : f x with
        | none => rfl
        | some y => exact absurd (hx x List.mem_cons_self _ h) hxa
      rw [List.filterMap_cons, hn, List.count_cons_of_ne hxa, filterMap_single f a b ha l hl]

end Basic

/-! ## The trigger list -/

section Trig
variable (H : Str → Str)

theorem ref_TKV6 {m : Nat} {r : Ref} (hr : r ∈ Formula6.refs (TKV6 m)) : r.head = m := by
  have : r.head ∈ scope (L6K id) (TKV6 m) := List.mem_map_of_mem hr
  rw [scope_TKV6] at this
  exact KM.scope_TKV5 id m this

theorem trig_K6 {m o1 o2 c : Nat} {F : List (Fact Formula6 Query6)} (hK : KF6 H m o1 o2 c F)
    (hcnt : F.count (gK m c) = 1) {dm dp : List (Fact Formula6 Query6)} (hd : ∀ f ∈ dm ++ dp, f.head = m) :
    trig (L6K H) F dm dp = if dm ++ dp = [] then [] else [(c, SELF, TKV6 m)] := by
  split
  · next he =>
    unfold trig
    rw [List.filterMap_eq_nil_iff]
    intro a _
    cases a <;> simp [he, touches]
  · next he =>
    unfold trig
    have hm := m_scope_TKV6 H m
    obtain ⟨f0, hf0⟩ := List.exists_mem_of_ne_nil _ he
    have htouch : touches (scope (L6K H) (TKV6 m)) (dm ++ dp) = true :=
      List.any_eq_true.2 ⟨f0, hf0, by rw [hd f0 hf0]; simpa using hm⟩
    rw [filterMap_single _ (gK m c) (c, SELF, TKV6 m) (by simp [gK, htouch]) F ?_, hcnt]
    · rfl
    · intro x hxF y hxy
      cases x with
      | guard c' q g κ =>
        simp only at hxy
        split at hxy
        · next ht =>
          obtain ⟨f, hf, hsc⟩ := List.any_eq_true.1 ht
          rw [hd f hf] at hsc
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hK.guards _ _ _ _ hxF (by simpa using hsc)
          rfl
        · cases hxy
      | _ => simp at hxy

end Trig

/-! ## Membership of the deltas -/

section Delta
variable (H : Str → Str) {m : Nat} (p : Nat) (zf : Nat × List Val → Nat)

theorem mem_dm_put6 {F : List (Fact Formula6 Query6)} (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b])
    (k v : Str) {f : Fact Formula6 Query6} :
    f ∈ dmOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F ↔
      f ∈ F ∧ (∃ x, f = .user m [.str k, x]) ∧ f ≠ .user m [.str k, .str v] := by
  simp only [dmOf, List.mem_filter, decide_eq_true_eq]
  rw [mem_put6 H p zf hT k v]
  constructor
  · rintro ⟨hf, hn⟩
    refine ⟨hf, Classical.byContradiction fun h => hn (Or.inl ⟨hf, h⟩), fun he => hn (Or.inr he)⟩
  · rintro ⟨hf, hx, hne⟩
    refine ⟨hf, ?_⟩
    rintro (⟨_, h⟩ | h)
    · exact h hx
    · exact hne h

theorem mem_dp_put6 {F : List (Fact Formula6 Query6)} (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b])
    (k v : Str) {f : Fact Formula6 Query6} :
    f ∈ dpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf F ↔ f = .user m [.str k, .str v] ∧ f ∉ F := by
  simp only [dpOf, List.mem_filter, decide_eq_true_eq]
  rw [mem_put6 H p zf hT k v]
  constructor
  · rintro ⟨(⟨hf, _⟩ | h), hn⟩
    · exact absurd hf hn
    · exact ⟨h, hn⟩
  · rintro ⟨h, hn⟩; exact ⟨Or.inr h, hn⟩

theorem mem_dm_rem6 {F : List (Fact Formula6 Query6)} (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b])
    (k : Str) {f : Fact Formula6 Query6} :
    f ∈ dmOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf F ↔ f ∈ F ∧ ∃ x, f = .user m [.str k, x] := by
  simp only [dmOf, List.mem_filter, decide_eq_true_eq]
  rw [mem_remove6 H p zf hT k]
  constructor
  · rintro ⟨hf, hn⟩
    exact ⟨hf, Classical.byContradiction fun h => hn ⟨hf, h⟩⟩
  · rintro ⟨hf, hx⟩
    exact ⟨hf, fun h => h.2 hx⟩

theorem dp_rem6 {F : List (Fact Formula6 Query6)} (hT : ∀ t ∈ rows F m, ∃ a b, t = [Val.str a, Val.str b])
    (k : Str) : dpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf F = [] := by
  unfold dpOf
  rw [List.filter_eq_nil_iff]
  intro f hf
  simp only [decide_eq_true_eq]
  exact fun h => h ((mem_remove6 H p zf hT k).1 hf).1

end Delta


/-! ## Closed forms of the `F`-independent pieces -/

section Closed
variable (u : Nat) (H : Str → Str) {m : Nat} (F : List (Fact Formula6 Query6)) (p : Nat) (args : List AVal)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

theorem P1of_put6 : P1of (L6K H) (codePut6 H m) p args w zf F = ⟨args, w, [], .prin p, none⟩ := by
  simp [P1of, P0of, Zof, Tof, mintReqs, codePut6, codePut5, Mor.codeUp, dedup]

theorem P1of_rem6 : P1of (L6K H) (codeRemove6 H m) p args w zf F = ⟨args, w, [], .prin p, none⟩ := by
  simp [P1of, P0of, Zof, Tof, mintReqs, codeRemove6, codeRemove5, Mor.codeUp, dedup]

theorem w5_put6 : w5 u H F p args w (codePut6 H m) = 0 := by
  simp [w5, codePut6, codePut5, Mor.codeUp, guardsRun6]

theorem w6_put6 : w6 u H F p args w zf (codePut6 H m) = 0 := by
  simp [w6, Zof, Tof, mintReqs, codePut6, codePut5, Mor.codeUp, dedup]

theorem w6_rem6 : w6 u H F p args w zf (codeRemove6 H m) = 0 := by
  simp [w6, Zof, Tof, mintReqs, codeRemove6, codeRemove5, Mor.codeUp, dedup]

theorem w5_rem6 : w5 u H F p args w (codeRemove6 H m) =
    costU6 u H ((M6 H).uF (gAbs5 m)) (progS F [m]) (P0of p args w) := by
  unfold w5
  simp only [codeRemove6, codeRemove5, Mor.codeUp, List.map, guardsRun6]
  split <;> simp

theorem w10_put6 : w10 u H F p args w zf (codePut6 H m) =
    ((dlt H F p args w zf (codePut6 H m)).map (fun f => 2 ^ arityF6 f)).sum := by
  simp [w10, codePut6, codePut5, Mor.codeUp]

theorem w10_rem6 : w10 u H F p args w zf (codeRemove6 H m) =
    ((dlt H F p args w zf (codeRemove6 H m)).map (fun f => 2 ^ arityF6 f)).sum := by
  simp [w10, codeRemove6, codeRemove5, Mor.codeUp]

end Closed

/-! ## Congruence -/

section Cong
variable (H : Str → Str) {m o1 o2 c : Nat} {Fa Fb : List (Fact Formula6 Query6)}
  (hKa : KF6 H m o1 o2 c Fa) (hKb : KF6 H m o1 o2 c Fb) (hca : Fa.count (gK m c) = 1)
  (hcb : Fb.count (gK m c) = 1) (hag : AgreeM m Fa Fb)
  (u : Nat) (utv : Bool) (p o : Nat) (zf : Nat × List Val → Nat)
include hKa hKb hag

theorem dm_put_agree (k v : Str) (f : Fact Formula6 Query6) :
    f ∈ dmOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fa ↔
      f ∈ dmOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fb := by
  rw [mem_dm_put6 H p zf hKa.typed, mem_dm_put6 H p zf hKb.typed]
  constructor
  · rintro ⟨h1, ⟨x, rfl⟩, h3⟩; exact ⟨(hag _).1 h1, ⟨x, rfl⟩, h3⟩
  · rintro ⟨h1, ⟨x, rfl⟩, h3⟩; exact ⟨(hag _).2 h1, ⟨x, rfl⟩, h3⟩

theorem dp_put_agree (k v : Str) (f : Fact Formula6 Query6) :
    f ∈ dpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fa ↔
      f ∈ dpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fb := by
  rw [mem_dp_put6 H p zf hKa.typed, mem_dp_put6 H p zf hKb.typed]
  constructor
  · rintro ⟨rfl, h2⟩; exact ⟨rfl, fun h => h2 ((hag _).2 h)⟩
  · rintro ⟨rfl, h2⟩; exact ⟨rfl, fun h => h2 ((hag _).1 h)⟩

theorem dm_rem_agree (k : Str) (f : Fact Formula6 Query6) :
    f ∈ dmOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fa ↔
      f ∈ dmOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fb := by
  rw [mem_dm_rem6 H p zf hKa.typed, mem_dm_rem6 H p zf hKb.typed]
  constructor
  · rintro ⟨h1, ⟨x, rfl⟩⟩; exact ⟨(hag _).1 h1, ⟨x, rfl⟩⟩
  · rintro ⟨h1, ⟨x, rfl⟩⟩; exact ⟨(hag _).2 h1, ⟨x, rfl⟩⟩

theorem post_put_agree (k v : Str) :
    AgreeM m (FpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fa)
      (FpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fb) := by
  apply agree_of_rows
  intro t
  rw [rows_put6 H p zf hKa.typed, rows_put6 H p zf hKb.typed, agree_rows hag t]

theorem post_rem_agree (k : Str) :
    AgreeM m (FpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fa)
      (FpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fb) := by
  apply agree_of_rows
  intro t
  rw [rows_remove6 H p zf hKa.typed, rows_remove6 H p zf hKb.typed, agree_rows hag t]

theorem costQ_progS_cong (P : Params) (E : List (Nat × Query6)) :
    (E.map (fun e => costQU6 u H e.2 (progS Fa [m]) P)).sum = (E.map (fun e => costQU6 u H e.2 (progS Fb [m]) P)).sum := by
  rw [List.map_congr_left (l := E) (g := fun e => costQU6 u H e.2 (progS Fb [m]) P)]
  intro e _
  exact costQU6_congr u H e.2 (fun r _ => progS_agree hag r)
    (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)

/-- The `T_KV` cost at step 9 depends only on the rows of `Map` in the four structures. -/
theorem costTKV_cong {F'a F'b dma dmb dpa dpb : List (Fact Formula6 Query6)} (hF' : AgreeM m F'a F'b)
    (hdm : ∀ f, f ∈ dma ↔ f ∈ dmb) (hdp : ∀ f, f ∈ dpa ↔ f ∈ dpb) (P : Params) :
    costU6 u H (TKV6 m) (conS Fa F'a dma dpa) P = costU6 u H (TKV6 m) (conS Fb F'b dmb dpb) P := by
  refine (costU6_congr u H (TKV6 m) (fun r hr => ?_)
    (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)).symm
  have hh := ref_TKV6 hr
  cases r with
  | pre x => simp only [Ref.head] at hh; subst hh; exact (agree_rows hag).symm
  | post x => simp only [Ref.head] at hh; subst hh; exact (agree_rows hF').symm
  | ins x => simp only [Ref.head] at hh; subst hh; exact (rows_of_mem hdp).symm
  | del x => simp only [Ref.head] at hh; subst hh; exact (rows_of_mem hdm).symm

include hca hcb

theorem w9_cong {F'a F'b dma dmb dpa dpb : List (Fact Formula6 Query6)} (hF' : AgreeM m F'a F'b)
    (hdm : ∀ f, f ∈ dma ↔ f ∈ dmb) (hdp : ∀ f, f ∈ dpa ↔ f ∈ dpb)
    (hda : ∀ f ∈ dma ++ dpa, f.head = m) (hdb : ∀ f ∈ dmb ++ dpb, f.head = m) :
    (((trig (L6K H) Fa dma dpa).filter (fun e => !utv || decide (e.2.1 = SELF))).map
      (fun e => costU6 u H e.2.2 (conS Fa F'a dma dpa) (conParams p o))).sum =
    (((trig (L6K H) Fb dmb dpb).filter (fun e => !utv || decide (e.2.1 = SELF))).map
      (fun e => costU6 u H e.2.2 (conS Fb F'b dmb dpb) (conParams p o))).sum := by
  have hset : SetEq (dma ++ dpa) (dmb ++ dpb) := fun f => by
    simp only [List.mem_append]; rw [hdm f, hdp f]
  rw [trig_K6 H hKa hca hda, trig_K6 H hKb hcb hdb]
  by_cases he : dma ++ dpa = []
  · rw [if_pos he, if_pos ((nil_iff_of_setEq hset).1 he)]; rfl
  · rw [if_neg he, if_neg (fun h => he ((nil_iff_of_setEq hset).2 h))]
    have hc := costTKV_cong H hKa hKb hag u hF' hdm hdp (conParams p o)
    simp only [List.filter_cons, List.filter_nil]
    split <;> simp [hc]

theorem workOk_put_cong (k v : Str) :
    workOk u H utv Fa p o (argsPut k v) [] zf (codePut6 H m) = workOk u H utv Fb p o (argsPut k v) [] zf (codePut6 H m) := by
  have hdm := dm_put_agree H hKa hKb hag p zf k v
  have hdp := dp_put_agree H hKa hKb hag p zf k v
  have hset : SetEq (dmOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fa ++ dpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fa)
      (dmOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fb ++ dpOf (L6K H) (codePut6 H m) p (argsPut k v) [] zf Fb) :=
    fun f => by simp only [List.mem_append]; rw [hdm f, hdp f]
  unfold workOk
  have h7 : w7 u H Fa p (argsPut k v) [] zf (codePut6 H m) = w7 u H Fb p (argsPut k v) [] zf (codePut6 H m) := by
    unfold w7 dlt
    rw [sum_dedup_congr (cellsF6 u) hset, P1of_put6, P1of_put6, show (codePut6 H m).Rd = [m] from rfl,
      costQ_progS_cong H hKa hKb hag u]
  have h9 : w9 u H utv Fa p o (argsPut k v) [] zf (codePut6 H m) = w9 u H utv Fb p o (argsPut k v) [] zf (codePut6 H m) := by
    unfold w9
    exact w9_cong H hKa hKb hca hcb hag u utv p o (post_put_agree H hKa hKb hag p zf k v) hdm hdp
      (put_heads6 H p zf Fa k v) (put_heads6 H p zf Fb k v)
  have h10 : w10 u H Fa p (argsPut k v) [] zf (codePut6 H m) = w10 u H Fb p (argsPut k v) [] zf (codePut6 H m) := by
    rw [w10_put6, w10_put6]; unfold dlt
    rw [sum_dedup_congr (fun f => 2 ^ arityF6 f) hset]
  rw [w5_put6, w5_put6, w6_put6, w6_put6, h7, h9, h10]

theorem workOk_rem_cong (k : Str) :
    workOk u H utv Fa p o (argsRem k) [] zf (codeRemove6 H m) = workOk u H utv Fb p o (argsRem k) [] zf (codeRemove6 H m) := by
  have hdm := dm_rem_agree H hKa hKb hag p zf k
  have hdp : ∀ f, f ∈ dpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fa ↔
      f ∈ dpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fb := by
    intro f; rw [dp_rem6 H p zf hKa.typed, dp_rem6 H p zf hKb.typed]
  have hset : SetEq (dmOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fa ++ dpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fa)
      (dmOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fb ++ dpOf (L6K H) (codeRemove6 H m) p (argsRem k) [] zf Fb) :=
    fun f => by simp only [List.mem_append]; rw [hdm f, hdp f]
  unfold workOk
  have h5 : w5 u H Fa p (argsRem k) [] (codeRemove6 H m) = w5 u H Fb p (argsRem k) [] (codeRemove6 H m) := by
    rw [w5_rem6, w5_rem6, costU6_congr u H _ (fun r _ => progS_agree hag r)
      (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)]
  have h7 : w7 u H Fa p (argsRem k) [] zf (codeRemove6 H m) = w7 u H Fb p (argsRem k) [] zf (codeRemove6 H m) := by
    unfold w7 dlt
    rw [sum_dedup_congr (cellsF6 u) hset, P1of_rem6, P1of_rem6, show (codeRemove6 H m).Rd = [m] from rfl,
      costQ_progS_cong H hKa hKb hag u]
  have h9 : w9 u H utv Fa p o (argsRem k) [] zf (codeRemove6 H m) = w9 u H utv Fb p o (argsRem k) [] zf (codeRemove6 H m) := by
    unfold w9
    exact w9_cong H hKa hKb hca hcb hag u utv p o (post_rem_agree H hKa hKb hag p zf k) hdm hdp
      (rem_heads6 H p zf Fa k) (rem_heads6 H p zf Fb k)
  have h10 : w10 u H Fa p (argsRem k) [] zf (codeRemove6 H m) = w10 u H Fb p (argsRem k) [] zf (codeRemove6 H m) := by
    rw [w10_rem6, w10_rem6]; unfold dlt
    rw [sum_dedup_congr (fun f => 2 ^ arityF6 f) hset]
  rw [h5, w6_rem6, w6_rem6, h7, h9, h10]

end Cong

end Quintessence.C6.Coop
