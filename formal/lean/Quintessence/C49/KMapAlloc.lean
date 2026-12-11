import Quintessence.C47Cost.GradeAM
import Quintessence.C44.Accommodation.KMapAcc
import Quintessence.C45.Model

/-!
# MC-T22(a), χ = coop, for **every admissible allocator** (C-4.8 R8 U-7; C-4.9 obligation 1)

Status: **Machine-checked.**

F-020's `kmap_grade_coop` is proved for `KMapT`, i.e. `K_map` installed at the one
allocator choice `[7, 8, 9, 10]` (`σ0 7 8 9 10`). FS-12.10/A6 quantify over every
allocator. Here the whole symbolic proof is redone with the installation choice
`[m, o₁, o₂, c]` as a parameter (`KMapTA m o₁ o₂ c`), under FS-0's admissibility side
conditions only (`C44.Acc.Gd`: the four Idents are distinct and non-genesis):

* `kmap_grade_coopA`: for every `Gd m o₁ o₂ c`, every `c_w ≥ 1` and every S-run of
  `S_KV`, `gradeCoop RHash7 (KMapTA m o₁ o₂ c) c_w 32 (fun _ => 1) ρ = true`.
* `kmap_space_coopA`: the observer-inclusive `space_H ≤ 3·space_R` (as `kmap_space_coop`).
* `kmap_grade_coop_all`: **for every admissible allocator `A`** (`AdmAlloc A`), the
  installation `instantiate mrun5 genesis KMap A` succeeds with some `(θ, σ0 m o₁ o₂ c)`,
  `KMapTA m o₁ o₂ c` is the cost-model template with that `σ₀`, and the grade holds.
  The invocations of `K_map` mint nothing, so the allocator's later choices
  (`A.inv`) do not enter (`kmap_invoke_zf`: on every invariant state the invocation result is
  the same for every invention choice `zf`).
* `kmapTA_7`: `KMapTA 7 8 9 10 = KMapT` (the F-020 instance is a special case).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C49
open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc
open Quintessence.C45Cost
open Quintessence.C47Cost

/-- `K_map`'s cost-model data at the allocator choice `[m, o₁, o₂, c]`. -/
def KMapTA (m o1 o2 c : Nat) : CoopT where
  σ₀ := σ0 m o1 o2 c
  p := 2
  tau := fun o => if o = 0 then some o1 else if o = 1 then some o2 else none
  obsQ := fun o => if o = 2 then some (qGetM m, .proj 0) else if o = 3 then some (qKeysM m, .proj 0) else none
  WK := fun _ _ _ => []
  VK := [m]
  aSize := fun σ => kvSizeF σ.F m
  labelIn := fun o r => match r with
    | .fail l => decide (o = 1 ∧ l = KMapRun.absentL)
    | .malformed => true
    | _ => false

theorem kmapTA_7 : KMapTA 7 8 9 10 = KMapT := rfl

section Param
variable {m o1 o2 c : Nat}


abbrev σK0A (m o1 o2 c : Nat) : St := σ0 m o1 o2 c

/-- Host-side invariant: the non-user facts are exactly the installation batch's,
and every user fact is a `Map` row of two strings. -/
structure HIA (m o1 o2 c : Nat) (F : List FactL) : Prop where
  gd : Gd m o1 o2 c
  nu : nonUser F = FK m o1 o2 c
  ty : ∀ f ∈ F, f.isUser = true → ∃ a b, f = .user m [.str a, .str b]

/-- Simulation of `R_hash`'s abstract map by the host's `Map` rows. -/
structure SimA (m : Nat) (F : List FactL) (mR : KVMap) : Prop where
  mem : ∀ a b : Val, [a, b] ∈ rows F m ↔ (a, b) ∈ mR
  ty : ∀ e ∈ mR, ∃ a b, e = (Val.str a, Val.str b)
  nd : (mR.map Prod.fst).Nodup

theorem HIA.findOp_eq {F : List FactL} (h : HIA m o1 o2 c F) (o : Nat) : findOp F o = findOp (FK m o1 o2 c) o := by
  unfold findOp opOf
  rw [filterMap_nonUser _ _ F, h.nu]
  · intro f hf; cases f <;> simp_all [Fact.isUser]

theorem findOp_FK1 (hg : Gd m o1 o2 c) : findOp (FK m o1 o2 c) o1 = some (codePutM m) := by
  have h12 : o2 ≠ o1 := fun e => hg.2.2.2.2.1 e.symm
  unfold findOp opOf
  rw [uniq?_of_unique (x := (pK, codePutM m))]
  · rfl
  · simp [FK, h12]
  · intro y hy; simp [FK, h12] at hy; exact hy

theorem findOp_FK2 (hg : Gd m o1 o2 c) : findOp (FK m o1 o2 c) o2 = some (codeRemoveM m) := by
  have h12 : o1 ≠ o2 := hg.2.2.2.2.1
  unfold findOp opOf
  rw [uniq?_of_unique (x := (pK, codeRemoveM m))]
  · rfl
  · simp [FK, h12]
  · intro y hy; simp [FK, h12] at hy; exact hy

theorem HIA.kf {F : List FactL} (h : HIA m o1 o2 c F) : KF m o1 o2 F where
  op1 := by rw [h.findOp_eq]; exact findOp_FK1 h.gd
  op2 := by rw [h.findOp_eq]; exact findOp_FK2 h.gd
  s1 := mem_of_nonUser (by rw [h.nu]; simp [FK])
  s2 := mem_of_nonUser (by rw [h.nu]; simp [FK])
  typed := by
    intro t ht
    obtain ⟨a, b, he⟩ := h.ty _ (mem_rows.1 ht) rfl
    simp at he; exact ⟨a, b, he⟩
  guards := by
    intro c q g κ hm _
    have := mem_nonUser hm rfl
    rw [h.nu] at this
    simp [FK] at this
    exact ⟨this.2.2.1, this.2.2.2⟩

theorem SimA.fn {F : List FactL} {mR : KVMap} (h : SimA m F mR) : Fn m F := by
  intro a b b' h1 h2
  exact keys_fn mR h.nd a b b' ((h.mem a b).1 h1) ((h.mem a b').1 h2)

/-! ## Preservation by `put` and `remove` -/

section Pres
variable {F : List FactL} {mR : KVMap} (p : Nat) (zf : Nat × List Val → Nat)

theorem hi_putA (hI : HIA m o1 o2 c F) (k v : Str) : HIA m o1 o2 c (FpOf (codePutM m) p [.str k, .str v] [] zf F) where
  gd := hI.gd
  nu := by
    unfold FpOf
    rw [nonUser_applyΔ, hI.nu]
    · intro f hf; obtain ⟨_, _, _, rfl⟩ := (mem_delPut p k v zf F).1 hf; rfl
    · intro f hf; rw [(mem_insPut p k v zf F).1 hf]; rfl
  ty := by
    intro f hf hu
    rcases (mem_put p k v zf F hI.kf).1 hf with ⟨h1, _⟩ | rfl
    · exact hI.ty f h1 hu
    · exact ⟨k, v, rfl⟩

theorem sim_putA (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (k v : Str) :
    SimA m (FpOf (codePutM m) p [.str k, .str v] [] zf F) (mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)]) where
  mem := by
    intro a b
    rw [rows_put hI.kf k v zf]
    simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq, Prod.mk.injEq,
      List.cons.injEq, and_true]
    rw [hS.mem]
    simp
  ty := by
    intro e he
    simp only [List.mem_append, List.mem_filter, List.mem_singleton] at he
    rcases he with ⟨he, _⟩ | rfl
    · exact hS.ty e he
    · exact ⟨k, v, rfl⟩
  nd := by
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hS.nd
    · intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_filter, decide_eq_true_eq] at he
      exact he.2 (hxy.trans hy)

theorem hi_removeA (hI : HIA m o1 o2 c F) (k : Str) : HIA m o1 o2 c (FpOf (codeRemoveM m) p [.str k] [] zf F) where
  gd := hI.gd
  nu := by
    unfold FpOf
    rw [nonUser_applyΔ, hI.nu]
    · intro f hf; obtain ⟨_, _, _, rfl⟩ := (mem_delRem p k zf F).1 hf; rfl
    · intro f hf; rw [insRem_nil] at hf; simp at hf
  ty := by
    intro f hf hu
    exact hI.ty f ((mem_remove p k zf F hI.kf).1 hf).1 hu

theorem sim_removeA (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (k : Str) :
    SimA m (FpOf (codeRemoveM m) p [.str k] [] zf F) (mR.filter (fun e => decide (e.1 ≠ .str k))) where
  mem := by
    intro a b
    rw [rows_remove hI.kf k zf]
    simp only [List.mem_filter, decide_eq_true_eq]
    rw [hS.mem]
    simp
  ty := fun e he => hS.ty e (List.mem_filter.1 he).1
  nd := List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hS.nd

end Pres

/-! ## Charges of one `put` / `remove` on an invariant state -/

theorem trig_HIA {F : List FactL} (hI : HIA m o1 o2 c F) (dm dp : List FactL) :
    trig L0 F dm dp = (if touches (scope L0 (TKVM m)) (dm ++ dp) then [(c, SELF, TKVM m)] else []) := by
  unfold trig
  rw [filterMap_nonUser _ _ F, hI.nu]
  · simp only [FK, List.filterMap_cons, List.filterMap_nil]
    split <;> simp_all
  · intro f hf; cases f <;> simp_all [Fact.isUser]

theorem s9All_leA {F : List FactL} (hI : HIA m o1 o2 c F) (u : Nat) (al : List Nat) (p o : Nat) (args : List Val)
    (zf : Nat × List Val → Nat) (code : Code Formula Query) :
    s9All u ⟨F, al⟩ p o args [] zf code ≤
      costU u (TKVM m) (conS F (FpOf code p args [] zf F) (dmOf code p args [] zf F) (dpOf code p args [] zf F))
        (conParams p o) := by
  unfold s9All
  simp only
  rw [trig_HIA hI]
  split <;> simp

theorem cellsF_userA (u : Nat) (vs : List Val) : cellsF u (.user m vs) = cellsT u vs := rfl

/-- The deletions and insertions of `put(k, v)` are `Map(k, v_old)` (if present) and `Map(k, v)`. -/
theorem delta_put_subA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (p : Nat)
    (zf : Nat × List Val → Nat) (k v : Str) (al : List Nat) :
    ∀ f ∈ deltaOf ⟨F, al⟩ p [.str k, .str v] [] zf (codePutM m),
      f ∈ (kvGetR mR (.str k)).map (fun b => Fact.user m [.str k, b]) ++ [Fact.user m [.str k, .str v]] := by
  intro f hf
  unfold deltaOf at hf
  rw [mem_dedup, List.mem_append] at hf
  simp only [dmOf, dpOf, List.mem_filter, decide_eq_true_eq] at hf
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mem_put p k v zf F hI.kf] at h2
    have : ∃ x, f = .user m [.str k, x] := by
      apply Classical.byContradiction; intro hn
      exact h2 (Or.inl ⟨h1, hn⟩)
    obtain ⟨x, rfl⟩ := this
    have hx : (Val.str k, x) ∈ mR := (hS.mem _ _).1 (mem_rows.2 h1)
    exact List.mem_append_left _ (List.mem_map.2 ⟨x, mem_kvGetR.2 hx, rfl⟩)
  · rcases (mem_put p k v zf F hI.kf).1 h1 with ⟨h3, _⟩ | rfl
    · exact absurd h3 h2
    · simp

theorem put_wAllA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (u p : Nat)
    (zf : Nat × List Val → Nat) (k v : Str) (al : List Nat) :
    wAll u ⟨F, al⟩ p o1 [.str k, .str v] [] zf (codePutM m) ≤
      29 + 6 * cellsV u (.str k) + 3 * cellsV u (.str v) + ((kvGetR mR (.str k)).map (cellsV u)).sum := by
  have hK := hI.kf
  have hsub := delta_put_subA hI hS p zf k v al
  have hnd : (deltaOf ⟨F, al⟩ p [.str k, .str v] [] zf (codePutM m)).Nodup := nodup_dedup _
  have hc := sum_le_of_nodup_sub (cellsF u) _ _ hnd hsub
  have ha := sum_le_of_nodup_sub (fun f => 2 ^ arityF f) _ _ hnd hsub
  have h9 := s9All_leA hI u al p o1 [.str k, .str v] zf (codePutM m)
  have hT := costU_TKV_le u m (conS F (FpOf (codePutM m) p [.str k, .str v] [] zf F)
      (dmOf (codePutM m) p [.str k, .str v] [] zf F) (dpOf (codePutM m) p [.str k, .str v] [] zf F))
    (conParams p o1) k v ?_ ?_ ?_
  rotate_left
  · intro r hr
    simp only [conS] at hr
    have := mem_rows.1 hr
    simp only [dpOf, List.mem_filter] at this
    rcases (mem_put p k v zf F hK).1 this.1 with ⟨h3, _⟩ | h3
    · simp at this; exact absurd h3 this.2
    · simp at h3; exact h3
  · intro r hr
    exact (hi_putA p zf hI k v).kf.typed r hr
  · exact (sim_putA p zf hI hS k v).fn
  have hDl := costQU_qDl_le u m k (progS F (codePutM m).Rd) (P1of (codePutM m) p [.str k, .str v] [] zf F)
    (by simp [P1of, P0of]) (fun r hr => hK.typed r (by simpa [progS, codePutM] using hr))
    (fun a b b' h1 h2 => hS.fn a b b' (by simpa [progS, codePutM] using h1) (by simpa [progS, codePutM] using h2))
  have hIn := costQU_qIn_le u k (progS F (codePutM m).Rd) (P1of (codePutM m) p [.str k, .str v] [] zf F)
    (by simp [P1of, P0of])
  have eU : usedE (codePutM m) (codePutM m).Dl ++ usedE (codePutM m) (codePutM m).In =
      [(m, qDlM m), (m, KMapRun.qIn)] := by simp [usedE, codePutM]
  have eZ : Zof (codePutM m) p [.str k, .str v] [] zf F = [] := rfl
  have eG : (codePutM m).G = [] := rfl
  have eN : (codePutM m).N = [] := rfl
  have eO : (codePutM m).Out = [] := rfl
  have eR : (codePutM m).Rd = [m] := rfl
  unfold wAll
  rw [eU, eZ, eG, eN, eO]
  simp only [guardsRun, List.map, List.sum_cons, List.sum_nil, List.length_nil]
  rw [eR] at hDl hIn ⊢
  rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at hc ha ⊢ <;>
    simp [cellsT, cellsF, arityF, wCellsU, dedup] at hc ha ⊢ <;> omega

theorem delta_remove_subA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (p : Nat)
    (zf : Nat × List Val → Nat) (k : Str) (al : List Nat) :
    ∀ f ∈ deltaOf ⟨F, al⟩ p [.str k] [] zf (codeRemoveM m),
      f ∈ (kvGetR mR (.str k)).map (fun b => Fact.user m [.str k, b]) := by
  intro f hf
  unfold deltaOf at hf
  rw [mem_dedup, List.mem_append] at hf
  simp only [dmOf, dpOf, List.mem_filter, decide_eq_true_eq] at hf
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mem_remove p k zf F hI.kf] at h2
    have : ∃ x, f = .user m [.str k, x] := by
      apply Classical.byContradiction; intro hn
      exact h2 ⟨h1, hn⟩
    obtain ⟨x, rfl⟩ := this
    have hx : (Val.str k, x) ∈ mR := (hS.mem _ _).1 (mem_rows.2 h1)
    exact List.mem_map.2 ⟨x, mem_kvGetR.2 hx, rfl⟩
  · exact absurd ((mem_remove p k zf F hI.kf).1 h1).1 h2

theorem remove_wAllA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (u p : Nat)
    (zf : Nat × List Val → Nat) (k : Str) (al : List Nat) :
    wAll u ⟨F, al⟩ p o2 [.str k] [] zf (codeRemoveM m) ≤
      24 + 6 * cellsV u (.str k) + ((kvGetR mR (.str k)).map (cellsV u)).sum := by
  have hK := hI.kf
  have hsub := delta_remove_subA hI hS p zf k al
  have hnd : (deltaOf ⟨F, al⟩ p [.str k] [] zf (codeRemoveM m)).Nodup := nodup_dedup _
  have hc := sum_le_of_nodup_sub (cellsF u) _ _ hnd hsub
  have ha := sum_le_of_nodup_sub (fun f => 2 ^ arityF f) _ _ hnd hsub
  have h9 := s9All_leA hI u al p o2 [.str k] zf (codeRemoveM m)
  have hT := costU_TKV_le u m (conS F (FpOf (codeRemoveM m) p [.str k] [] zf F)
      (dmOf (codeRemoveM m) p [.str k] [] zf F) (dpOf (codeRemoveM m) p [.str k] [] zf F))
    (conParams p o2) k k ?_ ?_ ?_
  rotate_left
  · intro r hr
    simp only [conS] at hr
    have := mem_rows.1 hr
    simp only [dpOf, List.mem_filter] at this
    exact absurd ((mem_remove p k zf F hK).1 this.1).1 (by simpa using this.2)
  · intro r hr
    exact (hi_removeA p zf hI k).kf.typed r hr
  · exact (sim_removeA p zf hI hS k).fn
  have hRd : progS F (codeRemoveM m).Rd (.pre m) = rows F m := by simp [progS, codeRemoveM]
  have hDl := costQU_qDl_le u m k (progS F (codeRemoveM m).Rd) (P1of (codeRemoveM m) p [.str k] [] zf F)
    (by simp [P1of, P0of]) (fun r hr => hK.typed r (by rwa [hRd] at hr))
    (fun a b b' h1 h2 => hS.fn a b b' (by rwa [hRd] at h1) (by rwa [hRd] at h2))
  have hG := costU_gAbs_le u m k (progS F (codeRemoveM m).Rd) (P0of p [.str k] [])
    (by simp [P0of]) (fun r hr => hK.typed r (by rwa [hRd] at hr))
    (fun a b b' h1 h2 => hS.fn a b b' (by rwa [hRd] at h1) (by rwa [hRd] at h2))
  have eU : usedE (codeRemoveM m) (codeRemoveM m).Dl ++ usedE (codeRemoveM m) (codeRemoveM m).In =
      [(m, qDlM m)] := by simp [usedE, codeRemoveM]
  have eZ : Zof (codeRemoveM m) p [.str k] [] zf F = [] := rfl
  have eG : (codeRemoveM m).G = [(KMapRun.absentL, gAbsM m)] := rfl
  have eN : (codeRemoveM m).N = [] := rfl
  have eO : (codeRemoveM m).Out = [] := rfl
  have eR : (codeRemoveM m).Rd = [m] := rfl
  have hgr : ((guardsRun [(KMapRun.absentL, gAbsM m)] (progS F [m]) (P0of p [.str k] [])).map
      (fun g => costU u g (progS F [m]) (P0of p [.str k] []))).sum =
      costU u (gAbsM m) (progS F [m]) (P0of p [.str k] []) := by
    simp only [guardsRun]; split <;> simp
  unfold wAll
  rw [eU, eZ, eG, eN, eO]
  rw [eR] at hDl hG ⊢
  simp only [List.map, List.sum_cons, List.sum_nil, List.length_nil]
  rw [hgr]
  rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at hc ha ⊢ <;>
    simp [cellsT, cellsF, arityF, wCellsU, dedup] at hc ha ⊢ <;> omega

/-! ## `wbits_H`, `space_H` and observer charges -/

theorem put_wbitsA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (u p : Nat)
    (zf : Nat × List Val → Nat) (k v : Str) (al : List Nat) :
    wbitsH u ⟨F, al⟩ p o1 [.str k, .str v] [] zf ≤ 9 + cellsV u (.str k) + cellsV u (.str v) := by
  have hK := hI.kf
  have hsub := delta_put_subA hI hS p zf k v al
  have hnd : (deltaOf ⟨F, al⟩ p [.str k, .str v] [] zf (codePutM m)).Nodup := nodup_dedup _
  have ha := sum_le_of_nodup_sub (fun f => 2 ^ arityF f) _ _ hnd hsub
  have hdp : ∀ f ∈ dedup (dpOf (codePutM m) p [.str k, .str v] [] zf F), f ∈ [Fact.user m [.str k, .str v]] := by
    intro f hf
    simp only [mem_dedup, dpOf, List.mem_filter, decide_eq_true_eq] at hf
    rcases (mem_put p k v zf F hK).1 hf.1 with ⟨h3, _⟩ | rfl
    · exact absurd h3 hf.2
    · simp
  have hc := sum_le_of_nodup_sub (cellsF u) _ _ (nodup_dedup _) hdp
  unfold wbitsH
  simp only [hK.op1]
  rw [invoke_put p k v zf F hK al]
  simp only [List.length_nil, Nat.add_zero]
  rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at ha <;>
    simp [cellsT, cellsF, arityF] at hc ha ⊢ <;> omega

theorem remove_wbitsA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (u p : Nat)
    (zf : Nat × List Val → Nat) (k : Str) (al : List Nat) :
    wbitsH u ⟨F, al⟩ p o2 [.str k] [] zf ≤ 4 := by
  have hK := hI.kf
  have hsub := delta_remove_subA hI hS p zf k al
  have hnd : (deltaOf ⟨F, al⟩ p [.str k] [] zf (codeRemoveM m)).Nodup := nodup_dedup _
  have ha := sum_le_of_nodup_sub (fun f => 2 ^ arityF f) _ _ hnd hsub
  have hdp : dedup (dpOf (codeRemoveM m) p [.str k] [] zf F) = [] := by
    rw [dedup_eq_nil]; unfold dpOf; rw [List.filter_eq_nil_iff]
    intro f hf
    simpa using ((mem_remove p k zf F hK).1 hf).1
  unfold wbitsH
  simp only [hK.op2]
  by_cases hp : ∃ x, [.str k, x] ∈ rows F m
  · rw [invoke_remove_present p k zf F hK al hp]
    simp only [hdp, List.map_nil, List.sum_nil, List.length_nil, Nat.add_zero, Nat.zero_add]
    rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at ha <;> simp [arityF] at ha ⊢ <;> omega
  · rw [invoke_remove_absent p k zf F hK al hp]
    simp

theorem space_leA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) {u w : Nat} (h1 : 1 ≤ w) (hwu : w ≤ u) :
    spaceH u [m] F ≤ 3 * rhSpace w mR := by
  have hsub : ∀ f ∈ dedup (F.filter (fun f => f.isUser && decide (f.head ∈ [m]))),
      f ∈ mR.map (fun e => Fact.user m [e.1, e.2]) := by
    intro f hf
    simp only [mem_dedup, List.mem_filter, Bool.and_eq_true] at hf
    obtain ⟨a, b, rfl⟩ := hI.ty f hf.1 hf.2.1
    exact List.mem_map.2 ⟨(.str a, .str b), (hS.mem _ _).1 (mem_rows.2 hf.1), rfl⟩
  have hc := sum_le_of_nodup_sub (fun f => cellsF u f + 2 ^ arityF f) _ _ (nodup_dedup _) hsub
  unfold spaceH rhSpace
  refine Nat.le_trans hc ?_
  clear hc hsub hS
  induction mR with
  | nil => simp
  | cons e mR ih =>
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at ih ⊢
    have a1 := cellsV_anti e.1 h1 hwu
    have a2 := cellsV_anti e.2 h1 hwu
    simp [cellsF, cellsT, arityF] at ih ⊢
    omega

theorem obs_get_leA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (u : Nat) (k : Str) :
    obsH u (qGetM m) (.proj 0) (progS F [m]) (obsParams [.str k]) ≤
      6 + cellsV u (.str k) + ((kvGetR mR (.str k)).map (cellsV u)).sum := by
  have hK := hI.kf
  have hq := costQU_qGet_le u m k (progS F [m]) (obsParams [.str k]) (by simp [obsParams])
    (fun r hr => hK.typed r (by simpa [progS] using hr))
    (fun a b b' h1 h2 => hS.fn a b b' (by simpa [progS] using h1) (by simpa [progS] using h2))
  have hsub : ∀ t ∈ dedup (evalQ (qGetM m) (progS F [m]) (obsParams [.str k])),
      t ∈ (kvGetR mR (.str k)).map (fun b => [b]) := by
    intro t ht
    obtain ⟨x, _, hm, rfl, _⟩ := mem_qGet.1 (mem_dedup.1 ht)
    have : (Val.str k, x) ∈ mR := (hS.mem _ _).1 (by simpa [progS, obsParams] using hm)
    exact List.mem_map.2 ⟨x, mem_kvGetR.2 this, rfl⟩
  have hc := sum_le_of_nodup_sub (cellsT u) _ _ (nodup_dedup _) hsub
  unfold obsH
  simp only [Dec.charge, cellsR]
  rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at hc ⊢ <;> simp [cellsT] at hc ⊢ <;> omega

theorem obs_keys_leA {F : List FactL} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) (u : Nat) :
    obsH u (qKeysM m) (.proj 0) (progS F [m]) (obsParams []) ≤
      3 + 3 * mR.length + (mR.map (fun e => cellsV u e.1)).sum := by
  have hq := costQU_qKeys_le u m (progS F [m]) (obsParams [])
  have hr : (dedup (progS F [m] (.pre m))).length ≤ mR.length := by
    have hsub : ∀ t ∈ dedup (progS F [m] (.pre m)), t ∈ mR.map (fun e => [e.1, e.2]) := by
      intro t ht
      have ht' : t ∈ rows F m := by simpa [progS] using mem_dedup.1 ht
      obtain ⟨a, b, rfl⟩ := hI.kf.typed t ht'
      exact List.mem_map.2 ⟨_, (hS.mem _ _).1 ht', rfl⟩
    have := List.Nodup.length_le_of_subset (nodup_dedup _) hsub
    simpa using this
  have hsub : ∀ t ∈ dedup (evalQ (qKeysM m) (progS F [m]) (obsParams [])), t ∈ mR.map (fun e => [e.1]) := by
    intro t ht
    obtain ⟨a, b, _, _, hm, rfl⟩ := mem_qKeys.1 (mem_dedup.1 ht)
    exact List.mem_map.2 ⟨(a, b), (hS.mem _ _).1 (by simpa [progS] using hm), rfl⟩
  have hc := sum_le_of_nodup_sub (cellsT u) _ _ (nodup_dedup _) hsub
  unfold obsH
  simp only [Dec.charge, cellsR]
  have : ((mR.map (fun e => [e.1])).map (cellsT u)).sum = mR.length + (mR.map (fun e => cellsV u e.1)).sum := by
    clear hc hsub hr hq hS
    induction mR with
    | nil => rfl
    | cons e mR ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; simp [cellsT] at ih ⊢; omega
  omega

/-! ## One coop event -/

/-- FS-12.9 (μ = wc, `g ≡ 1`) at one honest event, with the `n`-term of `space_H`
dropped (it only weakens the right-hand side). -/
def GoodEvA (m o1 o2 c : Nat) (u : Nat) (σ : St) (s : SStep) (r : StepCharge) : Prop :=
  if ((KMapTA m o1 o2 c).tau s.op).isNone then (evCharges (KMapTA m o1 o2 c) u σ s).2.1 ≤ cMap * (r.time + 1)
  else (evCharges (KMapTA m o1 o2 c) u σ s).1.work ≤ cMap * (r.time + 1) ∧
    (evCharges (KMapTA m o1 o2 c) u σ s).1.wbits ≤ cMap * (r.wlive + 1) ∧
    (evCharges (KMapTA m o1 o2 c) u σ s).1.space ≤ cMap * (r.space + 1) ∧
    (evCharges (KMapTA m o1 o2 c) u σ s).1.wit ≤ cMap * ((evCharges (KMapTA m o1 o2 c) u σ s).2.2 + r.wlive + 1)

theorem event_putA {F : List FactL} {al : List Nat} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) (k v : Str) :
    GoodEvA m o1 o2 c u ⟨F, al⟩ (putS k v) (rh7Step w mR (putS k v)).1 ∧ (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (putS k v)).2 = true ∧
      HIA m o1 o2 c (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (putS k v)).1.F ∧
      SimA m (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (putS k v)).1.F (rh7Step w mR (putS k v)).2 := by
  have hK := hI.kf
  have hc : coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (putS k v) =
      (⟨FpOf (codePutM m) 2 [.str k, .str v] [] zf0 F, al ++ []⟩, true) := by
    unfold coopStep
    simp only [KMapTA, putS, sv, argVals, List.filterMap, if_true]
    rw [invoke_put 2 k v zf0 F hK al]
  have hr : rh7Step w mR (putS k v) =
      (⟨1 + cellsV w (.str k) + cellsV w (.str v) + ((kvGetR mR (.str k)).map (cellsV w)).head?.getD 0,
        1 + cellsV w (.str k) + cellsV w (.str v),
        rhSpace w (mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)]),
        kvSize (mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)])⟩,
       mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)]) := rfl
  have hS' := sim_putA 2 zf0 hI hS k v
  have hI' := hi_putA 2 zf0 hI k v
  rw [hc, hr]
  refine ⟨?_, rfl, hI', hS'⟩
  have ev : evCharges (KMapTA m o1 o2 c) u ⟨F, al⟩ (putS k v) =
      (⟨workH u false ⟨F, al⟩ 2 o1 [.str k, .str v] [] zf0, wbitsH u ⟨F, al⟩ 2 o1 [.str k, .str v] [] zf0,
        spaceH u [m] (FpOf (codePutM m) 2 [.str k, .str v] [] zf0 F), witH u []⟩, 0, cellsT u [.str k, .str v]) := by
    have e1 : (KMapTA m o1 o2 c).tau (putS k v).op = some o1 := rfl
    have e2 : argVals (putS k v) = [.str k, .str v] := rfl
    have e3 : (KMapTA m o1 o2 c).WK ⟨F, al⟩ (putS k v).op [.str k, .str v] = [] := rfl
    have e4 : (KMapTA m o1 o2 c).VK = [m] := rfl
    have e5 : (KMapTA m o1 o2 c).p = 2 := rfl
    unfold evCharges
    simp only [e1, e2, e3, e4, e5]
    rw [hc]
  have tk := cellsV_anti (.str k) h1 hwu
  have tv := cellsV_anti (.str v) h1 hwu
  have hw := Nat.le_trans (workH_le u ⟨F, al⟩ 2 o1 [.str k, .str v] [] zf0 (codePutM m) false hK.op1)
    (put_wAllA hI hS u 2 zf0 k v al)
  have hb := put_wbitsA hI hS u 2 zf0 k v al
  have hsp := space_leA hI' hS' h1 hwu
  have hold : ((kvGetR mR (.str k)).map (cellsV u)).sum ≤ ((kvGetR mR (.str k)).map (cellsV w)).head?.getD 0 := by
    rw [← kvGetR_len hS.nd]
    exact sum_le_sum _ _ _ (fun x _ => cellsV_anti x h1 hwu)
  unfold GoodEvA
  rw [ev]
  simp only [KMapTA, putS, Option.isNone_some, Bool.false_eq_true, if_false, witH, wCellsU, dedup, List.map_nil,
    List.sum_nil, cMap]
  simp only [ite_true, Option.isNone_some, Bool.false_eq_true, if_false]
  omega

theorem present_iffA {F : List FactL} {mR : KVMap} (hS : SimA m F mR) (k : Str) :
    (∃ x, [.str k, x] ∈ rows F m) ↔ kvGetR mR (.str k) ≠ [] := by
  constructor
  · rintro ⟨x, hx⟩ h
    have := mem_kvGetR.2 ((hS.mem _ _).1 hx)
    rw [h] at this; simp at this
  · intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x, (hS.mem _ _).2 (mem_kvGetR.1 hx)⟩

theorem event_remA {F : List FactL} {al : List Nat} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) (k : Str) :
    GoodEvA m o1 o2 c u ⟨F, al⟩ (remS k) (rh7Step w mR (remS k)).1 ∧ (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (remS k)).2 = true ∧
      HIA m o1 o2 c (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (remS k)).1.F ∧
      SimA m (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (remS k)).1.F (rh7Step w mR (remS k)).2 := by
  have hK := hI.kf
  have e1 : (KMapTA m o1 o2 c).tau (remS k).op = some o2 := rfl
  have e2 : argVals (remS k) = [.str k] := rfl
  have e3 : (KMapTA m o1 o2 c).WK ⟨F, al⟩ (remS k).op [.str k] = [] := rfl
  have e4 : (KMapTA m o1 o2 c).VK = [m] := rfl
  have e5 : (KMapTA m o1 o2 c).p = 2 := rfl
  have tk := cellsV_anti (.str k) h1 hwu
  have hw := Nat.le_trans (workH_le u ⟨F, al⟩ 2 o2 [.str k] [] zf0 (codeRemoveM m) false hK.op2)
    (remove_wAllA hI hS u 2 zf0 k al)
  have hb := remove_wbitsA hI hS u 2 zf0 k al
  have hold : ((kvGetR mR (.str k)).map (cellsV u)).sum ≤ ((kvGetR mR (.str k)).map (cellsV w)).sum :=
    sum_le_sum _ _ _ (fun x _ => cellsV_anti x h1 hwu)
  by_cases hp : ∃ x, [.str k, x] ∈ rows F m
  · have hc : coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (remS k) = (⟨FpOf (codeRemoveM m) 2 [.str k] [] zf0 F, al ++ []⟩, true) := by
      unfold coopStep
      simp only [e1, e2, e3, e5]
      rw [invoke_remove_present 2 k zf0 F hK al hp]
    obtain ⟨b, hb'⟩ : ∃ b, kvGetR mR (.str k) = [b] := by
      rcases kvGetR_cases mR hS.nd (.str k) with h | h
      · exact absurd h ((present_iffA hS k).1 hp)
      · exact h
    have hr : rh7Step w mR (remS k) =
        (⟨1 + cellsV w (.str k) + cellsV w b, 1 + cellsV w (.str k) + cellsV w b,
          rhSpace w (mR.filter (fun e => decide (e.1 ≠ .str k))), kvSize (mR.filter (fun e => decide (e.1 ≠ .str k)))⟩,
         mR.filter (fun e => decide (e.1 ≠ .str k))) := by
      simp only [rh7Step, remS, sv, rhStep, hb']
    have hS' := sim_removeA 2 zf0 hI hS k
    have hI' := hi_removeA 2 zf0 hI k
    have hsp := space_leA hI' hS' h1 hwu
    rw [hc, hr]
    refine ⟨?_, rfl, hI', hS'⟩
    unfold GoodEvA
    unfold evCharges
    simp only [e1, e2, e3, e4, e5]
    rw [hc]
    rw [hb'] at hold hw
    simp only [ite_true, Option.isNone_some, Bool.false_eq_true, if_false, witH, wCellsU, dedup, List.map_nil,
      List.sum_nil, cMap, List.map_cons, List.sum_cons] at hold hw ⊢
    omega
  · have hc : coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (remS k) = (⟨F, al⟩, true) := by
      unfold coopStep
      simp only [e1, e2, e3, e5]
      rw [invoke_remove_absent 2 k zf0 F hK al hp]
      rfl
    have hg : kvGetR mR (.str k) = [] := by
      apply Classical.byContradiction; intro h; exact hp ((present_iffA hS k).2 h)
    have hr : rh7Step w mR (remS k) =
        (⟨1 + cellsV w (.str k), 1 + cellsV w (.str k), rhSpace w mR, kvSize mR⟩, mR) := by
      simp only [rh7Step, remS, sv, rhStep, hg]
    have hsp := space_leA hI hS h1 hwu
    rw [hc, hr]
    refine ⟨?_, rfl, hI, hS⟩
    unfold GoodEvA
    unfold evCharges
    simp only [e1, e2, e3, e4, e5]
    rw [hc]
    rw [hg] at hw
    simp only [ite_true, Option.isNone_some, Bool.false_eq_true, if_false, witH, wCellsU, dedup, List.map_nil,
      List.sum_nil, cMap] at hw ⊢
    omega

theorem event_getA {F : List FactL} {al : List Nat} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) (k : Str) :
    GoodEvA m o1 o2 c u ⟨F, al⟩ (getS k) (rh7Step w mR (getS k)).1 ∧ (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (getS k)).2 = true ∧
      HIA m o1 o2 c (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (getS k)).1.F ∧
      SimA m (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (getS k)).1.F (rh7Step w mR (getS k)).2 := by
  have hc : coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ (getS k) = (⟨F, al⟩, true) := rfl
  have hr : rh7Step w mR (getS k) =
      (⟨1 + cellsV w (.str k) + ((kvGetR mR (.str k)).map (cellsV w)).sum, 0, rhSpace w mR, kvSize mR⟩, mR) := rfl
  rw [hc, hr]
  refine ⟨?_, rfl, hI, hS⟩
  have ho := obs_get_leA hI hS u k
  have tk := cellsV_anti (.str k) h1 hwu
  have hold : ((kvGetR mR (.str k)).map (cellsV u)).sum ≤ ((kvGetR mR (.str k)).map (cellsV w)).sum :=
    sum_le_sum _ _ _ (fun x _ => cellsV_anti x h1 hwu)
  have ev : (evCharges (KMapTA m o1 o2 c) u ⟨F, al⟩ (getS k)).2.1 = obsH u (qGetM m) (.proj 0) (progS F [m]) (obsParams [.str k]) := rfl
  unfold GoodEvA
  simp only [show ((KMapTA m o1 o2 c).tau (getS k).op).isNone = true from rfl, if_true, ite_true, ev, cMap]
  omega

theorem event_keysA {F : List FactL} {al : List Nat} {mR : KVMap} (hI : HIA m o1 o2 c F) (hS : SimA m F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) :
    GoodEvA m o1 o2 c u ⟨F, al⟩ keysS (rh7Step w mR keysS).1 ∧ (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ keysS).2 = true ∧
      HIA m o1 o2 c (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ keysS).1.F ∧
      SimA m (coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ keysS).1.F (rh7Step w mR keysS).2 := by
  have hc : coopStep (KMapTA m o1 o2 c) ⟨F, al⟩ keysS = (⟨F, al⟩, true) := rfl
  have hr : rh7Step w mR keysS =
      (⟨1 + (mR.map (fun e => cellsV w e.1)).sum, 0, rhSpace w mR, kvSize mR⟩, mR) := rfl
  rw [hc, hr]
  refine ⟨?_, rfl, hI, hS⟩
  have ho := obs_keys_leA hI hS u
  have hl := len_le_cells w mR
  have hs : (mR.map (fun e => cellsV u e.1)).sum ≤ (mR.map (fun e => cellsV w e.1)).sum :=
    sum_le_sum _ _ _ (fun x _ => cellsV_anti x.1 h1 hwu)
  have ev : (evCharges (KMapTA m o1 o2 c) u ⟨F, al⟩ keysS).2.1 = obsH u (qKeysM m) (.proj 0) (progS F [m]) (obsParams []) := rfl
  unfold GoodEvA
  simp only [show ((KMapTA m o1 o2 c).tau keysS.op).isNone = true from rfl, if_true, ite_true, ev, cMap]
  omega

theorem event_okA {σ : St} {mR : KVMap} (hI : HIA m o1 o2 c σ.F) (hS : SimA m σ.F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) {s : SStep} (hs : KVStep s) :
    GoodEvA m o1 o2 c u σ s (rh7Step w mR s).1 ∧ (coopStep (KMapTA m o1 o2 c) σ s).2 = true ∧
      HIA m o1 o2 c (coopStep (KMapTA m o1 o2 c) σ s).1.F ∧ SimA m (coopStep (KMapTA m o1 o2 c) σ s).1.F (rh7Step w mR s).2 := by
  obtain ⟨F, al⟩ := σ
  cases hs with
  | put k v => exact event_putA hI hS h1 hwu k v
  | rem k => exact event_remA hI hS h1 hwu k
  | get k => exact event_getA hI hS h1 hwu k
  | keys => exact event_keysA hI hS h1 hwu

/-! ## Every coop run -/

theorem hi_initA (hg0 : Gd m o1 o2 c) : HIA m o1 o2 c (σK0A m o1 o2 c).F where
  gd := hg0
  nu := by simp [nonUser, σ0, FK, Fact.isUser]
  ty := by intro f hf hu; simp [σ0, FK] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Fact.isUser] at hu

theorem sim_initA : SimA m (σK0A m o1 o2 c).F [] where
  mem := by intro a b; simp [σ0, FK, rows]
  ty := by simp
  nd := by simp

theorem induced_eqA : ∀ (ρ : SRun) (σ : St) (mR : KVMap), HIA m o1 o2 c σ.F → SimA m σ.F mR → (∀ s ∈ ρ, KVStep s) →
    induced (KMapTA m o1 o2 c) σ ρ = ρ
  | [], _, _, _, _, _ => rfl
  | s :: ρ, σ, mR, hI, hS, hρ => by
    obtain ⟨_, h2, h3, h4⟩ := event_okA hI hS (Nat.le_refl 1) (Nat.le_refl 1) (hρ s (by simp))
    simp only [induced, h2, if_true, List.singleton_append]
    rw [induced_eqA ρ _ _ h3 h4 (fun x hx => hρ x (by simp [hx]))]

theorem good_allA {u w : Nat} (h1 : 1 ≤ w) (hwu : w ≤ u) :
    ∀ (ρ : SRun) (σ : St) (mR : KVMap), HIA m o1 o2 c σ.F → SimA m σ.F mR → (∀ s ∈ ρ, KVStep s) →
      ∀ y ∈ ((coopStates (KMapTA m o1 o2 c) σ ρ).zip ρ).zip (rh7Exec w mR ρ), GoodEvA m o1 o2 c u y.1.1 y.1.2 y.2
  | [], _, _, _, _, _, y, hy => by simp [coopStates] at hy
  | s :: ρ, σ, mR, hI, hS, hρ, y, hy => by
    obtain ⟨h0, _, h3, h4⟩ := event_okA hI hS h1 hwu (hρ s (by simp))
    simp only [coopStates, rh7Exec, List.zip_cons_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h0
    · exact good_allA h1 hwu ρ _ _ h3 h4 (fun x hx => hρ x (by simp [hx])) y hy

/-- **MC-T22(a), χ = coop, symbolic [MC].** For **every** S-run ρ of `S_KV` (any length,
any keys and values, overwrites, failed and successful `remove`s, `get`, `keys`), every
honest event of the coop run of ρ satisfies the FS-12.9 inequalities (μ = wc, `g ≡ 1`,
`c = 32`) against the amended `R_hash` (`RHash7`, [Fix] 34) with FS-12.3's least-`w`
word size, at **every** `c_w ≥ 1` (C-4.7 states `c_w = 1`). -/
theorem kmap_grade_coopA (hg0 : Gd m o1 o2 c) (cw : Nat) (hcw : 1 ≤ cw) (ρ : SRun) (hρ : ∀ s ∈ ρ, KVStep s) :
    gradeCoop RHash7 (KMapTA m o1 o2 c) cw cMap (fun _ => 1) ρ = true := by
  have hind : induced (KMapTA m o1 o2 c) (KMapTA m o1 o2 c).σ₀ ρ = ρ := induced_eqA ρ (σK0A m o1 o2 c) [] (hi_initA hg0) sim_initA hρ
  have h1 := (wRep7_spec ρ).1
  have hwu : wRep RHash7 ρ ≤ wH cw (wRep RHash7 ρ) := by
    unfold wH; exact Nat.le_mul_of_pos_left _ hcw
  have hg := good_allA h1 hwu ρ (σK0A m o1 o2 c) [] (hi_initA hg0) sim_initA hρ
  unfold gradeCoop
  rw [Bool.and_eq_true]
  refine ⟨by rw [hind]; simp, ?_⟩
  rw [List.all_eq_true]
  intro e he
  unfold coopRecords at he
  simp only [hind] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  have hx' := mem_zip4 _ _ _ _ x hx
  have hgx := hg _ hx'
  unfold GoodEvA at hgx
  simp only [RHash7] at hgx ⊢
  split
  · rename_i hob
    simp only [Option.isNone_iff_eq_none] at hob
    have : ((KMapTA m o1 o2 c).tau x.1.2.op).isNone = true := by simpa [Option.isNone_iff_eq_none] using hob
    rw [if_pos this] at hgx
    simp only [Nat.mul_one, decide_eq_true_eq]
    exact hgx
  · rename_i hob
    have : ¬ ((KMapTA m o1 o2 c).tau x.1.2.op).isNone = true := by simpa using hob
    rw [if_neg this] at hgx
    simp only [Nat.mul_one, decide_eq_true_eq]
    obtain ⟨a, b, c, d⟩ := hgx
    refine ⟨a, b, Nat.le_trans c (Nat.mul_le_mul_left _ (by omega)), d⟩

/-! ## Observer `space_H` (FS-12.9 [Fix] X14), which `gradeCoop` does not check -/

theorem space_allA {u w : Nat} (h1 : 1 ≤ w) (hwu : w ≤ u) :
    ∀ (ρ : SRun) (σ : St) (mR : KVMap), HIA m o1 o2 c σ.F → SimA m σ.F mR → (∀ s ∈ ρ, KVStep s) →
      ∀ y ∈ ((coopStates (KMapTA m o1 o2 c) σ ρ).zip ρ).zip (rh7Exec w mR ρ),
        spaceH u [m] (coopStep (KMapTA m o1 o2 c) y.1.1 y.1.2).1.F ≤ 3 * y.2.space
  | [], _, _, _, _, _, y, hy => by simp [coopStates] at hy
  | s :: ρ, σ, mR, hI, hS, hρ, y, hy => by
    obtain ⟨_, _, h3, h4⟩ := event_okA hI hS h1 hwu (hρ s (by simp))
    simp only [coopStates, rh7Exec, List.zip_cons_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp only
      rw [rh7_space_next (hρ s (by simp))]
      exact space_leA h3 h4 h1 hwu
    · exact space_allA h1 hwu ρ _ _ h3 h4 (fun x hx => hρ x (by simp [hx])) y hy

/-- **FS-12.9's `space_H` at every honest event, observers included** (C-4.6 X14; F-016's
`gradeCoop` omits observer events' `space_H`): `space_H(t) ≤ 3·space_R(ρ̂, t̂)`. -/
theorem kmap_space_coopA (hg0 : Gd m o1 o2 c) (cw : Nat) (hcw : 1 ≤ cw) (ρ : SRun) (hρ : ∀ s ∈ ρ, KVStep s) :
    ∀ y ∈ ((coopStates (KMapTA m o1 o2 c) (KMapTA m o1 o2 c).σ₀ ρ).zip ρ).zip (RHash7.exec (wRep RHash7 ρ) ρ),
      spaceH (wH cw (wRep RHash7 ρ)) [m] (coopStep (KMapTA m o1 o2 c) y.1.1 y.1.2).1.F ≤ 3 * y.2.space :=
  space_allA (wRep7_spec ρ).1 (by unfold wH; exact Nat.le_mul_of_pos_left _ hcw) ρ (σK0A m o1 o2 c) [] (hi_initA hg0)
    sim_initA hρ

end Param

/-! ## Every admissible allocator -/

/-- `K_map`'s codes have no invention clause, so the post-state of an invocation does not
depend on the allocator's invention choice `zf` (FS-7 step 6 mints nothing). -/
theorem fpOf_put_zf (p : Nat) (args : List Val) (F : List FactL) (zf zf' : Nat × List Val → Nat) (m : Nat) :
    FpOf (codePutM m) p args [] zf F = FpOf (codePutM m) p args [] zf' F := rfl

theorem fpOf_remove_zf (p : Nat) (args : List Val) (F : List FactL) (zf zf' : Nat × List Val → Nat) (m : Nat) :
    FpOf (codeRemoveM m) p args [] zf F = FpOf (codeRemoveM m) p args [] zf' F := rfl

/-- **The coop host step of `K_map` is the same for every invention choice** (so the
allocator enters the coop run only through the installation `σ₀`): on every invariant
state, the invocation of `put`/`remove` has the same result for every `zf`. -/
theorem kmap_invoke_zf {m o1 o2 c : Nat} {F : List FactL} (hI : HIA m o1 o2 c F) (al : List Nat)
    (zf zf' : Nat × List Val → Nat) :
    (∀ k v, invoke L0 ⟨F, al⟩ 2 o1 [.str k, .str v] [] zf = invoke L0 ⟨F, al⟩ 2 o1 [.str k, .str v] [] zf') ∧
    (∀ k, invoke L0 ⟨F, al⟩ 2 o2 [.str k] [] zf = invoke L0 ⟨F, al⟩ 2 o2 [.str k] [] zf') := by
  have hK := hI.kf
  refine ⟨fun k v => ?_, fun k => ?_⟩
  · rw [invoke_put 2 k v zf F hK al, invoke_put 2 k v zf' F hK al, fpOf_put_zf 2 _ F zf zf']
  · by_cases hp : ∃ x, [.str k, x] ∈ rows F m
    · rw [invoke_remove_present 2 k zf F hK al hp, invoke_remove_present 2 k zf' F hK al hp,
        fpOf_remove_zf 2 _ F zf zf']
    · rw [invoke_remove_absent 2 k zf F hK al hp, invoke_remove_absent 2 k zf' F hK al hp]

/-- **MC-T22(a), χ = coop, for every admissible allocator** (R8 U-7 closed). For every
admissible allocator `A`, `K_map`'s script instantiates on Model-C4.5 at some choice
`[m, o₁, o₂, c]` (FS-0 side conditions `Gd`), and the coop cost check holds on the run
from that `σ₀(A)`, for every `c_w ≥ 1` and every S-run of `S_KV`, with the same constant
`c = 32`; observer `space_H` is bounded by `3·space_R` (M8-4's extra inequality). -/
theorem kmap_grade_coop_all {A : Allocator} (hA : AdmAlloc A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      instantiate Quintessence.C45.mrun5 genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) ∧
      (KMapTA m o1 o2 c).σ₀ = σ0 m o1 o2 c ∧
      ∀ cw, 1 ≤ cw → ∀ ρ : SRun, (∀ s ∈ ρ, KVStep s) →
        gradeCoop RHash7 (KMapTA m o1 o2 c) cw cMap (fun _ => 1) ρ = true ∧
        ∀ y ∈ ((coopStates (KMapTA m o1 o2 c) (KMapTA m o1 o2 c).σ₀ ρ).zip ρ).zip (RHash7.exec (wRep RHash7 ρ) ρ),
          spaceH (wH cw (wRep RHash7 ρ)) [m] (coopStep (KMapTA m o1 o2 c) y.1.1 y.1.2).1.F ≤ 3 * y.2.space := by
  obtain ⟨m, o1, o2, c, hg, _, hI⟩ := instantiate_KMap hA
  refine ⟨m, o1, o2, c, hg, by rw [Quintessence.C45.instantiate_mrun5]; exact hI, rfl, fun cw hcw ρ hρ =>
    ⟨kmap_grade_coopA hg cw hcw ρ hρ, kmap_space_coopA hg cw hcw ρ hρ⟩⟩

/-- Non-vacuity: a choice other than F-020's (`[20, 21, 22, 23]`) satisfies `Gd`, and on
it F-016's run `ρ₁` passes at `c = 32` and fails at `c = 0`. -/
theorem kmapTA_other_nonvacuous :
    Gd 20 21 22 23 ∧ gradeCoop RHash7 (KMapTA 20 21 22 23) 1 cMap (fun _ => 1) ρ1 = true ∧
      gradeCoop RHash7 (KMapTA 20 21 22 23) 1 0 (fun _ => 1) ρ1 = false :=
  ⟨by unfold Gd; decide, kmap_grade_coopA (by unfold Gd; decide) 1 (Nat.le_refl 1) ρ1 ρ1_kv, by decide⟩

end Quintessence.C49
