import Quintessence.C47Cost.CostLemmas
import Quintessence.C44.Accommodation.KMapInv

/-!
# MC-T22(a) for `K_map`, χ = coop, symbolically over every S-run (C-4.7)

Status: **Machine-checked**, symbolic.

C-4.7 MC-T22(a): "`K_map` (`κ = strictly transparent`, `c_w = 1`): there is `c` such
that, for χ = nc, every honest event satisfies the FS-12.9 inequalities with `g ≡ 1` in
`work_H`, `wbits_H`, `space_H` and `obs_H`, together with A6-w, including failed
`remove`s", against `R_hash` as amended by [Fix] 34.

Proved here for **χ = coop** (the nc half is not encoded: C-12.9-NC is ABSENT):

* `kmap_grade_coop`: for every S-run ρ of `S_KV` (`KVStep`: `put`/`remove`/`get`/`keys`
  with string arguments, any length, any values) and **every** `c_w ≥ 1`,
  `gradeCoop RHash7 KMapT c_w 32 (fun _ => 1) ρ = true` — F-016's decidable FS-12.9
  check, with FS-12.3's least-`w` word size `wRep RHash7 ρ̂`.
* `kmap_space_coop`: `space_H ≤ 3·space_R` at every honest event, **observers
  included** (FS-12.9 as amended by C-4.6 X14 reads `space_H` at observer events;
  F-016's `gradeCoop` does not check it there).
* `t1_family`: R7 T1's family `[put("a","x"^L), put("a","z")]` passes for every `L`;
  `t1_old_fails_cMap`: against C-4.6's `R_hash` it fails at `c = 32`, `L = 400`.
* Non-vacuity: `kmap_grade_ρ1_amended` (F-016's `ρ₁` satisfies `KVStep`),
  `kmap_grade_ρ1_c0` (at `c = 0` the check fails on `ρ₁`).

Method: a host invariant `HI` (non-user facts are exactly the installation batch's;
user facts are `Map` rows of strings), a simulation `Sim` between `F|Map` and
`R_hash`'s abstract map, and per-event upper bounds on each executed FS-12.6 step
(`workH_le`: `work_H ≤` the sum over all steps), using `CostLemmas`. The constants:
`put` costs at most `29 + 6·cells(k) + 3·cells(v) + cells(v_old)`, `remove` at most
`24 + 6·cells(k) + cells(v_old)`, against `time_R + 1 ≥ 2 + cells(k) + cells(v) + cells(v_old)`
(cells at `w_H ≥ w`, so `cells_{w_H} ≤ cells_w`). Without [Fix] 34's `cells(v_old)` on the
reference side the `put` bound fails (R7 T1).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Quintessence.C47Cost
open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc
open Quintessence.C45Cost

/-! ## Generic sums -/

theorem sum_le_of_nodup_sub {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (l M : List α), l.Nodup → (∀ a ∈ l, a ∈ M) → (l.map f).sum ≤ (M.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | a :: t, M, hn, hs => by
    have hn' := List.nodup_cons.1 hn
    have ha : a ∈ M := hs a (by simp)
    have hp : M.Perm (a :: M.erase a) := List.perm_cons_erase ha
    rw [(hp.map f).sum_nat]
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add_left
    apply sum_le_of_nodup_sub f t (M.erase a) hn'.2
    intro x hx
    have hxa : x ≠ a := fun e => hn'.1 (e ▸ hx)
    exact (List.mem_erase_of_ne hxa).2 (hs x (by simp [hx]))

/-! ## The coop-run invariant -/

abbrev σK0 : St := σ0 7 8 9 10

def nonUser (F : List FactL) : List FactL := F.filter (fun f => !f.isUser)

/-- Host-side invariant: the non-user facts are exactly the installation batch's,
and every user fact is a `Map` row of two strings. -/
structure HI (F : List FactL) : Prop where
  nu : nonUser F = FK 7 8 9 10
  ty : ∀ f ∈ F, f.isUser = true → ∃ a b, f = .user 7 [.str a, .str b]

/-- Simulation of `R_hash`'s abstract map by the host's `Map` rows. -/
structure Sim (F : List FactL) (mR : KVMap) : Prop where
  mem : ∀ a b : Val, [a, b] ∈ rows F 7 ↔ (a, b) ∈ mR
  ty : ∀ e ∈ mR, ∃ a b, e = (Val.str a, Val.str b)
  nd : (mR.map Prod.fst).Nodup

theorem filterMap_nonUser {β : Type} (g : FactL → Option β) (hg : ∀ f, f.isUser = true → g f = none) :
    ∀ F : List FactL, F.filterMap g = (nonUser F).filterMap g
  | [] => rfl
  | f :: F => by
    unfold nonUser
    by_cases h : f.isUser = true
    · simp [List.filterMap_cons, List.filter_cons, h, hg f h]
      exact filterMap_nonUser g hg F
    · simp [List.filterMap_cons, List.filter_cons, h]
      have := filterMap_nonUser g hg F
      unfold nonUser at this
      rw [this]

theorem mem_of_nonUser {F : List FactL} {f : FactL} (h : f ∈ nonUser F) : f ∈ F := (List.mem_filter.1 h).1

theorem mem_nonUser {F : List FactL} {f : FactL} (h : f ∈ F) (hu : f.isUser = false) : f ∈ nonUser F :=
  List.mem_filter.2 ⟨h, by simp [hu]⟩

theorem HI.findOp_eq {F : List FactL} (h : HI F) (o : Nat) : findOp F o = findOp (FK 7 8 9 10) o := by
  unfold findOp opOf
  rw [filterMap_nonUser _ _ F, h.nu]
  · intro f hf; cases f <;> simp_all [Fact.isUser]

theorem HI.kf {F : List FactL} (h : HI F) : KF 7 8 9 F where
  op1 := by rw [h.findOp_eq]; decide
  op2 := by rw [h.findOp_eq]; decide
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

theorem keys_fn : ∀ (mR : KVMap), (mR.map Prod.fst).Nodup → ∀ a b b', (a, b) ∈ mR → (a, b') ∈ mR → b = b'
  | [], _, _, _, _, e1, _ => by simp at e1
  | e :: mR, hn, a, b, b', e1, e2 => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons] at e1 e2
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · rw [← e1] at e2; simp at e2; exact e2.symm
    · exact absurd ⟨_, e2, by rw [← e1]⟩ hn.1
    · exact absurd ⟨_, e1, by rw [← e2]⟩ hn.1
    · exact keys_fn mR hn.2 a b b' e1 e2

theorem Sim.fn {F : List FactL} {mR : KVMap} (h : Sim F mR) : Fn 7 F := by
  intro a b b' h1 h2
  exact keys_fn mR h.nd a b b' ((h.mem a b).1 h1) ((h.mem a b').1 h2)

theorem nonUser_applyΔ {F del ins : List FactL} (hd : ∀ f ∈ del, f.isUser = true) (hi : ∀ f ∈ ins, f.isUser = true) :
    nonUser (applyΔ F del ins) = nonUser F := by
  unfold nonUser applyΔ
  rw [List.filter_append, List.filter_filter]
  have h2 : (dedup (ins.filter (fun f => decide (f ∉ F)))).filter (fun f => !f.isUser) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf
    have := hi f (List.mem_filter.1 (mem_dedup.1 hf)).1
    simp [this]
  rw [h2, List.append_nil]
  apply List.filter_congr
  intro f _
  by_cases hu : f.isUser = true
  · simp [hu]
  · have : f ∉ del := fun hf => hu (hd f hf)
    simp [hu, this]

/-! ## `work_H` and `wbits_H` as sums of the executed steps (upper bound) -/

section WB
variable (u : Nat) (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
  (code : Code Formula Query)

/-- The steps-9 charge with every triggered guard counted (an upper bound for both `ν`). -/
def s9All : Nat :=
  let F' := FpOf code p args w zf σ.F
  let dm := dmOf code p args w zf σ.F
  let dp := dpOf code p args w zf σ.F
  ((trig L0 σ.F dm dp).map (fun e => costU u e.2.2 (conS σ.F F' dm dp) (conParams p o))).sum

/-- Every executed-step charge of FS-12.6, all steps counted. -/
def wAll : Nat :=
  let S := progS σ.F code.Rd
  let P0 := P0of p args w
  let P1 := P1of code p args w zf σ.F
  let Δ := deltaOf σ p args w zf code
  (cellsT u args + wCellsU u w + (dedup code.Rd).length) +
  ((guardsRun code.G S P0).map (fun g => costU u g S P0)).sum +
  ((code.N.map (fun q => costQU u q S P0)).sum + (Zof code p args w zf σ.F).length) +
  (((usedE code code.Dl ++ usedE code code.In).map (fun e => costQU u e.2 S P1)).sum + (Δ.map (cellsF u)).sum) +
  s9All u σ p o args w zf code +
  ((code.Out.map (fun q => costQU u q (progS (FpOf code p args w zf σ.F) code.Rd) P1)).sum +
    (Δ.map (fun f => 2 ^ arityF f)).sum)

theorem sum_filter_le {α : Type} (l : List α) (q : α → Bool) (f : α → Nat) :
    ((l.filter q).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.filter_cons]; split <;> simp <;> omega

theorem workH_le (utv : Bool) (hop : findOp σ.F o = some code) :
    workH u utv σ p o args w zf ≤ wAll u σ p o args w zf code := by
  have h9 := sum_filter_le (trig L0 σ.F (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F))
    (fun e => !utv || decide (e.2.1 = SELF))
    (fun e => costU u e.2.2 (conS σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F)
      (dpOf code p args w zf σ.F)) (conParams p o))
  unfold workH wAll s9All
  rw [hop]
  simp only
  repeat' split
  all_goals omega

end WB

/-! ## `R_hash`'s lookup -/

theorem mem_kvGetR {m : KVMap} {k x : Val} : x ∈ kvGetR m k ↔ (k, x) ∈ m := by
  unfold kvGetR
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩; exact he
  · intro h; exact ⟨(k, x), ⟨h, rfl⟩, rfl⟩

theorem kvGetR_cases : ∀ (m : KVMap), (m.map Prod.fst).Nodup → ∀ k, kvGetR m k = [] ∨ ∃ b, kvGetR m k = [b]
  | [], _, k => Or.inl rfl
  | e :: m, hn, k => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    unfold kvGetR
    by_cases he : e.1 = k
    · right; refine ⟨e.2, ?_⟩
      have : m.filter (fun e => decide (e.1 = k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hk
        simp at hk
        exact hn.1 ⟨x, hx, by rw [hk, he]⟩
      simp [List.filter_cons, he, this]
    · have := kvGetR_cases m hn.2 k
      unfold kvGetR at this
      rw [List.filter_cons_of_neg (by simpa using he)]; exact this

/-! ## Preservation by `put` and `remove` -/

section Pres
variable {F : List FactL} {mR : KVMap} (p : Nat) (zf : Nat × List Val → Nat)

theorem hi_put (hI : HI F) (k v : Str) : HI (FpOf (codePutM 7) p [.str k, .str v] [] zf F) where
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

theorem sim_put (hI : HI F) (hS : Sim F mR) (k v : Str) :
    Sim (FpOf (codePutM 7) p [.str k, .str v] [] zf F) (mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)]) where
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

theorem hi_remove (hI : HI F) (k : Str) : HI (FpOf (codeRemoveM 7) p [.str k] [] zf F) where
  nu := by
    unfold FpOf
    rw [nonUser_applyΔ, hI.nu]
    · intro f hf; obtain ⟨_, _, _, rfl⟩ := (mem_delRem p k zf F).1 hf; rfl
    · intro f hf; rw [insRem_nil] at hf; simp at hf
  ty := by
    intro f hf hu
    exact hI.ty f ((mem_remove p k zf F hI.kf).1 hf).1 hu

theorem sim_remove (hI : HI F) (hS : Sim F mR) (k : Str) :
    Sim (FpOf (codeRemoveM 7) p [.str k] [] zf F) (mR.filter (fun e => decide (e.1 ≠ .str k))) where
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

theorem trig_HI {F : List FactL} (hI : HI F) (dm dp : List FactL) :
    trig L0 F dm dp = (if touches (scope L0 (TKVM 7)) (dm ++ dp) then [(10, SELF, TKVM 7)] else []) := by
  unfold trig
  rw [filterMap_nonUser _ _ F, hI.nu]
  · simp only [FK, List.filterMap_cons, List.filterMap_nil]
    split <;> simp_all
  · intro f hf; cases f <;> simp_all [Fact.isUser]

theorem s9All_le {F : List FactL} (hI : HI F) (u : Nat) (al : List Nat) (p o : Nat) (args : List Val)
    (zf : Nat × List Val → Nat) (code : Code Formula Query) :
    s9All u ⟨F, al⟩ p o args [] zf code ≤
      costU u (TKVM 7) (conS F (FpOf code p args [] zf F) (dmOf code p args [] zf F) (dpOf code p args [] zf F))
        (conParams p o) := by
  unfold s9All
  simp only
  rw [trig_HI hI]
  split <;> simp

theorem cellsF_user (u : Nat) (vs : List Val) : cellsF u (.user 7 vs) = cellsT u vs := rfl

/-- The deletions and insertions of `put(k, v)` are `Map(k, v_old)` (if present) and `Map(k, v)`. -/
theorem delta_put_sub {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) (p : Nat)
    (zf : Nat × List Val → Nat) (k v : Str) (al : List Nat) :
    ∀ f ∈ deltaOf ⟨F, al⟩ p [.str k, .str v] [] zf (codePutM 7),
      f ∈ (kvGetR mR (.str k)).map (fun b => Fact.user 7 [.str k, b]) ++ [Fact.user 7 [.str k, .str v]] := by
  intro f hf
  unfold deltaOf at hf
  rw [mem_dedup, List.mem_append] at hf
  simp only [dmOf, dpOf, List.mem_filter, decide_eq_true_eq] at hf
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mem_put p k v zf F hI.kf] at h2
    have : ∃ x, f = .user 7 [.str k, x] := by
      apply Classical.byContradiction; intro hn
      exact h2 (Or.inl ⟨h1, hn⟩)
    obtain ⟨x, rfl⟩ := this
    have hx : (Val.str k, x) ∈ mR := (hS.mem _ _).1 (mem_rows.2 h1)
    exact List.mem_append_left _ (List.mem_map.2 ⟨x, mem_kvGetR.2 hx, rfl⟩)
  · rcases (mem_put p k v zf F hI.kf).1 h1 with ⟨h3, _⟩ | rfl
    · exact absurd h3 h2
    · simp

theorem put_wAll {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) (u p : Nat)
    (zf : Nat × List Val → Nat) (k v : Str) (al : List Nat) :
    wAll u ⟨F, al⟩ p 8 [.str k, .str v] [] zf (codePutM 7) ≤
      29 + 6 * cellsV u (.str k) + 3 * cellsV u (.str v) + ((kvGetR mR (.str k)).map (cellsV u)).sum := by
  have hK := hI.kf
  have hsub := delta_put_sub hI hS p zf k v al
  have hnd : (deltaOf ⟨F, al⟩ p [.str k, .str v] [] zf (codePutM 7)).Nodup := nodup_dedup _
  have hc := sum_le_of_nodup_sub (cellsF u) _ _ hnd hsub
  have ha := sum_le_of_nodup_sub (fun f => 2 ^ arityF f) _ _ hnd hsub
  have h9 := s9All_le hI u al p 8 [.str k, .str v] zf (codePutM 7)
  have hT := costU_TKV_le u 7 (conS F (FpOf (codePutM 7) p [.str k, .str v] [] zf F)
      (dmOf (codePutM 7) p [.str k, .str v] [] zf F) (dpOf (codePutM 7) p [.str k, .str v] [] zf F))
    (conParams p 8) k v ?_ ?_ ?_
  rotate_left
  · intro r hr
    simp only [conS] at hr
    have := mem_rows.1 hr
    simp only [dpOf, List.mem_filter] at this
    rcases (mem_put p k v zf F hK).1 this.1 with ⟨h3, _⟩ | h3
    · simp at this; exact absurd h3 this.2
    · simp at h3; exact h3
  · intro r hr
    exact (hi_put p zf hI k v).kf.typed r hr
  · exact (sim_put p zf hI hS k v).fn
  have hDl := costQU_qDl_le u 7 k (progS F (codePutM 7).Rd) (P1of (codePutM 7) p [.str k, .str v] [] zf F)
    (by simp [P1of, P0of]) (fun r hr => hK.typed r (by simpa [progS, codePutM] using hr))
    (fun a b b' h1 h2 => hS.fn a b b' (by simpa [progS, codePutM] using h1) (by simpa [progS, codePutM] using h2))
  have hIn := costQU_qIn_le u k (progS F (codePutM 7).Rd) (P1of (codePutM 7) p [.str k, .str v] [] zf F)
    (by simp [P1of, P0of])
  have eU : usedE (codePutM 7) (codePutM 7).Dl ++ usedE (codePutM 7) (codePutM 7).In =
      [(7, qDlM 7), (7, KMapRun.qIn)] := rfl
  have eZ : Zof (codePutM 7) p [.str k, .str v] [] zf F = [] := rfl
  have eG : (codePutM 7).G = [] := rfl
  have eN : (codePutM 7).N = [] := rfl
  have eO : (codePutM 7).Out = [] := rfl
  have eR : (codePutM 7).Rd = [7] := rfl
  unfold wAll
  rw [eU, eZ, eG, eN, eO]
  simp only [guardsRun, List.map, List.sum_cons, List.sum_nil, List.length_nil]
  rw [eR] at hDl hIn ⊢
  rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at hc ha ⊢ <;>
    simp [cellsT, cellsF, arityF, wCellsU, dedup] at hc ha ⊢ <;> omega

theorem delta_remove_sub {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) (p : Nat)
    (zf : Nat × List Val → Nat) (k : Str) (al : List Nat) :
    ∀ f ∈ deltaOf ⟨F, al⟩ p [.str k] [] zf (codeRemoveM 7),
      f ∈ (kvGetR mR (.str k)).map (fun b => Fact.user 7 [.str k, b]) := by
  intro f hf
  unfold deltaOf at hf
  rw [mem_dedup, List.mem_append] at hf
  simp only [dmOf, dpOf, List.mem_filter, decide_eq_true_eq] at hf
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mem_remove p k zf F hI.kf] at h2
    have : ∃ x, f = .user 7 [.str k, x] := by
      apply Classical.byContradiction; intro hn
      exact h2 ⟨h1, hn⟩
    obtain ⟨x, rfl⟩ := this
    have hx : (Val.str k, x) ∈ mR := (hS.mem _ _).1 (mem_rows.2 h1)
    exact List.mem_map.2 ⟨x, mem_kvGetR.2 hx, rfl⟩
  · exact absurd ((mem_remove p k zf F hI.kf).1 h1).1 h2

theorem remove_wAll {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) (u p : Nat)
    (zf : Nat × List Val → Nat) (k : Str) (al : List Nat) :
    wAll u ⟨F, al⟩ p 9 [.str k] [] zf (codeRemoveM 7) ≤
      24 + 6 * cellsV u (.str k) + ((kvGetR mR (.str k)).map (cellsV u)).sum := by
  have hK := hI.kf
  have hsub := delta_remove_sub hI hS p zf k al
  have hnd : (deltaOf ⟨F, al⟩ p [.str k] [] zf (codeRemoveM 7)).Nodup := nodup_dedup _
  have hc := sum_le_of_nodup_sub (cellsF u) _ _ hnd hsub
  have ha := sum_le_of_nodup_sub (fun f => 2 ^ arityF f) _ _ hnd hsub
  have h9 := s9All_le hI u al p 9 [.str k] zf (codeRemoveM 7)
  have hT := costU_TKV_le u 7 (conS F (FpOf (codeRemoveM 7) p [.str k] [] zf F)
      (dmOf (codeRemoveM 7) p [.str k] [] zf F) (dpOf (codeRemoveM 7) p [.str k] [] zf F))
    (conParams p 9) k k ?_ ?_ ?_
  rotate_left
  · intro r hr
    simp only [conS] at hr
    have := mem_rows.1 hr
    simp only [dpOf, List.mem_filter] at this
    exact absurd ((mem_remove p k zf F hK).1 this.1).1 (by simpa using this.2)
  · intro r hr
    exact (hi_remove p zf hI k).kf.typed r hr
  · exact (sim_remove p zf hI hS k).fn
  have hRd : progS F (codeRemoveM 7).Rd (.pre 7) = rows F 7 := by simp [progS, codeRemoveM]
  have hDl := costQU_qDl_le u 7 k (progS F (codeRemoveM 7).Rd) (P1of (codeRemoveM 7) p [.str k] [] zf F)
    (by simp [P1of, P0of]) (fun r hr => hK.typed r (by rwa [hRd] at hr))
    (fun a b b' h1 h2 => hS.fn a b b' (by rwa [hRd] at h1) (by rwa [hRd] at h2))
  have hG := costU_gAbs_le u 7 k (progS F (codeRemoveM 7).Rd) (P0of p [.str k] [])
    (by simp [P0of]) (fun r hr => hK.typed r (by rwa [hRd] at hr))
    (fun a b b' h1 h2 => hS.fn a b b' (by rwa [hRd] at h1) (by rwa [hRd] at h2))
  have eU : usedE (codeRemoveM 7) (codeRemoveM 7).Dl ++ usedE (codeRemoveM 7) (codeRemoveM 7).In =
      [(7, qDlM 7)] := rfl
  have eZ : Zof (codeRemoveM 7) p [.str k] [] zf F = [] := rfl
  have eG : (codeRemoveM 7).G = [(KMapRun.absentL, gAbsM 7)] := rfl
  have eN : (codeRemoveM 7).N = [] := rfl
  have eO : (codeRemoveM 7).Out = [] := rfl
  have eR : (codeRemoveM 7).Rd = [7] := rfl
  have hgr : ((guardsRun [(KMapRun.absentL, gAbsM 7)] (progS F [7]) (P0of p [.str k] [])).map
      (fun g => costU u g (progS F [7]) (P0of p [.str k] []))).sum =
      costU u (gAbsM 7) (progS F [7]) (P0of p [.str k] []) := by
    simp only [guardsRun]; split <;> simp
  unfold wAll
  rw [eU, eZ, eG, eN, eO]
  rw [eR] at hDl hG ⊢
  simp only [List.map, List.sum_cons, List.sum_nil, List.length_nil]
  rw [hgr]
  rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at hc ha ⊢ <;>
    simp [cellsT, cellsF, arityF, wCellsU, dedup] at hc ha ⊢ <;> omega

/-! ## `wbits_H`, `space_H` and observer charges -/

theorem put_wbits {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) (u p : Nat)
    (zf : Nat × List Val → Nat) (k v : Str) (al : List Nat) :
    wbitsH u ⟨F, al⟩ p 8 [.str k, .str v] [] zf ≤ 9 + cellsV u (.str k) + cellsV u (.str v) := by
  have hK := hI.kf
  have hsub := delta_put_sub hI hS p zf k v al
  have hnd : (deltaOf ⟨F, al⟩ p [.str k, .str v] [] zf (codePutM 7)).Nodup := nodup_dedup _
  have ha := sum_le_of_nodup_sub (fun f => 2 ^ arityF f) _ _ hnd hsub
  have hdp : ∀ f ∈ dedup (dpOf (codePutM 7) p [.str k, .str v] [] zf F), f ∈ [Fact.user 7 [.str k, .str v]] := by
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

theorem remove_wbits {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) (u p : Nat)
    (zf : Nat × List Val → Nat) (k : Str) (al : List Nat) :
    wbitsH u ⟨F, al⟩ p 9 [.str k] [] zf ≤ 4 := by
  have hK := hI.kf
  have hsub := delta_remove_sub hI hS p zf k al
  have hnd : (deltaOf ⟨F, al⟩ p [.str k] [] zf (codeRemoveM 7)).Nodup := nodup_dedup _
  have ha := sum_le_of_nodup_sub (fun f => 2 ^ arityF f) _ _ hnd hsub
  have hdp : dedup (dpOf (codeRemoveM 7) p [.str k] [] zf F) = [] := by
    rw [dedup_eq_nil]; unfold dpOf; rw [List.filter_eq_nil_iff]
    intro f hf
    simpa using ((mem_remove p k zf F hK).1 hf).1
  unfold wbitsH
  simp only [hK.op2]
  by_cases hp : ∃ x, [.str k, x] ∈ rows F 7
  · rw [invoke_remove_present p k zf F hK al hp]
    simp only [hdp, List.map_nil, List.sum_nil, List.length_nil, Nat.add_zero, Nat.zero_add]
    rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at ha <;> simp [arityF] at ha ⊢ <;> omega
  · rw [invoke_remove_absent p k zf F hK al hp]
    simp

theorem space_le {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) {u w : Nat} (h1 : 1 ≤ w) (hwu : w ≤ u) :
    spaceH u [7] F ≤ 3 * rhSpace w mR := by
  have hsub : ∀ f ∈ dedup (F.filter (fun f => f.isUser && decide (f.head ∈ [7]))),
      f ∈ mR.map (fun e => Fact.user 7 [e.1, e.2]) := by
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

theorem kvGetR_len {mR : KVMap} (hn : (mR.map Prod.fst).Nodup) (k : Val) (f : Val → Nat) :
    ((kvGetR mR k).map f).sum = ((kvGetR mR k).map f).head?.getD 0 := by
  rcases kvGetR_cases mR hn k with h | ⟨b, h⟩ <;> rw [h] <;> simp

theorem obs_get_le {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) (u : Nat) (k : Str) :
    obsH u (qGetM 7) (.proj 0) (progS F [7]) (obsParams [.str k]) ≤
      6 + cellsV u (.str k) + ((kvGetR mR (.str k)).map (cellsV u)).sum := by
  have hK := hI.kf
  have hq := costQU_qGet_le u 7 k (progS F [7]) (obsParams [.str k]) (by simp [obsParams])
    (fun r hr => hK.typed r (by simpa [progS] using hr))
    (fun a b b' h1 h2 => hS.fn a b b' (by simpa [progS] using h1) (by simpa [progS] using h2))
  have hsub : ∀ t ∈ dedup (evalQ (qGetM 7) (progS F [7]) (obsParams [.str k])),
      t ∈ (kvGetR mR (.str k)).map (fun b => [b]) := by
    intro t ht
    obtain ⟨x, _, hm, rfl, _⟩ := mem_qGet.1 (mem_dedup.1 ht)
    have : (Val.str k, x) ∈ mR := (hS.mem _ _).1 (by simpa [progS, obsParams] using hm)
    exact List.mem_map.2 ⟨x, mem_kvGetR.2 this, rfl⟩
  have hc := sum_le_of_nodup_sub (cellsT u) _ _ (nodup_dedup _) hsub
  unfold obsH
  simp only [Dec.charge, cellsR]
  rcases kvGetR_cases mR hS.nd (.str k) with h | ⟨b, h⟩ <;> rw [h] at hc ⊢ <;> simp [cellsT] at hc ⊢ <;> omega

theorem obs_keys_le {F : List FactL} {mR : KVMap} (hI : HI F) (hS : Sim F mR) (u : Nat) :
    obsH u (qKeysM 7) (.proj 0) (progS F [7]) (obsParams []) ≤
      3 + 3 * mR.length + (mR.map (fun e => cellsV u e.1)).sum := by
  have hq := costQU_qKeys_le u 7 (progS F [7]) (obsParams [])
  have hr : (dedup (progS F [7] (.pre 7))).length ≤ mR.length := by
    have hsub : ∀ t ∈ dedup (progS F [7] (.pre 7)), t ∈ mR.map (fun e => [e.1, e.2]) := by
      intro t ht
      have ht' : t ∈ rows F 7 := by simpa [progS] using mem_dedup.1 ht
      obtain ⟨a, b, rfl⟩ := hI.kf.typed t ht'
      exact List.mem_map.2 ⟨_, (hS.mem _ _).1 ht', rfl⟩
    have := List.Nodup.length_le_of_subset (nodup_dedup _) hsub
    simpa using this
  have hsub : ∀ t ∈ dedup (evalQ (qKeysM 7) (progS F [7]) (obsParams [])), t ∈ mR.map (fun e => [e.1]) := by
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

/-- FS-12.2 S-runs of `S_KV`: every step is `put(k, v)`, `remove(k)`, `get(k)` or `keys()`
with string arguments (S_KV's signature). -/
inductive KVStep : SStep → Prop
  | put (k v : Str) : KVStep (putS k v)
  | rem (k : Str) : KVStep (remS k)
  | get (k : Str) : KVStep (getS k)
  | keys : KVStep keysS

/-- The grade constant proved for MC-T22(a). -/
def cMap : Nat := 32

/-- FS-12.9 (μ = wc, `g ≡ 1`) at one honest event, with the `n`-term of `space_H`
dropped (it only weakens the right-hand side). -/
def GoodEv (u : Nat) (σ : St) (s : SStep) (r : StepCharge) : Prop :=
  if (KMapT.tau s.op).isNone then (evCharges KMapT u σ s).2.1 ≤ cMap * (r.time + 1)
  else (evCharges KMapT u σ s).1.work ≤ cMap * (r.time + 1) ∧
    (evCharges KMapT u σ s).1.wbits ≤ cMap * (r.wlive + 1) ∧
    (evCharges KMapT u σ s).1.space ≤ cMap * (r.space + 1) ∧
    (evCharges KMapT u σ s).1.wit ≤ cMap * ((evCharges KMapT u σ s).2.2 + r.wlive + 1)

theorem event_put {F : List FactL} {al : List Nat} {mR : KVMap} (hI : HI F) (hS : Sim F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) (k v : Str) :
    GoodEv u ⟨F, al⟩ (putS k v) (rh7Step w mR (putS k v)).1 ∧ (coopStep KMapT ⟨F, al⟩ (putS k v)).2 = true ∧
      HI (coopStep KMapT ⟨F, al⟩ (putS k v)).1.F ∧
      Sim (coopStep KMapT ⟨F, al⟩ (putS k v)).1.F (rh7Step w mR (putS k v)).2 := by
  have hK := hI.kf
  have hc : coopStep KMapT ⟨F, al⟩ (putS k v) =
      (⟨FpOf (codePutM 7) 2 [.str k, .str v] [] zf0 F, al ++ []⟩, true) := by
    unfold coopStep
    simp only [KMapT, putS, sv, argVals, List.filterMap, if_true]
    rw [invoke_put 2 k v zf0 F hK al]
  have hr : rh7Step w mR (putS k v) =
      (⟨1 + cellsV w (.str k) + cellsV w (.str v) + ((kvGetR mR (.str k)).map (cellsV w)).head?.getD 0,
        1 + cellsV w (.str k) + cellsV w (.str v),
        rhSpace w (mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)]),
        kvSize (mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)])⟩,
       mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)]) := rfl
  have hS' := sim_put 2 zf0 hI hS k v
  have hI' := hi_put 2 zf0 hI k v
  rw [hc, hr]
  refine ⟨?_, rfl, hI', hS'⟩
  have ev : evCharges KMapT u ⟨F, al⟩ (putS k v) =
      (⟨workH u false ⟨F, al⟩ 2 8 [.str k, .str v] [] zf0, wbitsH u ⟨F, al⟩ 2 8 [.str k, .str v] [] zf0,
        spaceH u [7] (FpOf (codePutM 7) 2 [.str k, .str v] [] zf0 F), witH u []⟩, 0, cellsT u [.str k, .str v]) := by
    have e1 : KMapT.tau (putS k v).op = some 8 := rfl
    have e2 : argVals (putS k v) = [.str k, .str v] := rfl
    have e3 : KMapT.WK ⟨F, al⟩ (putS k v).op [.str k, .str v] = [] := rfl
    have e4 : KMapT.VK = [7] := rfl
    have e5 : KMapT.p = 2 := rfl
    unfold evCharges
    simp only [e1, e2, e3, e4, e5]
    rw [hc]
  have tk := cellsV_anti (.str k) h1 hwu
  have tv := cellsV_anti (.str v) h1 hwu
  have hw := Nat.le_trans (workH_le u ⟨F, al⟩ 2 8 [.str k, .str v] [] zf0 (codePutM 7) false hK.op1)
    (put_wAll hI hS u 2 zf0 k v al)
  have hb := put_wbits hI hS u 2 zf0 k v al
  have hsp := space_le hI' hS' h1 hwu
  have hold : ((kvGetR mR (.str k)).map (cellsV u)).sum ≤ ((kvGetR mR (.str k)).map (cellsV w)).head?.getD 0 := by
    rw [← kvGetR_len hS.nd]
    exact sum_le_sum _ _ _ (fun x _ => cellsV_anti x h1 hwu)
  unfold GoodEv
  rw [ev]
  simp only [KMapT, putS, Option.isNone_some, Bool.false_eq_true, if_false, witH, wCellsU, dedup, List.map_nil,
    List.sum_nil, cMap]
  simp only [ite_true, Option.isNone_some, Bool.false_eq_true, if_false]
  omega

theorem present_iff {F : List FactL} {mR : KVMap} (hS : Sim F mR) (k : Str) :
    (∃ x, [.str k, x] ∈ rows F 7) ↔ kvGetR mR (.str k) ≠ [] := by
  constructor
  · rintro ⟨x, hx⟩ h
    have := mem_kvGetR.2 ((hS.mem _ _).1 hx)
    rw [h] at this; simp at this
  · intro h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x, (hS.mem _ _).2 (mem_kvGetR.1 hx)⟩

theorem event_rem {F : List FactL} {al : List Nat} {mR : KVMap} (hI : HI F) (hS : Sim F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) (k : Str) :
    GoodEv u ⟨F, al⟩ (remS k) (rh7Step w mR (remS k)).1 ∧ (coopStep KMapT ⟨F, al⟩ (remS k)).2 = true ∧
      HI (coopStep KMapT ⟨F, al⟩ (remS k)).1.F ∧
      Sim (coopStep KMapT ⟨F, al⟩ (remS k)).1.F (rh7Step w mR (remS k)).2 := by
  have hK := hI.kf
  have e1 : KMapT.tau (remS k).op = some 9 := rfl
  have e2 : argVals (remS k) = [.str k] := rfl
  have e3 : KMapT.WK ⟨F, al⟩ (remS k).op [.str k] = [] := rfl
  have e4 : KMapT.VK = [7] := rfl
  have e5 : KMapT.p = 2 := rfl
  have tk := cellsV_anti (.str k) h1 hwu
  have hw := Nat.le_trans (workH_le u ⟨F, al⟩ 2 9 [.str k] [] zf0 (codeRemoveM 7) false hK.op2)
    (remove_wAll hI hS u 2 zf0 k al)
  have hb := remove_wbits hI hS u 2 zf0 k al
  have hold : ((kvGetR mR (.str k)).map (cellsV u)).sum ≤ ((kvGetR mR (.str k)).map (cellsV w)).sum :=
    sum_le_sum _ _ _ (fun x _ => cellsV_anti x h1 hwu)
  by_cases hp : ∃ x, [.str k, x] ∈ rows F 7
  · have hc : coopStep KMapT ⟨F, al⟩ (remS k) = (⟨FpOf (codeRemoveM 7) 2 [.str k] [] zf0 F, al ++ []⟩, true) := by
      unfold coopStep
      simp only [e1, e2, e3, e5]
      rw [invoke_remove_present 2 k zf0 F hK al hp]
    obtain ⟨b, hb'⟩ : ∃ b, kvGetR mR (.str k) = [b] := by
      rcases kvGetR_cases mR hS.nd (.str k) with h | h
      · exact absurd h ((present_iff hS k).1 hp)
      · exact h
    have hr : rh7Step w mR (remS k) =
        (⟨1 + cellsV w (.str k) + cellsV w b, 1 + cellsV w (.str k) + cellsV w b,
          rhSpace w (mR.filter (fun e => decide (e.1 ≠ .str k))), kvSize (mR.filter (fun e => decide (e.1 ≠ .str k)))⟩,
         mR.filter (fun e => decide (e.1 ≠ .str k))) := by
      simp only [rh7Step, remS, sv, rhStep, hb']
    have hS' := sim_remove 2 zf0 hI hS k
    have hI' := hi_remove 2 zf0 hI k
    have hsp := space_le hI' hS' h1 hwu
    rw [hc, hr]
    refine ⟨?_, rfl, hI', hS'⟩
    unfold GoodEv
    unfold evCharges
    simp only [e1, e2, e3, e4, e5]
    rw [hc]
    rw [hb'] at hold hw
    simp only [ite_true, Option.isNone_some, Bool.false_eq_true, if_false, witH, wCellsU, dedup, List.map_nil,
      List.sum_nil, cMap, List.map_cons, List.sum_cons] at hold hw ⊢
    omega
  · have hc : coopStep KMapT ⟨F, al⟩ (remS k) = (⟨F, al⟩, true) := by
      unfold coopStep
      simp only [e1, e2, e3, e5]
      rw [invoke_remove_absent 2 k zf0 F hK al hp]
      rfl
    have hg : kvGetR mR (.str k) = [] := by
      apply Classical.byContradiction; intro h; exact hp ((present_iff hS k).2 h)
    have hr : rh7Step w mR (remS k) =
        (⟨1 + cellsV w (.str k), 1 + cellsV w (.str k), rhSpace w mR, kvSize mR⟩, mR) := by
      simp only [rh7Step, remS, sv, rhStep, hg]
    have hsp := space_le hI hS h1 hwu
    rw [hc, hr]
    refine ⟨?_, rfl, hI, hS⟩
    unfold GoodEv
    unfold evCharges
    simp only [e1, e2, e3, e4, e5]
    rw [hc]
    rw [hg] at hw
    simp only [ite_true, Option.isNone_some, Bool.false_eq_true, if_false, witH, wCellsU, dedup, List.map_nil,
      List.sum_nil, cMap] at hw ⊢
    omega

theorem event_get {F : List FactL} {al : List Nat} {mR : KVMap} (hI : HI F) (hS : Sim F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) (k : Str) :
    GoodEv u ⟨F, al⟩ (getS k) (rh7Step w mR (getS k)).1 ∧ (coopStep KMapT ⟨F, al⟩ (getS k)).2 = true ∧
      HI (coopStep KMapT ⟨F, al⟩ (getS k)).1.F ∧
      Sim (coopStep KMapT ⟨F, al⟩ (getS k)).1.F (rh7Step w mR (getS k)).2 := by
  have hc : coopStep KMapT ⟨F, al⟩ (getS k) = (⟨F, al⟩, true) := rfl
  have hr : rh7Step w mR (getS k) =
      (⟨1 + cellsV w (.str k) + ((kvGetR mR (.str k)).map (cellsV w)).sum, 0, rhSpace w mR, kvSize mR⟩, mR) := rfl
  rw [hc, hr]
  refine ⟨?_, rfl, hI, hS⟩
  have ho := obs_get_le hI hS u k
  have tk := cellsV_anti (.str k) h1 hwu
  have hold : ((kvGetR mR (.str k)).map (cellsV u)).sum ≤ ((kvGetR mR (.str k)).map (cellsV w)).sum :=
    sum_le_sum _ _ _ (fun x _ => cellsV_anti x h1 hwu)
  have ev : (evCharges KMapT u ⟨F, al⟩ (getS k)).2.1 = obsH u (qGetM 7) (.proj 0) (progS F [7]) (obsParams [.str k]) := rfl
  unfold GoodEv
  simp only [show (KMapT.tau (getS k).op).isNone = true from rfl, if_true, ite_true, ev, cMap]
  omega

theorem len_le_cells (w : Nat) : ∀ mR : KVMap, mR.length ≤ (mR.map (fun e => cellsV w e.1)).sum
  | [] => Nat.le_refl _
  | e :: mR => by
    have := len_le_cells w mR
    have h : 1 ≤ cellsV w e.1 := by cases e.1 <;> simp [cellsV] <;> omega
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem event_keys {F : List FactL} {al : List Nat} {mR : KVMap} (hI : HI F) (hS : Sim F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) :
    GoodEv u ⟨F, al⟩ keysS (rh7Step w mR keysS).1 ∧ (coopStep KMapT ⟨F, al⟩ keysS).2 = true ∧
      HI (coopStep KMapT ⟨F, al⟩ keysS).1.F ∧
      Sim (coopStep KMapT ⟨F, al⟩ keysS).1.F (rh7Step w mR keysS).2 := by
  have hc : coopStep KMapT ⟨F, al⟩ keysS = (⟨F, al⟩, true) := rfl
  have hr : rh7Step w mR keysS =
      (⟨1 + (mR.map (fun e => cellsV w e.1)).sum, 0, rhSpace w mR, kvSize mR⟩, mR) := rfl
  rw [hc, hr]
  refine ⟨?_, rfl, hI, hS⟩
  have ho := obs_keys_le hI hS u
  have hl := len_le_cells w mR
  have hs : (mR.map (fun e => cellsV u e.1)).sum ≤ (mR.map (fun e => cellsV w e.1)).sum :=
    sum_le_sum _ _ _ (fun x _ => cellsV_anti x.1 h1 hwu)
  have ev : (evCharges KMapT u ⟨F, al⟩ keysS).2.1 = obsH u (qKeysM 7) (.proj 0) (progS F [7]) (obsParams []) := rfl
  unfold GoodEv
  simp only [show (KMapT.tau keysS.op).isNone = true from rfl, if_true, ite_true, ev, cMap]
  omega

theorem event_ok {σ : St} {mR : KVMap} (hI : HI σ.F) (hS : Sim σ.F mR) {u w : Nat}
    (h1 : 1 ≤ w) (hwu : w ≤ u) {s : SStep} (hs : KVStep s) :
    GoodEv u σ s (rh7Step w mR s).1 ∧ (coopStep KMapT σ s).2 = true ∧
      HI (coopStep KMapT σ s).1.F ∧ Sim (coopStep KMapT σ s).1.F (rh7Step w mR s).2 := by
  obtain ⟨F, al⟩ := σ
  cases hs with
  | put k v => exact event_put hI hS h1 hwu k v
  | rem k => exact event_rem hI hS h1 hwu k
  | get k => exact event_get hI hS h1 hwu k
  | keys => exact event_keys hI hS h1 hwu

/-! ## Every coop run -/

theorem hi_init : HI σK0.F where
  nu := by decide
  ty := by intro f hf hu; simp [σ0, FK] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Fact.isUser] at hu

theorem sim_init : Sim σK0.F [] where
  mem := by intro a b; simp [σ0, FK, rows]
  ty := by simp
  nd := by simp

theorem induced_eq : ∀ (ρ : SRun) (σ : St) (mR : KVMap), HI σ.F → Sim σ.F mR → (∀ s ∈ ρ, KVStep s) →
    induced KMapT σ ρ = ρ
  | [], _, _, _, _, _ => rfl
  | s :: ρ, σ, mR, hI, hS, hρ => by
    obtain ⟨_, h2, h3, h4⟩ := event_ok hI hS (Nat.le_refl 1) (Nat.le_refl 1) (hρ s (by simp))
    simp only [induced, h2, if_true, List.singleton_append]
    rw [induced_eq ρ _ _ h3 h4 (fun x hx => hρ x (by simp [hx]))]

theorem good_all {u w : Nat} (h1 : 1 ≤ w) (hwu : w ≤ u) :
    ∀ (ρ : SRun) (σ : St) (mR : KVMap), HI σ.F → Sim σ.F mR → (∀ s ∈ ρ, KVStep s) →
      ∀ y ∈ ((coopStates KMapT σ ρ).zip ρ).zip (rh7Exec w mR ρ), GoodEv u y.1.1 y.1.2 y.2
  | [], _, _, _, _, _, y, hy => by simp [coopStates] at hy
  | s :: ρ, σ, mR, hI, hS, hρ, y, hy => by
    obtain ⟨h0, _, h3, h4⟩ := event_ok hI hS h1 hwu (hρ s (by simp))
    simp only [coopStates, rh7Exec, List.zip_cons_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h0
    · exact good_all h1 hwu ρ _ _ h3 h4 (fun x hx => hρ x (by simp [hx])) y hy

theorem mem_zip4 {α β γ δ : Type} : ∀ (l1 : List α) (l2 : List β) (l3 : List γ) (l4 : List δ)
    (x : α × β × γ × δ), x ∈ l1.zip (l2.zip (l3.zip l4)) → (x.1, x.2.2.1) ∈ l1.zip l3
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp at h
  | a :: l1, b :: l2, c :: l3, d :: l4, x, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_zip4 l1 l2 l3 l4 x h)

/-- **MC-T22(a), χ = coop, symbolic [MC].** For **every** S-run ρ of `S_KV` (any length,
any keys and values, overwrites, failed and successful `remove`s, `get`, `keys`), every
honest event of the coop run of ρ satisfies the FS-12.9 inequalities (μ = wc, `g ≡ 1`,
`c = 32`) against the amended `R_hash` (`RHash7`, [Fix] 34) with FS-12.3's least-`w`
word size, at **every** `c_w ≥ 1` (C-4.7 states `c_w = 1`). -/
theorem kmap_grade_coop (cw : Nat) (hcw : 1 ≤ cw) (ρ : SRun) (hρ : ∀ s ∈ ρ, KVStep s) :
    gradeCoop RHash7 KMapT cw cMap (fun _ => 1) ρ = true := by
  have hind : induced KMapT KMapT.σ₀ ρ = ρ := induced_eq ρ σK0 [] hi_init sim_init hρ
  have h1 := (wRep7_spec ρ).1
  have hwu : wRep RHash7 ρ ≤ wH cw (wRep RHash7 ρ) := by
    unfold wH; exact Nat.le_mul_of_pos_left _ hcw
  have hg := good_all h1 hwu ρ σK0 [] hi_init sim_init hρ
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
  unfold GoodEv at hgx
  simp only [RHash7] at hgx ⊢
  split
  · rename_i hob
    simp only [Option.isNone_iff_eq_none] at hob
    have : (KMapT.tau x.1.2.op).isNone = true := by simpa [Option.isNone_iff_eq_none] using hob
    rw [if_pos this] at hgx
    simp only [Nat.mul_one, decide_eq_true_eq]
    exact hgx
  · rename_i hob
    have : ¬ (KMapT.tau x.1.2.op).isNone = true := by simpa using hob
    rw [if_neg this] at hgx
    simp only [Nat.mul_one, decide_eq_true_eq]
    obtain ⟨a, b, c, d⟩ := hgx
    refine ⟨a, b, Nat.le_trans c (Nat.mul_le_mul_left _ (by omega)), d⟩

/-! ## Observer `space_H` (FS-12.9 [Fix] X14), which `gradeCoop` does not check -/

theorem rh7_space_next {w : Nat} {mR : KVMap} {s : SStep} (hs : KVStep s) :
    (rh7Step w mR s).1.space = rhSpace w (rh7Step w mR s).2 := by
  cases hs with
  | put k v => rfl
  | rem k =>
    simp only [rh7Step, remS, sv, rhStep]
    split <;> rfl
  | get k => rfl
  | keys => rfl

theorem space_all {u w : Nat} (h1 : 1 ≤ w) (hwu : w ≤ u) :
    ∀ (ρ : SRun) (σ : St) (mR : KVMap), HI σ.F → Sim σ.F mR → (∀ s ∈ ρ, KVStep s) →
      ∀ y ∈ ((coopStates KMapT σ ρ).zip ρ).zip (rh7Exec w mR ρ),
        spaceH u [7] (coopStep KMapT y.1.1 y.1.2).1.F ≤ 3 * y.2.space
  | [], _, _, _, _, _, y, hy => by simp [coopStates] at hy
  | s :: ρ, σ, mR, hI, hS, hρ, y, hy => by
    obtain ⟨_, _, h3, h4⟩ := event_ok hI hS h1 hwu (hρ s (by simp))
    simp only [coopStates, rh7Exec, List.zip_cons_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp only
      rw [rh7_space_next (hρ s (by simp))]
      exact space_le h3 h4 h1 hwu
    · exact space_all h1 hwu ρ _ _ h3 h4 (fun x hx => hρ x (by simp [hx])) y hy

/-- **FS-12.9's `space_H` at every honest event, observers included** (C-4.6 X14; F-016's
`gradeCoop` omits observer events' `space_H`): `space_H(t) ≤ 3·space_R(ρ̂, t̂)`. -/
theorem kmap_space_coop (cw : Nat) (hcw : 1 ≤ cw) (ρ : SRun) (hρ : ∀ s ∈ ρ, KVStep s) :
    ∀ y ∈ ((coopStates KMapT KMapT.σ₀ ρ).zip ρ).zip (RHash7.exec (wRep RHash7 ρ) ρ),
      spaceH (wH cw (wRep RHash7 ρ)) [7] (coopStep KMapT y.1.1 y.1.2).1.F ≤ 3 * y.2.space :=
  space_all (wRep7_spec ρ).1 (by unfold wH; exact Nat.le_mul_of_pos_left _ hcw) ρ σK0 [] hi_init sim_init hρ

/-! ## Corollaries and non-vacuity -/

/-- **R7 T1, the whole family**: `ρ_L = [put("a", "x"^L), put("a", "z")]` is within bound
for every `L`, at `c = 32`, against the amended `R_hash`. -/
theorem t1_family (L : Nat) : gradeCoop RHash7 KMapT 1 cMap (fun _ => 1) (ρOv L) = true :=
  kmap_grade_coop 1 (Nat.le_refl 1) (ρOv L) (by
    intro s hs
    simp only [ρOv, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> exact KVStep.put _ _)

/-- F-016's run `ρ₁` (every operation and observer) is an instance of the hypothesis. -/
theorem ρ1_kv : ∀ s ∈ ρ1, KVStep s := by
  intro s hs
  simp only [ρ1, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor

theorem kmap_grade_ρ1_amended : gradeCoop RHash7 KMapT 1 cMap (fun _ => 1) ρ1 = true :=
  kmap_grade_coop 1 (Nat.le_refl 1) ρ1 ρ1_kv

/-- Non-vacuity of the check: at `c = 0` the same run fails (the inequalities have content). -/
theorem kmap_grade_ρ1_c0 : gradeCoop RHash7 KMapT 1 0 (fun _ => 1) ρ1 = false := by decide

/-- Against C-4.6's `R_hash` the T1 family breaks even the constant proved here. -/
theorem t1_old_fails_cMap : gradeCoop RHash KMapT 1 cMap (fun _ => 1) (ρOv 400) = false := by decide

end Quintessence.C47Cost
