import Quintessence.C47Cost.RHash

/-!
# E₀ charges of `K_map`'s formulas and queries on arbitrary structures (FS-12.7)

Status: **Machine-checked**, symbolic (every structure, every parameter tuple with
the stated first argument, every cell width `u`).

Upper bounds on the FS-12.7 `E₀^u` charge (`costU`, `costQU`, C43 `Logic.lean`,
unchanged) of every formula and query an honest `K_map` event evaluates:

* `costU_TKV_le`: `E₀^u(T_KV) ≤ 10 + cells_u(k) + cells_u(v)` when `Map^ins ⊆ {(k, v)}`
  and `Map^post` is a typed function (C-4.7 §3.6 "E₀ charge: `O(1 + |Δ⁺|Map|·(1 + cells(v)))`"
  [IA], now [MC] with the key term made explicit);
* `costQU_qDl_le`, `costQU_qGet_le` (`≤ 4 + cells_u(k)`), `costQU_qIn_le` (`≤ 3 + cells_u(k)`),
  `costU_gAbs_le` (`≤ 3 + cells_u(k)`), `costQU_qKeys_le` (`≤ 2 + 2·|F|Map|`).

None depends on the size of the map: the enumerations of rows (A1), (C) and (N)
over `D_Str` are charged only where the enumerated atom holds, and a functional
`Map` has at most one row per key (`sum_ite_le`, `key_filter_le_one`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C47Cost

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc

section
variable (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) (Γ : SCtx) (env : Nat → Val) (ρ : Nat → List (List Val))

theorem costE_neg (φ : Formula) : costE u D N S P (.neg φ) Γ env ρ =
    sumL (enumE D N Γ (Uf Γ env φ) env) (fun e => 1 + costE u D N S P φ Γ e ρ) := rfl
theorem costE_conj (φ ψ : Formula) : costE u D N S P (.conj φ ψ) Γ env ρ =
    costE u D N S P φ Γ env ρ + sumL (enumE D N Γ (Uf Γ env φ) env)
        (fun e => if evalD D N S P φ e ρ then costE u D N S P ψ Γ e ρ else 0) := rfl
theorem costE_ex (x : Nat) (s : Srt) (φ : Formula) : costE u D N S P (.ex x s φ) Γ env ρ =
    1 + costE u D N S P φ (setG Γ x s) (unbind env [x]) ρ := rfl
end

theorem unbind_env0 (xs : List Nat) : unbind env0 xs = env0 := by
  funext y; simp [unbind, env0]

theorem sum_le_of_unique {α : Type} (f : α → Nat) (K : Nat) (hK : ∀ a, f a ≤ K) :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a ≠ 0 → f b ≠ 0 → a = b) → (l.map f).sum ≤ K
  | [], _, _ => Nat.zero_le _
  | a :: t, hn, hu => by
    simp only [List.map_cons, List.sum_cons]
    have hn' := List.nodup_cons.1 hn
    by_cases ha : f a = 0
    · rw [ha, Nat.zero_add]
      exact sum_le_of_unique f K hK t hn'.2 (fun x hx y hy => hu x (by simp [hx]) y (by simp [hy]))
    · have : (t.map f).sum = 0 := by
        rw [List.sum_eq_zero_iff_forall_eq_nat]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        apply Classical.byContradiction; intro hfb
        have := hu a (by simp) b (by simp [hb]) ha hfb
        subst this; exact hn'.1 hb
      rw [this]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (hK a)

theorem nodup_domS_str {D : List Val} (hD : D.Nodup) (N : Nat) : (domS D N .str).Nodup := by
  unfold domS
  simp only [reduceCtorEq, ite_false]
  exact List.Pairwise.filter _ hD

theorem nodup_dom (φ : Formula) (ts : List Term) (S : Struct) (P : Params) : (dom φ ts S P).Nodup :=
  nodup_dedup _

theorem flatten_map_single {α β : Type} (l : List α) (g : α → β) : (l.map (fun a => [g a])).flatten = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- At most one row of a typed functional relation has a given key. -/
theorem key_filter_le_one (R : List (List Val)) (k : Val)
    (hty : ∀ r ∈ R, ∃ a b, r = [Val.str a, Val.str b])
    (hfn : ∀ a b b', [a, b] ∈ R → [a, b'] ∈ R → b = b') :
    ((dedup R).filter (fun r => decide (r[0]? = some k))).length ≤ 1 := by
  have hl : ∀ x ∈ (dedup R).filter (fun r => decide (r[0]? = some k)),
      ∀ y ∈ (dedup R).filter (fun r => decide (r[0]? = some k)), x = y := by
    intro x hx y hy
    simp only [List.mem_filter, mem_dedup, decide_eq_true_eq] at hx hy
    obtain ⟨a, b, rfl⟩ := hty x hx.1
    obtain ⟨a', b', rfl⟩ := hty y hy.1
    simp at hx hy
    have e : Val.str a = Val.str a' := by rw [hx.2, hy.2]
    rw [e] at hx
    rw [hfn _ _ _ hx.1 hy.1, e]
  have hn : ((dedup R).filter (fun r => decide (r[0]? = some k))).Nodup := List.Pairwise.filter _ (nodup_dedup R)
  generalize (dedup R).filter (fun r => decide (r[0]? = some k)) = L at hl hn
  match L, hl, hn with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: t, hl, hn =>
    have := hl x (by simp) y (by simp)
    subst this
    simp at hn

theorem dedup_len_le_one (R : List (List Val)) (r0 : List Val) (h : ∀ r ∈ R, r = r0) : (dedup R).length ≤ 1 := by
  have hn := nodup_dedup R
  have hl : ∀ x ∈ dedup R, x = r0 := fun x hx => h x (mem_dedup.1 hx)
  generalize dedup R = L at hl hn
  match L, hl, hn with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: t, hl, hn =>
    have h1 := hl x (by simp); have h2 := hl y (by simp)
    subst h1; subst h2
    simp at hn

section
variable (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) (Γ : SCtx) (env : Nat → Val) (ρ : Nat → List (List Val))
theorem costE_rel (r : Ref) (ts : List Term) : costE u D N S P (.rel r ts) Γ env ρ =
    atomCost u D N P Γ env ts (S r) := rfl
end

/-- A sum over a duplicate-free list whose summand is supported on one element. -/
theorem sum_ite_le {α : Type} (l : List α) (hl : l.Nodup) (p : α → Bool) (g : α → Nat) (K : Nat)
    (hu : ∀ a b, p a = true → p b = true → a = b) (hK : ∀ a, p a = true → g a ≤ K) :
    (l.map (fun a => if p a = true then g a else 0)).sum ≤ K := by
  apply sum_le_of_unique _ K _ l hl
  · intro a _ b _ ha hb
    apply hu
    · cases h : p a <;> simp_all
    · cases h : p b <;> simp_all
  · intro a
    cases h : p a
    · simp
    · simpa [h] using hK a h

theorem atomIn_mem {vs : List Val} {R : List (List Val)} (h : atomIn vs R = true) : vs ∈ R := by
  simp [atomIn] at h; exact h.2

theorem TKV_inner (u m : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) (hD : D.Nodup) (k v : Str)
    (hpost_ty : ∀ r ∈ S (.post m), ∃ a b, r = [Val.str a, Val.str b])
    (hpost_fn : ∀ a b b', [a, b] ∈ S (.post m) → [a, b'] ∈ S (.post m) → b = b') :
    costE u D N S P (.conj (.rel (.post m) [.var 0, .var 2]) (.neg (.eq (.var 1) (.var 2))))
      (setG (setG (setG Γ0 0 .str) 1 .str) 2 .str) (setE (setE env0 0 (.str k)) 1 (.str v)) ρ0 ≤
      4 + cellsV u (.str k) + cellsV u (.str v) := by
  rw [costE_conj]
  simp only [costE_rel]
  have h1 := key_filter_le_one (S (.post m)) (.str k) hpost_ty hpost_fn
  have h2 : ∀ (a : Val), (if atomIn [Val.str k, a] (S (Ref.post m)) = true then
      costE u D N S P (Formula.eq (Term.var 1) (Term.var 2)).neg
        (setG (setG (setG Γ0 0 Srt.str) 1 Srt.str) 2 Srt.str)
        (setE (setE (setE env0 0 (Val.str k)) 1 (Val.str v)) 2 a) ρ0 else 0) ≤ 2 + cellsV u (.str v) := by
    intro a
    split
    · rename_i ha
      obtain ⟨x, y, hxy⟩ := hpost_ty _ (atomIn_mem ha)
      simp at hxy; obtain ⟨_, rfl⟩ := hxy
      simp [costE_neg, costE, Uf, unboundV, Formula.fv, Term.vars, enumE, groundT, sumL, tcost, evalT, setG, Γ0,
        Val.isBot, dedup, setE, cmpC]
      omega
    · omega
  have h3 := sum_ite_le (domS D N .str) (nodup_domS_str hD N) (fun a => atomIn [Val.str k, a] (S (Ref.post m)))
    (fun a => costE u D N S P (Formula.eq (Term.var 1) (Term.var 2)).neg
        (setG (setG (setG Γ0 0 Srt.str) 1 Srt.str) 2 Srt.str)
        (setE (setE (setE env0 0 (Val.str k)) 1 (Val.str v)) 2 a) ρ0) (2 + cellsV u (.str v))
    (fun a b ha hb => by
      have := hpost_fn _ _ _ (atomIn_mem ha) (atomIn_mem hb); exact this)
    (fun a ha => by have := h2 a; simpa [ha] using this)
  simp [Uf, unboundV, Formula.fv, Term.vars, Terms.vars, enumE, groundT, sumL, tcost, evalD, evalT, atomCost,
    setGL, setG, Γ0, isBare, env0, Val.isBot, dedup, List.zipIdx, List.flatMap, List.filter_cons, setE,
    Function.comp_def, flatten_map_single]
  omega

theorem sumL_flatMap' {α β : Type} (l : List α) (g : α → List β) (F : β → Nat) :
    ((l.flatMap g).map F).sum = (l.map (fun a => ((g a).map F).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **E₀ charge of `T_KV`**: at most `10 + cells(k) + cells(v)` when `Map^ins ⊆ {(k, v)}`
and `Map^post` is a typed function. -/
theorem costU_TKV_le (u m : Nat) (S : Struct) (P : Params) (k v : Str)
    (hins : ∀ r ∈ S (.ins m), r = [Val.str k, Val.str v])
    (hpost_ty : ∀ r ∈ S (.post m), ∃ a b, r = [Val.str a, Val.str b])
    (hpost_fn : ∀ a b b', [a, b] ∈ S (.post m) → [a, b'] ∈ S (.post m) → b = b') :
    costU u (TKVM m) S P ≤ 10 + cellsV u (.str k) + cellsV u (.str v) := by
  simp only [costU]
  generalize hD : dom (TKVM m) [] S P = D
  have hDn : D.Nodup := hD ▸ nodup_dom _ _ _ _
  generalize numBound D (TKVM m) = N
  unfold TKVM
  rw [costE_neg]
  have e1 : Uf Γ0 env0 (.ex 0 .str (.ex 1 .str (.ex 2 .str
    (.conj (.rel (.ins m) [.var 0, .var 1])
      (.conj (.rel (.post m) [.var 0, .var 2]) (.neg (.eq (.var 1) (.var 2)))))))) = [] := by
    simp [Uf, unboundV, Formula.fv, Term.vars, Terms.vars, Γ0, dedup]
  rw [e1]
  simp only [enumE, sumL, List.map, List.sum_cons, List.sum_nil, costE_ex, unbind_env0]
  rw [costE_conj, costE_rel]
  have hins1 := dedup_len_le_one _ _ hins
  have ha : atomCost u D N P (setG (setG (setG Γ0 0 Srt.str) 1 Srt.str) 2 Srt.str) env0 [Term.var 0, Term.var 1]
      (S (Ref.ins m)) = 1 + (dedup (S (Ref.ins m))).length := by
    simp [atomCost, unboundV, Terms.vars, Term.vars, isBare, enumE, sumL, groundT, env0, Val.isBot, dedup,
      List.zipIdx]
  have hU : Uf (setG (setG (setG Γ0 0 Srt.str) 1 Srt.str) 2 Srt.str) env0
      (Formula.rel (Ref.ins m) [Term.var 0, Term.var 1]) = [0, 1] := by
    simp [Uf, unboundV, Formula.fv, Terms.vars, Term.vars, env0, Val.isBot, setG, dedup]
  have hE : enumE D N (setG (setG (setG Γ0 0 Srt.str) 1 Srt.str) 2 Srt.str) [0, 1] env0 =
      (domS D N .str).flatMap (fun a => (domS D N .str).flatMap (fun b => [setE (setE env0 0 a) 1 b])) := by
    simp [enumE, setG]
  rw [ha, hU, hE]
  unfold sumL
  simp only [sumL_flatMap']
  have hin : ∀ a b, evalD D N S P (Formula.rel (Ref.ins m) [Term.var 0, Term.var 1]) (setE (setE env0 0 a) 1 b) ρ0 =
      atomIn [a, b] (S (Ref.ins m)) := by
    intro a b; simp [evalD, evalT, setE]
  simp only [hin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hb := TKV_inner u m D N S P hDn k v hpost_ty hpost_fn
  have hsum : ((domS D N .str).map (fun a => ((domS D N .str).map (fun b =>
      if atomIn [a, b] (S (Ref.ins m)) = true then
        costE u D N S P (.conj (.rel (.post m) [.var 0, .var 2]) (.neg (.eq (.var 1) (.var 2))))
          (setG (setG (setG Γ0 0 Srt.str) 1 Srt.str) 2 Srt.str) (setE (setE env0 0 a) 1 b) ρ0
      else 0)).sum)).sum ≤ 4 + cellsV u (.str k) + cellsV u (.str v) := by
    have hinner : ∀ a, ((domS D N .str).map (fun b =>
        if atomIn [a, b] (S (Ref.ins m)) = true then
          costE u D N S P (.conj (.rel (.post m) [.var 0, .var 2]) (.neg (.eq (.var 1) (.var 2))))
            (setG (setG (setG Γ0 0 Srt.str) 1 Srt.str) 2 Srt.str) (setE (setE env0 0 a) 1 b) ρ0
        else 0)).sum ≤ 4 + cellsV u (.str k) + cellsV u (.str v) := by
      intro a
      apply sum_ite_le _ (nodup_domS_str hDn N)
      · intro b b' hb1 hb2
        have e1 := hins _ (atomIn_mem hb1); have e2 := hins _ (atomIn_mem hb2)
        simp at e1 e2; rw [e1.2, e2.2]
      · intro b hb1
        have e1 := hins _ (atomIn_mem hb1)
        simp at e1; rw [e1.1, e1.2]; exact hb
    apply sum_le_of_unique _ _ hinner _ (nodup_domS_str hDn N)
    intro a _ a' _ h1 h2
    have g : ∀ a, ((domS D N .str).map (fun b =>
        if atomIn [a, b] (S (Ref.ins m)) = true then
          costE u D N S P (.conj (.rel (.post m) [.var 0, .var 2]) (.neg (.eq (.var 1) (.var 2))))
            (setG (setG (setG Γ0 0 Srt.str) 1 Srt.str) 2 Srt.str) (setE (setE env0 0 a) 1 b) ρ0
        else 0)).sum ≠ 0 → a = .str k := by
      intro a h
      apply Classical.byContradiction; intro hne
      apply h
      rw [List.sum_eq_zero_iff_forall_eq_nat]
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
      split
      · rename_i hab
        have e1 := hins _ (atomIn_mem hab)
        simp at e1; exact absurd e1.1 hne
      · rfl
    rw [g a h1, g a' h2]
  omega

theorem ind_sum_le_one (l : List Val) (hl : l.Nodup) (p : Val → Bool) (hu : ∀ a b, p a = true → p b = true → a = b) :
    (l.map (fun x => if p x = true then 1 else 0)).sum ≤ 1 :=
  sum_ite_le l hl p (fun _ => 1) 1 hu (fun _ _ => Nat.le_refl _)

theorem costQU_qDl_le (u m : Nat) (k : Str) (S : Struct) (P : Params) (hk : P.args[0]? = some (.str k))
    (hty : ∀ r ∈ S (.pre m), ∃ a b, r = [Val.str a, Val.str b])
    (hfn : ∀ a b b', [a, b] ∈ S (.pre m) → [a, b'] ∈ S (.pre m) → b = b') :
    costQU u (qDlM m) S P ≤ 4 + cellsV u (.str k) := by
  simp [costQU, qDlM, costE, Uf, unboundV, Formula.fv, Term.vars, Terms.vars, enumE, groundT, sumL, tcost, evalD,
    evalT, atomCost, hk, setGL, setG, Γ0, isBare, env0, Val.isBot, dedup, List.zipIdx, List.flatMap, List.filter_cons,
    setE, Function.comp_def, flatten_map_single]
  have h1 := key_filter_le_one _ (.str k) hty hfn
  have h2 := ind_sum_le_one _ (nodup_domS_str (nodup_dom (Formula.rel (Ref.pre m) [Term.arg 0, Term.var 0])
    [Term.arg 0, Term.var 0] S P) (numBound (dom (Formula.rel (Ref.pre m) [Term.arg 0, Term.var 0]) [Term.arg 0, Term.var 0] S P)
      (Formula.rel (Ref.pre m) [Term.arg 0, Term.var 0])))
    (fun x => atomIn [Val.str k, x] (S (Ref.pre m))) (fun a b ha hb => hfn _ _ _ (atomIn_mem ha) (atomIn_mem hb))
  omega

theorem costQU_qGet_le (u m : Nat) (k : Str) (S : Struct) (P : Params) (hk : P.args[0]? = some (.str k))
    (hty : ∀ r ∈ S (.pre m), ∃ a b, r = [Val.str a, Val.str b])
    (hfn : ∀ a b b', [a, b] ∈ S (.pre m) → [a, b'] ∈ S (.pre m) → b = b') :
    costQU u (qGetM m) S P ≤ 4 + cellsV u (.str k) := by
  simp [costQU, qGetM, costE, Uf, unboundV, Formula.fv, Term.vars, Terms.vars, enumE, groundT, sumL, tcost, evalD,
    evalT, atomCost, hk, setGL, setG, Γ0, isBare, env0, Val.isBot, dedup, List.zipIdx, List.flatMap, List.filter_cons,
    setE, Function.comp_def, flatten_map_single]
  have h1 := key_filter_le_one _ (.str k) hty hfn
  have h2 := ind_sum_le_one _ (nodup_domS_str (nodup_dom (Formula.rel (Ref.pre m) [Term.arg 0, Term.var 0])
    [Term.var 0] S P) (numBound (dom (Formula.rel (Ref.pre m) [Term.arg 0, Term.var 0]) [Term.var 0] S P)
      (Formula.rel (Ref.pre m) [Term.arg 0, Term.var 0])))
    (fun x => atomIn [Val.str k, x] (S (Ref.pre m))) (fun a b ha hb => hfn _ _ _ (atomIn_mem ha) (atomIn_mem hb))
  omega

theorem costQU_qIn_le (u : Nat) (k : Str) (S : Struct) (P : Params) (hk : P.args[0]? = some (.str k)) :
    costQU u KMapRun.qIn S P ≤ 3 + cellsV u (.str k) := by
  simp [costQU, KMapRun.qIn, costE, Uf, unboundV, Formula.fv, Term.vars, enumE, groundT, sumL, tcost, cmpC, evalD,
    evalT, hk, Val.isBot]
  omega

theorem costU_gAbs_le (u m : Nat) (k : Str) (S : Struct) (P : Params) (hk : P.args[0]? = some (.str k))
    (hty : ∀ r ∈ S (.pre m), ∃ a b, r = [Val.str a, Val.str b])
    (hfn : ∀ a b b', [a, b] ∈ S (.pre m) → [a, b'] ∈ S (.pre m) → b = b') :
    costU u (gAbsM m) S P ≤ 3 + cellsV u (.str k) := by
  simp [costU, gAbsM, costE, Uf, unboundV, Formula.fv, Term.vars, Terms.vars, enumE, groundT, sumL, tcost, evalD,
    evalT, atomCost, hk, setGL, setG, Γ0, isBare, env0, Val.isBot, dedup, List.zipIdx, List.flatMap, List.filter_cons,
    setE, Function.comp_def, flatten_map_single, unbind]
  have h1 := key_filter_le_one _ (.str k) hty hfn
  omega

theorem flatten_sum_eq (L : List (List Nat)) : L.flatten.sum = (L.map List.sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem pairs_nodup (l2 : List Val) (h2 : l2.Nodup) :
    ∀ (l : List Val), l.Nodup → (l.flatMap (fun a => l2.map (fun b => [a, b]))).Nodup
  | [], _ => by simp
  | a :: l, h1 => by
    rw [List.flatMap_cons, List.nodup_append]
    have h1' := List.nodup_cons.1 h1
    refine ⟨?_, pairs_nodup l2 h2 l h1'.2, ?_⟩
    · exact List.Pairwise.map _ (fun x y hxy h => hxy (by simp at h; exact h)) h2
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_flatMap, List.mem_map] at hy
      obtain ⟨a', ha', b', _, h⟩ := hy
      simp at h
      exact h1'.1 (h.1 ▸ ha')

theorem sum_pairs_eq (l2 : List Val) (p : List Val → Bool) :
    ∀ (l : List Val), (l.map (fun a => (l2.map (fun b => if p [a, b] = true then 1 else 0)).sum)).sum =
      ((l.flatMap (fun a => l2.map (fun b => [a, b]))).filter p).length
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append, List.length_append, sum_pairs_eq l2 p l]
    congr 1
    clear l
    induction l2 with
    | nil => rfl
    | cons b l2 ih => simp only [List.map_cons, List.sum_cons, List.filter_cons]; split <;> simp_all <;> omega

theorem pair_count_le (l : List Val) (hl : l.Nodup) (R : List (List Val)) :
    (l.map (fun a => (l.map (fun b => if atomIn [a, b] R = true then 1 else 0)).sum)).sum ≤ (dedup R).length := by
  rw [sum_pairs_eq l (fun t => atomIn t R) l]
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (pairs_nodup l hl l hl))
  intro t ht
  rw [List.mem_filter] at ht
  exact mem_dedup.2 (atomIn_mem ht.2)

theorem costQU_qKeys_le (u m : Nat) (S : Struct) (P : Params) :
    costQU u (qKeysM m) S P ≤ 2 + 2 * (dedup (S (.pre m))).length := by
  simp [costQU, qKeysM, costE, Uf, unboundV, Formula.fv, Term.vars, Terms.vars, enumE, groundT, sumL, tcost, evalD,
    evalT, atomCost, setGL, setG, Γ0, isBare, env0, Val.isBot, dedup, List.zipIdx, List.flatMap, List.filter_cons,
    setE, Function.comp_def, flatten_map_single, unbind, flatten_sum_eq]
  have := pair_count_le _ (nodup_domS_str (nodup_dom (Formula.rel (Ref.pre m) [Term.var 0, Term.var 1]) [Term.var 0] S P)
    (numBound (dom (Formula.rel (Ref.pre m) [Term.var 0, Term.var 1]) [Term.var 0] S P)
      (Formula.rel (Ref.pre m) [Term.var 0, Term.var 1]))) (S (.pre m))
  have hf : ((dedup (S (Ref.pre m))).filter (fun _ => true)).length = (dedup (S (Ref.pre m))).length := by simp
  omega

end Quintessence.C47Cost
