import Quintessence.C47Cost.KMapSym
import Quintessence.C45Cost.Slowfail

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Quintessence.C47Cost
open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc
open Quintessence.C45Cost

/-! ## `K_slowfail` (C-4.7 §3.6) -/

/-- `code_remove` with its guard replaced by `γ` (label `"absent"` kept). -/
def codeRemoveSF (m : Nat) : Code Formula Query :=
  { Asig := [.str], W := [m], Rd := [m], Wsig := [], β := (0, 0, 0),
    G := [(KMapRun.absentL, gammaS m)], N := [], Dl := [(m, qDlM m)], In := [], Out := [] }

/-- The installation batch's facts at the allocator choice `[7, 8, 9, 10]`. -/
def FKsf : List FactL :=
  [.rel 7 pK .frozen [.str, .str], .op 8 pK (codePutM 7), .op 9 pK (codeRemoveSF 7),
   .seal 7 8, .seal 7 9, .guard 10 pK SELF (TKVM 7)]

def σsf : St := ⟨FKsf, genesisIds ++ [7, 8, 9, 10]⟩

/-- `K_slowfail` as a coop template: as `K_map` (`KMapT`) with `σ₀ := σsf`. -/
def KSFT : CoopT := { KMapT with σ₀ := σsf }

/-! ## `put` on states whose `OP[8]` is `code_put` (the `put` half of `KF`) -/

structure KP (F : List FactL) : Prop where
  op1 : findOp F 8 = some (codePutM 7)
  s1 : Fact.seal 7 8 ∈ F
  typed : ∀ t ∈ rows F 7, ∃ a b, t = [Val.str a, Val.str b]
  guards : ∀ c q g κ, Fact.guard c q g κ ∈ F → 7 ∈ scope L0 κ → g = SELF ∧ κ = TKVM 7

section PutP
variable (p : Nat) (k v : Str) (zf : Nat × List Val → Nat) (F : List FactL)

theorem mem_putP (hK : KP F) {f : FactL} :
    f ∈ FpOf (codePutM 7) p [.str k, .str v] [] zf F ↔
      (f ∈ F ∧ ¬ ∃ x, f = .user 7 [.str k, x]) ∨ f = .user 7 [.str k, .str v] := by
  unfold FpOf
  rw [mem_applyΔ, mem_insPut]
  constructor
  · rintro (⟨hf, hd⟩ | h)
    · refine Or.inl ⟨hf, ?_⟩
      rintro ⟨x, rfl⟩
      apply hd
      have hm := mem_rows.2 hf
      obtain ⟨a, b, he⟩ := hK.typed _ hm
      simp only [List.cons.injEq] at he
      obtain ⟨_, rfl, _⟩ := he
      exact (mem_delPut p k v zf F).2 ⟨.str b, rfl, hm, rfl⟩
    · exact Or.inr h
  · rintro (⟨hf, hn⟩ | h)
    · refine Or.inl ⟨hf, fun hd => hn ?_⟩
      obtain ⟨x, _, _, rfl⟩ := (mem_delPut p k v zf F).1 hd
      exact ⟨x, rfl⟩
    · exact Or.inr h

theorem invoke_putP (hK : KP F) (alloc : List Nat) :
    invoke L0 ⟨F, alloc⟩ p 8 [.str k, .str v] [] zf =
      .ok ⟨FpOf (codePutM 7) p [.str k, .str v] [] zf F, alloc ++ []⟩ [] [] := by
  rw [invoke_core (codePutM 7) p 8 [.str k, .str v] [] zf ⟨F, alloc⟩ hK.op1]
  have hd := put_heads (m := 7) p k v zf F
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
    rcases (mem_putP p k v zf F hK).1 (mem_rows.1 h2) with ⟨_, hn⟩ | h
    · exact absurd ⟨b', rfl⟩ hn
    · simp at h; exact h.symm

theorem rows_putP (hK : KP F) (t : List Val) : t ∈ rows (FpOf (codePutM 7) p [.str k, .str v] [] zf F) 7 ↔
      (t ∈ rows F 7 ∧ t.head? ≠ some (.str k)) ∨ t = [.str k, .str v] := by
  rw [mem_rows, mem_putP p k v zf F hK, mem_rows]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · refine Or.inl ⟨h1, ?_⟩
      obtain ⟨a, b, rfl⟩ := hK.typed _ (mem_rows.2 h1)
      intro hh
      simp at hh; subst hh
      exact h2 ⟨.str b, rfl⟩
    · simp at h; exact Or.inr h
  · rintro (⟨h1, h2⟩ | rfl)
    · refine Or.inl ⟨h1, ?_⟩
      rintro ⟨x, hx⟩
      simp at hx; subst hx; simp at h2
    · exact Or.inr rfl

end PutP

/-! ## The coop-run invariant for `K_slowfail` -/

structure HIsf (F : List FactL) : Prop where
  nu : nonUser F = FKsf
  ty : ∀ f ∈ F, f.isUser = true → ∃ a b, f = .user 7 [.str a, .str b]

theorem HIsf.findOp_eq {F : List FactL} (h : HIsf F) (o : Nat) : findOp F o = findOp FKsf o := by
  unfold findOp opOf
  rw [filterMap_nonUser _ _ F, h.nu]
  · intro f hf; cases f <;> simp_all [Fact.isUser]

theorem HIsf.kp {F : List FactL} (h : HIsf F) : KP F where
  op1 := by rw [h.findOp_eq]; decide
  s1 := mem_of_nonUser (by rw [h.nu]; simp [FKsf])
  typed := by
    intro t ht
    obtain ⟨a, b, he⟩ := h.ty _ (mem_rows.1 ht) rfl
    simp at he; exact ⟨a, b, he⟩
  guards := by
    intro c q g κ hm _
    have := mem_nonUser hm rfl
    rw [h.nu] at this
    simp [FKsf] at this
    exact ⟨this.2.2.1, this.2.2.2⟩

theorem HIsf.op2 {F : List FactL} (h : HIsf F) : findOp F 9 = some (codeRemoveSF 7) := by
  rw [h.findOp_eq]; decide

theorem hisf_put {F : List FactL} (hI : HIsf F) (p : Nat) (zf : Nat × List Val → Nat) (k v : Str) :
    HIsf (FpOf (codePutM 7) p [.str k, .str v] [] zf F) where
  nu := by
    unfold FpOf
    rw [nonUser_applyΔ, hI.nu]
    · intro f hf; obtain ⟨_, _, _, rfl⟩ := (mem_delPut p k v zf F).1 hf; rfl
    · intro f hf; rw [(mem_insPut p k v zf F).1 hf]; rfl
  ty := by
    intro f hf hu
    rcases (mem_putP p k v zf F hI.kp).1 hf with ⟨h1, _⟩ | rfl
    · exact hI.ty f h1 hu
    · exact ⟨k, v, rfl⟩

theorem simsf_put {F : List FactL} {mR : KVMap} (hI : HIsf F) (hS : Sim F mR) (p : Nat)
    (zf : Nat × List Val → Nat) (k v : Str) :
    Sim (FpOf (codePutM 7) p [.str k, .str v] [] zf F) (mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)]) where
  mem := by
    intro a b
    rw [rows_putP p k v zf F hI.kp]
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

theorem hisf_init : HIsf σsf.F where
  nu := by decide
  ty := by intro f hf hu; simp [σsf, FKsf] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Fact.isUser] at hu

theorem simsf_init : Sim σsf.F [] where
  mem := by intro a b; simp [σsf, FKsf, rows]
  ty := by simp
  nd := by simp

/-! ## The charge of `γ` on an absent key: at least `|D_Str|⁶` -/

/-- `x_j = x_j ∧ … ∧ x_6 = x_6 ∧ x_1 < x_1` (the body of `ψ` from position `j`). -/
def chainF : Nat → Nat → Formula
  | _, 0 => .lt (.var 1) (.var 1)
  | j, n + 1 => .conj (eqv j) (chainF (j + 1) n)

theorem psiS_eq : psiS = .ex 1 .str (.ex 2 .str (.ex 3 .str (.ex 4 .str (.ex 5 .str (.ex 6 .str (chainF 1 6)))))) := rfl

theorem len_mul_le_sum {α : Type} (l : List α) (f : α → Nat) (a : Nat) (h : ∀ x ∈ l, a ≤ f x) :
    l.length * a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

theorem str_of_domS {D : List Val} {N : Nat} {v : Val} (h : v ∈ domS D N .str) : ∃ s, v = .str s :=
  srt_str (domS_str.1 h).2

theorem chain_ge (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params) (Γ : SCtx)
    (hΓ : ∀ i, 1 ≤ i → i ≤ 6 → Γ i = some .str) :
    ∀ (n j : Nat) (env : Nat → Val), j + n = 7 → 1 ≤ j → (∀ i, j ≤ i → i ≤ 6 → env i = .bot) →
      (1 < j → (env 1).isBot = false) →
      (domS D N .str).length ^ n ≤ costE u D N S P (chainF j n) Γ env ρ0
  | 0, j, env, hj, h1, hb, h1b => by
    have : 1 < j := by omega
    have e1 := h1b this
    simp only [chainF, costE, unboundV, Term.vars, List.filter, e1, Bool.false_and, dedup, enumE, sumL,
      List.map, List.sum_cons, List.sum_nil, Nat.pow_zero]
    simp [List.filter, e1, dedup, enumE]
    omega
  | n + 1, j, env, hj, h1, hb, h1b => by
    simp only [chainF]
    rw [costE_conj]
    have hU : Uf Γ env (eqv j) = [j] := by
      have ej := hb j (Nat.le_refl _) (by omega)
      have gj := hΓ j h1 (by omega)
      simp [Uf, unboundV, eqv, Formula.fv, Term.vars, ej, gj, Val.isBot, dedup]
    have hE : enumE D N Γ [j] env = (domS D N .str).map (fun v => setE env j v) := by
      have gj := hΓ j h1 (by omega)
      simp [enumE, gj, flatten_map_single]
      induction (domS D N .str) with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, ih]
    rw [hU, hE]
    unfold sumL
    rw [List.map_map, Nat.pow_succ, Nat.mul_comm]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply len_mul_le_sum
    intro v hv
    obtain ⟨s, rfl⟩ := str_of_domS hv
    have hev : evalD D N S P (eqv j) (setE env j (.str s)) ρ0 = true := by
      simp [evalD, eqv, evalT, setE, Val.isBot]
    simp only [Function.comp_apply, hev, if_true, ite_true]
    apply chain_ge u D N S P Γ hΓ n (j + 1) (setE env j (.str s)) (by omega) (by omega)
    · intro i hi1 hi2
      have : i ≠ j := by omega
      simp [setE, this, hb i (by omega) hi2]
    · intro _
      by_cases e : j = 1
      · subst e; simp [setE, Val.isBot]
      · have : (1 : Nat) ≠ j := by omega
        simp only [setE, this, if_false]
        exact h1b (by omega)

/-- **`γ` on an absent key costs at least `|D_Str|⁶`** (C-4.7 §3.6 `K_slowfail`: "row (C)
costs `E(¬ψ)`, which enumerates `D_Str⁶` through row (A2)'s third case"). -/
theorem gamma_ge (u : Nat) (S : Struct) (P : Params) (k : Str) (hk : P.args[0]? = some (.str k))
    (habs : ∀ x, [Val.str k, x] ∉ S (.pre 7)) :
    (domS (dom (gammaS 7) [] S P) (numBound (dom (gammaS 7) [] S P) (gammaS 7)) .str).length ^ 6 ≤
      costU u (gammaS 7) S P := by
  simp only [costU]
  generalize dom (gammaS 7) [] S P = D
  generalize numBound D (gammaS 7) = N
  unfold gammaS
  rw [costE_neg]
  have e1 : Uf Γ0 env0 (.conj (.neg (.ex 0 .str (.rel (.pre 7) [.arg 0, .var 0]))) (.neg psiS)) = [] := by
    simp [Uf, unboundV, Formula.fv, Term.vars, Terms.vars, Γ0, dedup, psiS, eqv]
  rw [e1]
  simp only [enumE, sumL, List.map, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [costE_conj]
  have e2 : Uf Γ0 env0 (.neg (.ex 0 .str (.rel (.pre 7) [.arg 0, .var 0]))) = [] := by
    simp [Uf, unboundV, Formula.fv, Term.vars, Terms.vars, Γ0, dedup]
  have e3 : evalD D N S P (.neg (.ex 0 .str (.rel (.pre 7) [.arg 0, .var 0]))) env0 ρ0 = true := by
    simp only [evalD, Bool.not_eq_true', List.any_eq_false]
    intro v _
    simp [atomIn, evalT, setE, hk, habs]
  rw [e2]
  simp only [enumE, sumL, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, e3, if_true, ite_true]
  have e4 : Uf Γ0 env0 psiS = [] := by
    simp [Uf, unboundV, Formula.fv, Term.vars, Terms.vars, Γ0, dedup, psiS, eqv]
  have e5 : costE u D N S P psiS.neg Γ0 env0 ρ0 = 1 + costE u D N S P psiS Γ0 env0 ρ0 := by
    rw [costE_neg, e4]; simp [enumE, sumL]
  rw [e5, psiS_eq]
  simp only [costE_ex, unbind_env0]
  have := chain_ge u D N S P (setG (setG (setG (setG (setG (setG Γ0 1 .str) 2 .str) 3 .str) 4 .str) 5 .str) 6 .str)
    (by intro i h1 h2; simp only [setG]; split <;> (try rfl) <;> split <;> (try rfl) <;> split <;> (try rfl) <;>
          split <;> (try rfl) <;> split <;> (try rfl) <;> split <;> (try rfl) <;> omega)
    6 1 env0 rfl (Nat.le_refl _) (fun i _ _ => rfl) (fun h => absurd h (Nat.lt_irrefl _))
  omega

theorem ltV_irrefl (v : Val) : ltV v v = false := by
  cases v <;> simp [ltV]
  all_goals exact List.lt_irrefl _

theorem eval_gamma_false (S : Struct) (P : Params) (k : Str) (hk : P.args[0]? = some (.str k))
    (habs : ∀ x, [Val.str k, x] ∉ S (.pre 7)) : eval (gammaS 7) S P = false := by
  unfold eval gammaS
  have hpsi : ∀ D N env, evalD D N S P psiS env ρ0 = false := by
    intro D N env
    simp [psiS, eqv, evalD, ltV_irrefl, evalT, setE]
  simp only [evalD, hpsi]
  have : (domS (dom (gammaS 7) [] S P) (numBound (dom (gammaS 7) [] S P) (gammaS 7)) .str).any
      (fun v => evalD (dom (gammaS 7) [] S P) (numBound (dom (gammaS 7) [] S P) (gammaS 7)) S P
        (.rel (.pre 7) [.arg 0, .var 0]) (setE env0 0 v) ρ0) = false := by
    rw [List.any_eq_false]
    intro v _
    simp [evalD, atomIn, evalT, setE, hk, habs]
  unfold gammaS at this
  simp [this]
  intro x _
  simp [atomIn, evalT, setE, hk, habs]

/-- `D_Str` of `γ` contains `$1` and every key of `Map`. -/
theorem dom_gamma_arg (S : Struct) (P : Params) (k : Str) (hk : P.args[0]? = some (.str k)) :
    Val.str k ∈ dom (gammaS 7) [] S P := by
  unfold dom
  rw [mem_dedup, List.mem_filter]
  refine ⟨?_, rfl⟩
  apply List.mem_append_right
  simp [mvals, gammaS, psiS, eqv, Formula.args, Term.args, Terms.args, hk]

theorem domS_gamma_len (S : Struct) (P : Params) (k : Str) (hk : P.args[0]? = some (.str k))
    (ks : List Str) (hks : ks.Nodup) (hk' : k ∉ ks) (hrows : ∀ a ∈ ks, ∃ b, [Val.str a, Val.str b] ∈ S (.pre 7)) :
    ks.length + 1 ≤ (domS (dom (gammaS 7) [] S P) (numBound (dom (gammaS 7) [] S P) (gammaS 7)) .str).length := by
  have hsub : ∀ x ∈ (k :: ks).map Val.str, x ∈ domS (dom (gammaS 7) [] S P)
      (numBound (dom (gammaS 7) [] S P) (gammaS 7)) .str := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine domS_str.2 ⟨?_, rfl⟩
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact dom_gamma_arg S P a hk
    · obtain ⟨b, hb⟩ := hrows a ha
      exact mem_dom_of_row (r := .pre 7) (by simp [gammaS, Formula.refs]) hb (by simp) rfl
  have hnd : ((k :: ks).map Val.str).Nodup := by
    apply List.Pairwise.map _ (fun a b h e => h (by injection e)) (List.nodup_cons.2 ⟨hk', hks⟩)
  have := List.Nodup.length_le_of_subset hnd hsub
  simpa using this

/-! ## The failed `remove` on an `HIsf` state -/

theorem P0_arg (p : Nat) (k : Str) : (P0of p [.str k] []).args[0]? = some (.str k) := rfl

theorem rem_sf_absent {F : List FactL} (hI : HIsf F) (al : List Nat) (k : Str) (hab : ∀ x, [Val.str k, x] ∉ rows F 7) :
    invoke L0 ⟨F, al⟩ 2 9 [.str k] [] zf0 = .fail KMapRun.absentL ∧
      costU 0 (gammaS 7) (progS F [7]) (P0of 2 [.str k] []) ≤ costU 0 (gammaS 7) (progS F [7]) (P0of 2 [.str k] []) := by
  refine ⟨?_, Nat.le_refl _⟩
  have hev := eval_gamma_false (progS F [7]) (P0of 2 [.str k] []) k rfl (by simpa [progS] using hab)
  rw [invoke_core (codeRemoveSF 7) 2 9 [.str k] [] zf0 ⟨F, al⟩ hI.op2]
  simp [core9, wellShaped, sortsMatch, tooBig, wCells, dedup, argIdents, firstFail, codeRemoveSF, Val.srt?,
    Val.ident?, L0, hev]

theorem workH_rem_sf_ge {F : List FactL} (hI : HIsf F) (u : Nat) (al : List Nat) (k : Str) :
    costU u (gammaS 7) (progS F [7]) (P0of 2 [.str k] []) ≤ workH u false ⟨F, al⟩ 2 9 [.str k] [] zf0 := by
  unfold workH
  rw [hI.op2]
  have hg : ((guardsRun (codeRemoveSF 7).G (progS F (codeRemoveSF 7).Rd) (P0of 2 [.str k] [])).map
      (fun g => costU u g (progS F (codeRemoveSF 7).Rd) (P0of 2 [.str k] []))).sum =
      costU u (gammaS 7) (progS F [7]) (P0of 2 [.str k] []) := by
    simp only [codeRemoveSF, guardsRun]; split <;> simp
  simp only [show wellShaped (codeRemoveSF 7) [.str k] [] = true from rfl,
    show tooBig (codeRemoveSF 7) F [.str k] [] = false from by simp [tooBig, wCells, dedup],
    show argIdents [.str k] [] = [] from rfl]
  simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, if_false, List.all_nil, Bool.not_true]
  rw [← hg]
  repeat' split
  all_goals simp only [hg]; omega

/-! ## The run `put(k₁, v₁) … put(k_N, v_N) remove(k*)` -/

def ρSF (ps : List (Str × Str)) (kstar : Str) : SRun := ps.map (fun e => putS e.1 e.2) ++ [remS kstar]

theorem coopStep_put_sf {F : List FactL} (hI : HIsf F) (al : List Nat) (k v : Str) :
    coopStep KSFT ⟨F, al⟩ (putS k v) = (⟨FpOf (codePutM 7) 2 [.str k, .str v] [] zf0 F, al ++ []⟩, true) := by
  unfold coopStep
  have e1 : KSFT.tau (putS k v).op = some 8 := rfl
  have e2 : argVals (putS k v) = [.str k, .str v] := rfl
  have e3 : KSFT.WK ⟨F, al⟩ (putS k v).op [.str k, .str v] = [] := rfl
  have e5 : KSFT.p = 2 := rfl
  simp only [e1, e2, e3, e5]
  rw [invoke_putP 2 k v zf0 F hI.kp al]

theorem coopStep_rem_sf {F : List FactL} (hI : HIsf F) (al : List Nat) (k : Str) (hab : ∀ x, [Val.str k, x] ∉ rows F 7) :
    coopStep KSFT ⟨F, al⟩ (remS k) = (⟨F, al⟩, true) := by
  unfold coopStep
  have e1 : KSFT.tau (remS k).op = some 9 := rfl
  have e2 : argVals (remS k) = [.str k] := rfl
  have e3 : KSFT.WK ⟨F, al⟩ (remS k).op [.str k] = [] := rfl
  have e5 : KSFT.p = 2 := rfl
  simp only [e1, e2, e3, e5]
  rw [(rem_sf_absent hI al k hab).1]
  rfl

theorem run_sf (w : Nat) (kstar : Str) :
    ∀ (ps : List (Str × Str)) (σ : St) (mR : KVMap), HIsf σ.F → Sim σ.F mR →
      (ps.map Prod.fst).Nodup → kstar ∉ ps.map Prod.fst → kvGetR mR (.str kstar) = [] →
      ∃ σ' mR', HIsf σ'.F ∧ Sim σ'.F mR' ∧ (∀ e ∈ ps, (Val.str e.1, Val.str e.2) ∈ mR') ∧
        (∀ e ∈ mR, (∀ q ∈ ps, e.1 ≠ Val.str q.1) → e ∈ mR') ∧
        kvGetR mR' (.str kstar) = [] ∧
        ((σ', remS kstar), (rh7Step w mR' (remS kstar)).1) ∈
          ((coopStates KSFT σ (ρSF ps kstar)).zip (ρSF ps kstar)).zip (rh7Exec w mR (ρSF ps kstar)) ∧
        induced KSFT σ (ρSF ps kstar) = ρSF ps kstar
  | [], σ, mR, hI, hS, _, _, hg => by
    obtain ⟨F, al⟩ := σ
    have hab : ∀ x, [Val.str kstar, x] ∉ rows F 7 := by
      intro x hx
      have := mem_kvGetR.2 ((hS.mem _ _).1 hx)
      rw [hg] at this; simp at this
    refine ⟨⟨F, al⟩, mR, hI, hS, by simp, fun e he _ => he, hg, ?_, ?_⟩
    · simp [ρSF, coopStates, rh7Exec]
    · simp [ρSF, induced, coopStep_rem_sf hI al kstar hab]
  | (k, v) :: ps, σ, mR, hI, hS, hnd, hks, hg => by
    obtain ⟨F, al⟩ := σ
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd hks
    have hI1 := hisf_put hI 2 zf0 k v
    have hS1 := simsf_put hI hS 2 zf0 k v
    have hg1 : kvGetR (mR.filter (fun e => decide (e.1 ≠ .str k)) ++ [(.str k, .str v)]) (.str kstar) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      rw [mem_kvGetR] at hx
      simp only [List.mem_append, List.mem_filter, List.mem_singleton, Prod.mk.injEq] at hx
      rcases hx with ⟨hx, _⟩ | ⟨hx, _⟩
      · have := mem_kvGetR.2 hx; rw [hg] at this; simp at this
      · injection hx with hx; exact hks.1 hx
    obtain ⟨σ', mR', hI', hS', hall, hkeep, hg', hmem, hind⟩ :=
      run_sf w kstar ps ⟨FpOf (codePutM 7) 2 [.str k, .str v] [] zf0 F, al ++ []⟩ _ hI1 hS1 hnd.2 hks.2 hg1
    refine ⟨σ', mR', hI', hS', ?_, ?_, hg', ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · apply hkeep _ (by simp)
        intro q hq e
        injection e with e
        exact hnd.1 (by rw [show k = q.1 from e]; exact List.mem_map_of_mem hq)
      · exact hall e he
    · intro e he hne
      apply hkeep e _ (fun q hq => hne q (by simp [hq]))
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      exact Or.inl ⟨he, hne (k, v) (by simp)⟩
    · have hc := coopStep_put_sf hI al k v
      simp only [ρSF, List.map_cons, List.cons_append, coopStates, rh7Exec, List.zip_cons_cons, List.mem_cons]
      right
      rw [hc]
      exact hmem
    · have hc := coopStep_put_sf hI al k v
      simp only [ρSF, List.map_cons, List.cons_append, induced, hc, if_true, List.singleton_append]
      simp only [ρSF] at hind
      simp only [List.append_nil] at hind ⊢; simp [hind]

theorem prefMax_length : ∀ (m : Nat) (l : List Nat), (prefMax m l).length = l.length
  | _, [] => rfl
  | m, x :: l => by simp [prefMax, prefMax_length (max m x) l]

theorem mem_zip4_rev {α β γ δ : Type} : ∀ (l1 : List α) (l2 : List β) (l3 : List γ) (l4 : List δ),
    l1.length ≤ l2.length → l3.length ≤ l4.length → ∀ y ∈ l1.zip l3,
      ∃ b d, (y.1, (b, (y.2, d))) ∈ l1.zip (l2.zip (l3.zip l4))
  | [], _, _, _, _, _, y, hy => by simp at hy
  | _ :: _, _, [], _, _, _, y, hy => by simp at hy
  | _ :: _, [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, h, _, _ => by simp at h
  | a :: l1, b :: l2, c :: l3, d :: l4, h1, h2, y, hy => by
    simp only [List.zip_cons_cons, List.mem_cons, List.length_cons] at hy h1 h2 ⊢
    rcases hy with rfl | hy
    · exact ⟨b, d, Or.inl rfl⟩
    · obtain ⟨b', d', h⟩ := mem_zip4_rev l1 l2 l3 l4 (by omega) (by omega) y hy
      exact ⟨b', d', Or.inr h⟩

/-- **MC-T22(c), symbolic over all `N` [MC].** For every `c_w ≥ 1` and every `c`, every coop
run of `N` `put`s with pairwise-distinct keys (any values) followed by one `remove` of an
absent key `k*` is fully induced, and its last honest event violates `work_H` at grade 1
as soon as `c·(2 + cells₁(k*)) < (N+1)⁶`: the failing guard `γ` costs at least
`|D_Str|⁶ ≥ (N+1)⁶`, against `time_R = 1 + cells_w(k*)`. -/
theorem slowfail_work_violation (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (2 + cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    induced KSFT KSFT.σ₀ (ρSF ps kstar) = ρSF ps kstar ∧
      ∃ e ∈ coopRecords RHash7 KSFT cw (ρSF ps kstar), e.isObs = false ∧
        ¬ e.h.work ≤ c * (fun _ => 1) e.n * (e.r.time + 1) := by
  generalize hw : wRep RHash7 (ρSF ps kstar) = w
  have h1 : 1 ≤ w := hw ▸ (wRep7_spec _).1
  obtain ⟨⟨F', al'⟩, mR', hI', hS', hall, _, hg', hmem, hind⟩ :=
    run_sf w kstar ps σsf [] hisf_init simsf_init hnd hks rfl
  refine ⟨hind, ?_⟩
  unfold coopRecords
  have hind' : induced KSFT KSFT.σ₀ (ρSF ps kstar) = ρSF ps kstar := hind
  simp only [hind', hw]
  obtain ⟨b, d, hx⟩ := mem_zip4_rev _
    (prefMax (KSFT.aSize KSFT.σ₀) (((coopStates KSFT KSFT.σ₀ (ρSF ps kstar)).zip (ρSF ps kstar)).map
      (fun e => KSFT.aSize (coopStep KSFT e.1 e.2).1)))
    (RHash7.exec w (ρSF ps kstar)) (prefMax 0 ((RHash7.exec w (ρSF ps kstar)).map StepCharge.absSize))
    (by rw [prefMax_length, List.length_map]; exact Nat.le_refl _)
    (by rw [prefMax_length, List.length_map]; exact Nat.le_refl _) _ hmem
  refine ⟨_, List.mem_map.2 ⟨_, hx, rfl⟩, rfl, ?_⟩
  simp only
  -- the host charge
  have hab : ∀ x, [Val.str kstar, x] ∉ rows F' 7 := by
    intro x hx
    have := mem_kvGetR.2 ((hS'.mem _ _).1 hx)
    rw [hg'] at this; simp at this
  have ev : (evCharges KSFT (wH cw w) ⟨F', al'⟩ (remS kstar)).1.work =
      workH (wH cw w) false ⟨F', al'⟩ 2 9 [.str kstar] [] zf0 := rfl
  have hr : (rh7Step w mR' (remS kstar)).1.time = 1 + cellsV w (.str kstar) := by
    simp only [rh7Step, remS, sv, rhStep, hg']
  rw [ev, hr]
  have hW := workH_rem_sf_ge hI' (wH cw w) al' kstar
  have hG := gamma_ge (wH cw w) (progS F' [7]) (P0of 2 [.str kstar] []) kstar rfl (by simpa [progS] using hab)
  have hL := domS_gamma_len (progS F' [7]) (P0of 2 [.str kstar] []) kstar rfl (ps.map Prod.fst) hnd hks
    (by
      intro a ha
      obtain ⟨⟨a', b'⟩, hp, rfl⟩ := List.mem_map.1 ha
      exact ⟨b', by simpa [progS] using (hS'.mem _ _).2 (hall _ hp)⟩)
  rw [List.length_map] at hL
  have hp := Nat.pow_le_pow_left hL 6
  have hc1 := cellsV_anti (.str kstar) (Nat.le_refl 1) h1
  have : c * (1 + cellsV w (.str kstar) + 1) ≤ c * (2 + cellsV 1 (.str kstar)) :=
    Nat.mul_le_mul_left _ (by omega)
  simp only [Nat.mul_one]
  exact Nat.not_le.2 (Nat.lt_of_le_of_lt this (Nat.lt_of_lt_of_le hN (Nat.le_trans hp (Nat.le_trans hG hW))))

/-- Hence F-016's grade-1 check fails on every such run. -/
theorem slowfail_grade_false (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (2 + cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    gradeCoop RHash7 KSFT cw c (fun _ => 1) (ρSF ps kstar) = false := by
  obtain ⟨_, e, he, hobs, hw⟩ := slowfail_work_violation cw c hcw ps hnd kstar hks hN
  apply Bool.eq_false_iff.2
  intro hg
  have := gradeCoop_sound hg e he
  rw [hobs] at this
  simp only [Bool.false_eq_true, if_false] at this
  exact hw this.1

/-- "For all large `N`": for every `c`, `c_w ≥ 1` and absent key `k*`, every such run with
`N ≥ c·(2 + cells₁(k*))` distinct keys violates `work_H` at grade 1. -/
theorem slowfail_large_N (cw c : Nat) (hcw : 1 ≤ cw) (kstar : Str) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (hks : kstar ∉ ps.map Prod.fst)
    (hlen : c * (2 + cellsV 1 (.str kstar)) ≤ ps.length) :
    gradeCoop RHash7 KSFT cw c (fun _ => 1) (ρSF ps kstar) = false := by
  apply slowfail_grade_false cw c hcw ps hnd kstar hks
  have : ps.length + 1 ≤ (ps.length + 1) ^ 6 := by
    have := Nat.pow_le_pow_right (n := ps.length + 1) (by omega) (show 1 ≤ 6 by omega)
    simpa using this
  omega

/-! ## `K_slowfail`'s script and non-vacuity -/

/-- `code_remove` of `K_slowfail` with the batch slot `MAPS` (as `KMapRun.codeRemove`). -/
def codeRemoveSFS : Code Formula Query :=
  { KMapRun.codeRemove with G := [(KMapRun.absentL, gammaS KMapRun.MAPS)] }

/-- `K_slowfail`'s installation batch (`K_map`'s, with `code_remove` replaced). -/
def scriptSF : List MetaOpR :=
  [.base (.register [[.str, .str]] .frozen),
   .installOpS KMapRun.codePut [(KMapRun.MAPS, .ph 0 0)],
   .installOpS codeRemoveSFS [(KMapRun.MAPS, .ph 0 0)],
   .base (.seal (.ph 0 0) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)),
   .installGuardS KMapRun.TKV [(KMapRun.MAPS, .ph 0 0)] (.lit SELF)]

/-- **The script commits** at the allocator choice `[7, 8, 9, 10]`, with result `σsf`. -/
theorem scriptSF_run :
    (match metaCommitR genesis pK scriptSF [7, 8, 9, 10] with
      | .ok σ M => decide (σ.F = σsf.F ∧ σ.alloc = σsf.alloc ∧ M = [7, 8, 9, 10])
      | _ => false) = true := by decide

/-- A concrete instance of the hypotheses: one `put`, then `remove` of an absent key, `c = 1`. -/
theorem slowfail_instance : gradeCoop RHash7 KSFT 1 1 (fun _ => 1) (ρSF [([97], [98])] [99]) = false :=
  slowfail_grade_false 1 1 (Nat.le_refl 1) [([97], [98])] (by decide) [99] (by decide) (by decide)

/-- The same run passes against `K_map` (whose `remove` guard is `∃v. Map($1, v)`). -/
theorem slowfail_instance_kmap : gradeCoop RHash7 KMapT 1 cMap (fun _ => 1) (ρSF [([97], [98])] [99]) = true :=
  kmap_grade_coop 1 (Nat.le_refl 1) _ (by
    intro s hs
    simp only [ρSF, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> constructor)

/-! ## MC-T22(b): `K_junk`'s guard charge is at least the number of junk strings, for all `J` -/

/-- **The `putJ` guard `∀s:Str. Junk(s) → s = s` costs at least `|D_Str|`.** -/
theorem junk_ge (u j : Nat) (S : Struct) (P : Params) :
    (domS (dom (junkGuard j) [] S P) (numBound (dom (junkGuard j) [] S P) (junkGuard j)) .str).length ≤
      costU u (junkGuard j) S P := by
  simp only [costU]
  generalize dom (junkGuard j) [] S P = D
  generalize numBound D (junkGuard j) = N
  unfold junkGuard costE
  have e1 : unboundV Γ0 env0 (((Formula.rel (.pre j) [.var 0]).neg.disj (Formula.eq (.var 0) (.var 0))).fv.filter
      (fun y => !decide (y = 0))) = [] := by
    simp [unboundV, Formula.fv, Term.vars, Terms.vars, dedup]
  have e2 : Uf (setG Γ0 0 .str) (unbind env0 [0]) ((Formula.rel (.pre j) [.var 0]).neg.disj (Formula.eq (.var 0) (.var 0))) = [0] := by
    simp [Uf, unboundV, Formula.fv, Term.vars, Terms.vars, dedup, unbind_env0, setG, env0, Val.isBot]
  rw [e1]
  simp only [enumE, sumL, List.map, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [e2]
  have hE : enumE D N (setG Γ0 0 .str) [0] (unbind env0 [0]) =
      (domS D N .str).map (fun v => setE (unbind env0 [0]) 0 v) := by
    simp [enumE, setG, flatten_map_single]
    induction (domS D N .str) with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]
  rw [hE]
  simp only [enumE, sumL, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, List.map_map]
  have := len_mul_le_sum (domS D N .str) (fun v => 1 + costE u D N S P
      ((Formula.rel (.pre j) [.var 0]).neg.disj (Formula.eq (.var 0) (.var 0))) (setG Γ0 0 .str)
      (setE (unbind env0 [0]) 0 v) ρ0) 1 (fun _ _ => Nat.le_add_right _ _)
  simp only [Nat.mul_one] at this
  simp only [Function.comp_def]
  omega

/-- `D_Str` of the junk guard contains every `Junk` string. -/
theorem junk_dom_len (j : Nat) (S : Struct) (P : Params) (js : List Str) (hjs : js.Nodup)
    (hrows : ∀ s ∈ js, [Val.str s] ∈ S (.pre j)) :
    js.length ≤ (domS (dom (junkGuard j) [] S P) (numBound (dom (junkGuard j) [] S P) (junkGuard j)) .str).length := by
  have hsub : ∀ x ∈ js.map Val.str, x ∈ domS (dom (junkGuard j) [] S P)
      (numBound (dom (junkGuard j) [] S P) (junkGuard j)) .str := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact domS_str.2 ⟨mem_dom_of_row (r := .pre j) (by simp [junkGuard, Formula.refs]) (hrows a ha) (by simp) rfl, rfl⟩
  have hnd : (js.map Val.str).Nodup :=
    List.Pairwise.map _ (fun a b h e => h (by injection e)) hjs
  simpa using List.Nodup.length_le_of_subset hnd hsub

/-- **MC-T22(b), guard charge for all `J` [MC]**: with `J` distinct strings in `Junk`, the
honest `putJ` guard costs at least `J`, whatever else the state holds (generalizes F-016's
`junk_cost_grows`, checked for `J ≤ 6`). -/
theorem junk_cost_all (u j : Nat) (S : Struct) (P : Params) (js : List Str) (hjs : js.Nodup)
    (hrows : ∀ s ∈ js, [Val.str s] ∈ S (.pre j)) : js.length ≤ costU u (junkGuard j) S P :=
  Nat.le_trans (junk_dom_len j S P js hjs hrows) (junk_ge u j S P)

end Quintessence.C47Cost
