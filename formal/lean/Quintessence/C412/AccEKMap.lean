import Quintessence.C412.AccEMach
import Quintessence.C44.Accommodation.KMapAcc
import Quintessence.C45.Acc.Port

/-!
# M10-1 transfer: S_KV / K_map on the corrected-cost machine `L0E` (C-4.10's L0E′)

Status: **Machine-checked.** Mechanical port of `C410/KMap.lean` with `L0E` for `L0E` (C412/AccEMach.lean's
machine lemmas). The template invocations equal `invoke L0` because the template's guards are
`self` (no cost-dependent budget veto) and TC-agreeing. The original module doc follows.


# C-4.10 transfer: `S_KV` / `K_map` on the corrected machine (`AccRE`, F-023)

Status: **Machine-checked.**

* `invoke_put`, `invoke_remove_present`, `invoke_remove_absent`, `invoke_malformed`: on every
  state satisfying `KF` (C44's state invariant), `invoke L0E` is `invoke L0` (`invoke_congr`:
  `K_map`'s codes are TC-free and the only guard over `Map` is its own `T_KV`, TC-free), so
  C44's computations hold verbatim on the corrected machine.
* `kinv`, `inv_effect`, `func_inv`, `a2_core`, `a3_core`, `a4_core`, `a1_core`, `t1_core`: C44's
  proofs re-run over the corrected machine's `Steps` (`C410/Machine.lean`): every commit, by any
  principal, with any choice, **including foreign guard installations whose TC verdict differs**
  (`Cex.l0c_admission_differs`); those never touch `Map` (frozen non-interference over `L0E`).
* **`acc_kv_kmapRE : AccRE .frozen .strict .strict genesis SKV`** — MC-T12′ on the corrected machine.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412.E.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2 hiding metaCommitR metaCommitR_ok
open Quintessence.C44 hiding Step Steps Reachable
open Quintessence.C44.Acc
open Quintessence.C48
open Quintessence.C412 (L0E L0E_eval)
open Quintessence.C412.WC (L0E_qsound live_L0E scope_L0E applyOps_L0E metaCommit_L0E metaCommitRL_L0E)
open Quintessence.C49 (StepL StepsL ReachableL metaCommitRL runCL KReachRL runScriptL instantiateL A2RL A3L A4L
  A5RL AccRL)

/-! ## `invoke L0E = invoke L0` on `KF` states -/

theorem kmap_hT {m o1 o2 : Nat} {F : List FactL} (hK : KF m o1 o2 F) (W : List Nat) (hW : W = [m]) :
    ∀ c q g κ, Fact.guard c q g κ ∈ F → (∃ x ∈ scope L0 κ, x ∈ W) → AgreeF0 κ := by
  intro c q g κ hm ⟨x, hx, hxW⟩
  subst hW
  simp only [List.mem_singleton] at hxW
  subst hxW
  rw [(hK.guards c q g κ hm hx).2]
  exact agreeF0_of_safe rfl

/-- Every guard over `Map` is `self` (no cost-dependent budget). -/
theorem kmap_hS {m o1 o2 : Nat} {F : List FactL} (hK : KF m o1 o2 F) (W : List Nat) (hW : W = [m]) :
    ∀ c q g κ, Fact.guard c q g κ ∈ F → (∃ x ∈ scope L0 κ, x ∈ W) → g = SELF := by
  intro c q g κ hm ⟨x, hx, hxW⟩
  subst hW
  simp only [List.mem_singleton] at hxW
  subst hxW
  exact (hK.guards c q g κ hm hx).1

theorem invC_put {m o1 o2 : Nat} {F : List FactL} (hK : KF m o1 o2 F) (alloc : List Nat) (p : Nat)
    (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    invoke L0E ⟨F, alloc⟩ p o1 args w zf = invoke L0 ⟨F, alloc⟩ p o1 args w zf :=
  invoke_congr_ok hK.op1 rfl (kmap_hT hK _ rfl) (kmap_hS hK _ rfl)

theorem invC_remove {m o1 o2 : Nat} {F : List FactL} (hK : KF m o1 o2 F) (alloc : List Nat) (p : Nat)
    (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    invoke L0E ⟨F, alloc⟩ p o2 args w zf = invoke L0 ⟨F, alloc⟩ p o2 args w zf :=
  invoke_congr_ok hK.op2 rfl (kmap_hT hK _ rfl) (kmap_hS hK _ rfl)

theorem invoke_put {m o1 o2 : Nat} (p : Nat) (k v : Str) (zf : Nat × List Val → Nat) (F : List FactL)
    (hK : KF m o1 o2 F) (alloc : List Nat) :
    invoke L0E ⟨F, alloc⟩ p o1 [.str k, .str v] [] zf =
      .ok ⟨FpOf (codePutM m) p [.str k, .str v] [] zf F, alloc ++ []⟩ [] [] := by
  rw [invC_put hK]; exact C44.Acc.invoke_put p k v zf F hK alloc

theorem invoke_remove_present {m o1 o2 : Nat} (p : Nat) (k : Str) (zf : Nat × List Val → Nat) (F : List FactL)
    (hK : KF m o1 o2 F) (alloc : List Nat) (hp : ∃ x, [.str k, x] ∈ rows F m) :
    invoke L0E ⟨F, alloc⟩ p o2 [.str k] [] zf =
      .ok ⟨FpOf (codeRemoveM m) p [.str k] [] zf F, alloc ++ []⟩ [] [] := by
  rw [invC_remove hK]; exact C44.Acc.invoke_remove_present p k zf F hK alloc hp

theorem invoke_remove_absent {m o1 o2 : Nat} (p : Nat) (k : Str) (zf : Nat × List Val → Nat) (F : List FactL)
    (hK : KF m o1 o2 F) (alloc : List Nat) (hp : ¬ ∃ x, [.str k, x] ∈ rows F m) :
    invoke L0E ⟨F, alloc⟩ p o2 [.str k] [] zf = .fail KMapRun.absentL := by
  rw [invC_remove hK]; exact C44.Acc.invoke_remove_absent p k zf F hK alloc hp

theorem invoke_malformed {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : wellShaped code args w = false) :
    invoke L0E σ p o args w zf = .malformed := by
  unfold invoke; rw [hop]; simp only [h, Bool.not_false, ↓reduceIte]

/-! ## C44's run invariant and conditions, re-run on the corrected machine -/

theorem typed_of {σ : St} (hR : Reachable σ) {m : Nat} (hrel : Fact.rel m pK .frozen [.str, .str] ∈ σ.F) :
    ∀ t ∈ rows σ.F m, ∃ a b, t = [Val.str a, Val.str b] := by
  intro t ht
  obtain ⟨q, mo, s, h1, h2⟩ := inv_type' hR m t (mem_rows.1 ht)
  rw [(relOf_iff (inv_uniq hR)).2 hrel] at h1
  cases h1
  obtain ⟨a, b, rfl⟩ := kvArgs2 h2
  simp [sortsMatch] at h2
  obtain ⟨a', rfl⟩ := srt_str h2.1
  obtain ⟨b', rfl⟩ := srt_str h2.2
  exact ⟨a', b', rfl⟩

/-- **The run invariant.** -/
theorem kinv {m o1 o2 c : Nat} (hr0 : Reachable (σ0 m o1 o2 c)) {σ : St} (hs : Steps (σ0 m o1 o2 c) σ) :
    Reachable σ ∧ KF m o1 o2 σ.F ∧ Fact.rel m pK .frozen [.str, .str] ∈ σ.F ∧
      (∀ o, Fact.seal m o ∈ σ.F → o = o1 ∨ o = o2) := by
  have hR := reachable_steps hr0 hs
  obtain ⟨hrel, hseal⟩ := frozen_steps hr0 (rel0 m o1 o2 c) hs
  have hU := inv_uniq hR
  refine ⟨hR, ⟨?_, ?_, ?_, ?_, typed_of hR hrel, ?_⟩, hrel, ?_⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp [σ0, FK])⟩
  · exact (findOp_iff hU).2 ⟨pK, steps_perm_op hs _ _ _ (by simp [σ0, FK])⟩
  · exact (hseal o1).2 (by simp [σ0, FK])
  · exact (hseal o2).2 (by simp [σ0, FK])
  · intro c' q g κ hm hsc
    rcases frozen_noninterference hr0 (rel0 m o1 o2 c) hs c' q g κ hm hsc with ⟨hg, h0⟩ | ⟨_, _, _, _, _, _, _, h0, _⟩
    · simp [σ0, FK] at h0
      exact ⟨hg, h0.2.2.2⟩
    · simp [σ0, FK] at h0
  · intro o ho
    have := (hseal o).1 ho
    simp [σ0, FK] at this
    exact this


/-- **Effect of an admitted invocation** on a state satisfying the invariant. -/
theorem inv_effect {m o1 o2 : Nat} {σ σ' : St} (hK : KF m o1 o2 σ.F)
    (hso : ∀ o, Fact.seal m o ∈ σ.F → o = o1 ∨ o = o2) (h12 : o1 ≠ o2)
    {p o : Nat} {args : List Val} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : Outs} (h : invoke L0E σ p o args w zf = .ok σ' Z outs) :
    (o = o1 ∧ ∃ k v, args = [.str k, .str v] ∧ w = [] ∧
        σ' = ⟨FpOf (codePutM m) p [.str k, .str v] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o = o2 ∧ ∃ k, args = [.str k] ∧ w = [] ∧ (∃ x, [.str k, x] ∈ rows σ.F m) ∧
        σ' = ⟨FpOf (codeRemoveM m) p [.str k] [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o ≠ o1 ∧ o ≠ o2 ∧ ∀ t, Fact.user m t ∈ σ'.F ↔ Fact.user m t ∈ σ.F) := by
  obtain ⟨F, alloc⟩ := σ
  by_cases e1 : o = o1
  · subst e1
    obtain ⟨⟨k, v, rfl⟩, rfl⟩ := shape_put (wellShaped_of_okG hK.op1 h)
    rw [invoke_put p k v zf F hK alloc] at h
    injection h with h1 _ h3
    exact Or.inl ⟨rfl, k, v, rfl, rfl, h1.symm, h3.symm⟩
  by_cases e2 : o = o2
  · subst e2
    obtain ⟨⟨k, rfl⟩, rfl⟩ := shape_remove (wellShaped_of_okG hK.op2 h)
    by_cases hp : ∃ x, [.str k, x] ∈ rows F m
    · rw [invoke_remove_present p k zf F hK alloc hp] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inl ⟨rfl, k, rfl, rfl, hp, h1.symm, h3.symm⟩)
    · rw [invoke_remove_absent p k zf F hK alloc hp] at h; cases h
  refine Or.inr (Or.inr ⟨e1, e2, fun t => ?_⟩)
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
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


/-- **`Inv_KV` on every state reachable from `σ₀`.** -/
theorem func_inv {m o1 o2 c : Nat} (hg : Gd m o1 o2 c) (hr0 : Reachable (σ0 m o1 o2 c)) {σ : St}
    (hs : Steps (σ0 m o1 o2 c) σ) : Fn m σ.F := by
  induction hs with
  | refl => intro a b b' h; simp [σ0, FK, rows] at h
  | @tail σ1 σ2 hs1 st ih =>
    obtain ⟨_, hK, _, hso⟩ := kinv hr0 hs1
    have h12 : o1 ≠ o2 := hg.2.2.2.2.1
    cases st with
    | inv p o args w zf Z outs h =>
      rcases inv_effect hK hso h12 h with ⟨_, k, v, _, _, rfl, _⟩ | ⟨_, k, _, _, _, rfl, _⟩ | ⟨_, _, he⟩
      · intro a b b' h1 h2
        rw [rows_put hK] at h1 h2
        rcases h1 with ⟨h1, n1⟩ | h1 <;> rcases h2 with ⟨h2, n2⟩ | h2
        · exact ih a b b' h1 h2
        · simp at h2; obtain ⟨rfl, rfl⟩ := h2; simp at n1
        · simp at h1; obtain ⟨rfl, rfl⟩ := h1; simp at n2
        · simp at h1 h2; rw [h1.2, h2.2]
      · intro a b b' h1 h2
        rw [rows_remove hK] at h1 h2
        exact ih a b b' h1.1 h2.1
      · intro a b b' h1 h2
        exact ih a b b' (mem_rows.2 ((he _).1 (mem_rows.1 h1))) (mem_rows.2 ((he _).1 (mem_rows.1 h2)))
    | mc p ops M h =>
      intro a b b' h1 h2
      exact ih a b b' (mem_rows.2 ((meta_rows h m _).1 (mem_rows.1 h1)))
        (mem_rows.2 ((meta_rows h m _).1 (mem_rows.1 h2)))


section Core
variable {m o1 o2 c : Nat} (hg : Gd m o1 o2 c) (hr0 : Reachable (σ0 m o1 o2 c))
include hg hr0

/-- the reach predicate: every state reachable from `σ₀` by admitted commits -/
abbrev R0 (m o1 o2 c : Nat) : St → Prop := fun σ => Steps (σ0 m o1 o2 c) σ

/-- **A2** for every admitted commit (any principal, any choice). -/
theorem a2_core : ∀ σ, R0 m o1 o2 c σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    (KMap.rz (thK m o1 o2 c) σ κ = none → SEq (KMap.alpha (thK m o1 o2 c) σ') (KMap.alpha (thK m o1 o2 c) σ)) ∧
    (∀ o arg, KMap.rz (thK m o1 o2 c) σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, SKV.ops o (KMap.alpha (thK m o1 o2 c) σ) arg (.ok s' ret) ∧ SEq s' (KMap.alpha (thK m o1 o2 c) σ') ∧
        (KMap.IsTau (thK m o1 o2 c) κ o arg → OutEq ((KMap.decO o).runO outs) ret)) ∧
    (∀ o arg, KMap.IsTau (thK m o1 o2 c) κ o arg → KMap.rz (thK m o1 o2 c) σ κ = some (o, arg)) := by
  intro σ hs κ σ' outs hκ
  obtain ⟨_, hK, _, hso⟩ := kinv hr0 hs
  have h12 : o1 ≠ o2 := hg.2.2.2.2.1
  cases κ with
  | mc p ops =>
    obtain ⟨⟨M, h⟩, _⟩ := hκ
    refine ⟨fun _ r => ?_, fun o arg h => (by cases h), fun o arg ⟨_, _, h⟩ => (by cases h)⟩
    simp only [alpha_eq]
    split
    · exact rows_setEq (meta_rows h m)
    · exact SetEq.refl _
  | inv p o args w =>
    obtain ⟨zf, Z, h⟩ := hκ
    rcases inv_effect hK hso h12 h with ⟨ho, k, v, rfl, rfl, rfl, rfl⟩ | ⟨ho, k, rfl, rfl, hp, rfl, rfl⟩ |
      ⟨n1, n2, he⟩
    · rw [ho]
      have hrz : KMap.rz (thK m o1 o2 c) σ (.inv p o1 [.str k, .str v] []) = some (.put, [.str k, .str v]) := by
        simp only [KMap, kRz]
        simp only [show instS kslots (thK m o1 o2 c) SPUT = o1 from rfl, ↓reduceIte]
        rfl
      refine ⟨fun h => (by rw [hrz] at h; cases h), fun o arg h => ?_, fun o arg ⟨p', w', h⟩ => ?_⟩
      · rw [hrz] at h; cases h
        refine ⟨(by simp [argIds, Val.ident?]), _, .unit, ⟨.str k, .str v, rfl, _, rfl, fun t => ?_, fun r hr => ?_⟩,
          SEq.refl _, fun _ => rfl⟩
        · simp only [alpha_eq, MAPR, ↓reduceIte]
          exact rows_put hK k v zf t
        · simp only [alpha_eq, hr, ↓reduceIte]; exact SetEq.refl _
      · cases o with
        | put => simp only [KMap, kTau, Commit.inv.injEq] at h; obtain ⟨_, _, rfl, _⟩ := h; exact hrz
        | remove =>
          simp only [KMap, kTau, Commit.inv.injEq, inst_SREM] at h
          exact absurd h.2.1 h12
    · rw [ho]
      have hrz : KMap.rz (thK m o1 o2 c) σ (.inv p o2 [.str k] []) = some (.remove, [.str k]) := by
        simp only [KMap, kRz]
        simp only [show instS kslots (thK m o1 o2 c) SPUT = o1 from rfl,
          show instS kslots (thK m o1 o2 c) SREM = o2 from rfl, Ne.symm h12, ↓reduceIte]
        rfl
      refine ⟨fun h => (by rw [hrz] at h; cases h), fun o arg h => ?_, fun o arg ⟨p', w', h⟩ => ?_⟩
      · rw [hrz] at h; cases h
        refine ⟨(by simp [argIds, Val.ident?]), _, .unit, ⟨.str k, rfl, Or.inr ⟨?_, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · simpa [alpha_eq, MAPR] using hp
        · simp only [alpha_eq, MAPR, ↓reduceIte]
          exact rows_remove hK k zf t
        · simp only [alpha_eq, hr, ↓reduceIte]; exact SetEq.refl _
      · cases o with
        | remove => simp only [KMap, kTau, Commit.inv.injEq] at h; obtain ⟨_, _, rfl, _⟩ := h; exact hrz
        | put =>
          simp only [KMap, kTau, Commit.inv.injEq, inst_SPUT] at h
          exact absurd h.2.1.symm h12
    · have hrz : KMap.rz (thK m o1 o2 c) σ (.inv p o args w) = none := by
        simp only [KMap, kRz]
        simp only [show instS kslots (thK m o1 o2 c) SPUT = o1 from rfl,
          show instS kslots (thK m o1 o2 c) SREM = o2 from rfl, n1, n2, ↓reduceIte]
        rfl
      refine ⟨fun _ r => ?_, fun o arg h => (by rw [hrz] at h; cases h), fun o' arg ⟨p', w', h⟩ => ?_⟩
      · simp only [alpha_eq]
        split
        · exact rows_setEq he
        · exact SetEq.refl _
      · cases o' with
        | put => simp only [KMap, kTau, Commit.inv.injEq, inst_SPUT] at h; exact absurd h.2.1 n1
        | remove => simp only [KMap, kTau, Commit.inv.injEq, inst_SREM] at h; exact absurd h.2.1 n2

variable {reach : St → Prop} (hR : ∀ σ, reach σ → R0 m o1 o2 c σ)
include hR

/-- **A3** (a)–(c), for every principal and every allocator choice. -/
theorem a3_core : A3L KMap L0E (thK m o1 o2 c) .strict reach := by
  intro σ hs o arg hsort hids
  obtain ⟨_, hK, _, _⟩ := kinv hr0 (hR σ hs)
  obtain ⟨F, alloc⟩ := σ
  cases o with
  | put =>
    obtain ⟨k, v, rfl⟩ := args2 hsort
    refine ⟨fun _ p _ zf => Or.inl ⟨_, _, _, invoke_put p k v zf F hK alloc⟩, fun ℓ h => ?_⟩
    obtain ⟨_, _, _, _, h, _⟩ := h; cases h
  | remove =>
    obtain ⟨k, rfl⟩ := args1 hsort
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ h => ?_⟩
    · obtain ⟨k', hk, h⟩ := hok
      simp only [List.cons.injEq, and_true] at hk; subst hk
      rcases h with ⟨_, h⟩ | ⟨⟨x, hx⟩, _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_remove_present p k zf F hK alloc ⟨x, by simpa [alpha_eq, MAPR] using hx⟩⟩
    · obtain ⟨k', hk, h⟩ := h
      simp only [List.cons.injEq, and_true] at hk; subst hk
      rcases h with ⟨habs, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have habs' : ¬ ∃ x, [Val.str k, x] ∈ rows F m := by simpa [alpha_eq, MAPR] using habs
        have hf : ∀ p zf, invoke L0E ⟨F, alloc⟩ p o2 [.str k] [] zf = .fail KMapRun.absentL :=
          fun p zf => invoke_remove_absent p k zf F hK alloc habs'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons e w =>
          refine Or.inr (Or.inr ?_)
          apply invoke_malformed hK.op2
          cases e' : wellShaped (codeRemoveM m) [.str k] (e :: w)
          · rfl
          · have := (shape_remove e').2; cases this
      · cases h

/-- **A4** (`get`, `keys`). -/
theorem a4_core : A4 KMap (thK m o1 o2 c) reach := by
  intro σ hs q arg hsort hids
  obtain ⟨_, hK, _, _⟩ := kinv hr0 (hR σ hs)
  cases q with
  | get =>
    obtain ⟨k, rfl⟩ := args1 hsort
    rw [show Query.ren (KMap.inst (thK m o1 o2 c)) (KMap.Q .get) = qGetM m from rfl, VK_eq]
    rw [show ∀ R, (KMap.decQ KVOb.get).runQ R = .set (dedup (R.map fun t => [t.getD 0 .bot])) from fun _ => rfl]
    rw [show SKV.obs .get (KMap.alpha (thK m o1 o2 c) σ) [.str k] = .set (kvGet (.str k) (rows σ.F m)) from rfl]
    rw [show KMap.inpQ .get [.str k] = [.str k] from rfl]
    show SetEq _ _
    intro x
    rw [mem_dedup, List.mem_map, kvGet, mem_dedup, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨v, _, hm, rfl, _⟩ := mem_qGet.1 ht
      refine ⟨[.str k, v], by simpa [progS, obsParams] using hm, ?_⟩
      simp
    · rintro ⟨t, ht, he⟩
      obtain ⟨a, b, rfl⟩ := hK.typed t ht
      simp only at he
      split at he
      · rename_i hak
        cases he
        refine ⟨[.str b], mem_qGet.2 ⟨.str b, rfl, ?_, rfl, by simp [obsParams]⟩, rfl⟩
        rw [hak] at ht
        simpa [progS, obsParams] using ht
      · cases he
  | keys =>
    have harg : arg = [] := by
      cases arg with
      | nil => rfl
      | cons a l => simp [SKV, sortsMatch] at hsort
    subst harg
    rw [show Query.ren (KMap.inst (thK m o1 o2 c)) (KMap.Q .keys) = qKeysM m from rfl, VK_eq]
    rw [show ∀ R, (KMap.decQ KVOb.keys).runQ R = .set (dedup (R.map fun t => [t.getD 0 .bot])) from fun _ => rfl]
    rw [show SKV.obs .keys (KMap.alpha (thK m o1 o2 c) σ) [] = .set (kvKeys (rows σ.F m)) from rfl]
    rw [show KMap.inpQ .keys [] = [] from rfl]
    show SetEq _ _
    intro x
    rw [mem_dedup, List.mem_map, kvKeys, mem_dedup, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, b, _, _, hm, rfl⟩ := mem_qKeys.1 ht
      exact ⟨[a, b], by simpa [progS] using hm, rfl⟩
    · rintro ⟨t, ht, he⟩
      obtain ⟨a, b, rfl⟩ := hK.typed t ht
      simp only [Option.some.injEq] at he; subst he
      exact ⟨[.str a], mem_qKeys.2 ⟨.str a, .str b, rfl, rfl, by simpa [progS] using ht, rfl⟩, rfl⟩

/-- **A1** (i)–(iv). -/
theorem a1_core : A1 KMap (thK m o1 o2 c) genesis reach where
  local_ := by
    intro σ σ' h r
    simp only [alpha_eq]
    split
    · exact h m (by simp [VK_eq])
    · exact SetEq.refl _
  defined := by
    intro σ hs
    have hf := func_inv hg hr0 (hR σ hs)
    obtain ⟨_, hK, _, _⟩ := kinv hr0 (hR σ hs)
    refine ⟨fun r hr => ?_, fun r hr t ht => ?_, fun I hI => ?_⟩
    · have : r ≠ MAPR := by simpa [SKV] using hr
      simp [alpha_eq, this]
    · have hr' : r = MAPR := by simpa [SKV] using hr
      subst hr'
      simp only [alpha_eq, ↓reduceIte] at ht
      obtain ⟨a, b, rfl⟩ := hK.typed t ht
      rfl
    · have hI' : I = invKV := by simpa [SKV] using hI
      subst hI'
      exact eval_invKV_of (h := MAPR) (fun a b b' h1 h2 => hf a b b' h1 h2)
  equiv := by
    intro π hP hfix σ r
    show SetEq (if r = MAPR then rows (σ.F.map (Fact.ren π)) (π m) else [])
      (renLL π (if r = MAPR then rows σ.F m else []))
    split
    · rw [rows_ren hP.1]; exact SetEq.refl _
    · exact SetEq.refl _
  ents := by
    intro σ _ e he
    simp [SKV] at he

/-- **T1** (head map `η(Map) = Map`; no entity column). -/
theorem t1_core : T1 KMap (thK m o1 o2 c) reach where
  inj := by rw [VS_eq]; simp
  sub := by rw [VS_eq, VK_eq]; intro h hh; exact hh
  rel := by
    intro σ _ r hr
    have hr' : r = MAPR := by simpa [SKV] using hr
    subst hr'
    show SetEq (if MAPR = MAPR then rows σ.F m else []) (rows σ.F m)
    simp only [↓reduceIte]; exact SetEq.refl _
  ent := by intro E j h; cases h
  entNeeded := by
    rintro ⟨r, hr, hs⟩
    have hr' : r = MAPR := by simpa [SKV] using hr
    subst hr'
    simp [SKV, MAPR] at hs

end Core


/-! ## MC-T12′ on the corrected machine -/

/-- `K_map`'s script runs identically on the two machines (its batch installs `T_KV`,
TC-free, for every allocator choice). -/
theorem instantiateL_KMap_eq {A : Allocator} (hA : AdmAlloc A) :
    instantiateL L0E (metaCommitRL L0E) genesis KMap A = instantiateL L0 (metaCommitRL L0) genesis KMap A := by
  obtain ⟨m, o1, o2, c, hM, -⟩ := script_run (hA.1 genesis pK KMapRun.script)
  unfold instantiateL
  apply runScriptL_mc1 slots_ok script_ren
  rw [hM]
  exact metaCommitRL_congr (resolve_script m o1 o2 c) (kmap_tcAgree m o1 o2 c).1

theorem instantiateC_KMap {A : Allocator} (hA : AdmAlloc A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧
      P2.metaCommitR genesis pK KMapRun.script [m, o1, o2, c] = .ok (σ0 m o1 o2 c) [m, o1, o2, c] ∧
      instantiateL L0E (metaCommitRL L0E) genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) := by
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := C44.Acc.instantiate_KMap hA
  refine ⟨m, o1, o2, c, hg, hrun, ?_⟩
  rw [instantiateL_KMap_eq hA, Quintessence.C49.instantiateL_L0]
  show instantiate Quintessence.C45.mrun5 genesis KMap A = _
  rw [Quintessence.C45.instantiate_mrun5]
  exact hI

/-- `σ₀` is reachable on the corrected machine (the script's commit is admitted there). -/
theorem kmap_r0 {m o1 o2 c : Nat}
    (hrun : P2.metaCommitR genesis pK KMapRun.script [m, o1, o2, c] = .ok (σ0 m o1 o2 c) [m, o1, o2, c]) :
    Reachable (σ0 m o1 o2 c) := by
  refine Steps.single (.mc pK KMapRun.script [m, o1, o2, c] ?_)
  show metaCommitRL L0E genesis pK KMapRun.script [m, o1, o2, c] = _
  rw [metaCommitRL_congr (resolve_script m o1 o2 c) (kmap_tcAgree m o1 o2 c).1,
    Quintessence.C49.metaCommitRL_L0, Quintessence.C45.metaCommitR5_eq, hrun]
  simp only [Quintessence.C45.liftIdxR, resolve_script, Quintessence.C45.liftIdx]

/-- **MC-T12′ on the corrected machine** (`AccRE`): `S_KV` is accommodated by `K_map`, frozen,
strictly transparent, strict, Γ = σ_g, every admissible allocator. -/
theorem acc_kv_kmapRE : AccRE .frozen .strict .strict genesis SKV := by
  refine ⟨KMap, fun A hA => ?_⟩
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiateC_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := kmap_r0 hrun
  have hsub : ∀ σ, KReachRL L0E (metaCommitRL L0E) A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ →
      R0 m o1 o2 c σ := fun σ h => steps_of_kreach h
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, hI, a0_kmap hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub,
    a4L_of_a4 ((kmap_tcAgree m o1 o2 c).2.1 _) (a4_core hg hr0 hsub), ?_,
    fun _ => ⟨t1_core hg hr0 hsub, t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ _ κ σ' outs _ _ e he
    simp [SKV] at he

end Quintessence.C412.E.Acc
