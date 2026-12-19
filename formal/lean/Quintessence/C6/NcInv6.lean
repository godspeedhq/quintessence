import Quintessence.C6.NcKMap6

/-!
# C6-K3 (positive half), piece 1c: `K_map`'s run invariant over Core6's own step relation

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3) Δ-K3, FS-8
(MC-T3 frozen heads, Inv-TYPE, Inv-CONSENT; C-5.6, unchanged), FS-12.9 χ = nc ("`Runs_frozen`
admits every commit of every principal"). C-5 original: `C5/KMapAcc5.lean` (`kinv5`,
`func_inv5`).

* `Inv6` — on every state reachable from σK6 by **any** Core6 commits (any principal, any
  allocator choice, any L₆ formulas, meta-commits included): reachable, `KF6`, `Map` frozen,
  `Map` sealed only by `o₁`, `o₂`, and the `T_KV` guard fact occurs **exactly once** in `F`
  (`gK_count`; the host charge `work_H` sums over the trigger list, so multiplicity matters).
* **`kinv6`** — the invariant; `func_inv6` — `Inv_KV` (functional rows) on the same states.
* `reach_σK6` — σK6 is reachable on Core6.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq SELF genesisIds Mode mem_dedup)
open Quintessence.C5
open Quintessence.C5.KM (codePut5 codeRemove5 TKV5 argsPut argsRem)

/-- `K`'s own `T_KV` guard fact on Core6. -/
def gK (m c : Nat) : Fact Formula6 Query6 := .guard c C44.Acc.pK SELF (TKV6 m)

/-- **`K_map`'s run invariant on Core6.** -/
structure Inv6 (H : Str → Str) (m o1 o2 c : Nat) (σ : State Formula6 Query6) : Prop where
  reach : Reachable (L6K H) σ
  kf : KF6 H m o1 o2 c σ.F
  rel : Fact.rel m C44.Acc.pK .frozen [.str, .str] ∈ σ.F
  seals : ∀ o, Fact.seal m o ∈ σ.F → o = o1 ∨ o = o2
  cnt : σ.F.count (gK m c) = 1

section Inv
variable (H : Str → Str)

theorem σK6_F (m o1 o2 c : Nat) : (σK6 H m o1 o2 c).F =
    [.rel m C44.Acc.pK .frozen [.str, .str], .op o1 C44.Acc.pK (codePut6 H m), .op o2 C44.Acc.pK (codeRemove6 H m),
     .seal m o1, .seal m o2, gK m c] := rfl

theorem rel0_6 (m o1 o2 c : Nat) : Fact.rel m C44.Acc.pK .frozen [.str, .str] ∈ (σK6 H m o1 o2 c).F := by
  rw [σK6_F]; simp

theorem reach_σK6 {m o1 o2 c : Nat} {M : List Nat}
    (h : metaCommitP (L6K H) genesis C44.Acc.pK (script6 H) M = .ok (σK6 H m o1 o2 c) M) :
    Reachable (L6K H) (σK6 H m o1 o2 c) :=
  Steps.tail (Steps.refl _) (Step.mc _ _ _ h)

theorem m_scope_TKV6 (m : Nat) : m ∈ scope (L6K H) (TKV6 m) := by
  rw [scope_TKV6]; exact KM.m_scope_TKV5 H m

/-! ### Counting the guard fact -/

theorem count_filter_keep {α : Type} [DecidableEq α] {a : α} {p : α → Bool} (hp : p a = true) :
    ∀ l : List α, (l.filter p).count a = l.count a
  | [] => rfl
  | x :: l => by
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx, List.count_cons, List.count_cons, count_filter_keep hp l]
    · have hne : x ≠ a := fun h => hx (h ▸ hp)
      rw [List.filter_cons_of_neg hx, List.count_cons, count_filter_keep hp l]
      simp [hne]

theorem count_app_none {α : Type} [DecidableEq α] {a : α} (l : List α) {l' : List α} (h : ∀ x ∈ l', x ≠ a) :
    (l ++ l').count a = l.count a := by
  rw [List.count_append, List.count_eq_zero_of_not_mem (fun hm => h a hm rfl)]; rfl

variable {H}

theorem count_invoke {m c : Nat} {σ σ' : State Formula6 Query6} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke (L6K H) σ p o args w zf = .ok σ' Z outs) :
    σ'.F.count (gK m c) = σ.F.count (gK m c) := by
  obtain ⟨code, del, ins, hI⟩ := G.invoke_ok h
  rw [hI.hF]
  unfold applyΔ
  have hd : gK m c ∉ del := fun hm => by have := (hI.del_user _ hm).1; simp [gK, Fact.isUser] at this
  have hi : gK m c ∉ ins := fun hm => by have := (hI.ins_user _ hm).1; simp [gK, Fact.isUser] at this
  rw [count_app_none _ (fun x hx hxe => by
      subst hxe
      exact hi (List.mem_filter.1 (mem_dedup.1 hx)).1)]
  exact count_filter_keep (by simp [hd]) _

theorem ite_some_eq {α : Type} {c : Prop} [Decidable c] {x y : α}
    (h : (if c then some x else none) = some y) : c ∧ x = y := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, Option.some.inj h⟩
  · rw [if_neg hc] at h; cases h

/-- One meta operation keeps the multiplicity of `K`'s frozen own guard. -/
theorem count_applyOp {m c p : Nat} {ws ws' : WS Formula6 Query6} {op : MetaOp Formula6 Query6}
    (hP : G.FrozenP (L6K H) m ws) (hc : c ∈ ws.alloc) (hop : applyOp (L6K H) p ws op = some ws') :
    ws'.F.count (gK m c) = ws.F.count (gK m c) := by
  have hnr : ∀ (r q : Nat) (mo : Mode) (s : List Srt), Fact.rel r q mo s ≠ gK m c := by
    intro r q mo s h; cases h
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at hop
    obtain ⟨-, rfl⟩ := ite_some_eq hop
    exact count_app_none _ (by intro x hx; obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx; exact hnr _ _ _ _)
  | installOp o code =>
    simp only [applyOp] at hop
    obtain ⟨-, rfl⟩ := ite_some_eq hop
    exact count_app_none _ (by intro x hx; simp at hx; subst hx; intro h; cases h)
  | «seal» r o =>
    simp only [applyOp] at hop
    obtain ⟨-, rfl⟩ := ite_some_eq hop
    rcases G.addF_eq ws.F (Fact.seal r o) with h | h
    · show (addF ws.F _).count _ = _; rw [h]
    · show (addF ws.F _).count _ = _; rw [h]
      exact count_app_none _ (by intro x hx; simp at hx; subst hx; intro h; cases h)
  | «unseal» r o =>
    simp only [applyOp] at hop
    obtain ⟨-, rfl⟩ := ite_some_eq hop
    exact count_filter_keep (by simp [gK]) _
  | installGuard c' code g =>
    simp only [applyOp] at hop
    obtain ⟨hcond, rfl⟩ := ite_some_eq hop
    refine count_app_none _ (by
      intro x hx; simp at hx; subst hx; intro h
      simp only [gK, Fact.guard.injEq] at h
      obtain ⟨rfl, -, -, -⟩ := h
      simp only [Bool.and_eq_true, fresh, decide_eq_true_eq, List.all_cons, List.all_nil] at hcond
      exact hcond.1.1.1.2.1 hc)
  | removeGuard c'' =>
    simp only [applyOp] at hop
    split at hop
    · rename_i q g code hgo
      obtain ⟨hauth, rfl⟩ := ite_some_eq hop
      by_cases he : Fact.guard c'' q g code = gK m c
      · exfalso
        simp only [gK, Fact.guard.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hfr : hasMode ws.F m .frozen = true := hP.isReg
        have hm := m_scope_TKV6 H m
        have hall : (scope (L6K H) (TKV6 m)).all (fun h => !hasMode ws.F h .frozen) = false := by
          rw [List.all_eq_false]; exact ⟨m, hm, by simp [hfr]⟩
        have : removeAuth (L6K H) p ws.F C44.Acc.pK SELF (TKV6 m) = false := by
          unfold removeAuth
          simp [hall]
        rw [this] at hauth; cases hauth
      · exact count_filter_keep (by simp [Ne.symm he]) _
    · cases hop
  | grant g b Hs kind b0 b1 rev =>
    simp only [applyOp] at hop
    obtain ⟨-, rfl⟩ := ite_some_eq hop
    exact count_app_none _ (by intro x hx; simp at hx; subst hx; intro h; cases h)
  | revoke g =>
    simp only [applyOp] at hop
    obtain ⟨hcond, rfl⟩ := ite_some_eq hop
    have hg : g ≠ SELF := by
      intro hgs; subst hgs
      cases hgo : grantOf ws.F SELF with
      | none => rw [hgo] at hcond; simp at hcond
      | some e =>
        have hm := G.grantOf_mem hgo
        have := (hP.good.subjA _ hm SELF rfl).2
        exact this (by decide)
    exact count_filter_keep (by simp [gK, Ne.symm hg]) _
  | name s r =>
    simp only [applyOp] at hop
    obtain ⟨-, rfl⟩ := ite_some_eq hop
    exact count_app_none _ (by intro x hx; simp at hx; subst hx; intro h; cases h)
  | unname s =>
    simp only [applyOp] at hop
    obtain ⟨-, rfl⟩ := ite_some_eq hop
    exact count_filter_keep (by simp [gK]) _

theorem count_meta {m c : Nat} {σ σ' : State Formula6 Query6} {p : Nat} {ops : List (MetaOpP Formula6 Query6)}
    {M : List Nat} (h : metaCommitP (L6K H) σ p ops M = .ok σ' M) (hr : Reachable (L6K H) σ)
    {a : Nat} {s : List Srt} (hrel : Fact.rel m a .frozen s ∈ σ.F) (hc : c ∈ σ.alloc) :
    σ'.F.count (gK m c) = σ.F.count (gK m c) := by
  have hG := G.good_reachable hr
  obtain ⟨ops', _, h', _⟩ := G.metaCommitP_ok h
  obtain ⟨ws, hws, rfl, _⟩ := G.metaCommit_ok h'
  have hP0 : G.FrozenP (L6K H) m ⟨σ.F, σ.alloc, [], []⟩ :=
    ⟨(G.hasMode_iff hG.uniq).2 ⟨a, s, hrel⟩, (hG.subjA _ hrel m rfl).1, by simp, hG⟩
  obtain ⟨_, hR⟩ := G.applyOps_induct (L := L6K H) (p := p)
    (P := fun ws => G.FrozenP (L6K H) m ws ∧ c ∈ ws.alloc)
    (R := fun a b => b.F.count (gK m c) = a.F.count (gK m c))
    (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    (fun ws op ws' hP hop => ⟨⟨(G.op_frozen hP.1 hop).1, (G.op_good hP.1.good hop).2.1 c hP.2⟩,
      count_applyOp hP.1 hP.2 hop⟩)
    ops' _ 0 ws ⟨hP0, hc⟩ hws
  exact hR

variable (H)

/-- **The run invariant on Core6**: every state reachable from σK6 by any Core6 commits. -/
theorem kinv6 {m o1 o2 c : Nat} (hr0 : Reachable (L6K H) (σK6 H m o1 o2 c)) {σ : State Formula6 Query6}
    (hs : Steps (L6K H) (σK6 H m o1 o2 c) σ) : Inv6 H m o1 o2 c σ := by
  induction hs with
  | refl =>
    refine ⟨hr0, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rel0_6 H m o1 o2 c, ?_, ?_⟩
    · exact (G.findOp_iff (G.inv_uniq hr0)).2 ⟨C44.Acc.pK, by rw [σK6_F]; simp⟩
    · exact (G.findOp_iff (G.inv_uniq hr0)).2 ⟨C44.Acc.pK, by rw [σK6_F]; simp⟩
    · rw [σK6_F]; simp
    · rw [σK6_F]; simp
    · intro t ht
      rw [σK6_F] at ht; simp [rows, gK] at ht
    · intro c' q g κ hm _
      rw [σK6_F] at hm; simp [gK] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro o ho; rw [σK6_F] at ho; simp [gK] at ho; exact ho
    · rw [σK6_F]; simp [gK, List.count_cons]
  | @tail σ1 σ2 hs1 st ih =>
    have hs2 : Steps (L6K H) (σK6 H m o1 o2 c) σ2 := Steps.tail hs1 st
    obtain ⟨hR, hrel, hseal, -, -⟩ := G.frozen_steps hr0 (rel0_6 H m o1 o2 c) hs2
    have hU := G.inv_uniq hR
    refine ⟨hR, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hrel, ?_, ?_⟩
    · exact (G.findOp_iff hU).2 ⟨C44.Acc.pK, steps_perm_op5 hs2 _ _ _ (by rw [σK6_F]; simp)⟩
    · exact (G.findOp_iff hU).2 ⟨C44.Acc.pK, steps_perm_op5 hs2 _ _ _ (by rw [σK6_F]; simp)⟩
    · exact (hseal o1).2 (by rw [σK6_F]; simp)
    · exact (hseal o2).2 (by rw [σK6_F]; simp)
    · intro t ht
      obtain ⟨q', mo, s, h1, h2⟩ := typed_reachable_L6 H (cost6 H) hR m t (mem_rows5.1 ht)
      have e := (G.relOf_iff hU).2 h1
      rw [(G.relOf_iff hU).2 hrel] at e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      exact KM.sorts2 h2
    · intro c' q g κ hm hsc
      rcases G.frozen_noninterference hr0 (rel0_6 H m o1 o2 c) hs2 c' q g κ hm hsc with ⟨hg, h0⟩ |
        ⟨_, _, _, _, _, _, _, h0, _⟩
      · rw [σK6_F] at h0; simp [gK] at h0
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [σK6_F] at h0; simp [gK] at h0
    · intro o ho
      have := (hseal o).1 ho
      rw [σK6_F] at this; simp [gK] at this
      exact this
    · rw [← ih.cnt]
      cases st with
      | inv p o args w zf Z outs h => exact count_invoke h
      | mc p ops M h =>
        have hc : c ∈ σ1.alloc := by
          have hm : gK m c ∈ σ1.F := List.count_pos_iff.1 (by rw [ih.cnt]; decide)
          exact ((G.good_reachable ih.reach).subjA _ hm c rfl).1
        exact count_meta h ih.reach ih.rel hc

/-- Functional rows (`Inv_KV` on `F|m`). -/
def Fn6 (m : Nat) (F : List (Fact Formula6 Query6)) : Prop :=
  ∀ a b b', [a, b] ∈ rows F m → [a, b'] ∈ rows F m → b = b'

/-- **`Inv_KV` on every state reachable from σK6** (every commit of Core6). -/
theorem func_inv6 {m o1 o2 c : Nat} (hg : C44.Acc.Gd m o1 o2 c) (hr0 : Reachable (L6K H) (σK6 H m o1 o2 c))
    {σ : State Formula6 Query6} (hs : Steps (L6K H) (σK6 H m o1 o2 c) σ) : Fn6 m σ.F := by
  induction hs with
  | refl => intro a b b' h; rw [σK6_F] at h; simp [rows, gK] at h
  | @tail σ1 σ2 hs1 st ih =>
    have hI := kinv6 H hr0 hs1
    have h12 : o1 ≠ o2 := hg.2.2.2.2.1
    cases st with
    | inv p o args w zf Z outs h =>
      rcases inv_effect6 H hI.kf hI.seals h12 h with ⟨_, k, v, _, _, rfl⟩ | ⟨_, k, _, _, _, rfl⟩ | ⟨_, _, he⟩
      · intro a b b' h1 h2
        rw [rows_put6 H _ _ hI.kf.typed] at h1 h2
        rcases h1 with ⟨h1, n1⟩ | h1 <;> rcases h2 with ⟨h2, n2⟩ | h2
        · exact ih a b b' h1 h2
        · simp at h2; obtain ⟨rfl, rfl⟩ := h2; simp at n1
        · simp at h1; obtain ⟨rfl, rfl⟩ := h1; simp at n2
        · simp at h1 h2; rw [h1.2, h2.2]
      · intro a b b' h1 h2
        rw [rows_remove6 H _ _ hI.kf.typed] at h1 h2
        exact ih a b b' h1.1 h2.1
      · intro a b b' h1 h2
        exact ih a b b' (mem_rows5.2 ((he _).1 (mem_rows5.1 h1))) (mem_rows5.2 ((he _).1 (mem_rows5.1 h2)))
    | mc p ops M h =>
      intro a b b' h1 h2
      exact ih a b b' (mem_rows5.2 ((meta_user5 h _ rfl).1 (mem_rows5.1 h1)))
        (mem_rows5.2 ((meta_user5 h _ rfl).1 (mem_rows5.1 h2)))

end Inv

end Quintessence.C6.Coop
