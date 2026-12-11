import Quintessence.C44.Accommodation2.TRInv
import Quintessence.C44.Accommodation2.TRObs
import Quintessence.C44.Accommodation2.TRRef
import Quintessence.C44.Accommodation2.TRClose

/-!
# MC-T24 (`acc_tr`): the ordered tree `S_TR` accommodated by `K_tr` on Model-C4.4 (F-015)

Status: **Machine-checked.**

`acc_tr : Acc mrunR .frozen .strict .strict genesis STR`: for **every admissible
allocator**, `K_tr`'s script runs (`instantiate_KTR`), and A0–A5, T1, T2, `V_K = V_S`
and `lamDisjoint` hold over every K-reachable state (every admitted commit, any
principal, any choice: the conditions are proved over `Steps σ₁ σ`).

* A0(ii) `init` is matched up to the swap `0 ↔ z` (the spec's fixed root `0` is the
  allocator's root `z`).
* A1 (ii) by `sigma_iff` + the run invariant's `TInv`; (iv) by `nnorel`.
* A2 by `tr_effect` and the symbolic queries: `insertChild` = `upd(upd(s, Node, +), Child,
  attach)`, `deleteLeaf` = filter + `detach`, `move` = `attach ∘ detach`; every other
  admitted commit (including any later `init`, which is never admitted) leaves
  `Node`/`Root`/`Child` unchanged.
* A3: the guards are the spec's failure conditions, in the spec's order (`guards_*`).
* A4: `children` through `obs_children` (sorted by position), `label`, `parent`.
* T2: `Inv_TR` (1), (3)–(8) by the state guards (`eval_post_plain`); (2) by the
  transition guard `T_root` (a non-empty `Root` gains and loses no row).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc2
open Quintessence.C44.Acc (AdmC admC_of_runC steps_of_kreach rows_setEq)

/-! ## Generic helpers -/

theorem ws_falseT {code : Code Formula Query} (hW : code.Wsig = []) {args : List Val} {x : Nat × List Val}
    {w : List (Nat × List Val)} : wellShaped code args (x :: w) = false := by
  simp [wellShaped, hW]

theorem seq_upd2 {s' s : SSt} {XN XC : List (List Val)} (h0 : SetEq (s' NODE) XN) (h1 : SetEq (s' ROOT) (s ROOT))
    (h2 : SetEq (s' CHILD) XC) (ho : ∀ k, k ≠ NODE → k ≠ ROOT → k ≠ CHILD → SetEq (s' k) (s k)) :
    SEq s' (upd (upd s NODE XN) CHILD XC) := by
  intro k
  by_cases hc : k = CHILD
  · subst hc; rw [show upd (upd s NODE XN) CHILD XC CHILD = XC from if_pos rfl]; exact h2
  · rw [show upd (upd s NODE XN) CHILD XC k = upd s NODE XN k from if_neg hc]
    by_cases hn : k = NODE
    · subst hn; rw [show upd s NODE XN NODE = XN from if_pos rfl]; exact h0
    · rw [show upd s NODE XN k = s k from if_neg hn]
      by_cases hr : k = ROOT
      · subst hr; exact h1
      · exact ho k hn hr hc

theorem seq_upd1 {s' s : SSt} {XC : List (List Val)} (h0 : SetEq (s' NODE) (s NODE)) (h1 : SetEq (s' ROOT) (s ROOT))
    (h2 : SetEq (s' CHILD) XC) (ho : ∀ k, k ≠ NODE → k ≠ ROOT → k ≠ CHILD → SetEq (s' k) (s k)) :
    SEq s' (upd s CHILD XC) := by
  intro k
  by_cases hc : k = CHILD
  · subst hc; rw [show upd s CHILD XC CHILD = XC from if_pos rfl]; exact h2
  · rw [show upd s CHILD XC k = s k from if_neg hc]
    by_cases hn : k = NODE
    · subst hn; exact h0
    · by_cases hr : k = ROOT
      · subst hr; exact h1
      · exact ho k hn hr hc

theorem ents_seqT {s s' : SSt} (h : SEq s s') {x : Nat} : x ∈ entsTR s ↔ x ∈ entsTR s' := by
  rw [mem_entsTR, mem_entsTR]
  constructor
  · rintro ⟨l, hl⟩; exact ⟨l, (h NODE _).1 hl⟩
  · rintro ⟨l, hl⟩; exact ⟨l, (h NODE _).2 hl⟩

theorem parOf_exists {N R C : List (List Val)} (T : TInv N R C) {x : Nat} (hx : isN N x) (hxR : [Val.id x] ∉ R) :
    ∃ p0 i0, parOf C x = some (p0, i0) := by
  cases h : parOf C x with
  | none =>
    obtain ⟨p, i, hm⟩ := T.s5a x hx hxR
    exact absurd hm (parOf_none h p i)
  | some pi => exact ⟨pi.1, pi.2, rfl⟩

theorem leaf_iff {C : List (List Val)} (hT : TyC C) {x : Nat} :
    degS C x = 0 ↔ ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ C := by
  rw [deg_zero]
  constructor
  · intro h j y hm; exact h _ hm rfl
  · intro h t ht he
    obtain ⟨P, j, y, rfl⟩ := hT t ht
    simp only [List.head?_cons, Option.some.injEq, Val.id.injEq] at he
    subst he; exact h j y ht

theorem ins_iff {C : List (List Val)} (hC : CInv C) {p : Nat} {i : Int} :
    ¬ (i < 0 ∨ (degS C p : Int) < i) ↔ (0 ≤ i ∧ (i = 0 ∨ occ C p (i - 1))) := by
  constructor
  · intro h
    have h0 : 0 ≤ i := by omega
    exact ⟨h0, (deg_iff hC p h0).1 (by omega)⟩
  · rintro ⟨h0, h1⟩
    have := (deg_iff hC p h0).2 h1
    omega

theorem mv_iff {C : List (List Val)} (hC : CInv C) {x p p0 : Nat} {i0 i : Int} (hp : parOf C x = some (p0, i0)) :
    ¬ (i < 0 ∨ (degS (detachL C x) p : Int) < i) ↔ MvPos C x p i := by
  constructor
  · intro h
    have h0 : 0 ≤ i := by omega
    exact ⟨h0, (mvpos_iff hC hp h0).2 (by omega)⟩
  · rintro ⟨h0, h1⟩
    have := (mvpos_iff hC hp h0).1 h1
    omega

/-- The transposition `a ↔ b`. -/
def swp (a b : Nat) (x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem swp_swp (a b x : Nat) : swp a b (swp a b x) = x := by
  unfold swp
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2] <;> omega

theorem perm_swp (a b : Nat) : Perm (swp a b) :=
  ⟨fun x y h => by rw [← swp_swp a b x, h, swp_swp], fun y => ⟨swp a b y, swp_swp a b y⟩⟩

/-! ## The instantiated template -/

section Basic
variable {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z : Nat}


theorem VK_eq : KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) = [n, r, c] := rfl
theorem VS_eq : KTR.VS (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) = [n, r, c] := rfl
theorem alphaN (σ : St) : KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ NODE = rows σ.F n := rfl
theorem alphaR (σ : St) : KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ ROOT = rows σ.F r := rfl
theorem alphaC (σ : St) : KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ CHILD = rows σ.F c := rfl
theorem alphaO (σ : St) {k : Nat} (h0 : k ≠ NODE) (h1 : k ≠ ROOT) (h2 : k ≠ CHILD) : KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ k = [] := by
  show (if k = NODE then _ else if k = ROOT then _ else if k = CHILD then _ else []) = []
  rw [if_neg h0, if_neg h1, if_neg h2]

theorem rz_inv (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) :
    KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ (.inv p o args w) =
      if o = oS then some (.insertChild, args) else if o = oD then some (.deleteLeaf, args)
      else if o = oM then some (.move, args) else none := rfl

theorem rz_mc (σ : St) (p : Nat) (ops : List MetaOpR) : KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ (.mc p ops) = none := rfl

theorem alpha_seq {σ σ' : St} (hn : SetEq (rows σ'.F n) (rows σ.F n)) (hr : SetEq (rows σ'.F r) (rows σ.F r))
    (hc : SetEq (rows σ'.F c) (rows σ.F c)) : SEq (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ') (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) := by
  intro k
  by_cases h0 : k = NODE
  · subst h0; exact hn
  by_cases h1 : k = ROOT
  · subst h1; exact hr
  by_cases h2 : k = CHILD
  · subst h2; exact hc
  rw [alphaO _ h0 h1 h2, alphaO _ h0 h1 h2]; exact SetEq.refl _

theorem alphaO_seq {σ σ' : St} : ∀ k, k ≠ NODE → k ≠ ROOT → k ≠ CHILD →
    SetEq (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ' k) (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ k) := by
  intro k h0 h1 h2; rw [alphaO _ h0 h1 h2, alphaO _ h0 h1 h2]; exact SetEq.refl _

theorem ents_alpha {σ : St} (hT : TyN (rows σ.F n)) {x : Nat} : x ∈ entsTR (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) ↔ isN (rows σ.F n) x :=
  ents_isN (s := KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) hT

end Basic

/-! ## The conditions -/

section Core
variable {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z : Nat} (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8))
  (hr1 : Reachable (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z))
include hg hr1


theorem hd6 : oI ≠ oS ∧ oI ≠ oD ∧ oI ≠ oM ∧ oS ≠ oD ∧ oS ≠ oM ∧ oD ≠ oM := by
  obtain ⟨_, _, _, h⟩ := gd_ne hg; exact h

/-- `Node` rows after an admitted invocation: old rows, or the newly minted node. -/
theorem rowsN_step {σ σ' : St} (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ) {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs}
    (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
    ∀ t ∈ rows σ'.F n, t ∈ rows σ.F n ∨ ∃ l, t = [.id (zf (0, [])), .str l] ∧ zf (0, []) ∉ σ.alloc := by
  have hS := trinv hg hr1 hs
  have hK := hS.K
  intro t ht
  rcases tr_effect hS (hd6 hg hr1) h with ⟨_, q, i, l, _, _, _, _, _, hz, rfl, _⟩ |
    ⟨_, x, _, _, hx, hxR, _, _, rfl, _⟩ | ⟨_, x, q, i, _, _, hx, _, hxR, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, hn, _, _⟩
  · rcases (rows_ins_n p q i l zf hK).1 ht with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨l, h1, hz⟩
  · obtain ⟨p0, i0, hp⟩ := parOf_exists hK.T hx hxR
    exact Or.inl ((rows_del_n p x zf hK hp).1 ht).1
  · obtain ⟨p0, i0, hp⟩ := parOf_exists hK.T hx hxR
    exact Or.inl ((rows_mv_o p x q i zf hK hp hK.nc).1 ht)
  · exact Or.inl (mem_rows.2 ((hn t).1 (mem_rows.1 ht)))

/-- No node Ident is ever a registered head (A1(iv)). -/
theorem nnorel (hz : z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc) {σ : St} (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ) :
    ∀ x l, [Val.id x, l] ∈ rows σ.F n → ∀ r' q m s, Fact.rel r' q m s ∈ σ.F → r' ≠ x := by
  obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
  induction hs with
  | refl =>
    intro x l hx r' q m s hr
    have hx' : x = z := by
      rw [mem_rows] at hx
      simp [σ1tr, FKtr, hnr] at hx
      exact hx.1
    subst hx'
    have : r' = n ∨ r' = r ∨ r' = c := by
      simp [σ1tr, FKtr] at hr
      rcases hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    intro he; subst he
    apply hz
    show _ ∈ genesisIds ++ [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8]
    rcases this with h | h | h <;> rw [h] <;> simp
  | @tail σ1 σ2 hs1 st ih =>
    have hS := trinv hg hr1 hs1
    intro x l hx r' q m s hr
    cases st with
    | inv p o args w zf Z outs h =>
      have hr1' : Fact.rel r' q m s ∈ σ1.F := (inv_meta.2.2 _ _ _ _ _ _ _ _ _ h _ rfl).1 hr
      rcases rowsN_step hg hr1 hs1 h _ hx with h1 | ⟨l', h1, hz'⟩
      · exact ih x l h1 r' q m s hr1'
      · simp only [List.cons.injEq, Val.id.injEq] at h1
        obtain ⟨rfl, _⟩ := h1
        intro hrx; subst hrx
        exact hz' ((inv_meta.1 _ hS.R).1 _ _ _ _ hr1').2
    | mc p ops M h =>
      have hx1 : [Val.id x, l] ∈ rows σ1.F n := mem_rows.2 ((Acc.meta_rows h n _).1 (mem_rows.1 hx))
      rcases rel_new_meta h hr with hr1' | hM
      · exact ih x l hx1 r' q m s hr1'
      · intro hrx; subst hrx
        have hxa := inv_id hS.R r' (live_of_row' (mem_rows.1 hx1) (by simp))
        exact (inv_fresh_meta h r' hM).2 hxa

theorem sigma_alpha {σ : St} (hs : Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ) : STR.Sigma (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) :=
  sigma_iff.2 ⟨fun k h0 h1 h2 => alphaO σ h0 h1 h2, (trinv hg hr1 hs).K.T⟩

/-- **A2** for every admitted commit (any principal, any choice). -/
theorem a2_core : ∀ σ, Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    (KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ = none → SEq (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ') (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ)) ∧
    (∀ o arg, KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, STR.ops o (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) arg (.ok s' ret) ∧ SEq s' (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ') ∧
        (KTR.IsTau (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) κ o arg → OutEq ((KTR.decO o).runO outs) ret)) ∧
    (∀ o arg, KTR.IsTau (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) κ o arg → KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ = some (o, arg)) := by
  intro σ hs κ σ' outs hκ
  have hS := trinv hg hr1 hs
  have hK := hS.K
  obtain ⟨hnr, hnc, hrc, d1, d2, d3, d4, d5, d6⟩ := gd_ne hg
  cases κ with
  | mc p ops =>
    obtain ⟨⟨M, h⟩, _⟩ := hκ
    refine ⟨fun _ => alpha_seq (rows_setEq (Acc.meta_rows h n)) (rows_setEq (Acc.meta_rows h r))
      (rows_setEq (Acc.meta_rows h c)), fun o arg h => (by rw [rz_mc] at h; cases h), fun o arg ⟨_, _, h⟩ => (by cases h)⟩
  | inv p o args w =>
    obtain ⟨zf, Z, h⟩ := hκ
    have htau : ∀ o' arg, KTR.IsTau (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (.inv p o args w) o' arg → KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ (.inv p o args w) = some (o', arg) := by
      rintro o' arg ⟨p', w', he⟩
      simp only [Commit.inv.injEq] at he
      obtain ⟨_, ho, ha, _⟩ := he
      subst ha
      rw [rz_inv]
      cases o'
      · have ho' : o = oS := ho; rw [ho', if_pos rfl]
      · have ho' : o = oD := ho; rw [ho', if_neg (Ne.symm d4), if_pos rfl]
      · have ho' : o = oM := ho; rw [ho', if_neg (Ne.symm d5), if_neg (Ne.symm d6), if_pos rfl]
    refine ⟨?_, ?_, htau⟩
    · intro hrz
      rcases tr_effect hS ⟨d1, d2, d3, d4, d5, d6⟩ h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨n1, n2, n3, hn, hr, hc⟩
      · rw [rz_inv] at hrz; simp at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d4] at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d5, Ne.symm d6] at hrz
      · exact alpha_seq (rows_setEq hn) (rows_setEq hr) (rows_setEq hc)
    · intro o' arg hrz
      rcases tr_effect hS ⟨d1, d2, d3, d4, d5, d6⟩ h with
        ⟨ho, q, i, l, rfl, rfl, hp, hb, hq, hz, rfl, rfl⟩ |
        ⟨ho, x, rfl, rfl, hx, hxR, hleaf, hxa, rfl, rfl⟩ |
        ⟨ho, x, q, i, rfl, rfl, hx, hq, hxR, hcyc, hb, hxa, hqa, rfl, rfl⟩ | ⟨n1, n2, n3, _, _, _⟩
      · subst o; rw [rz_inv] at hrz; simp at hrz; obtain ⟨rfl, rfl⟩ := hrz
        have hzn : zf (0, []) ∉ entsTR (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) := by
          rw [ents_alpha hK.T.tyN]
          rintro ⟨l', hl'⟩
          exact hz (inv_id hS.R _ (live_of_row' (mem_rows.1 hl') (by simp)))
        refine ⟨by simp [argIds, Val.ident?, hq], _, .val (.id (zf (0, []))),
          ⟨q, i, l, rfl, Or.inr (Or.inr ⟨(ents_alpha hK.T.tyN).2 hp, (ins_iff hK.T.ci).2 hb, _, _, hzn, rfl,
            ?_⟩)⟩, SEq.refl _, fun _ => rfl⟩
        refine seq_upd2 (fun t => ?_) (fun t => ?_) (fun t => ?_) (alphaO_seq)
        · rw [alphaN, alphaN, rows_ins_n p q i l zf hK, List.mem_append, List.mem_singleton]
        · rw [alphaR, alphaR]; exact rows_ins_o p q i l zf hK (Ne.symm hnr) hrc
        · rw [alphaC, alphaC]; exact rows_ins_c p q i l zf hK
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d4] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        obtain ⟨p0, i0, hpo⟩ := parOf_exists hK.T hx hxR
        refine ⟨by simpa [argIds, Val.ident?] using hxa, _, .unit,
          ⟨x, rfl, Or.inr (Or.inr (Or.inr ⟨(ents_alpha hK.T.tyN).2 hx, hxR, (leaf_iff hK.T.ci.ty).2 hleaf, _, rfl,
            ?_⟩))⟩, SEq.refl _, fun _ => rfl⟩
        refine seq_upd2 (fun t => ?_) (fun t => ?_) (fun t => ?_) (alphaO_seq)
        · rw [alphaN, alphaN, rows_del_n p x zf hK hpo, List.mem_filter]
          simp
        · rw [alphaR, alphaR]; exact rows_del_o p x zf hK hpo (Ne.symm hnr) hrc
        · rw [alphaC, alphaC]; exact rows_del_c p x zf hK hpo
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d5, Ne.symm d6] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        obtain ⟨p0, i0, hpo⟩ := parOf_exists hK.T hx hxR
        refine ⟨by simp [argIds, Val.ident?, hxa, hqa], _, .unit,
          ⟨x, q, i, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨(ents_alpha hK.T.tyN).2 hx, (ents_alpha hK.T.tyN).2 hq,
            hxR, hcyc, (mv_iff hK.T.ci hpo).2 hb, _, rfl, ?_⟩)))⟩, SEq.refl _, fun _ => rfl⟩
        refine seq_upd1 (fun t => ?_) (fun t => ?_) (fun t => ?_) (alphaO_seq)
        · rw [alphaN, alphaN]; exact rows_mv_o p x q i zf hK hpo hnc
        · rw [alphaR, alphaR]; exact rows_mv_o p x q i zf hK hpo hrc
        · rw [alphaC, alphaC]; exact rows_mv_c p x q i zf hK hpo
      · rw [rz_inv] at hrz; simp [n1, n2, n3] at hrz

/-- **A5** (new entities only by `insertChild`), from A2. -/
theorem a5_core : ∀ σ, Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    ∀ x ∈ STR.ents (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ'), x ∉ STR.ents (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) →
      ∃ o arg s' ret, KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ = some (o, arg) ∧ STR.ops o (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ) arg (.ok s' ret) ∧
        SEq s' (KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ') ∧ x ∈ STR.ents s' := by
  intro σ hs κ σ' outs hκ x hx hn
  obtain ⟨h1, h2, _⟩ := a2_core hg hr1 σ hs κ σ' outs hκ
  cases hrz : KTR.rz (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ κ with
  | none => exact absurd ((ents_seqT (h1 hrz)).1 hx) hn
  | some oa =>
    obtain ⟨o, arg⟩ := oa
    obtain ⟨_, s', ret, hop, hseq, _⟩ := h2 o arg hrz
    exact ⟨o, arg, s', ret, rfl, hop, hseq, (ents_seqT hseq).2 hx⟩

variable {reach : St → Prop} (hR : ∀ σ, reach σ → Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ)
include hR

/-- **A3** (a)–(c), for every principal and every allocator choice. -/
theorem a3_core : A3 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) .strict reach := by
  intro σ hs o arg hsort hids
  have hS := trinv hg hr1 (hR σ hs)
  have hK := hS.K
  rw [show KTR.WK (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ o arg = [] from rfl, show KTR.inp o arg = arg from rfl]
  have hmal : ∀ {code : Code Formula Query} {o' : Nat}, findOp σ.F o' = some code → code.Wsig = [] →
      ∀ p x w zf, invoke L0 σ p o' arg (x :: w) zf = .malformed :=
    fun hop hW p x w zf => invoke_eq_malformed hop (ws_falseT hW)
  -- the failure half, from a fixed failing result on `w = []`
  have hfail : ∀ {code : Code Formula Query} {o' : Nat} {lbl : Str} (ℓ : Nat), findOp σ.F o' = some code →
      code.Wsig = [] → KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o) = o' → KTR.lam o ℓ (.fail lbl) →
      (∀ p zf, invoke L0 σ p o' arg [] zf = .fail lbl) →
      (∀ p w zf, invoke L0 σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg w zf = .inadmissible ∨
        KTR.lam o ℓ (invoke L0 σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg w zf) ∨
        KTR.LamW (invoke L0 σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg w zf)) ∧
      (∀ p zf, invoke L0 σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg [] zf = .inadmissible ∨
        KTR.lam o ℓ (invoke L0 σ p (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (KTR.tau o)) arg [] zf)) := by
    intro code o' lbl ℓ hop hW he hl hf'
    rw [he]
    refine ⟨fun p w zf => ?_, fun p zf => Or.inr (by rw [hf' p zf]; exact hl)⟩
    cases w with
    | nil => exact Or.inr (Or.inl (by rw [hf' p zf]; exact hl))
    | cons y w => exact Or.inr (Or.inr (by rw [hmal hop hW p y w zf]; rfl))
  cases o with
  | insertChild =>
    obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := trSm3 hsort
    obtain ⟨q, rfl⟩ := trSrtId ha
    obtain ⟨i, rfl⟩ := trSrtInt hb
    obtain ⟨l, rfl⟩ := trSrtStr hc
    have hq : q ∈ σ.alloc := hids q (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨q', i', l', he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hp, hb, _⟩
      · cases h
      · cases h
      · have hp' := (ents_alpha hK.T.tyN).1 hp
        have hb' := (ins_iff hK.T.ci).1 hb
        cases hadm : admissible L0 σ (litsI oS (aI q i l) []) [zf (0, [])]
        · exact Or.inr (Or.inl (invoke_ins_inadm p q i l zf hK hp' hb' hq hadm))
        · exact Or.inl ⟨_, _, _, invoke_ins_ok p q i l zf hK hp' hb' hq hadm⟩
    · obtain ⟨q', i', l', he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨hp, hl⟩ | ⟨hp, hb, hl⟩ | ⟨_, _, _, _, _, h, _⟩
      · cases hl
        have hp' : ¬ isN (rows σ.F n) q := fun h => hp ((ents_alpha hK.T.tyN).2 h)
        exact hfail absentF hK.opS rfl rfl rfl fun p zf => invoke_ins_fail p q i l zf hK hq
          (by rw [guards_ins p q i l hK, if_pos hp'])
      · cases hl
        have hp' := (ents_alpha hK.T.tyN).1 hp
        have hb' : ¬ (0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) q (i - 1))) := fun h => (ins_iff hK.T.ci).2 h hb
        exact hfail badPosF hK.opS rfl rfl rfl fun p zf => invoke_ins_fail p q i l zf hK hq
          (by rw [guards_ins p q i l hK, if_neg (not_not_intro hp'), if_pos hb'])
      · cases h
  | deleteLeaf =>
    obtain ⟨a, rfl, ha⟩ := trSm1 hsort
    obtain ⟨x, rfl⟩ := trSrtId ha
    have hx : x ∈ σ.alloc := hids x (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨h1, h2, h3, _⟩
      · cases h
      · cases h
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_del_ok p x zf hK ((ents_alpha hK.T.tyN).1 h1) h2
          ((leaf_iff hK.T.ci.ty).1 h3) hx⟩
    · obtain ⟨x', he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
      rcases h with ⟨h1, hl⟩ | ⟨h1, h2, hl⟩ | ⟨h1, h2, h3, hl⟩ | ⟨_, _, _, _, h, _⟩
      · cases hl
        have h1' : ¬ isN (rows σ.F n) x := fun h => h1 ((ents_alpha hK.T.tyN).2 h)
        exact hfail absentF hK.opD rfl rfl rfl fun p zf => invoke_del_fail p x zf hK hx
          (by rw [guards_del p x hK, if_pos h1'])
      · cases hl
        have h1' := (ents_alpha hK.T.tyN).1 h1
        exact hfail isRootF hK.opD rfl rfl rfl fun p zf => invoke_del_fail p x zf hK hx
          (by rw [guards_del p x hK, if_neg (not_not_intro h1'), if_pos (show [Val.id x] ∈ rows σ.F r from h2)])
      · cases hl
        have h1' := (ents_alpha hK.T.tyN).1 h1
        have h3' : ¬ ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ rows σ.F c := fun h =>
          (Nat.pos_iff_ne_zero.1 h3) ((leaf_iff hK.T.ci.ty).2 h)
        exact hfail notLeafF hK.opD rfl rfl rfl fun p zf => invoke_del_fail p x zf hK hx
          (by rw [guards_del p x hK, if_neg (not_not_intro h1'), if_neg (show [Val.id x] ∉ rows σ.F r from h2), if_pos h3'])
      · cases h
  | move =>
    obtain ⟨a, b, c', rfl, ha, hb, hc⟩ := trSm3 hsort
    obtain ⟨x, rfl⟩ := trSrtId ha
    obtain ⟨q, rfl⟩ := trSrtId hb
    obtain ⟨i, rfl⟩ := trSrtInt hc
    have hx : x ∈ σ.alloc := hids x (by simp [argIds, Val.ident?])
    have hq : q ∈ σ.alloc := hids q (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', q', i', he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨h1, h2, h3, h4, h5, _⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · have h1' := (ents_alpha hK.T.tyN).1 h1
        obtain ⟨p0, i0, hpo⟩ := parOf_exists hK.T h1' h3
        exact Or.inl ⟨_, _, _, invoke_mv_ok p x q i zf hK h1' ((ents_alpha hK.T.tyN).1 h2) h3 h4
          ((mv_iff hK.T.ci hpo).1 h5) hx hq⟩
    · obtain ⟨x', q', i', he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, Val.int.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨h1, hl⟩ | ⟨h1, h2, h3, hl⟩ | ⟨h1, h2, h3, h4, hl⟩ | ⟨h1, h2, h3, h4, h5, hl⟩ |
        ⟨_, _, _, _, _, _, h, _⟩
      · cases hl
        have h1' : ¬ (isN (rows σ.F n) x ∧ isN (rows σ.F n) q) := fun h =>
          h1 ⟨(ents_alpha hK.T.tyN).2 h.1, (ents_alpha hK.T.tyN).2 h.2⟩
        exact hfail absentF hK.opM rfl rfl rfl fun p zf => invoke_mv_fail p x q i zf hK hx hq
          (by rw [guards_mv p x q i hK, if_pos h1'])
      · cases hl
        have h1' : isN (rows σ.F n) x ∧ isN (rows σ.F n) q :=
          ⟨(ents_alpha hK.T.tyN).1 h1, (ents_alpha hK.T.tyN).1 h2⟩
        exact hfail isRootF hK.opM rfl rfl rfl fun p zf => invoke_mv_fail p x q i zf hK hx hq
          (by rw [guards_mv p x q i hK, if_neg (not_not_intro h1'), if_pos (show [Val.id x] ∈ rows σ.F r from h3)])
      · cases hl
        have h1' : isN (rows σ.F n) x ∧ isN (rows σ.F n) q :=
          ⟨(ents_alpha hK.T.tyN).1 h1, (ents_alpha hK.T.tyN).1 h2⟩
        exact hfail cycleF hK.opM rfl rfl rfl fun p zf => invoke_mv_fail p x q i zf hK hx hq
          (by rw [guards_mv p x q i hK, if_neg (not_not_intro h1'), if_neg (show [Val.id x] ∉ rows σ.F r from h3), if_pos (show (q = x ∨ AncR (rows σ.F c) q x) from h4)])
      · cases hl
        have h1' : isN (rows σ.F n) x ∧ isN (rows σ.F n) q :=
          ⟨(ents_alpha hK.T.tyN).1 h1, (ents_alpha hK.T.tyN).1 h2⟩
        obtain ⟨p0, i0, hpo⟩ := parOf_exists hK.T h1'.1 h3
        have h5' : ¬ MvPos (rows σ.F c) x q i := fun h => (mv_iff hK.T.ci hpo).2 h h5
        exact hfail badPosF hK.opM rfl rfl rfl fun p zf => invoke_mv_fail p x q i zf hK hx hq
          (by rw [guards_mv p x q i hK, if_neg (not_not_intro h1'), if_neg (show [Val.id x] ∉ rows σ.F r from h3), if_neg (show ¬ (q = x ∨ AncR (rows σ.F c) q x) from h4), if_pos h5'])
      · cases h

/-- **A4** (`children`, `label`, `parent`). -/
theorem a4_core : A4 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) reach := by
  intro σ hs q arg hsort hids
  have hK := (trinv hg hr1 (hR σ hs)).K
  obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
  rw [VK_eq, show KTR.inpQ q arg = arg from rfl]
  obtain ⟨a, rfl, ha⟩ := trSm1 hsort
  obtain ⟨x, rfl⟩ := trSrtId ha
  have pc : progS σ.F [n, r, c] (.pre c) = rows σ.F c := by simp [progS]
  have pn : progS σ.F [n, r, c] (.pre n) = rows σ.F n := by simp [progS]
  cases q with
  | children =>
    rw [show Query.ren (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (KTR.Q .children) = qCh c from rfl]
    have hTy : TyC (progS σ.F [n, r, c] (.pre c)) := by rw [pc]; exact hK.T.ci.ty
    have hmem := fun t => mem_qCh (P := obsParams [.id x]) rfl hTy (t := t)
    rw [pc] at hmem
    show OutEq ((Dec.seq 0).runQ _) _
    rw [obs_children hK.T.ci.ty hK.T.ci hmem]
    rfl
  | label =>
    rw [show Query.ren (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (KTR.Q .label) = AccGR.qLabel n from rfl,
      show ∀ R, (KTR.decQ .label).runQ R = .set (dedup R) from fun _ => rfl]
    show SetEq _ _
    intro t
    rw [mem_dedup, AccGR.mem_qLabel, pn]
    show _ ↔ t ∈ dedup ((KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ NODE).filterMap _)
    rw [mem_dedup, alphaN, List.mem_filterMap]
    simp only [obsParams, List.getD_cons_zero]
    constructor
    · rintro ⟨l, _, hm, rfl, _⟩
      exact ⟨_, hm, by simp⟩
    · rintro ⟨rw, hrw, he⟩
      obtain ⟨i, l, rfl⟩ := hK.T.tyN rw hrw
      simp only at he
      split at he
      · rename_i hix
        cases he
        refine ⟨.str l, rfl, by rw [← hix]; exact hrw, rfl, rfl⟩
      · cases he
  | parent =>
    rw [show Query.ren (KTR.inst (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (KTR.Q .parent) = qPar c from rfl,
      show ∀ R, (KTR.decQ .parent).runQ R = .set (dedup R) from fun _ => rfl]
    show SetEq _ _
    intro t
    have hTy : TyC (progS σ.F [n, r, c] (.pre c)) := by rw [pc]; exact hK.T.ci.ty
    rw [mem_dedup, mem_qPar (P := obsParams [.id x]) rfl hTy, pc]
    show _ ↔ t ∈ dedup ((KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) σ CHILD).filterMap _)
    rw [mem_dedup, alphaC, List.mem_filterMap]
    simp only [List.getD_cons_zero]
    constructor
    · rintro ⟨p, j, hm, rfl⟩
      exact ⟨_, hm, by simp⟩
    · rintro ⟨rw, hrw, he⟩
      obtain ⟨p, j, y, rfl⟩ := hK.T.ci.ty rw hrw
      simp only at he
      split at he
      · rename_i hix
        cases he
        simp only [Val.id.injEq] at hix
        subst hix
        exact ⟨p, j, hrw, rfl⟩
      · cases he

/-- **A1** (i)–(iv). -/
theorem a1_core (hz : z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc) : A1 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) genesis reach where
  local_ := by
    intro σ σ' h
    exact (alpha_seq (fun t => (h n (by simp [VK_eq]) t).symm) (fun t => (h r (by simp [VK_eq]) t).symm)
      (fun t => (h c (by simp [VK_eq]) t).symm)).symm
  defined := fun σ hs => sigma_alpha hg hr1 (hR σ hs)
  equiv := by
    intro π hP hfix σ k
    show SetEq (if k = NODE then rows (σ.F.map (Fact.ren π)) (π n)
        else if k = ROOT then rows (σ.F.map (Fact.ren π)) (π r)
        else if k = CHILD then rows (σ.F.map (Fact.ren π)) (π c) else [])
      (renLL π (if k = NODE then rows σ.F n else if k = ROOT then rows σ.F r
        else if k = CHILD then rows σ.F c else []))
    split
    · rw [rows_ren hP.1]; exact SetEq.refl _
    · split
      · rw [rows_ren hP.1]; exact SetEq.refl _
      · split
        · rw [rows_ren hP.1]; exact SetEq.refl _
        · exact SetEq.refl _
  ents := by
    intro σ hs x hx
    have hs' := hR σ hs
    have hS := trinv hg hr1 hs'
    obtain ⟨l, hl⟩ := mem_entsTR.1 hx
    refine ⟨⟨n, by simp [VK_eq], _, hl, by simp⟩, ?_⟩
    cases hrel : relOf σ.F x with
    | none => rfl
    | some qms =>
      obtain ⟨q, m, s⟩ := qms
      exact absurd rfl (nnorel hg hr1 hz hs' x l hl x q m s ((relOf_iff (inv_uniq hS.R)).1 hrel))

/-- **T1** (`η = id` on `τ_TR`, entity column `(Node, 0)`). -/
theorem t1_core : T1 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) reach where
  inj := by
    rw [VS_eq]; obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
    simp [hnr, hnc, hrc]
  sub := by rw [VS_eq, VK_eq]; intro h hh; exact hh
  rel := by
    intro σ _ k hk
    simp only [STR, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> exact SetEq.refl _
  ent := by
    intro E j h
    simp only [KTR, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [STR], fun σ hs x => ?_⟩
    have hK := (trinv hg hr1 (hR σ hs)).K
    show x ∈ entsTR _ ↔ _
    rw [mem_entsTR, alphaN]
    constructor
    · rintro ⟨l, hl⟩; exact ⟨_, hl, rfl⟩
    · rintro ⟨vs, hv, he⟩
      obtain ⟨a, l, rfl⟩ := hK.T.tyN vs hv
      simp at he; subst he
      exact ⟨_, hv⟩
  entNeeded := fun _ => rfl

end Core

/-! ## A0, T2 -/

section A0T2
variable {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z : Nat}


theorem a0_tr (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8))
    (hz : z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc) :
    A0 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) genesis (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) .frozen .strict where
  init := by
    obtain ⟨hnr, hnc, hrc, -⟩ := gd_ne hg
    have hz0 : z ≠ 0 := fun h => hz (by subst h; simp [σ0tr, genesisIds])
    refine ⟨swp 0 z, perm_swp 0 z, fun k t => ?_⟩
    have hs0 : swp 0 z 0 = z := by simp [swp]
    show t ∈ KTR.alpha (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) k ↔ t ∈ renLL (swp 0 z) (initTR k)
    by_cases h0 : k = NODE
    · subst h0
      rw [alphaN, mem_rows]
      simp [σ1tr, FKtr, initTR, renLL, rootP, hnr, Val.ren, hs0]
    by_cases h1 : k = ROOT
    · subst h1
      rw [alphaR, mem_rows]
      simp [σ1tr, FKtr, initTR, renLL, rootP, hnr, Ne.symm hnr, Val.ren, hs0, NODE, ROOT]
    by_cases h2 : k = CHILD
    · subst h2
      rw [alphaC, mem_rows]
      simp [σ1tr, FKtr, initTR, renLL, hnc, hrc, Ne.symm hnc, Ne.symm hrc, NODE, ROOT, CHILD]
    rw [alphaO _ h0 h1 h2]
    simp [initTR, renLL, h0, h1]
  vk := by
    intro h hh
    rw [VK_eq] at hh
    have h7 := hg.2.1
    simp only [ML, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp] at h7
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · refine ⟨⟨[.ident, .str], by simp [σ1tr, FKtr, KTR]⟩, by simp [σ1tr], ?_⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
    · refine ⟨⟨[.ident], by simp [σ1tr, FKtr, KTR]⟩, by simp [σ1tr], ?_⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
    · refine ⟨⟨[.ident, .int, .ident], by simp [σ1tr, FKtr, KTR]⟩, by simp [σ1tr], ?_⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
  seals := by
    intro h hh o ho
    have h7 := hg.2.1
    simp only [ML, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp] at h7
    have hgen : ∀ x, 7 ≤ x → x ∉ (genesis : St).alloc := by
      intro x hx; simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
    simp only [σ1tr, FKtr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Fact.seal.injEq] at ho
    rcases ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hgen _ h7.2.2.2.1, pK, codeInit n r, by simp [σ1tr, FKtr]⟩
    · exact ⟨hgen _ h7.2.2.2.1, pK, codeInit n r, by simp [σ1tr, FKtr]⟩
    · exact ⟨hgen _ h7.2.2.2.2.1, pK, codeIns n c, by simp [σ1tr, FKtr]⟩
    · exact ⟨hgen _ h7.2.2.2.2.1, pK, codeIns n c, by simp [σ1tr, FKtr]⟩
    · exact ⟨hgen _ h7.2.2.2.2.2.1, pK, codeDel n r c, by simp [σ1tr, FKtr]⟩
    · exact ⟨hgen _ h7.2.2.2.2.2.1, pK, codeDel n r c, by simp [σ1tr, FKtr]⟩
    · exact ⟨hgen _ h7.2.2.2.2.2.2.1, pK, codeMv n r c, by simp [σ1tr, FKtr]⟩
  strictG := by
    intro _ g a b H k b0 b1 rev hm
    simp [σ1tr, FKtr] at hm

/-- `Inv_TR(2)` is preserved by `T_root` (over all pairs of finite fact sets). -/
theorem troot_pres {F F' : List FactL} {p o : Nat}
    (h1 : holdsPlain (I2 .pre n r c) F = true)
    (h2 : eval (TRoot r) (conS F F' (F.filter (fun f => decide (f ∉ F'))) (F'.filter (fun f => decide (f ∉ F))))
      (conParams p o) = true) :
    holdsPlain (I2 .pre n r c) F' = true := by
  unfold holdsPlain at h1 ⊢
  rw [eval_I2] at h1 ⊢
  obtain ⟨⟨x0, hx0⟩, hu⟩ := h1
  rcases eval_TRoot.1 h2 with h | h
  · exact absurd ⟨x0, hx0⟩ h
  have key : ∀ x, [Val.id x] ∈ rows F' r ↔ [Val.id x] ∈ rows F r := by
    intro x
    constructor
    · intro hm
      refine Classical.byContradiction fun hn => h ⟨x, Or.inl ?_⟩
      show [Val.id x] ∈ rows (F'.filter (fun f => decide (f ∉ F))) r
      rw [mem_rows] at hm hn ⊢
      exact List.mem_filter.2 ⟨hm, by simpa using hn⟩
    · intro hm
      refine Classical.byContradiction fun hn => h ⟨x, Or.inr ?_⟩
      show [Val.id x] ∈ rows (F.filter (fun f => decide (f ∉ F'))) r
      rw [mem_rows] at hm hn ⊢
      exact List.mem_filter.2 ⟨hm, by simpa using hn⟩
  show Sem2 (rows F' r)
  exact ⟨⟨x0, (key x0).2 hx0⟩, fun x y hx hy => hu x y ((key x).1 hx) ((key y).1 hy)⟩

/-- **T2**: `Inv_TR` (1), (3)–(8) by state guards, (2) by the transition guard `T_root`. -/
theorem t2_tr : T2 KTR (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z) (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) := by
  intro I hI
  simp only [STR, invTR, List.mem_cons, List.not_mem_nil, or_false] at hI
  have st : ∀ {g : Nat} (mkI : (Nat → Ref) → Nat → Nat → Nat → Formula),
      Fact.guard g pK SELF (mkI .post n r c) ∈ (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F →
      Formula.ren (KTR.etaF (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (mkI .pre NODE ROOT CHILD) = mkI .pre n r c →
      mkI .post n r c = Formula.mapRef swapPost (mkI .pre n r c) →
      (mkI .post n r c).stateC = true →
      (∀ h ∈ scope L0 (mkI .post n r c), h ∈ [n, r, c]) →
      (∀ h ∈ scope L0 (mkI .pre n r c), h ∈ scope L0 (mkI .post n r c)) →
      ∃ c' κ, Fact.guard c' KTR.pK SELF κ ∈ (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z).F ∧
        (∀ h ∈ scope L0 κ, h ∈ KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) ∧
        (∀ h ∈ scope L0 (Formula.ren (KTR.etaF (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (mkI .pre NODE ROOT CHILD)), h ∈ scope L0 κ) ∧
        ((Formula.stateC κ = true ∧ ∀ F, eval κ (postS F) p0 = true →
            holdsPlain (Formula.ren (KTR.etaF (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (mkI .pre NODE ROOT CHILD)) F = true) ∨
         (∀ F F' p o, holdsPlain (Formula.ren (KTR.etaF (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (mkI .pre NODE ROOT CHILD)) F = true →
            eval κ (conS F F' (F.filter (fun f => decide (f ∉ F'))) (F'.filter (fun f => decide (f ∉ F))))
              (conParams p o) = true →
            holdsPlain (Formula.ren (KTR.etaF (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (mkI .pre NODE ROOT CHILD)) F' = true)) := by
    intro g mkI hm hren hsw hst hsc1 hsc2
    refine ⟨g, mkI .post n r c, hm, fun h hh => by rw [VK_eq]; exact hsc1 h hh, ?_, Or.inl ⟨hst, fun F hF => ?_⟩⟩
    · rw [hren]; exact hsc2
    · rw [hren, ← eval_post_plain, ← hsw]; exact hF
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact st (g := g1) I1 (by simp [σ1tr, FKtr]) rfl rfl rfl
      (by intro h hh; simp [scope, L0, I1, imp, Formula.refs, Ref.head] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by intro h hh; simpa [scope, L0, I1, imp, Formula.refs, Ref.head] using hh)
  · refine ⟨gR, TRoot r, by simp [σ1tr, FKtr, KTR], ?_, ?_, Or.inr fun F F' p o h1 h2 => ?_⟩
    · intro h hh; rw [VK_eq]; simp [scope, L0, TRoot, Formula.refs, Ref.head] at hh; simp [hh]
    · intro h hh
      rw [show Formula.ren (KTR.etaF (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (I2 .pre NODE ROOT CHILD) = I2 .pre n r c from rfl] at hh
      simp [scope, L0, I2, imp, Formula.refs, Ref.head] at hh
      simp [scope, L0, TRoot, Formula.refs, Ref.head, hh]
    · rw [show Formula.ren (KTR.etaF (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z)) (I2 .pre NODE ROOT CHILD) = I2 .pre n r c from rfl] at h1 ⊢
      exact troot_pres h1 h2
  · exact st (g := g3) I3 (by simp [σ1tr, FKtr]) rfl rfl rfl
      (by intro h hh; simp [scope, L0, I3, imp, exNode, Formula.refs, Ref.head] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by intro h hh; simpa [scope, L0, I3, imp, exNode, Formula.refs, Ref.head] using hh)
  · exact st (g := g4) I4 (by simp [σ1tr, FKtr]) rfl rfl rfl
      (by intro h hh; simp [scope, L0, I4, imp, exNode, Formula.refs, Ref.head] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by intro h hh; simpa [scope, L0, I4, imp, exNode, Formula.refs, Ref.head] using hh)
  · exact st (g := g5) I5 (by simp [σ1tr, FKtr]) rfl rfl rfl
      (by intro h hh; simp [scope, L0, I5, imp, exNode, Formula.refs, Ref.head] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by intro h hh; simpa [scope, L0, I5, imp, exNode, Formula.refs, Ref.head] using hh)
  · exact st (g := g6) I6 (by simp [σ1tr, FKtr]) rfl rfl rfl
      (by intro h hh; simp [scope, L0, I6, imp, Formula.refs, Ref.head] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by intro h hh; simpa [scope, L0, I6, imp, Formula.refs, Ref.head] using hh)
  · exact st (g := g7) I7 (by simp [σ1tr, FKtr]) rfl rfl rfl
      (by intro h hh; simp [scope, L0, I7, imp, Formula.refs, Ref.head] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by intro h hh; simpa [scope, L0, I7, imp, Formula.refs, Ref.head] using hh)
  · exact st (g := g8) I8 (by simp [σ1tr, FKtr]) rfl rfl rfl
      (by intro h hh; simp [scope, L0, I8, imp, exNode, anc, Formula.refs, Ref.head] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by intro h hh; simpa [scope, L0, I8, imp, exNode, anc, Formula.refs, Ref.head] using hh)

end A0T2

/-! ## MC-T24 -/

/-- **MC-T24 (`acc_tr`)**: `A^{frozen, strictly-transparent, strict}(F₄.₄, M, σ_g, S_TR)`
via `K_tr`, on Model-C4.4 (`mrunR` = `metaCommitR`), for every admissible allocator. -/
theorem acc_tr : Acc mrunR .frozen .strict .strict genesis STR := by
  refine ⟨KTR, fun A hA => ?_⟩
  obtain ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, z, hg, hz, hrun, hinv, hI⟩ := instantiate_KTR hA
  have hr1 : Reachable (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) :=
    (Steps.single (.mc pK _ _ hrun)).tail (.inv pK oI [] [] _ _ _ hinv)
  have hsub : ∀ σ, KReach mrunR A .frozen KTR.pK (KTR.VKθ (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z))
      (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ →
      Steps (S1 n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) σ := fun σ h => steps_of_kreach h
  refine ⟨thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
    hI, a0_tr hg hz, a1_core hg hr1 hsub hz, ?_, a3_core hg hr1 hsub, a4_core hg hr1 hsub, ?_,
    fun _ => ⟨t1_core hg hr1 hsub, t2_tr⟩, fun _ => by rw [vs_KTR]; exact SetEq.refl _, lam_KTR⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr1 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C44.AccTR
