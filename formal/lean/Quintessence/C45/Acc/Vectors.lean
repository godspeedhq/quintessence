import Quintessence.C45.Acc.Port

/-!
# C-11.2 side-condition vectors and `slotsDisjoint` for `K_map`, `K_tb`, `K_gr` (F-017)

Status: **Machine-checked.**

The FS-11.2 side conditions that are not `Tmpl` fields (C-4.6 part A rows
C-11.2-OP, -IN, -WIT, -OBS) are stated as predicates on templates
(`TauInj`, `InpStructural`, `WKMatches`, `QHeads`) and proved, as closed vectors, for
the three templates of the positive rows B-T12 (`K_map`), B-T20 (`K_gr`) and B-T23
(`K_tb`). `slotsDisjoint` (S9/S18) is proved for `K_tb` and `K_gr` (`K_map`'s is
F-014's `C45.Cex.kmap_slotsDisjoint`). `tmpl_vectors_*` bundles each template's
vector with its Model-C4.5 accommodation (`AccRK mrun5`), so that the template the
vectors are about is the one that witnesses the theorem.

* **C-11.2-OP `TauInj`**: for every admissible allocator, `o ↦ τ(o)[θ_A]` is injective.
* **C-11.2-IN `InpStructural`**: `in` and `in_q` are the structural translation.
  `Val` has atoms (`int`, `str`, `bool`, `prin`, `num`, `bot`) and Idents only (no
  sequence or set values), and M-in maps atoms to equal atoms and entities to
  themselves, so on `List Val` the structural translation is the identity. Consequences:
  `inp_injective`, and equivariance of `in`/`in_q` under **every** π
  (`inpQ_equiv_of_structural`, `inp_equiv_of_structural`), which discharges Th-G's
  hypothesis `InpQEquiv` (C-4.6 X4).
* **C-11.2-WIT `WKMatches`**: every witness tuple produced by `W_K` matches the
  `Wsig` of τ(o)'s code (vacuous for the three templates: `W_K ≡ ∅`).
* **C-11.2-OBS `QHeads`**: every reference of `Q_q` is a pre-state reference to a
  head of `V_K` (`heads(Q_q) ⊆ V_K`, observer context).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C45.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## The side conditions -/

section Defs
variable {S : P2.Spec} (K : Tmpl S)

/-- **C-11.2-OP `tau_inj`**: "`τ` is injective", on every instantiation of the script
from Γ under an admissible allocator (Model-C4.5). -/
def TauInj (Γ : St) : Prop :=
  ∀ A : Allocator, AdmAlloc A → ∀ θ σ₀, instantiate mrun5 Γ K A = some (θ, σ₀) →
    Function.Injective (fun o => K.inst θ (K.tau o))

/-- **C-11.2-IN `inp_structural`** on `List Val` (atoms and Idents only): `in` and
`in_q` are the identity. -/
def InpStructural : Prop :=
  (∀ o arg, K.inp o arg = arg) ∧ (∀ q arg, K.inpQ q arg = arg)

/-- **C-11.2-WIT `WK_matches`**: every `(j, t) ∈ W_K(θ, σ, o, arg)` matches slot `j` of
the witness signature of τ(o)'s code (`codeOf o`). -/
def WKMatches (codeOf : S.Op → Code Formula Query) : Prop :=
  ∀ θ σ o arg, ∀ e ∈ K.WK θ σ o arg, ∃ ss, (codeOf o).Wsig[e.1]? = some ss ∧ sortsMatch ss e.2 = true

/-- **C-11.2-OBS `Q_heads`**: every reference of `Q_q` is `h` (pre-state) with `h ∈ V_K`. -/
def QHeads : Prop :=
  ∀ q, ∀ r ∈ (K.Q q).φ.refs, ∃ h, r = .pre h ∧ h ∈ K.VK

/-- Boolean checker for `QHeads` on one query. -/
def qHeadsB (VK : List Nat) (Q : Query) : Bool :=
  Q.φ.refs.all fun r => match r with
    | .pre h => decide (h ∈ VK)
    | _ => false

theorem qHeads_of_B (h : ∀ q, qHeadsB K.VK (K.Q q) = true) : QHeads K := by
  intro q r hr
  have := List.all_eq_true.1 (h q) r hr
  cases r with
  | pre x => exact ⟨x, rfl, by simpa using this⟩
  | _ => simp at this

/-! ### Consequences of `InpStructural` -/

theorem inp_injective (h : InpStructural K) (o : S.Op) : Function.Injective (K.inp o) := by
  intro a b e; rw [h.1, h.1] at e; exact e

theorem inpQ_injective (h : InpStructural K) (q : S.Ob) : Function.Injective (K.inpQ q) := by
  intro a b e; rw [h.2, h.2] at e; exact e

/-- `in_q` is equivariant under every renaming (discharges Th-G's `InpQEquiv`). -/
theorem inpQ_equiv_of_structural (h : InpStructural K) (π : Nat → Nat) : C44.ThG.InpQEquiv K π := by
  intro q arg; rw [h.2, h.2]

/-- `in` is equivariant under every renaming (the hypothesis `hin` of `thG_op_ok5`). -/
theorem inp_equiv_of_structural (h : InpStructural K) (π : Nat → Nat) (o : S.Op) (arg : List Val) :
    K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (Val.ren π) := by
  rw [h.1, h.1]

theorem wkMatches_of_nil (h : ∀ θ σ o arg, K.WK θ σ o arg = []) (codeOf : S.Op → Code Formula Query) :
    WKMatches K codeOf := by
  intro θ σ o arg e he; rw [h] at he; cases he

end Defs

/-! ## `K_map` (B-T12) -/

section KMap
open Quintessence.C44.Acc (KMap thK Gd instantiate_KMap)

theorem kmap_tauInj : TauInj KMap genesis := by
  intro A hA θ σ₀ hI
  obtain ⟨m, o1, o2, c, hg, -, hI'⟩ := instantiate_KMap hA
  rw [instantiate_mrun5, hI'] at hI
  simp only [Option.some.injEq, Prod.mk.injEq] at hI
  obtain ⟨rfl, rfl⟩ := hI
  have hne : o1 ≠ o2 := hg.2.2.2.2.1
  intro a b e
  cases a <;> cases b
  · rfl
  · exact absurd e hne
  · exact absurd e.symm hne
  · rfl

theorem kmap_inpStructural : InpStructural KMap := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem kmap_wkMatches (codeOf : KVOp → Code Formula Query) : WKMatches KMap codeOf :=
  wkMatches_of_nil KMap (fun _ _ _ _ => rfl) codeOf

theorem kmap_qHeads : QHeads KMap := qHeads_of_B KMap (fun q => by cases q <;> decide)

/-- **B-T12 vectors**: `K_map` witnesses MC-T12′ on Model-C4.5, and satisfies the
C-11.2 side conditions and `slotsDisjoint`. -/
theorem tmpl_vectors_kmap :
    AccRK mrun5 .frozen .strict .strict genesis SKV KMap ∧ TauInj KMap genesis ∧ InpStructural KMap ∧
      (∀ codeOf, WKMatches KMap codeOf) ∧ QHeads KMap ∧ KMap.slotsDisjoint :=
  ⟨accRK_kmap5, kmap_tauInj, kmap_inpStructural, kmap_wkMatches, kmap_qHeads, Cex.kmap_slotsDisjoint⟩

end KMap

/-! ## `K_tb` (B-T23) -/

section KTB
open Quintessence.C44.Acc2 (KTB thT GdTB instantiate_KTB STB)

theorem ktb_tauInj : TauInj KTB genesis := by
  intro A hA θ σ₀ hI
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hg, -, hI'⟩ := instantiate_KTB hA
  rw [instantiate_mrun5, hI'] at hI
  simp only [Option.some.injEq, Prod.mk.injEq] at hI
  obtain ⟨rfl, rfl⟩ := hI
  have hnd := hg.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨-, -, ⟨h1, h2, -⟩, ⟨h3, -⟩, -⟩ := hnd
  intro a b e
  cases a <;> cases b <;> first | rfl | (exfalso; revert e; show _ ≠ _; first
    | exact h1 | exact h2 | exact h3 | exact Ne.symm h1 | exact Ne.symm h2 | exact Ne.symm h3)

theorem ktb_inpStructural : InpStructural KTB := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem ktb_wkMatches (codeOf : C44.Acc2.TBOp → Code Formula Query) : WKMatches KTB codeOf :=
  wkMatches_of_nil KTB (fun _ _ _ _ => rfl) codeOf

theorem ktb_qHeads : QHeads KTB := qHeads_of_B KTB (fun q => by cases q <;> decide)

/-- **S9/S18 for `K_tb`**: its batch-slot keys (1000, 1001) are pairwise distinct,
not script slots (2000–2007) and not genesis Idents. -/
theorem ktb_slotsDisjoint : KTB.slotsDisjoint := by
  intro c hc p ops he
  simp only [KTB, List.mem_singleton] at hc
  subst hc; cases he
  decide

/-- **B-T23 vectors.** -/
theorem tmpl_vectors_tb :
    AccRK mrun5 .frozen .transparent .strict genesis STB KTB ∧ TauInj KTB genesis ∧ InpStructural KTB ∧
      (∀ codeOf, WKMatches KTB codeOf) ∧ QHeads KTB ∧ KTB.slotsDisjoint :=
  ⟨accRK_tb5, ktb_tauInj, ktb_inpStructural, ktb_wkMatches, ktb_qHeads, ktb_slotsDisjoint⟩

end KTB

/-! ## `K_gr` (B-T20) -/

section KGr
open Quintessence.C44.AccGR (KGr thG GdG instantiate_KGr SGR)

theorem kgr_tauInj : TauInj KGr genesis := by
  intro A hA θ σ₀ hI
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, -, hI'⟩ := instantiate_KGr hA
  rw [instantiate_mrun5, hI'] at hI
  simp only [Option.some.injEq, Prod.mk.injEq] at hI
  obtain ⟨rfl, rfl⟩ := hI
  have hnd := hg.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨-, -, ⟨h1, h2, h3, -⟩, ⟨h4, h5, -⟩, ⟨h6, -⟩, -⟩ := hnd
  intro a b e
  cases a <;> cases b <;> first | rfl | (exfalso; revert e; show _ ≠ _; first
    | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
    | exact Ne.symm h1 | exact Ne.symm h2 | exact Ne.symm h3 | exact Ne.symm h4 | exact Ne.symm h5
    | exact Ne.symm h6)

theorem kgr_inpStructural : InpStructural KGr := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem kgr_wkMatches (codeOf : C44.AccGR.GOp → Code Formula Query) : WKMatches KGr codeOf :=
  wkMatches_of_nil KGr (fun _ _ _ _ => rfl) codeOf

theorem kgr_qHeads : QHeads KGr := qHeads_of_B KGr (fun q => by cases q <;> decide)

/-- **S9/S18 for `K_gr`.** -/
theorem kgr_slotsDisjoint : KGr.slotsDisjoint := by
  intro c hc p ops he
  simp only [KGr, List.mem_singleton] at hc
  subst hc; cases he
  decide

/-- **B-T20 vectors.** -/
theorem tmpl_vectors_gr :
    AccRK mrun5 .frozen .strict .strict genesis SGR KGr ∧ TauInj KGr genesis ∧ InpStructural KGr ∧
      (∀ codeOf, WKMatches KGr codeOf) ∧ QHeads KGr ∧ KGr.slotsDisjoint :=
  ⟨accRK_gr5, kgr_tauInj, kgr_inpStructural, kgr_wkMatches, kgr_qHeads, kgr_slotsDisjoint⟩

end KGr

/-! ## Non-vacuity of the predicates -/

namespace Cex

/-- `QHeads` is not trivially true: a query reading a head outside `V_K` fails the
checker (`K_map`'s `Q_get` read against `V_K = []`). -/
theorem qHeadsB_rejects : qHeadsB [] (C44.Acc.qGetM 2000) = false := by decide

end Cex

end Quintessence.C45.Acc
