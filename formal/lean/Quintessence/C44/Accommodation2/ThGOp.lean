import Quintessence.C44.Accommodation2.ThGKV

/-!
# Th-G, operation half (ok outcomes, ν = strict) on Model-C4.4

Status: **Machine-checked.**

`thG_op_ok`: under the hypotheses of `thG_obs_clean` plus `π(τ(o)) = τ(o)` (slot
name of the operation's program) and `in_o(π·arg) = π·in_o(arg)`, if `o` has an
`ok` outcome at `(α(θ,σ), arg)` then there are **realised** outcomes
`ok(s₁, r₁)` of `o` at `(α(θ,σ), arg)` and `ok(s₂, r₂)` at `(α(π∘θ, π·σ), π·arg)`
with `s₂ ≡ π·s₁` and `r₂ ≡ π·r₁`; and `α(π∘θ, π·σ) ≡ π·α(θ,σ)`.

Route: A3(a) with the allocator's own choice (ν = strict excludes the veto escape;
`AdmAlloc` excludes `inadmissible`), the closure lemma `runC_conj` (the renamed
commit is a commit of `conjA π A` from `π·σ`), A2 for A and for `conjA π A`,
`Dec.runO_ren`, A1(iii).

This is the strongest operation statement A2/A3 support: since `S.ops` is a
relation (minting operations are nondeterministic), A2 only pins the realised
outcome; the full outcome-set equivariance of FS-15 G1b for operations is not
derivable from A0–A5 alone (open item).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.ThG

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc

theorem Dec.runO_ren {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (d : Dec) (outs : Outs) :
    d.runO (outs.map (renLL π)) = SOut.ren π (d.runO outs) := by
  unfold Dec.runO
  rw [show DV.rels (outs.map (renLL π)) = DV.ren π (.rels outs) from rfl, Dec.run_ren hπ]
  cases d.run (.rels outs) <;> rfl

theorem SEq.ren' (π : Nat → Nat) {a b : SSt} (h : SEq a b) : SEq (a.ren π) (b.ren π) :=
  fun r => SetEq.map _ (h r)

/-- **Th-G, operation half (realised `ok` outcomes).** -/
theorem thG_op_ok {S : Spec} {K : Tmpl S} {π : Nat → Nat} {κ : Kap} {Γ : St}
    (hK : AccK mrunR .frozen κ .strict Γ S K)
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} (hI : instantiate mrunR Γ K A = some (θ, σ₀))
    {σ : St} (hσ : KReach mrunR A .frozen K.pK (K.VKθ θ) σ₀ σ)
    (hP : Perm π) (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : State.ren π Γ = Γ) (hF : ScriptFix K π)
    (o : S.Op) (hτ : π (K.tau o) = K.tau o) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (Val.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ argIds arg, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) :
    SEq (K.alpha (thetaRen π θ) (State.ren π σ)) ((K.alpha θ σ).ren π) ∧
    ∃ s₁ r₁ s₂ r₂, S.ops o (K.alpha θ σ) arg (.ok s₁ r₁) ∧
      S.ops o (K.alpha (thetaRen π θ) (State.ren π σ)) (arg.map (Val.ren π)) (.ok s₂ r₂) ∧
      SEq s₂ (s₁.ren π) ∧ OutEq r₂ (SOut.ren π r₁) := by
  have hG : ∀ i ∈ genesisIds, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  obtain ⟨θ1, σ1, hI1, -, hA1, hA2, hA3, -⟩ := hK A hA
  rw [hI] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  obtain ⟨θ2, σ2, hI2, -, -, hB2, -⟩ := hK (conjA π A) (admAlloc_conj hP hG hA)
  rw [instantiate_conj hP hG hΓ hF hI] at hI2
  simp only [Option.some.injEq, Prod.mk.injEq] at hI2
  obtain ⟨rfl, rfl⟩ := hI2
  refine ⟨hA1.equiv π hP hfix σ, ?_⟩
  -- the invocation of τ(o)[θ] with the allocator's own choice is `ok`
  let κ0 : Commit := .inv p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)
  rcases (hA3 σ hσ o arg hs ha).1 hex p hp
      (A.inv σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg)) with
    ⟨σ', Z, outs, hok⟩ | hinad | ⟨hν, -⟩
  · have hrun : runC mrunR A σ κ0 = some (σ', outs) := by simp only [κ0, runC, hok]
    have h2 := hA2 σ hσ κ0 σ' outs trivial hrun
    obtain ⟨-, s₁, r₁, hops1, hseq1, hret1⟩ := h2.2.1 o arg (h2.2.2 o arg ⟨p, _, rfl⟩)
    have hret1' := hret1 ⟨p, _, rfl⟩
    -- the renamed commit, run by `conjA π A` from `π·σ`
    have hrun' := runC_conj hP hG hrun
    have hκ : Commit.ren π κ0 = .inv p (K.inst (thetaRen π θ) (K.tau o)) (K.inp o (arg.map (Val.ren π)))
        (wren π (K.WK θ σ o arg)) := by
      rw [show K.inst (thetaRen π θ) (K.tau o) = π (K.inst θ (K.tau o)) from instS_ren K.slots θ hτ, hin]
      rfl
    rw [hκ] at hrun'
    have hσ' := kreach_conj hP hG (VK' := K.VKθ (thetaRen π θ)) hσ
    have h2' := hB2 (State.ren π σ) hσ' (.inv p (K.inst (thetaRen π θ) (K.tau o)) (K.inp o (arg.map (Val.ren π)))
      (wren π (K.WK θ σ o arg))) _ _ trivial hrun'
    obtain ⟨-, s₂, r₂, hops2, hseq2, hret2⟩ := h2'.2.1 o (arg.map (Val.ren π)) (h2'.2.2 o _ ⟨p, _, rfl⟩)
    have hret2' := hret2 ⟨p, _, rfl⟩
    rw [Dec.runO_ren hP.1] at hret2'
    refine ⟨s₁, r₁, s₂, r₂, hops1, hops2, ?_, OutEq.trans (OutEq.symm hret2') (OutEq.ren π hret1')⟩
    exact (hseq2.trans (hA1.equiv π hP hfix σ')).trans (SEq.ren' π hseq1.symm)
  · exact absurd hinad (hA.2 _ _ _ _ _)
  · cases hν

/-- **Non-vacuity of `thG_op_ok`**: every hypothesis is discharged for S_KV / `K_map`,
allocator `A₀`, the installed state, π = (7 5000) (moves the map head), `put([97],[98])`. -/
theorem thG_op_kv_nonvacuous :
    SEq (KMap.alpha (thetaRen (swapF 7 5000) (thK 7 8 9 10)) (State.ren (swapF 7 5000) (σ0 7 8 9 10)))
      ((KMap.alpha (thK 7 8 9 10) (σ0 7 8 9 10)).ren (swapF 7 5000)) ∧
    ∃ s₁ r₁ s₂ r₂, SKV.ops .put (KMap.alpha (thK 7 8 9 10) (σ0 7 8 9 10)) [.str [97], .str [98]] (.ok s₁ r₁) ∧
      SKV.ops .put (KMap.alpha (thetaRen (swapF 7 5000) (thK 7 8 9 10)) (State.ren (swapF 7 5000) (σ0 7 8 9 10)))
        ([.str [97], .str [98]].map (Val.ren (swapF 7 5000))) (.ok s₂ r₂) ∧
      SEq s₂ (s₁.ren (swapF 7 5000)) ∧ OutEq r₂ (SOut.ren (swapF 7 5000) r₁) := by
  have hp := swapF_perm (a := 7) (b := 5000) (by decide) (by decide)
  exact thG_op_ok (o := KVOp.put) accK_kmap admAlloc_A0 alloc0_kmap KReach.refl ⟨hp.1, hp.2.1⟩
    (fun i hi => by rcases List.mem_append.1 hi with h | h <;> exact hp.2.2 i h)
    (genesis_fix hp.2.2) (kfix_kmap kvIds_fix).1 (by decide) _ rfl rfl
    (fun i hi => by simp [argIds, Val.ident?] at hi) 0 trivial ⟨_, _, kvPut_spec _ _ _⟩

end Quintessence.C44.ThG
