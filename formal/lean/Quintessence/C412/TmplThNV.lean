import Quintessence.C412.TmplUtv
import Quintessence.C47.Block.ThNV
import Quintessence.C411.AllocHist

/-!
# C-4.12 item 28, rows B-T11 and B-T11-utv: MC-T11(ii) on the corrected machine

C47's `thnv_coreR`, `thnv_regFI`, `thnv_regFI_H` and C49's `thnv_regFI_utv_owner` are stated on
Model-C4.5 (`invoke L0`, `AccR mrun5`). Here the same statements, same shape, over every
logic `L` with any meta-commit runner `mr` and any allocator class whose members admit every
invocation (the trajectory and decoding lemmas), then on L0C with `AccRCC` and `AccHRC`:

* `TrajL L`: C43's `Traj` over `invoke L`.
* `thnv_coreRL` (any `L`, `mr`, allocator class; ν = strict).
* `thnv_regFIC`, `thnv_regFI_HC` (row B-T11): `AccRCC` / `AccHRC` with `Inv_RegF`.
* `thnv_regFI_utv_ownerC` (row B-T11-utv): **every ν, every Γ** (no reachability), on `AccROC`
  (`AccRCC` with `ScriptByOwner`), from `TmplUtv.utv_sigma0_no_granted_guardL`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412.ThNV

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C47.Block (NoGrantedGuard RegFI Spec.withInv Tmpl.castInv)
open Quintessence.C49 (ScriptByOwner metaCommitRL runCL KReachRL instantiateL A2RL A3L A4L)
open Quintessence.C48 (L0C)
open Quintessence.C411 (AccRLA AccRCC AdmAllocC)
open Quintessence.C411.Hist (AccRKC AccHRC accH_accC mrC)

/-- C43's `Traj` over `invoke L`. -/
inductive TrajL (L : Logic Formula Query) {S : P2.Spec} (K : Tmpl S) (θ : Theta) (A : Allocator) (o : S.Op)
    (σ₀ : St) : Nat → St → Prop
  | zero : TrajL L K θ A o σ₀ 0 σ₀
  | succ {t : Nat} {σ σ' : St} {p : Nat} {w : List (Nat × List Val)} {Z : List (Nat × List Val × Nat)}
      {outs : Outs} : TrajL L K θ A o σ₀ t σ →
      invoke L σ p (K.inst θ (K.tau o)) (K.inp o []) w (A.inv σ p (K.inst θ (K.tau o)) (K.inp o []) w) =
        .ok σ' Z outs → TrajL L K θ A o σ₀ (t + 1) σ'

theorem trajL_L0 {S : P2.Spec} {K : Tmpl S} {θ : Theta} {A : Allocator} {o : S.Op} {σ₀ : St} {t : Nat}
    {σ : St} : TrajL L0 K θ A o σ₀ t σ ↔ Traj K θ A o σ₀ t σ := by
  constructor
  · intro h; induction h with
    | zero => exact .zero
    | succ _ hI ih => exact .succ ih hI
  · intro h; induction h with
    | zero => exact .zero
    | succ _ hI ih => exact .succ ih hI

section Generic
variable {L : Logic Formula Query} {mr : MRun}

theorem trajL_kreach {S : P2.Spec} {K : Tmpl S} {θ : Theta} {A : Allocator} {o : S.Op} {σ₀ : St}
    {τ : Mode} {t : Nat} {σ : St} (h : TrajL L K θ A o σ₀ t σ) :
    KReachRL L mr A τ K.pK (K.VKθ θ) σ₀ σ := by
  induction h with
  | zero => exact .refl
  | @succ t σ σ' p w Z outs _ hI ih =>
    exact .step (κ := .inv p (K.inst θ (K.tau o)) (K.inp o []) w) (outs := outs) ih trivial (by simp [runCL, hI])

theorem thnv_alphaRL {f : Int → Int} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)} {A : Allocator}
    {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀)) :
    ∀ t σ, TrajL L K θ A RegOp.step σ₀ t σ → ∀ x, x ∈ K.alpha θ σ REGR ↔ x = [.int (orbI f t)] := by
  intro t σ hT
  induction hT with
  | zero =>
    obtain ⟨π, _, hi⟩ := h0.init
    intro x; rw [hi REGR x]
    simp [SSt.ren, RegF, renLL, Val.ren, orbI, REGR, iter]
  | @succ t σ σ' p w Z outs hT' hI ih =>
    have hR : KReachRL L mr A τ K.pK (K.VKθ θ) σ₀ σ := trajL_kreach hT'
    have hrun : runCL L mr A σ (.inv p (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) w) =
        some (σ', outs) := by simp [runCL, hI]
    have hA2 := h2 σ hR (.inv p (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) w) σ' outs trivial hrun
    have hrz := hA2.2.2 RegOp.step [] ⟨p, w, rfl⟩
    obtain ⟨_, s', ret, hop, hseq, _⟩ := hA2.2.1 RegOp.step [] hrz
    obtain ⟨_, hv⟩ := hop
    obtain ⟨s'', hout, hmem, _⟩ := hv _ ih
    cases hout
    intro x
    rw [← hseq REGR x, hmem x]
    rfl

theorem thnv_trajRL {f : Int → Int} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)} {A : Allocator}
    {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀))
    (h4 : A4L K L θ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀)) :
    ∀ t σ, TrajL L K θ A RegOp.step σ₀ t σ →
      OutEq ((K.decQ RegOb.get).runQ (L.evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
        (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  intro t σ hT
  have hα := thnv_alphaRL h0 h2 t σ hT
  have h := h4 σ (trajL_kreach hT) RegOb.get [] rfl (by simp [argIds])
  have hobs : (RegF f).obs RegOb.get (K.alpha θ σ) [] = .val (.int (orbI f t)) := by
    simp only [RegF, regObs, setEq_single hα]
  rw [hobs] at h; exact h

/-- `invoke L` reports `veto(B, V)` only with `B ∪ V ≠ ∅` (every logic). -/
theorem invoke_veto_neL {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {B V : List Nat} (h : invoke L σ p o args w zf = .veto B V) :
    B ≠ [] ∨ V ≠ [] := by
  unfold invoke at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hBV
    injection h with h1 h2
    subst h1 h2
    exact hBV
  · cases h

theorem noGrantedGuard_invokeL {VK : List Nat} {σ σ' : St} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L σ p o args w zf = .ok σ' Z outs)
    (hN : NoGrantedGuard VK σ) : NoGrantedGuard VK σ' := by
  intro c q g κ hc hg a b H k b0 b1 rev hgr
  exact hN c q g κ ((invoke_nonuser h rfl).1 hc) hg a b H k b0 b1 rev ((invoke_nonuser h rfl).1 hgr)

theorem noGrantedGuard_trajL {S : P2.Spec} {K : Tmpl S} {θ : Theta} {A : Allocator} {o : S.Op} {σ₀ : St}
    {t : Nat} {σ : St} (hT : TrajL L K θ A o σ₀ t σ) (h0 : NoGrantedGuard (K.VKθ θ) σ₀) :
    NoGrantedGuard (K.VKθ θ) σ := by
  induction hT with
  | zero => exact h0
  | succ _ hI ih => exact noGrantedGuard_invokeL hI ih

theorem not_vetoByGrantL {S : P2.Spec} {K : Tmpl S} {θ : Theta} {σ : St} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (hN : NoGrantedGuard (K.VKθ θ) σ) :
    ¬ K.vetoByGrant θ σ (invoke L σ p o args w zf) := by
  rintro ⟨B, V, hr, hall⟩
  have hne := invoke_veto_neL hr
  obtain ⟨c, hc⟩ : ∃ c, c ∈ B ++ V := by
    rcases hne with hB | hV
    · obtain ⟨c, _, rfl⟩ := List.exists_cons_of_ne_nil hB; exact ⟨c, by simp⟩
    · obtain ⟨c, _, rfl⟩ := List.exists_cons_of_ne_nil hV; exact ⟨c, by simp⟩
  obtain ⟨q, g, κ, hg, hgs, a, b, H, k, b0, b1, rev, hgr, h, hH, hV⟩ := hall c hc
  exact hN c q g κ hg hgs a b H k b0 b1 rev hgr h hH hV

/-- Trajectories exist (every ν), given that the allocator admits every invocation and, for
ν = up-to-veto, X7's conclusion at σ₀. -/
theorem thnv_traj_existsRL {f : Int → Int} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)}
    {A : Allocator} (hA : ∀ σ p o args w, invoke L σ p o args w (A.inv σ p o args w) ≠ .inadmissible)
    {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2RL K L θ mr A τ (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀))
    (h3 : A3L K L θ ν (KReachRL L mr A τ K.pK (K.VKθ θ) σ₀))
    (hX7 : ν = .upToVeto → NoGrantedGuard (K.VKθ θ) σ₀) :
    ∀ t, ∃ σ, TrajL L K θ A RegOp.step σ₀ t σ := by
  intro t
  induction t with
  | zero => exact ⟨σ₀, .zero⟩
  | succ t ih =>
    obtain ⟨σ, hT⟩ := ih
    have hα := thnv_alphaRL h0 h2 t σ hT
    have hen : ∃ s' ret, (RegF f).ops RegOp.step (K.alpha θ σ) [] (.ok s' ret) := by
      refine ⟨fun r => if r = REGR then [[.int (f (orbI f t))]] else K.alpha θ σ r, .unit, rfl, ?_⟩
      intro v hv
      have hvv : v = orbI f t := by
        have := (hv [.int (orbI f t)]).1 ((hα _).2 rfl)
        simp at this; exact this.symm
      subst hvv
      refine ⟨_, rfl, fun x => by simp [REGR], fun r hr => by simp [hr]; exact SetEq.refl _⟩
    have := (h3 σ (trajL_kreach hT) RegOp.step [] rfl (by simp [argIds])).1 hen 0 trivial
      (A.inv σ 0 (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) (K.WK θ σ RegOp.step []))
    rcases this with ⟨σ', Z, outs, hI⟩ | hbad | ⟨hν, hv⟩
    · exact ⟨σ', .succ hT hI⟩
    · exact absurd hbad (hA _ _ _ _ _)
    · exact absurd hv (not_vetoByGrantL (noGrantedGuard_trajL hT (hX7 hν)))

/-- **MC-T11 (ii) over every logic** (`AccRLA L mr Adm`, every τ, κ, Γ; ν = strict;
`RegF f`), for every allocator class whose members admit every invocation. -/
theorem thnv_coreRL {f : Int → Int} {Adm : Allocator → Prop} {τ : Mode} {κ : Kap} {Γ : St}
    (hacc : AccRLA L mr Adm τ κ .strict Γ (RegF f)) {A : Allocator} (hA : Adm A)
    (hAi : ∀ σ p o args w, invoke L σ p o args w (A.inv σ p o args w) ≠ .inadmissible) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiateL L mr Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, TrajL L K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, TrajL L K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (L.evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K, hK⟩ := hacc
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hK A hA
  exact ⟨K, θ, σ₀, hI, thnv_traj_existsRL hAi h0 h2 h3 (fun h => by cases h), thnv_trajRL h0 h2 h4⟩

end Generic

/-! ## On the corrected machine -/

/-- `Inv_RegF` dropped from an `AccRCC` witness (C47's `acc_inv_weaken` on `AccRKC`). -/
theorem accRKC_castInv {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {f : Int → Int} {K0 : Tmpl (RegFI f)}
    (hK0 : AccRKC τ κ ν Γ (RegFI f) K0) : AccRKC τ κ ν Γ (Spec.withInv (RegFI f) []) (Tmpl.castInv K0 []) := by
  intro A hA
  obtain ⟨θ, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK0 A hA
  exact ⟨θ, σ₀, h1, ⟨h2.init, h2.vk, h2.seals, h2.strictG⟩,
    ⟨h3.local_, fun σ hσ => Quintessence.C47.Block.sigma_withInv (fun I hI => by cases hI) (h3.defined σ hσ),
      h3.equiv, h3.ents⟩,
    h4, h5, h6, h7, fun hk => ⟨⟨(h8 hk).1.inj, (h8 hk).1.sub, (h8 hk).1.rel, (h8 hk).1.ent, (h8 hk).1.entNeeded⟩,
      fun I hI => by cases hI⟩, h9, h10⟩

/-- **MC-T11 (ii) with `Inv_RegF` on the corrected machine** (`AccRCC`; every τ, κ, Γ;
ν = strict; every `AdmAllocC` allocator). Row B-T11. -/
theorem thnv_regFIC {f : Int → Int} {τ : Mode} {κ : Kap} {Γ : St}
    (hacc : AccRCC τ κ .strict Γ (RegFI f)) {A : Allocator} (hA : AdmAllocC A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiateL L0C mrC Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, TrajL L0C K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, TrajL L0C K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (L0C.evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K0, hK0⟩ := hacc
  exact thnv_coreRL (Adm := AdmAllocC) ⟨Tmpl.castInv K0 [], accRKC_castInv hK0⟩ hA hA.2

/-- The same for FS-14's history relation on the corrected machine (`AccHRC`). Row B-T11. -/
theorem thnv_regFI_HC {f : Int → Int} {τ : Mode} {κ : Kap} {Γ : St}
    (hacc : AccHRC τ κ .strict Γ (RegFI f)) {A : Allocator} (hA : AdmAllocC A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiateL L0C mrC Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, TrajL L0C K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, TrajL L0C K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (L0C.evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) :=
  thnv_regFIC (accH_accC hacc) hA

/-- `AccRCC` whose witness template has the FS-11.1 side condition. -/
def AccROC (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ K : Tmpl S, ScriptByOwner K ∧ AccRKC τ κ ν Γ S K

/-- **MC-T11 (ii) for every ν and every Γ on the corrected machine** (row B-T11-utv, R9 V-8):
no reachability hypothesis on Γ; trajectories of every length exist and the observer decodes
`orb_f(t)`. -/
theorem thnv_regFI_utv_ownerC {f : Int → Int} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St}
    (hacc : AccROC τ κ ν Γ (RegFI f)) {A : Allocator} (hA : AdmAllocC A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiateL L0C mrC Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, TrajL L0C K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, TrajL L0C K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (L0C.evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K0, hpK, hK0⟩ := hacc
  have hKc := accRKC_castInv hK0
  have hpKc : ScriptByOwner (Tmpl.castInv K0 []) := hpK
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hKc A hA
  have hX := Quintessence.C412.Utv.utv_sigma0_no_granted_guardL hpKc hI h0
  exact ⟨Tmpl.castInv K0 [], θ, σ₀, hI, thnv_traj_existsRL hA.2 h0 h2 h3 (fun _ => hX), thnv_trajRL h0 h2 h4⟩

/-! ## Non-vacuity -/

/-- `utv_sigma0_no_granted_guardC` applies: `K_map` from `σ_g`, every `AdmAllocC` allocator
(A0 from `a0_kmap`), and `AdmAllocC` is inhabited (`admAllocC_A0C`). -/
theorem kmapC_noGrantedGuard {A : Allocator} (hA : AdmAllocC A) :
    ∃ θ σ₀, instantiateL L0C mrC genesis Quintessence.C44.Acc.KMap A = some (θ, σ₀) ∧
      NoGrantedGuard (Quintessence.C44.Acc.KMap.VKθ θ) σ₀ := by
  obtain ⟨m, o1, o2, c, hg, _, hI⟩ := Quintessence.C410.Acc.instantiateCC_KMap hA
  exact ⟨_, _, hI, Quintessence.C412.Utv.utv_sigma0_no_granted_guardC
    Quintessence.C49.kmap_scriptByOwner hI (Quintessence.C44.Acc.a0_kmap hg)⟩

theorem kmapC_noGrantedGuard_A0C :
    ∃ θ σ₀, instantiateL L0C mrC genesis Quintessence.C44.Acc.KMap Quintessence.C411.Alloc0C = some (θ, σ₀) ∧
      NoGrantedGuard (Quintessence.C44.Acc.KMap.VKθ θ) σ₀ :=
  kmapC_noGrantedGuard Quintessence.C411.admAllocC_A0C

end Quintessence.C412.ThNV
