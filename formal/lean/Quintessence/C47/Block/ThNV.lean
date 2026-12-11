import Quintessence.C47.Block.AccHAcc
import Quintessence.C43.Phase2.ThNV

/-!
# MC-T11 (Th-NV) on Model-C4.5, with `Inv_RegF` restored (F-019)

Status: **Machine-checked**, for ν = strict (C-4.7 §4.3 item 13, row S-REGF, B-T11).
The ν = up-to-veto half (`honest_traj_no_foreign_guard`) stays **open**.

* **`acc_inv_weaken`** (row S-REGF's alternative): if a template accommodates S, the
  same template accommodates S with any sub-list of its invariants (`Spec.withInv`),
  on Model-C4.5's `AccR` (any `mr`, τ, κ, ν, Γ). `Inv_S` occurs in FS-14 only
  positively: in A1(ii) (`Σ_S`) and in T2 (one constraint per invariant).
* **`RegFI f`**: §3.5's `RegF f` with `Inv_RegF` restored as three L₀ sentences
  (`invRegF`); `RegF f` (F-011, `Inv = []`) is `(RegFI f).withInv []`. Vectors:
  `invRegF_init` (the three sentences hold on `{Reg(0)}`), `invRegF_two`,
  `invRegF_neg`, `invRegF_empty` (each sentence is violated by a structure it should
  exclude).
* **`thnv_coreR`**: MC-T11 (ii) on Model-C4.5 (`AccR mrun5`, every τ, κ, Γ, ν = strict):
  for every admissible allocator, trajectories of admitted `τ(step)` invocations of
  every length exist, and along every trajectory (any principals, any admitted
  witnesses) the `Q_get` answer at step `t` decodes to `orb_f(t)`.
* **`thnv_regFI`**, **`thnv_regFI_H`**: the same with §3.5's `Inv_RegF`, for Lean's
  state-based relation and for FS-14's history relation (`accH_acc`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C47.Block

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C45
open Quintessence.C45.Acc

/-! ## `acc_inv_weaken` -/

/-- S with its invariant list replaced by `J`. -/
def Spec.withInv (S : P2.Spec) (J : List Formula) : P2.Spec := { S with inv := J }

/-- A template for S read as a template for `S.withInv J` (no field depends on `Inv`). -/
def Tmpl.castInv {S : P2.Spec} (K : Tmpl S) (J : List Formula) : Tmpl (Spec.withInv S J) where
  pK := K.pK
  script := K.script
  slots := K.slots
  VK := K.VK
  tau := K.tau
  inp := K.inp
  inpQ := K.inpQ
  rz := K.rz
  WK := K.WK
  Q := K.Q
  decQ := K.decQ
  decO := K.decO
  alpha := K.alpha
  lam := K.lam
  LamW := K.LamW
  eta := K.eta
  entCol := K.entCol

theorem sigma_withInv {S : P2.Spec} {J : List Formula} (hJ : ∀ I ∈ J, I ∈ S.inv) {s : SSt}
    (hs : S.Sigma s) : (Spec.withInv S J).Sigma s :=
  ⟨hs.1, hs.2.1, fun I hI => hs.2.2 I (hJ I hI)⟩

/-- **`acc_inv_weaken`** (Model-C4.5 `AccR`, every `mr`, τ, κ, ν, Γ). -/
theorem acc_inv_weaken {mr : MRun} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec}
    {J : List Formula} (hJ : ∀ I ∈ J, I ∈ S.inv) :
    AccR mr τ κ ν Γ S → AccR mr τ κ ν Γ (Spec.withInv S J) := by
  rintro ⟨K, hK⟩
  refine ⟨Tmpl.castInv K J, fun A hA => ?_⟩
  obtain ⟨θ, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK A hA
  refine ⟨θ, σ₀, h1, ⟨h2.init, h2.vk, h2.seals, h2.strictG⟩,
    ⟨h3.local_, fun σ hσ => sigma_withInv hJ (h3.defined σ hσ), h3.equiv, h3.ents⟩,
    h4, h5, h6, h7, fun hk => ⟨⟨(h8 hk).1.inj, (h8 hk).1.sub, (h8 hk).1.rel, (h8 hk).1.ent, (h8 hk).1.entNeeded⟩,
      fun I hI => (h8 hk).2 I (hJ I hI)⟩, h9, h10⟩

/-- `acc_inv_weaken` for FS-14's history relation. -/
theorem accHR_inv_weaken {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec}
    {J : List Formula} (hJ : ∀ I ∈ J, I ∈ S.inv) :
    AccHR τ κ ν Γ S → AccHR τ κ ν Γ (Spec.withInv S J) :=
  fun h => acc_alloc_history (acc_inv_weaken hJ (accH_acc h))

/-! ## `RegF f` with §3.5's `Inv_RegF` -/

/-- `∃v. Reg(v)`. -/
def invReg1 : Formula := .ex 0 .int (.rel (.pre REGR) [.var 0])
/-- `∀v v′. (Reg(v) ∧ Reg(v′)) → v = v′`. -/
def invReg2 : Formula :=
  .all 0 .int (.all 1 .int (.disj (.neg (.conj (.rel (.pre REGR) [.var 0]) (.rel (.pre REGR) [.var 1])))
    (.eq (.var 0) (.var 1))))
/-- `∀v. Reg(v) → ¬(v < 0)`. -/
def invReg3 : Formula :=
  .all 0 .int (.disj (.neg (.rel (.pre REGR) [.var 0])) (.neg (.lt (.var 0) (.const (.int 0)))))

/-- §3.5 `Inv_RegF`. -/
def invRegF : List Formula := [invReg1, invReg2, invReg3]

/-- **§3.5 `RegF f` with `Inv_RegF`.** -/
def RegFI (f : Int → Int) : P2.Spec := { RegF f with inv := invRegF }

theorem regF_eq (f : Int → Int) : Spec.withInv (RegFI f) [] = RegF f := rfl

def sReg (vs : List Int) : SSt := fun r => if r = REGR then vs.map (fun v => [.int v]) else []

/-- `Inv_RegF` holds on `init = {Reg(0)}`. -/
theorem invRegF_init : ∀ I ∈ invRegF, holdsS I (sReg [0]) = true := by
  intro I hI
  simp only [invRegF, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl <;> decide

/-- `∃v. Reg(v)` excludes `∅`. -/
theorem invRegF_empty : holdsS invReg1 (sReg []) = false := by decide
/-- uniqueness excludes `{Reg(0), Reg(1)}`. -/
theorem invRegF_two : holdsS invReg2 (sReg [0, 1]) = false := by decide
/-- non-negativity excludes `{Reg(−1)}`. -/
theorem invRegF_neg : holdsS invReg3 (sReg [-1]) = false := by decide

/-! ## Th-NV on Model-C4.5 (`AccR`, every τ) -/

theorem traj_kreachR {S : P2.Spec} {K : Tmpl S} {θ : Theta} {A : Allocator} {o : S.Op} {σ₀ : St}
    {τ : Mode} {t : Nat} {σ : St} (h : Traj K θ A o σ₀ t σ) :
    KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀ σ := by
  induction h with
  | zero => exact .refl
  | @succ t σ σ' p w Z outs _ hI ih =>
    exact .step (κ := .inv p (K.inst θ (K.tau o)) (K.inp o []) w) (outs := outs) ih trivial (by simp [runC, hI])

theorem thnv_alphaR {f : Int → Int} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)} {A : Allocator}
    {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2R K θ mrun5 A τ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀)) :
    ∀ t σ, Traj K θ A RegOp.step σ₀ t σ → ∀ x, x ∈ K.alpha θ σ REGR ↔ x = [.int (orbI f t)] := by
  intro t σ hT
  induction hT with
  | zero =>
    obtain ⟨π, _, hi⟩ := h0.init
    intro x; rw [hi REGR x]
    simp [SSt.ren, RegF, renLL, Val.ren, orbI, REGR, iter]
  | @succ t σ σ' p w Z outs hT' hI ih =>
    have hR : KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀ σ := traj_kreachR hT'
    have hrun : runC mrun5 A σ (.inv p (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) w) =
        some (σ', outs) := by simp [runC, hI]
    have hA2 := h2 σ hR (.inv p (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) w) σ' outs trivial hrun
    have hrz := hA2.2.2 RegOp.step [] ⟨p, w, rfl⟩
    obtain ⟨_, s', ret, hop, hseq, _⟩ := hA2.2.1 RegOp.step [] hrz
    obtain ⟨_, hv⟩ := hop
    obtain ⟨s'', hout, hmem, _⟩ := hv _ ih
    cases hout
    intro x
    rw [← hseq REGR x, hmem x]
    rfl

theorem thnv_trajR {f : Int → Int} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)} {A : Allocator}
    {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2R K θ mrun5 A τ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀))
    (h4 : A4 K θ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀)) :
    ∀ t σ, Traj K θ A RegOp.step σ₀ t σ →
      OutEq ((K.decQ RegOb.get).runQ (evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
        (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  intro t σ hT
  have hα := thnv_alphaR h0 h2 t σ hT
  have h := h4 σ (traj_kreachR hT) RegOb.get [] rfl (by simp [argIds])
  have hobs : (RegF f).obs RegOb.get (K.alpha θ σ) [] = .val (.int (orbI f t)) := by
    simp only [RegF, regObs, setEq_single hα]
  rw [hobs] at h; exact h

theorem thnv_traj_existsR {f : Int → Int} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)}
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2R K θ mrun5 A τ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀))
    (h3 : A3 K θ .strict (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀)) :
    ∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ := by
  intro t
  induction t with
  | zero => exact ⟨σ₀, .zero⟩
  | succ t ih =>
    obtain ⟨σ, hT⟩ := ih
    have hα := thnv_alphaR h0 h2 t σ hT
    have hen : ∃ s' ret, (RegF f).ops RegOp.step (K.alpha θ σ) [] (.ok s' ret) := by
      refine ⟨fun r => if r = REGR then [[.int (f (orbI f t))]] else K.alpha θ σ r, .unit, rfl, ?_⟩
      intro v hv
      have hvv : v = orbI f t := by
        have := (hv [.int (orbI f t)]).1 ((hα _).2 rfl)
        simp at this; exact this.symm
      subst hvv
      refine ⟨_, rfl, fun x => by simp [REGR], fun r hr => by simp [hr]; exact SetEq.refl _⟩
    have := (h3 σ (traj_kreachR hT) RegOp.step [] rfl (by simp [argIds])).1 hen 0 trivial
      (A.inv σ 0 (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) (K.WK θ σ RegOp.step []))
    rcases this with ⟨σ', Z, outs, hI⟩ | hbad | ⟨hν, _⟩
    · exact ⟨σ', .succ hT hI⟩
    · exact absurd hbad (hA.2 _ _ _ _ _)
    · cases hν

/-- **MC-T11 (ii) on Model-C4.5** (`AccR mrun5`, every τ, κ, Γ; ν = strict;
F-011's `RegF f` with `Inv = []`). -/
theorem thnv_coreR {f : Int → Int} {τ : Mode} {κ : Kap} {Γ : St}
    (hacc : AccR mrun5 τ κ .strict Γ (RegF f)) {A : Allocator} (hA : AdmAlloc A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiate mrun5 Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K, hK⟩ := hacc
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hK A hA
  exact ⟨K, θ, σ₀, hI, thnv_traj_existsR hA h0 h2 h3, thnv_trajR h0 h2 h4⟩

/-- **MC-T11 (ii) with §3.5's `Inv_RegF`** (Model-C4.5, Lean's state-based relation;
every τ, κ, Γ; ν = strict). The template is the one that accommodates `RegFI f`, read
through `acc_inv_weaken`. -/
theorem thnv_regFI {f : Int → Int} {τ : Mode} {κ : Kap} {Γ : St}
    (hacc : AccR mrun5 τ κ .strict Γ (RegFI f)) {A : Allocator} (hA : AdmAlloc A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiate mrun5 Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) :=
  thnv_coreR (acc_inv_weaken (J := []) (fun I hI => by cases hI) hacc) hA

/-- **MC-T11 (ii) for FS-14's relation** (history allocators), with `Inv_RegF`. -/
theorem thnv_regFI_H {f : Int → Int} {τ : Mode} {κ : Kap} {Γ : St}
    (hacc : AccHR τ κ .strict Γ (RegFI f)) {A : Allocator} (hA : AdmAlloc A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiate mrun5 Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) :=
  thnv_regFI (accH_acc hacc) hA

/-! ## ν = up-to-veto: the honest-trajectory half of `honest_traj_no_foreign_guard` -/

/-- `invoke` reports `veto(B, V)` only with `B ∪ V ≠ ∅`. -/
theorem invoke_veto_ne {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {B V : List Nat} (h : invoke L0 σ p o args w zf = .veto B V) :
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

/-- No guard under a grant whose `H` meets `V_K` (X7's conclusion, as a predicate). -/
def NoGrantedGuard (VK : List Nat) (σ : St) : Prop :=
  ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → g ≠ SELF →
    ∀ a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ.F → ∀ h ∈ H, h ∉ VK

/-- Admitted invocations change no non-user fact, so they preserve `NoGrantedGuard`
(any principal, any witnesses, any choice). -/
theorem noGrantedGuard_invoke {VK : List Nat} {σ σ' : St} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0 σ p o args w zf = .ok σ' Z outs)
    (hN : NoGrantedGuard VK σ) : NoGrantedGuard VK σ' := by
  intro c q g κ hc hg a b H k b0 b1 rev hgr
  have e := C45.inv_meta.2.2 σ σ' p o args w zf Z outs h
  exact hN c q g κ ((e (.guard c q g κ) rfl).1 hc) hg a b H k b0 b1 rev ((e (.grant g a b H k b0 b1 rev) rfl).1 hgr)

theorem noGrantedGuard_traj {S : P2.Spec} {K : Tmpl S} {θ : Theta} {A : Allocator} {o : S.Op} {σ₀ : St}
    {t : Nat} {σ : St} (hT : Traj K θ A o σ₀ t σ) (h0 : NoGrantedGuard (K.VKθ θ) σ₀) :
    NoGrantedGuard (K.VKθ θ) σ := by
  induction hT with
  | zero => exact h0
  | succ _ hI ih => exact noGrantedGuard_invoke hI ih

/-- Where no granted guard meets `V_K`, no result is `vetoByGrant`. -/
theorem not_vetoByGrant {S : P2.Spec} {K : Tmpl S} {θ : Theta} {σ : St} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (hN : NoGrantedGuard (K.VKθ θ) σ) :
    ¬ K.vetoByGrant θ σ (invoke L0 σ p o args w zf) := by
  rintro ⟨B, V, hr, hall⟩
  have hne := invoke_veto_ne hr
  obtain ⟨c, hc⟩ : ∃ c, c ∈ B ++ V := by
    rcases hne with hB | hV
    · obtain ⟨c, _, rfl⟩ := List.exists_cons_of_ne_nil hB; exact ⟨c, by simp⟩
    · obtain ⟨c, _, rfl⟩ := List.exists_cons_of_ne_nil hV; exact ⟨c, by simp⟩
  obtain ⟨q, g, κ, hg, hgs, a, b, H, k, b0, b1, rev, hgr, h, hH, hV⟩ := hall c hc
  exact hN c q g κ hg hgs a b H k b0 b1 rev hgr h hH hV

/-- **Trajectories exist for ν = up-to-veto**, given X7's conclusion at σ₀(A)
(`NoGrantedGuard (V_K[θ]) σ₀`): honest invocations change no meta fact, so no
granted guard over `V_K` ever appears along the trajectory, and A3's up-to-veto
escape never applies. -/
theorem thnv_traj_exists_utv {f : Int → Int} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)}
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2R K θ mrun5 A τ (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀))
    (h3 : A3 K θ ν (KReachR mrun5 A τ K.pK (K.VKθ θ) σ₀)) (hX7 : NoGrantedGuard (K.VKθ θ) σ₀) :
    ∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ := by
  intro t
  induction t with
  | zero => exact ⟨σ₀, .zero⟩
  | succ t ih =>
    obtain ⟨σ, hT⟩ := ih
    have hα := thnv_alphaR h0 h2 t σ hT
    have hen : ∃ s' ret, (RegF f).ops RegOp.step (K.alpha θ σ) [] (.ok s' ret) := by
      refine ⟨fun r => if r = REGR then [[.int (f (orbI f t))]] else K.alpha θ σ r, .unit, rfl, ?_⟩
      intro v hv
      have hvv : v = orbI f t := by
        have := (hv [.int (orbI f t)]).1 ((hα _).2 rfl)
        simp at this; exact this.symm
      subst hvv
      refine ⟨_, rfl, fun x => by simp [REGR], fun r hr => by simp [hr]; exact SetEq.refl _⟩
    have := (h3 σ (traj_kreachR hT) RegOp.step [] rfl (by simp [argIds])).1 hen 0 trivial
      (A.inv σ 0 (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) (K.WK θ σ RegOp.step []))
    rcases this with ⟨σ', Z, outs, hI⟩ | hbad | ⟨_, hv⟩
    · exact ⟨σ', .succ hT hI⟩
    · exact absurd hbad (hA.2 _ _ _ _ _)
    · exact absurd hv (not_vetoByGrant (noGrantedGuard_traj hT hX7))

/-- **MC-T11 (ii) for every ν**, on Model-C4.5, with `Inv_RegF`, conditional on X7's
conclusion at σ₀(A) for ν = up-to-veto (for ν = strict use `thnv_regFI`). -/
theorem thnv_regFI_utv {f : Int → Int} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St}
    (hacc : AccR mrun5 τ κ ν Γ (RegFI f)) {A : Allocator} (hA : AdmAlloc A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiate mrun5 Γ K A = some (θ, σ₀) ∧
      (NoGrantedGuard (K.VKθ θ) σ₀ → ∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K, hK⟩ := acc_inv_weaken (J := []) (fun I hI => by cases hI) hacc
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hK A hA
  exact ⟨K, θ, σ₀, hI, fun hX => thnv_traj_exists_utv hA h0 h2 h3 hX, thnv_trajR h0 h2 h4⟩

end Quintessence.C47.Block
