import Quintessence.C5.ThGOp
import Quintessence.C5.Frozen
import Quintessence.C43.Phase2.ThNV

/-!
# RC-19 (Th-NV, G1a core, MC-T11(ii), ν = strict) on C-5's machine

Status: **Machine-checked** (phase 6) for the core statement; the up-to-veto owner variant and
non-vacuity (a `RegF` template satisfying `AccK5` on C-5's machine) are **open**. Spec:
`foundations/candidates/C-5.4.md` §1 (k) ("the Lean reduction must be rebuilt on the new machine"),
§3.3 RC-19. C-4.12 originals: `C412/TmplThNV.lean` (`TrajL`, `trajL_kreach`, `thnv_alphaRL`,
`thnv_trajRL`, `invoke_veto_neL`, `noGrantedGuard_invokeL`, `not_vetoByGrantL`,
`thnv_traj_existsRL`, `thnv_coreRL`), on C-4.12's `RegF f` spec (`C43/Phase2/ThNV.lean`).

* `Traj5` — a trajectory of successful `τ(step)[θ]` invocations (any principal, any witnesses, the
  allocator's own choice);
* `thnv_alpha5` — along a trajectory, α's register holds `f^t(0)` (A0 init, A2);
* `thnv_traj5` — the decoded observer `get` answers `f^t(0)` (A4);
* `thnv_traj_exists5` — trajectories of every length exist (A3, `Adm5`; for up-to-veto, X7's
  no-granted-guard conclusion at σ₀);
* **`thnv_core5`** — **MC-T11(ii) on C-5's machine, any logic**, over FS-0's class `Adm5`, every τ,
  κ, Γ, ν = strict; `thnv_core5_L5E` (L₅/E₅).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds Mode SELF)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec SEq Outcome prinOK Kap Nu RegF RegOp RegOb REGR orbI
  regOps regObs iter setEq_single)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- A trajectory of successful `τ(o)[θ]` invocations from σ₀, no arguments (C-4.12 `TrajL`). -/
inductive Traj5 (L : Logic5 Fm Qm) {S : Spec} (K : TmplOp5 Fm Qm S) (θ : Theta5) (A : Alloc5 Fm Qm)
    (o : S.Op) (σ₀ : State Fm Qm) : Nat → State Fm Qm → Prop
  | zero : Traj5 L K θ A o σ₀ 0 σ₀
  | succ {t : Nat} {σ σ' : State Fm Qm} {p : Nat} {w : List (Nat × List Val)} {Z : List (Nat × List Val × Nat)}
      {outs : List (List (List Val))} : Traj5 L K θ A o σ₀ t σ →
      invoke L σ p (K.tau θ o) (K.inp o []) w (A.inv σ p (K.tau θ o) (K.inp o []) w) = .ok σ' Z outs →
      Traj5 L K θ A o σ₀ (t + 1) σ'

/-- A trajectory is K-reachable in the frozen run class. -/
theorem traj5_kreach {L : Logic5 Fm Qm} {S : Spec} {K : TmplOp5 Fm Qm S} {θ : Theta5} {A : Alloc5 Fm Qm}
    {o : S.Op} {σ₀ : State Fm Qm} {t : Nat} {σ : State Fm Qm} (h : Traj5 L K θ A o σ₀ t σ) :
    KReach5 L A (frozen5 A θ) σ₀ σ := by
  induction h with
  | zero => exact .refl
  | @succ t σ σ' p w Z outs _ hI ih =>
    exact .step (κ := .inv p (K.tau θ o) (K.inp o []) w) (outs := outs) (ms := Z.map (fun e => e.2.2)) ih trivial
      (by simp [runC5, hI])

section RegF
variable {L : Logic5 Fm Qm} {RF : RenFam L} {f : Int → Int} {τ : Mode} {Γ : State Fm Qm}
  {K : TmplOp5 Fm Qm (RegF f)} {A : Alloc5 Fm Qm} {θ : Theta5} {σ₀ : State Fm Qm} {ν : Nu}

theorem thnv_alpha5 (h0 : K.A0_5 θ Γ σ₀ τ ν)
    (h2 : K.A2_5 L θ A (frozen5 A θ) (KReach5 L A (frozen5 A θ) σ₀)) :
    ∀ t σ, Traj5 L K θ A RegOp.step σ₀ t σ → ∀ x, x ∈ K.alpha θ σ REGR ↔ x = [.int (orbI f t)] := by
  intro t σ hT
  induction hT with
  | zero =>
    obtain ⟨π, _, _, hi⟩ := h0.init
    intro x; rw [hi REGR x]
    simp [SSt.ren, RegF, renLL, Val.ren, orbI, REGR, iter]
  | @succ t σ σ' p w Z outs hT' hI ih =>
    have hR : KReach5 L A (frozen5 A θ) σ₀ σ := traj5_kreach hT'
    have hrun : runC5 L A σ (.inv p (K.tau θ RegOp.step) (K.inp RegOp.step []) w) =
        some (σ', outs, Z.map (fun e => e.2.2)) := by simp [runC5, hI]
    have hA2 := h2 σ hR (.inv p (K.tau θ RegOp.step) (K.inp RegOp.step []) w) σ' outs _ trivial hrun
    have hrz := hA2.2.2 RegOp.step [] ⟨p, w, rfl⟩
    obtain ⟨_, s', ret, hop, hseq, _⟩ := hA2.2.1 RegOp.step [] hrz
    obtain ⟨_, hv⟩ := hop
    obtain ⟨s'', hout, hmem, _⟩ := hv _ ih
    cases hout
    intro x
    rw [← hseq REGR x, hmem x]
    rfl

theorem thnv_traj5 (h0 : K.A0_5 θ Γ σ₀ τ ν)
    (h2 : K.A2_5 L θ A (frozen5 A θ) (KReach5 L A (frozen5 A θ) σ₀))
    (h4 : A4_5 L K.toTmpl5 θ (KReach5 L A (frozen5 A θ) σ₀)) :
    ∀ t σ, Traj5 L K θ A RegOp.step σ₀ t σ →
      OutEq ((K.decQ RegOb.get).runQ (L.evalQ (K.Q θ RegOb.get) (progS σ.F (K.VK θ))
        (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  intro t σ hT
  have hα := thnv_alpha5 h0 h2 t σ hT
  have h := h4 σ (traj5_kreach hT) RegOb.get [] rfl (by simp)
  have hobs : (RegF f).obs RegOb.get (K.alpha θ σ) [] = .val (.int (orbI f t)) := by
    simp only [RegF, regObs, setEq_single hα]
  rw [hobs] at h; exact h

end RegF

/-- `invoke` reports `veto(B, V)` only with `B ∪ V ≠ ∅` (every logic). -/
theorem invoke_veto_ne5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {B V : List Nat}
    (h : invoke L σ p o args w zf = .veto B V) : B ≠ [] ∨ V ≠ [] := by
  cases hop : findOp σ.F o with
  | none => unfold invoke at h; rw [hop] at h; cases h
  | some code =>
    rw [invoke_core L code p o args w zf σ hop] at h
    unfold core9 at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h
    · rename_i hBV
      injection h with h1 h2
      subst h1 h2
      exact hBV
    · cases h

/-- No foreign guard under a grant naming `V_K` (C-4.12 `NoGrantedGuard`). -/
def NoGrantedGuard5 (VK : List Nat) (σ : State Fm Qm) : Prop :=
  ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → g ≠ SELF →
    ∀ a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ.F → ∀ h ∈ H, h ∉ VK

theorem noGrantedGuard_invoke5 {L : Logic5 Fm Qm} {VK : List Nat} {σ σ' : State Fm Qm} {p o : Nat}
    {args : List AVal} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) (hN : NoGrantedGuard5 VK σ) : NoGrantedGuard5 VK σ' := by
  intro c q g κ hc hg a b H k b0 b1 rev hgr
  exact hN c q g κ ((G.invoke_nonuser h rfl).1 hc) hg a b H k b0 b1 rev ((G.invoke_nonuser h rfl).1 hgr)

theorem noGrantedGuard_traj5 {L : Logic5 Fm Qm} {S : Spec} {K : TmplOp5 Fm Qm S} {θ : Theta5}
    {A : Alloc5 Fm Qm} {o : S.Op} {σ₀ : State Fm Qm} {t : Nat} {σ : State Fm Qm}
    (hT : Traj5 L K θ A o σ₀ t σ) (h0 : NoGrantedGuard5 (K.VK θ) σ₀) : NoGrantedGuard5 (K.VK θ) σ := by
  induction hT with
  | zero => exact h0
  | succ _ hI ih => exact noGrantedGuard_invoke5 hI ih

theorem not_vetoByGrant5 {L : Logic5 Fm Qm} {S : Spec} {K : TmplOp5 Fm Qm S} {θ : Theta5} {σ : State Fm Qm}
    {p o : Nat} {args : List AVal} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (hN : NoGrantedGuard5 (K.VK θ) σ) : ¬ K.vetoByGrant θ σ (invoke L σ p o args w zf) := by
  rintro ⟨B, V, hr, hall⟩
  have hne := invoke_veto_ne5 hr
  obtain ⟨c, hc⟩ : ∃ c, c ∈ B ++ V := by
    rcases hne with hB | hV
    · obtain ⟨c, _, rfl⟩ := List.exists_cons_of_ne_nil hB; exact ⟨c, by simp⟩
    · obtain ⟨c, _, rfl⟩ := List.exists_cons_of_ne_nil hV; exact ⟨c, by simp⟩
  obtain ⟨q, g, κ, hg, hgs, a, b, H, k, b0, b1, rev, hgr, h, hH, hV⟩ := hall c hc
  exact hN c q g κ hg hgs a b H k b0 b1 rev hgr h hH hV

/-- Trajectories of every length exist (C-4.12 `thnv_traj_existsRL`). -/
theorem thnv_traj_exists5 {L : Logic5 Fm Qm} {RF : RenFam L} {f : Int → Int} {τ : Mode} {Γ : State Fm Qm}
    {K : TmplOp5 Fm Qm (RegF f)} {A : Alloc5 Fm Qm}
    (hA : ∀ σ p o args w, invoke L σ p o args w (A.inv σ p o args w) ≠ .inadmissible)
    {θ : Theta5} {σ₀ : State Fm Qm} {ν : Nu} (h0 : K.A0_5 θ Γ σ₀ τ ν)
    (h2 : K.A2_5 L θ A (frozen5 A θ) (KReach5 L A (frozen5 A θ) σ₀))
    (h3 : K.A3_5 L θ ν (KReach5 L A (frozen5 A θ) σ₀))
    (hX7 : ν = .upToVeto → NoGrantedGuard5 (K.VK θ) σ₀) :
    ∀ t, ∃ σ, Traj5 L K θ A RegOp.step σ₀ t σ := by
  intro t
  induction t with
  | zero => exact ⟨σ₀, .zero⟩
  | succ t ih =>
    obtain ⟨σ, hT⟩ := ih
    have hα := thnv_alpha5 h0 h2 t σ hT
    have hen : ∃ s' ret, (RegF f).ops RegOp.step (K.alpha θ σ) [] (.ok s' ret) := by
      refine ⟨fun r => if r = REGR then [[.int (f (orbI f t))]] else K.alpha θ σ r, .unit, rfl, ?_⟩
      intro v hv
      have hvv : v = orbI f t := by
        have := (hv [.int (orbI f t)]).1 ((hα _).2 rfl)
        simp at this; exact this.symm
      subst hvv
      refine ⟨_, rfl, fun x => by simp [REGR], fun r hr => by simp [hr]; exact SetEq.refl _⟩
    have := (h3 σ (traj5_kreach hT) RegOp.step [] rfl (by simp)).1 hen 0 trivial
      (A.inv σ 0 (K.tau θ RegOp.step) (K.inp RegOp.step []) (K.WK θ σ RegOp.step []))
    rcases this with ⟨σ', Z, outs, hI⟩ | hbad | ⟨hν, hv⟩
    · exact ⟨σ', .succ hT hI⟩
    · exact absurd hbad (hA _ _ _ _ _)
    · exact absurd hv (not_vetoByGrant5 (noGrantedGuard_traj5 hT (hX7 hν)))

/-- **MC-T11(ii) (Th-NV core, G1a) on C-5's machine, any logic** (C-4.12 `thnv_coreRL`): if `RegF f`
is accommodated (FS-14 body `AccK5`, frozen run class, FS-0's class, ν = strict), then for every
allocator of the class the installed template's observer, along every trajectory of `t` steps,
answers `f^t(0)`, and trajectories of every length exist. -/
theorem thnv_core5 {L : Logic5 Fm Qm} {RF : RenFam L} {f : Int → Int} {τ : Mode} {κ : Kap} {Γ : State Fm Qm}
    (hacc : ∃ K : TmplOp5 Fm Qm (RegF f), AccK5 L RF (Adm5 L) frozen5 τ κ .strict Γ K)
    {A : Alloc5 Fm Qm} (hA : Adm5 L A) :
    ∃ (K : TmplOp5 Fm Qm (RegF f)) (θ : Theta5) (σ₀ : State Fm Qm), instantiate5 L Γ K.toTmpl5 A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj5 L K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj5 L K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (L.evalQ (K.Q θ RegOb.get) (progS σ.F (K.VK θ))
          (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K, hK⟩ := hacc
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hK A hA
  exact ⟨K, θ, σ₀, hI, thnv_traj_exists5 (RF := RF) hA.2 h0 h2 h3 (fun h => by cases h), thnv_traj5 h0 h2 h4⟩

/-- **MC-T11(ii) on L₅ with E₅, every `H`** (RC-19). -/
theorem thnv_core5_L5E (H : Str → Str) {f : Int → Int} {τ : Mode} {κ : Kap} {Γ : State Formula Query}
    (hacc : ∃ K : TmplOp5 Formula Query (RegF f),
      AccK5 (L5 H (cost5 H)) (rfL5E H) (Adm5 (L5 H (cost5 H))) frozen5 τ κ .strict Γ K)
    {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A) :
    ∃ (K : TmplOp5 Formula Query (RegF f)) (θ : Theta5) (σ₀ : State Formula Query),
      instantiate5 (L5 H (cost5 H)) Γ K.toTmpl5 A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj5 (L5 H (cost5 H)) K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj5 (L5 H (cost5 H)) K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ H (K.Q θ RegOb.get) (progS σ.F (K.VK θ))
          (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) :=
  thnv_core5 hacc hA

end Quintessence.C5
