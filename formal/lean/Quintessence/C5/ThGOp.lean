import Quintessence.C5.ThGA

/-!
# RC-20 (Th-G): FS-14 A0–A3, A5, T1 on C-5's machine; Th-G operation half over FS-0's class

Status: **Machine-checked** (phase 6). Spec: `foundations/candidates/C-5.4.md` FS-14 (A0–A5, T1),
FS-15 G1b, §3.3 RC-20. C-4.12 originals: `C43/Phase2/Framework.lean` (`A0`, `A1`, `A2`, `A3`, `A5`,
`T1`), `C49/MachineL.lean` (`A2RL`, `A3L`, `A5RL`), `C413/ThGE.lean` (`AccKE`, `thG_op_okGE`,
`thG_op_okEE`), `C44/Accommodation2/ThGOp.lean` (`Dec.runO_ren`, `SEq.ren'`).

* `TmplOp5` — `Tmpl5` plus the operation side of an FS-11 template: `p_K`, `τ(o)[θ]`, `in_o`
  (M-in, `Rel` values allowed), `W_K`, the realisation map `rz`, `dec_o`, the label maps
  `λ`/`Λ_W`, `V_S`, η.
* `A0_5`, `A1_5`, `A2_5`, `A3_5`, `A5_5`, `T1_5` — FS-14's conditions over C-5's `runC5`/`invoke`;
  `AccK5` — the per-template body over an allocator class (`τ`, `κ`, `ν`), with projections
  `AccK5.toObs` (to `AccObsA5`, so the observer theorems of `ThGA` apply).
* **`thG_op5`** (generic logic) / **`thG_op5_L5E`** — **Th-G operation half** (MC-T10b′(i); C-4.12
  `thG_op_okEE`): over FS-0's class `Adm5`, frozen run class, `ν = strict`, if `o` has an `ok`
  outcome at `(α(θ, σ), arg)`, then realised outcomes `ok(s₁, r₁)` at `(α(θ, σ), arg)` and
  `ok(s₂, r₂)` at `(α(π∘θ, π·σ), π·arg)` exist with `s₂ ≡ π·s₁`, `r₂ ≡ π·r₁`. No conjugate-allocator
  hypothesis (`LInv.adm5_conj`).

**Not modelled:** T2 (`Inv_S` is a list of C-4.12 L0 formulas, translated along η and checked
against a constraint of the logic; stating it for a generic `Logic5` needs an embedding of `Inv_S`
into `Fm`) and A1(ii) (`Σ_S` membership). Neither is read by Th-G.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds Mode SELF Kind)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec SEq Outcome prinOK Kap Nu)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem Dec.runO_ren5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (d : Dec) (outs : List (List (List Val))) :
    d.runO (outs.map (renLL π)) = SOut.ren π (d.runO outs) := by
  unfold Dec.runO
  rw [show C43.P2.DV.rels (outs.map (renLL π)) = Quintessence.C44.ThG.DV.ren π (.rels outs) from rfl,
    Quintessence.C44.ThG.Dec.run_ren hπ]
  cases d.run (.rels outs) <;> rfl

theorem SEq.ren5 (π : Nat → Nat) {a b : SSt} (h : SEq a b) : SEq (SSt.ren π a) (SSt.ren π b) :=
  fun r => SetEq.map _ (h r)

/-- An FS-11 template on C-5's machine: the observer part (`Tmpl5`) and the operation part. -/
structure TmplOp5 (Fm Qm : Type) (S : Spec) extends Tmpl5 Fm Qm S where
  pK : Nat
  /-- `τ(o)[θ]`: the program Ident of operation `o` (instantiated by θ) -/
  tau : Theta5 → S.Op → Nat
  /-- M-in `in_o` (`Rel` values allowed) -/
  inp : S.Op → List Val → List AVal
  /-- the witness list `W_K` -/
  WK : Theta5 → State Fm Qm → S.Op → List Val → List (Nat × List Val)
  /-- the realisation map: which spec operation a commit realises (if any) -/
  rz : Theta5 → State Fm Qm → Commit5 Fm Qm → Option (S.Op × List Val)
  decO : S.Op → Dec
  /-- the label map `λ_o(ℓ)` and the witness labels `Λ_W` -/
  lam : S.Op → Nat → Res Fm Qm → Prop
  LamW : Res Fm Qm → Prop
  VS : Theta5 → List Nat
  /-- η: τ_S relation ↦ head (instantiated by θ) -/
  eta : Theta5 → Nat → Nat

namespace TmplOp5
variable {S : Spec} (K : TmplOp5 Fm Qm S)

/-- "κ is an invocation of `τ(o)[θ]` on `in(arg)`". -/
def IsTau (θ : Theta5) (κ : Commit5 Fm Qm) (o : S.Op) (arg : List Val) : Prop :=
  ∃ p w, κ = .inv p (K.tau θ o) (K.inp o arg) w

/-- A3(c): every member of `B ∪ V` is a guard under a grant whose `H` meets `V_K`. -/
def vetoByGrant (θ : Theta5) (σ : State Fm Qm) (r : Res Fm Qm) : Prop :=
  ∃ B V, r = .veto B V ∧ ∀ c ∈ B ++ V, ∃ q g κ, Fact.guard c q g κ ∈ σ.F ∧ g ≠ SELF ∧
    ∃ a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ.F ∧ ∃ h ∈ H, h ∈ K.VK θ

/-- **A0 Installation** (ii)–(v). -/
structure A0_5 (θ : Theta5) (Γ σ₀ : State Fm Qm) (τ : Mode) (ν : Nu) : Prop where
  init : ∃ π : Nat → Nat, (∀ a b, π a = π b → a = b) ∧ (∀ b, ∃ a, π a = b) ∧
    SEq (K.alpha θ σ₀) (SSt.ren π S.init)
  vk : ∀ h ∈ K.VK θ, (∃ s, Fact.rel h K.pK τ s ∈ σ₀.F) ∧ h ∈ σ₀.alloc ∧ h ∉ Γ.alloc
  seals : ∀ h ∈ K.VK θ, ∀ o, Fact.seal h o ∈ σ₀.F → o ∉ Γ.alloc ∧ ∃ q c, Fact.op o q c ∈ σ₀.F
  strictG : ν = .strict → ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ₀.F →
    ∀ h ∈ H, h ∉ K.VK θ

/-- **A1 Abstraction** (i), (iii), (iv). -/
structure A1_5 {L : Logic5 Fm Qm} (RF : RenFam L) (θ : Theta5) (Γ : State Fm Qm)
    (reach : State Fm Qm → Prop) : Prop where
  local_ : ∀ σ σ' : State Fm Qm, (∀ h ∈ K.VK θ, SetEq (rows σ.F h) (rows σ'.F h)) →
    SEq (K.alpha θ σ) (K.alpha θ σ')
  equiv : A1e5 RF Γ K.toTmpl5 θ
  ents : ∀ σ, reach σ → ∀ e ∈ S.ents (K.alpha θ σ),
    (∃ h ∈ K.VK θ, ∃ vs ∈ rows σ.F h, Val.id e ∈ vs) ∧ relOf σ.F e = none

/-- **A2 Soundness against non-cooperation.** -/
def A2_5 (L : Logic5 Fm Qm) (θ : Theta5) (A : Alloc5 Fm Qm) (allowed : State Fm Qm → Commit5 Fm Qm → Prop)
    (reach : State Fm Qm → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs ms, allowed σ κ → runC5 L A σ κ = some (σ', outs, ms) →
    (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
    (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) ∧
      ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
        (K.IsTau θ κ o arg → OutEq ((K.decO o).runO outs) ret)) ∧
    (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg))

/-- **A3 Completeness** (a)–(c), every allocator choice `zf`. -/
def A3_5 (L : Logic5 Fm Qm) (θ : Theta5) (ν : Nu) (reach : State Fm Qm → Prop) : Prop :=
  ∀ σ, reach σ → ∀ o arg, sortsMatch (S.argS o) arg = true → (∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) →
    ((∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) → ∀ p, prinOK S o arg p → ∀ zf,
      (∃ σ' Z outs, invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf = .ok σ' Z outs) ∨
      invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
      (ν = .upToVeto ∧ K.vetoByGrant θ σ (invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf))) ∧
    (∀ ℓ, S.ops o (K.alpha θ σ) arg (.fail ℓ) →
      (∀ p w zf, invoke L σ p (K.tau θ o) (K.inp o arg) w zf = .inadmissible ∨
        K.lam o ℓ (invoke L σ p (K.tau θ o) (K.inp o arg) w zf) ∨
        K.LamW (invoke L σ p (K.tau θ o) (K.inp o arg) w zf)) ∧
      (∀ p zf, invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
        K.lam o ℓ (invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf)))

/-- **A5 Identity.** -/
def A5_5 (L : Logic5 Fm Qm) (θ : Theta5) (A : Alloc5 Fm Qm) (allowed : State Fm Qm → Commit5 Fm Qm → Prop)
    (reach : State Fm Qm → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs ms, allowed σ κ → runC5 L A σ κ = some (σ', outs, ms) →
    ∀ e ∈ S.ents (K.alpha θ σ'), e ∉ S.ents (K.alpha θ σ) →
      ∃ o arg s' ret, K.rz θ σ κ = some (o, arg) ∧ S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧
        SEq s' (K.alpha θ σ') ∧ e ∈ S.ents s'

/-- **T1** (transparent): `V_S` injective, inside `V_K`, every τ_S relation is its head's rows. -/
structure T1_5 (θ : Theta5) (reach : State Fm Qm → Prop) : Prop where
  inj : (K.VS θ).Nodup
  sub : ∀ h ∈ K.VS θ, h ∈ K.VK θ
  rel : ∀ σ, reach σ → ∀ r ∈ S.rels, SetEq (K.alpha θ σ r) (rows σ.F (K.eta θ r))

end TmplOp5

/-- **FS-14's per-template body on C-5's machine** over an allocator class `Adm` (C-4.12 `AccKE`),
T2 excepted. -/
def AccK5 {S : Spec} (L : Logic5 Fm Qm) (RF : RenFam L) (Adm : Alloc5 Fm Qm → Prop)
    (allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop)
    (τ : Mode) (κ : Kap) (ν : Nu) (Γ : State Fm Qm) (K : TmplOp5 Fm Qm S) : Prop :=
  ∀ A, Adm A → ∃ θ σ₀, instantiate5 L Γ K.toTmpl5 A = some (θ, σ₀) ∧
    K.A0_5 θ Γ σ₀ τ ν ∧
    K.A1_5 RF θ Γ (KReach5 L A (allowed A θ) σ₀) ∧
    K.A2_5 L θ A (allowed A θ) (KReach5 L A (allowed A θ) σ₀) ∧
    K.A3_5 L θ ν (KReach5 L A (allowed A θ) σ₀) ∧
    A4_5 L K.toTmpl5 θ (KReach5 L A (allowed A θ) σ₀) ∧
    K.A5_5 L θ A (allowed A θ) (KReach5 L A (allowed A θ) σ₀) ∧
    (κ ≠ .opaque → K.T1_5 θ (KReach5 L A (allowed A θ) σ₀)) ∧
    (κ = .strict → SetEq (K.VK θ) (K.VS θ))

/-- The body gives the observer part (so `thG_obs_cleanA5` applies to every `AccK5` template). -/
theorem AccK5.toObs {S : Spec} {L : Logic5 Fm Qm} {RF : RenFam L} {Adm : Alloc5 Fm Qm → Prop}
    {allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop} {τ : Mode} {κ : Kap} {ν : Nu}
    {Γ : State Fm Qm} {K : TmplOp5 Fm Qm S} (h : AccK5 L RF Adm allowed τ κ ν Γ K) :
    AccObsA5 L RF Adm allowed Γ K.toTmpl5 := by
  intro A hA
  obtain ⟨θ, σ₀, h0, -, h1, -, -, h4, -⟩ := h A hA
  exact ⟨θ, σ₀, h0, h1.equiv, h4⟩

/-- **Th-G, operation half (realised `ok` outcomes), over FS-0's class `Adm5`, frozen run class,
`ν = strict`, generic logic** (MC-T10b′(i); C-4.12 `thG_op_okEE`). -/
theorem thG_op5 {S : Spec} {L : Logic5 Fm Qm} {RF : RenFam L} {π ρ : Nat → Nat}
    (hπ : ∀ a b, π a = π b → a = b) {R' : LRen L ρ} (hI : LInv (RF π hπ) R') (hM : (RF π hπ).MetaOK)
    {κk : Kap} {Γ : State Fm Qm} {K : TmplOp5 Fm Qm S}
    (hK : AccK5 L RF (Adm5 L) frozen5 .frozen κk .strict Γ K)
    {A : Alloc5 Fm Qm} (hA : Adm5 L A) {θ : Theta5} {σ₀ : State Fm Qm}
    (hIn : instantiate5 L Γ K.toTmpl5 A = some (θ, σ₀))
    {σ : State Fm Qm} (hσ : KReach5 L A (frozen5 A θ) σ₀ σ)
    (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : (RF π hπ).st Γ = Γ) (hF : KFix5 (RF π hπ) K.toTmpl5)
    (o : S.Op) (hτ : K.tau (thetaRen5 π θ) o = π (K.tau θ o)) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (AVal.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) :
    SEq (K.alpha (thetaRen5 π θ) ((RF π hπ).st σ)) (SSt.ren π (K.alpha θ σ)) ∧
    ∃ s₁ r₁ s₂ r₂, S.ops o (K.alpha θ σ) arg (.ok s₁ r₁) ∧
      S.ops o (K.alpha (thetaRen5 π θ) ((RF π hπ).st σ)) (arg.map (Val.ren π)) (.ok s₂ r₂) ∧
      SEq s₂ (SSt.ren π s₁) ∧ OutEq r₂ (SOut.ren π r₁) := by
  have hG : ∀ i ∈ genesisIds, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have hs' : ∀ b, ∃ a, π a = b := fun b => ⟨ρ b, hI.πρ b⟩
  obtain ⟨θ1, σ1, hI1, -, hA1, hA2, hA3, -⟩ := hK A hA
  rw [hIn] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  obtain ⟨θ2, σ2, hI2, -, -, hB2, -⟩ := hK _ (hI.adm5_conj hG hA)
  have hrun0 := (RF π hπ).runScript5_conj hM hπ hG (hI.conj5 A) K.script Γ [] θ σ₀ hF.script hIn
  rw [hΓ] at hrun0
  have e2 : instantiate5 L Γ K.toTmpl5 (conjA5 R' π A) = some (thetaRen5 π θ, (RF π hπ).st σ₀) := hrun0
  rw [e2] at hI2
  simp only [Option.some.injEq, Prod.mk.injEq] at hI2
  obtain ⟨rfl, rfl⟩ := hI2
  refine ⟨hA1.equiv π hπ hs' hfix σ, ?_⟩
  rcases (hA3 σ hσ o arg hs ha).1 hex p hp (A.inv σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg)) with
    ⟨σ', Z, outs, hok⟩ | hinad | ⟨hν, -⟩
  · have hrun : runC5 L A σ (.inv p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg)) =
        some (σ', outs, Z.map (fun e => e.2.2)) := by simp only [runC5, hok]
    have hτ0 : K.IsTau θ (.inv p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg)) o arg := ⟨p, _, rfl⟩
    have h2 := hA2 σ hσ _ σ' outs _ trivial hrun
    obtain ⟨-, s₁, r₁, hops1, hseq1, hret1⟩ := h2.2.1 o arg (h2.2.2 o arg hτ0)
    have hret1' := hret1 hτ0
    have hrun' := (RF π hπ).runC5_conj hM hπ hG (hI.conj5 A) hrun
    have hκ : (RF π hπ).commit (.inv p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg)) =
        .inv p (K.tau (thetaRen5 π θ) o) (K.inp o (arg.map (Val.ren π))) (wren5 π (K.WK θ σ o arg)) := by
      rw [hτ, hin]; rfl
    rw [hκ] at hrun'
    have hσ' : KReach5 L (conjA5 R' π A) (frozen5 (conjA5 R' π A) (thetaRen5 π θ)) ((RF π hπ).st σ₀)
        ((RF π hπ).st σ) :=
      (RF π hπ).kreach5_conj hM hπ hG (hI.conj5 A) (fun _ _ _ => trivial) hσ
    have hτ1 : K.IsTau (thetaRen5 π θ) (.inv p (K.tau (thetaRen5 π θ) o) (K.inp o (arg.map (Val.ren π)))
        (wren5 π (K.WK θ σ o arg))) o (arg.map (Val.ren π)) := ⟨p, _, rfl⟩
    have h2' := hB2 _ hσ' _ _ _ _ trivial hrun'
    obtain ⟨-, s₂, r₂, hops2, hseq2, hret2⟩ := h2'.2.1 o _ (h2'.2.2 o _ hτ1)
    have hret2' := hret2 hτ1
    rw [Dec.runO_ren5 hπ] at hret2'
    refine ⟨s₁, r₁, s₂, r₂, hops1, hops2, ?_,
      Quintessence.C44.ThG.OutEq.trans (Quintessence.C44.ThG.OutEq.symm hret2')
        (Quintessence.C44.ThG.OutEq.ren π hret1')⟩
    exact (hseq2.trans (hA1.equiv π hπ hs' hfix σ')).trans (SEq.ren5 π hseq1.symm)
  · exact absurd hinad (hA.2 _ _ _ _ _)
  · cases hν

/-- **Th-G, operation half, on L₅ with E₅, every `H`, FS-0's class** (RC-20). -/
theorem thG_op5_L5E {S : Spec} (H : Str → Str) {π ρ : Nat → Nat} (hρπ : ∀ i, ρ (π i) = i)
    (hπρ : ∀ i, π (ρ i) = i) {κk : Kap} {Γ : State Formula Query} {K : TmplOp5 Formula Query S}
    (hK : AccK5 (L5 H (cost5 H)) (rfL5E H) (Adm5 (L5 H (cost5 H))) frozen5 .frozen κk .strict Γ K)
    {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A) {θ : Theta5} {σ₀ : State Formula Query}
    (hIn : instantiate5 (L5 H (cost5 H)) Γ K.toTmpl5 A = some (θ, σ₀))
    {σ : State Formula Query} (hσ : KReach5 (L5 H (cost5 H)) A (frozen5 A θ) σ₀ σ)
    (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : (renL5E (inj_of_linv5 hρπ) H).st Γ = Γ)
    (hF : KFix5 (renL5E (inj_of_linv5 hρπ) H) K.toTmpl5)
    (o : S.Op) (hτ : K.tau (thetaRen5 π θ) o = π (K.tau θ o)) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (AVal.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) :
    SEq (K.alpha (thetaRen5 π θ) ((renL5E (inj_of_linv5 hρπ) H).st σ)) (SSt.ren π (K.alpha θ σ)) ∧
    ∃ s₁ r₁ s₂ r₂, S.ops o (K.alpha θ σ) arg (.ok s₁ r₁) ∧
      S.ops o (K.alpha (thetaRen5 π θ) ((renL5E (inj_of_linv5 hρπ) H).st σ)) (arg.map (Val.ren π)) (.ok s₂ r₂) ∧
      SEq s₂ (SSt.ren π s₁) ∧ OutEq r₂ (SOut.ren π r₁) :=
  thG_op5 (RF := rfL5E H) (inj_of_linv5 hρπ) (linvL5E hρπ hπρ H) (metaOK_L5E _ H) hK hA hIn hσ hfix hΓ hF
    o hτ arg hin hs ha p hp hex

end Quintessence.C5
