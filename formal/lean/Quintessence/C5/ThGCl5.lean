import Quintessence.C5.Slot5
import Quintessence.C44.Accommodation2.ThGCl

/-!
# RC-21 (G1b′ / MC-T10c) on C-5's machine: `S_cl^≺` is not accommodated

Status: **Machine-checked** (phase 11). Spec: `foundations/candidates/C-5.4.md` FS-15 G1b′, FS-14,
FS-11.1, §3.3 RC-21. C-4.12 original: `C44/Accommodation2/ThGCl.lean` (`not_acc_cl`, `AllocB`,
`AInv`, `add_step`), re-used through C-4.12's `Spec` (C-5 shares it): `C44.ThG.SCl srt`,
`ListFn`, `clEnts`, `obsResp_cl`, `two_elems`.

* `AllocB5 L B` — FS-0 allocator minting above `B` and above every allocated, live and literal
  Ident; **`adm5_AllocB5`**: it is in FS-0's class `Adm5` (any logic).
* `AInv5 B` — every allocated Ident is genesis or `≥ B`; preserved by every `AllocB5` commit
  (`allocB5_step`), script run and K-run.
* **`not_acc_cl5`** (generic in the template, L₅/E₅, every `H`): for every listing function
  `srt`, every κ, and every template K that is **uniform** (`Uniform5`, spec issue 35: π fixing every
  Ident below a bound fixes K), `¬ AccK5 … .frozen κ .strict genesis K` (FS-0's class, frozen run
  class, ν = strict, from genesis). Route as C-4.12: two `addVertex` runs under `AllocB5 B` mint two
  distinct vertices `≥ B` (A0(ii), A2, A3(a), A1(iv), Inv-ENT, Inv-ID, `AInv5`), and their
  transposition contradicts the G1b clean form `thG_obs_cleanA5_L5E`.
* **`not_acc_cl_syn5`** — **G1b′ as stated (FS-11.1 templates are syntax)**: no template that is a
  syntactic template `STmpl5` (`Slot5.lean`) accommodates `S_cl^≺`, in `AccKFull5` (A0–A5, T1, T2,
  A1(ii)) or in `AccK5`; `not_acc_cl_lt5` for `≺ = <`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds PH Mode Kind)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec SEq prinOK Kap Nu)
open Quintessence.C44.ThG (SCl ListFn clEnts clAdd clEnts_seteq clEnts_add clEnts_ren obsResp_cl two_elems VR
  srtLt listFn_lt)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## An allocator minting above a bound -/

/-- C-4.12 `AllocB` on C-5's machine. -/
def AllocB5 (L : Logic5 Fm Qm) (B : Nat) : Alloc5 Fm Qm where
  mc σ _ ops := (List.range ((ops.map MetaOpP.nMints).sum)).map
    (max B (bnd5 (σ.alloc ++ live L σ.F ++ litsP L ops)) + ·)
  inv σ p o args w e := max B (bnd5 (σ.alloc ++ live L σ.F ++ litsI o args w)) + (reqs5 L σ p o args w).idxOf e

theorem ge_max5 (B b n : Nat) : b ≤ max B b + n := by have := Nat.le_max_right B b; omega

theorem adm5_AllocB5 (L : Logic5 Fm Qm) (B : Nat) : Adm5 L (AllocB5 L B) := by
  refine ⟨fun σ p ops => ?_, fun σ p o args w h => ?_⟩
  · unfold admissibleMP admissible
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fresh_above5 _ _ ?_ ?_, by simp [AllocB5]⟩
    · rw [AllocB5, List.Nodup, List.pairwise_map]
      exact List.nodup_range.imp (fun h1 h2 => h1 (by omega))
    · intro z hz
      simp only [AllocB5, List.mem_map] at hz
      obtain ⟨n, _, rfl⟩ := hz
      exact ge_max5 _ _ _
  · obtain ⟨code, hop, hadm⟩ := invoke_inadm5 h
    have hT : reqs5 L σ p o args w = Tof L code p args w σ.F := by simp [reqs5, hop]
    have hz : zsOf L code p args w ((AllocB5 L B).inv σ p o args w) σ.F =
        (Tof L code p args w σ.F).map (fun e => max B (bnd5 (σ.alloc ++ live L σ.F ++ litsI o args w)) +
          (Tof L code p args w σ.F).idxOf e) := by
      simp only [zsOf, Zof, List.map_map, AllocB5, hT]; rfl
    have hnd : (Tof L code p args w σ.F).Nodup := by
      unfold Tof mintReqs; exact C43.nodup_dedup _
    have : admissible L σ (litsI o args w) (zsOf L code p args w ((AllocB5 L B).inv σ p o args w) σ.F) = true := by
      unfold admissible
      rw [hz]
      refine fresh_above5 _ _ (nodup_map_idxOf5 _ hnd) (fun z hz' => ?_)
      simp only [List.mem_map] at hz'
      obtain ⟨e, _, rfl⟩ := hz'
      exact ge_max5 _ _ _
    rw [this] at hadm; cases hadm

/-! ## Allocation invariant -/

/-- Every allocated Ident is genesis or `≥ B`. -/
def AInv5 (B : Nat) (σ : State Fm Qm) : Prop := ∀ i ∈ σ.alloc, i ∈ genesisIds ∨ B ≤ i

theorem allocB5_step {L : Logic5 Fm Qm} {B : Nat} {σ σ' : State Fm Qm} {κ : Commit5 Fm Qm}
    {outs : List (List (List Val))} {ms : List Nat} (hI : AInv5 B σ)
    (h : runC5 L (AllocB5 L B) σ κ = some (σ', outs, ms)) : AInv5 B σ' := by
  cases κ with
  | inv p o args w =>
    simp only [runC5] at h
    split at h
    · rename_i σ1 Z o1 hok
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      obtain ⟨code, -, -, -, -, -, -, -, -, -, -, rfl, -, -⟩ := invoke_ok5 hok
      intro i hi
      rcases List.mem_append.1 hi with h1 | h1
      · exact hI i h1
      · right
        simp only [zsOf, Zof, List.map_map, List.mem_map, Function.comp_apply] at h1
        obtain ⟨e, _, rfl⟩ := h1
        simp only [AllocB5]
        have := Nat.le_max_left B (bnd5 (σ.alloc ++ live L σ.F ++ litsI o args w)); omega
    · cases h
  | mc p ops =>
    simp only [runC5] at h
    split at h
    · rename_i σ1 M hM
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      obtain ⟨ops', -, hmc, hMM, -⟩ := G.metaCommitP_ok hM
      obtain ⟨ws, hws, rfl, hMeq, -, -⟩ := G.metaCommit_ok hmc
      intro i hi
      rw [show (State.alloc ⟨ws.F, ws.alloc⟩ : List Nat) = ws.alloc from rfl, G.applyOps_alloc hws,
        List.mem_append] at hi
      rcases hi with h1 | h1
      · exact hI i h1
      · right
        rw [← hMeq, hMM] at h1
        simp only [AllocB5, List.mem_map] at h1
        obtain ⟨n, _, rfl⟩ := h1
        have := Nat.le_max_left B (bnd5 (σ.alloc ++ live L σ.F ++ litsP L ops)); omega
    · cases h

theorem runScript5_pres {L : Logic5 Fm Qm} {A : Alloc5 Fm Qm} (P : State Fm Qm → Prop)
    (hP : ∀ σ κ σ' outs ms, P σ → runC5 L A σ κ = some (σ', outs, ms) → P σ') :
    ∀ (cs : List (Theta5 → Commit5 Fm Qm)) (σ : State Fm Qm) (θ θf : Theta5) (σf : State Fm Qm), P σ →
      runScript5 L A σ θ cs = some (θf, σf) → P σf := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θf σf hσ h
    simp only [runScript5, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hσ
  | cons c cs ih =>
    intro σ θ θf σf hσ h
    simp only [runScript5] at h
    split at h
    · rename_i σ1 outs1 ms1 hr
      exact ih _ _ _ _ (hP _ _ _ _ _ hσ hr) h
    · cases h

theorem kreach5_pres {L : Logic5 Fm Qm} {A : Alloc5 Fm Qm} {allowed : State Fm Qm → Commit5 Fm Qm → Prop}
    (P : State Fm Qm → Prop) (hP : ∀ σ κ σ' outs ms, P σ → runC5 L A σ κ = some (σ', outs, ms) → P σ')
    {σ₀ σ : State Fm Qm} (h0 : P σ₀) (h : KReach5 L A allowed σ₀ σ) : P σ := by
  induction h with
  | refl => exact h0
  | step _ _ hr ih => exact hP _ _ _ _ _ ih hr

/-! ## MC-T10c on L₅/E₅ -/

theorem swapF_inv5 (a b i : Nat) : C43.swapF a b (C43.swapF a b i) = i := by
  unfold C43.swapF
  by_cases h1 : i = a
  · subst h1; by_cases h2 : b = i <;> simp_all
  · by_cases h2 : i = b
    · subst h2; simp_all
    · simp [h1, h2]

section Main
variable (H : Str → Str) {srt : List Nat → List Nat} {K : TmplOp5 Formula Query (SCl srt)} {B : Nat}
  {θ : Theta5} {σ₀ : State Formula Query}

/-- One `addVertex` from any K-reachable state (A3(a) at the allocator's own choice, ν = strict;
A2). C-4.12 `add_step`. -/
theorem add_step5
    (h3 : K.A3_5 (L5 H (cost5 H)) θ .strict (KReach5 (L5 H (cost5 H)) (AllocB5 (L5 H (cost5 H)) B)
      (frozen5 (AllocB5 (L5 H (cost5 H)) B) θ) σ₀))
    (h2 : K.A2_5 (L5 H (cost5 H)) θ (AllocB5 (L5 H (cost5 H)) B) (frozen5 (AllocB5 (L5 H (cost5 H)) B) θ)
      (KReach5 (L5 H (cost5 H)) (AllocB5 (L5 H (cost5 H)) B) (frozen5 (AllocB5 (L5 H (cost5 H)) B) θ) σ₀))
    {σ : State Formula Query}
    (hσ : KReach5 (L5 H (cost5 H)) (AllocB5 (L5 H (cost5 H)) B) (frozen5 (AllocB5 (L5 H (cost5 H)) B) θ) σ₀ σ) :
    ∃ σ', KReach5 (L5 H (cost5 H)) (AllocB5 (L5 H (cost5 H)) B) (frozen5 (AllocB5 (L5 H (cost5 H)) B) θ) σ₀ σ' ∧
      ∃ v, v ∉ clEnts (K.alpha θ σ) ∧ SEq (clAdd (K.alpha θ σ) v) (K.alpha θ σ') := by
  have hv0 : bnd5 (clEnts (K.alpha θ σ)) ∉ clEnts (K.alpha θ σ) := fun h => by
    have := lt_bnd5 h; omega
  have hA := (h3 σ hσ () [] rfl (fun i hi => by simp at hi)).1
    ⟨_, _, rfl, _, hv0, rfl⟩ 0 trivial
    ((AllocB5 (L5 H (cost5 H)) B).inv σ 0 (K.tau θ ()) (K.inp () []) (K.WK θ σ () []))
  rcases hA with ⟨σ', Z, outs, hok⟩ | hin | ⟨hν, -⟩
  · have hrun : runC5 (L5 H (cost5 H)) (AllocB5 (L5 H (cost5 H)) B) σ
        (.inv 0 (K.tau θ ()) (K.inp () []) (K.WK θ σ () [])) = some (σ', outs, Z.map (fun e => e.2.2)) := by
      simp only [runC5, hok]
    refine ⟨σ', KReach5.step hσ trivial hrun, ?_⟩
    have hA2 := h2 σ hσ _ σ' outs _ trivial hrun
    have hrz := hA2.2.2 () [] ⟨0, K.WK θ σ () [], rfl⟩
    obtain ⟨-, s', ret, hops, hseq, -⟩ := hA2.2.1 () [] hrz
    obtain ⟨-, v, hv, heq⟩ := hops
    injection heq with hs' _
    subst hs'
    exact ⟨v, hv, hseq⟩
  · exact absurd hin ((adm5_AllocB5 _ B).2 _ _ _ _ _)
  · cases hν

end Main

/-- **MC-T10c / G1b′ on C-5's machine (L₅/E₅, every `H`), every uniform template.** For every
listing order `srt` and every κ, no template K whose observer part is uniform (spec issue 35)
accommodates `S_cl^≺` over FS-0's class, frozen, strict, from genesis. -/
theorem not_acc_cl5 (H : Str → Str) {srt : List Nat → List Nat} (hs : ListFn srt) (κ : Kap)
    (K : TmplOp5 Formula Query (SCl srt)) (hU : Uniform5 (rfL5E H) K.toTmpl5) :
    ¬ AccK5 (L5 H (cost5 H)) (rfL5E H) (Adm5 (L5 H (cost5 H))) frozen5 .frozen κ .strict genesis K := by
  intro hK
  obtain ⟨B, hB⟩ := hU
  let L := L5 H (cost5 H)
  obtain ⟨θ, σ₀, hI, hA0, hA1, hA2, hA3, hA4, hA5, -⟩ := hK (AllocB5 L B) (adm5_AllocB5 L B)
  have hP : ∀ σ κ σ' outs ms, (Reachable L σ ∧ AInv5 B σ) →
      runC5 L (AllocB5 L B) σ κ = some (σ', outs, ms) → (Reachable L σ' ∧ AInv5 B σ') :=
    fun σ κ σ' outs ms h hr => ⟨reachable_of_steps5 h.1 (runC5_steps hr), allocB5_step h.2 hr⟩
  have hg0 : Reachable L σ₀ ∧ AInv5 B σ₀ :=
    runScript5_pres _ hP K.script genesis [] θ σ₀ ⟨Steps.refl _, fun i hi => Or.inl hi⟩ hI
  -- ents(α σ₀) = ∅ (A0(ii))
  have he0 : clEnts (K.alpha θ σ₀) = [] := by
    obtain ⟨π₀, -, -, h⟩ := hA0.init
    have : K.alpha θ σ₀ VR = [] := (h VR).nil_iff.2 rfl
    simp [clEnts, this]
  -- two addVertex steps
  obtain ⟨σ₁, hσ₁, v1, -, hs1⟩ := add_step5 H hA3 hA2 KReach5.refl
  obtain ⟨σ₂, hσ₂, v2, hv2, hs2⟩ := add_step5 H hA3 hA2 hσ₁
  have hE1 : SetEq (clEnts (K.alpha θ σ₁)) [v1] := by
    have := clEnts_seteq hs1
    rw [clEnts_add, he0] at this
    exact this.symm
  have hne : v1 ≠ v2 := fun e => hv2 ((hE1 v2).2 (by simp [e]))
  have hE2 : SetEq (clEnts (K.alpha θ σ₂)) [v1, v2] := by
    have := (clEnts_seteq hs2).symm
    rw [clEnts_add] at this
    intro x
    rw [this x, List.mem_append, hE1 x]
    simp
  -- both vertices are minted Idents ≥ B
  have hg2 := kreach5_pres _ hP hg0 hσ₂
  have hG2 := G.good_reachable hg2.1
  have hbig : ∀ v ∈ clEnts (K.alpha θ σ₂), v ∉ genesisIds ∧ B ≤ v := by
    intro v hv
    obtain ⟨⟨h, -, vs, hvs, hid⟩, hrel⟩ := hA1.ents σ₂ hσ₂ v hv
    have hf : Fact.user h vs ∈ σ₂.F := mem_rows5.1 hvs
    have hval : v ∈ (Fact.user h vs : Fact Formula Query).vals := List.mem_filterMap.2 ⟨.id v, hid, rfl⟩
    have hng : v ∉ genesisIds := by
      rcases hG2.ent _ hf rfl v hval with ⟨q, m, s, hr⟩ | ⟨hng, -⟩
      · exact absurd hr ((G.relOf_none hG2.uniq).1 hrel q m s)
      · exact hng
    have hal : v ∈ σ₂.alloc := hG2.liveA v (G.mem_live.2 ⟨_, hf, G.vals_sub_idents hval⟩)
    rcases hg2.2 v hal with h | h
    · exact absurd h hng
    · exact ⟨hng, h⟩
  have h1 := hbig v1 ((hE2 v1).2 (by simp))
  have h2 := hbig v2 ((hE2 v2).2 (by simp))
  -- the transposition
  let π := C43.swapF v1 v2
  have hinv : ∀ i, π (π i) = i := swapF_inv5 v1 v2
  have hπ : ∀ a b, π a = π b → a = b := inj_of_linv5 hinv
  have fixLt : ∀ x, x < B → π x = x := by
    intro x hx
    have a1 : x ≠ v1 := by omega
    have a2 : x ≠ v2 := by omega
    simp [π, C43.swapF, a1, a2]
  have hgen : ∀ i ∈ genesisIds, π i = i := by
    intro i hi
    have a1 : i ≠ v1 := fun e => h1.1 (e ▸ hi)
    have a2 : i ≠ v2 := fun e => h2.1 (e ▸ hi)
    simp [π, C43.swapF, a1, a2]
  have hfix : ∀ i ∈ (genesis : State Formula Query).alloc ++ genesisIds, π i = i := fun i hi => by
    rcases List.mem_append.1 hi with h | h <;> exact hgen i h
  have hKF : KFix5 (renL5E (inj_of_linv5 hinv) H) K.toTmpl5 := hB π (inj_of_linv5 hinv) fixLt
  have hΓ : (renL5E (inj_of_linv5 hinv) H).st genesis = genesis := (renL5E (inj_of_linv5 hinv) H).st_genesis hgen
  have key := thG_obs_cleanA5_L5E H hinv hinv hK.toObs (fun q s t a h => obsResp_cl hs q s t a h)
    (adm5_AllocB5 L B) hfix hΓ hKF hI hσ₂ () [] rfl (fun i hi => by simp at hi)
  change OutEq (SOut.seq ((srt (clEnts (SSt.ren π (K.alpha θ σ₂)))).map (fun v => [Val.id v])))
    (SOut.ren π (SOut.seq ((srt (clEnts (K.alpha θ σ₂))).map (fun v => [Val.id v])))) at key
  have hsw : SetEq ((clEnts (K.alpha θ σ₂)).map π) (clEnts (K.alpha θ σ₂)) := by
    have hm := SetEq.map π hE2
    have e : [v1, v2].map π = [v2, v1] := by simp [π, C43.swapF, hne, Ne.symm hne]
    rw [e] at hm
    intro x
    rw [hm x, hE2 x]
    simp [or_comm]
  rw [show SSt.ren π (K.alpha θ σ₂) = (K.alpha θ σ₂).ren π from rfl, clEnts_ren, hs.1 _ _ hsw] at key
  rcases two_elems (hs.2 _).2 (SetEq.trans (hs.2 _).1 hE2) hne with e | e <;>
    rw [e] at key <;> simp [OutEq, SOut.ren, renLL, Val.ren, π, C43.swapF, hne, Ne.symm hne] at key

/-- A template is **syntactic** if its observer part is the denotation of an `STmpl5`. -/
def IsSyn5 {S : Spec} (L : Logic5 Fm Qm) (K : TmplOp5 Fm Qm S) : Prop :=
  ∃ SK : STmpl5 Fm Qm S, K.toTmpl5 = SK.toTmpl5 L

/-- **G1b′ (MC-T10c) on C-5's machine, as stated (FS-11.1 templates are syntax), L₅/E₅, every `H`:**
for every listing order and every κ, no syntactic template accommodates `S_cl^≺` (FS-0's class,
frozen, strict, from genesis), neither in the complete body `AccKFull5` (any `Inv_S` translation)
nor in `AccK5`. -/
theorem not_acc_cl_syn5 (H : Str → Str) {srt : List Nat → List Nat} (hs : ListFn srt) (κ : Kap)
    (up : C43.Formula → Formula) :
    ¬ ∃ K : TmplOp5 Formula Query (SCl srt), IsSyn5 (L5 H (cost5 H)) K ∧
      AccKFull5 (L5 H (cost5 H)) (rfL5E H) up (Adm5 (L5 H (cost5 H))) frozen5 .frozen κ .strict genesis K := by
  rintro ⟨K, ⟨SK, hSK⟩, hK⟩
  have hU : Uniform5 (rfL5E H) K.toTmpl5 := by
    rw [hSK]
    exact STmpl5.uniform_L5E H SK ⟨Query.idents (SK.Q ()), fun q x hx => by cases q; exact hx⟩
  exact not_acc_cl5 H hs κ K hU hK.toAccK5

/-- The `AccK5` form (T2, A1(ii) not required). -/
theorem not_acc_cl_synK5 (H : Str → Str) {srt : List Nat → List Nat} (hs : ListFn srt) (κ : Kap) :
    ¬ ∃ K : TmplOp5 Formula Query (SCl srt), IsSyn5 (L5 H (cost5 H)) K ∧
      AccK5 (L5 H (cost5 H)) (rfL5E H) (Adm5 (L5 H (cost5 H))) frozen5 .frozen κ .strict genesis K := by
  rintro ⟨K, ⟨SK, hSK⟩, hK⟩
  have hU : Uniform5 (rfL5E H) K.toTmpl5 := by
    rw [hSK]
    exact STmpl5.uniform_L5E H SK ⟨Query.idents (SK.Q ()), fun q x hx => by cases q; exact hx⟩
  exact not_acc_cl5 H hs κ K hU hK

/-- **MC-T10c for `≺ = <`** on C-5. -/
theorem not_acc_cl_lt5 (H : Str → Str) (κ : Kap) (up : C43.Formula → Formula) :
    ¬ ∃ K : TmplOp5 Formula Query (SCl srtLt), IsSyn5 (L5 H (cost5 H)) K ∧
      AccKFull5 (L5 H (cost5 H)) (rfL5E H) up (Adm5 (L5 H (cost5 H))) frozen5 .frozen κ .strict genesis K :=
  not_acc_cl_syn5 H listFn_lt κ up

end Quintessence.C5
