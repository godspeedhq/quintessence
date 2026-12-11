import Quintessence.C44.Accommodation2.ThG

/-!
# MC-T10c: `S_cl^≺` is not accommodated (Model-C4.4)

Status: **Machine-checked.**

`S_cl^≺` (C-4.5 §3.5): `τ = {V(v)}`, `ents = {v : V(v)}`, `init = ∅`,
`addVertex()` mints some `v ∉ ents` and returns it, `list()` = the entities as a
sequence increasing in `≺`. The order is a parameter: any **listing function**
`srt` (`ListFn`: a function of the *set*, returning a duplicate-free enumeration of
it), e.g. `srtLt` (increasing in `<`).

`not_acc_cl`: for every listing function, every κ:
`¬ A^{frozen,κ,strict}(F₄.₄, M, σ_g, S_cl^≺)`.

Route (C-4.5 §4: "MC-T2c + MC-T10a′ + A1(iii) + A4, two minted vertices outside
`Alloc(Γ)` swapped"): pick the admissible allocator `AllocB B` minting above every
Ident written in K; A3(a) (ν = strict, admissible choice) + A2 run `addVertex` twice;
A0(ii), A2 and A1(iv) + Inv-ENT + Inv-ID show the two vertices are distinct minted
Idents ≥ B; π = their transposition satisfies every hypothesis of Th-G
(`thG_obs_clean`), which forces `list(s) = π·list(s)`: impossible for a 2-element
sequence.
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

/-! ## The specification -/

/-- the relation index of `V` in `τ_S` -/
def VR : Nat := 0

def clId : List Val → Option Nat
  | [.id v] => some v
  | _ => none

def clEnts (s : SSt) : List Nat := (s VR).filterMap clId

def clAdd (s : SSt) (v : Nat) : SSt := fun r => if r = VR then s VR ++ [[.id v]] else s r

/-- A listing function: depends only on the set, enumerates it without duplicates. -/
def ListFn (srt : List Nat → List Nat) : Prop :=
  (∀ l l', SetEq l l' → srt l = srt l') ∧ ∀ l, SetEq (srt l) l ∧ (srt l).Nodup

/-- **§3.5 `S_cl^≺`**, the order given by its listing function. -/
def SCl (srt : List Nat → List Nat) : Spec where
  Op := Unit
  Ob := Unit
  rels := [VR]
  sorts := fun r => if r = VR then [.ident] else []
  ents := clEnts
  inv := []
  init := fun _ => []
  argS := fun _ => []
  argQ := fun _ => []
  prin := fun _ => none
  ops := fun _ s arg out => arg = [] ∧ ∃ v, v ∉ clEnts s ∧ out = .ok (clAdd s v) (.val (.id v))
  obs := fun _ s _ => .seq ((srt (clEnts s)).map (fun v => [Val.id v]))

theorem clEnts_seteq {s t : SSt} (h : SEq s t) : SetEq (clEnts s) (clEnts t) := SetEq.filterMap _ (h VR)

theorem clEnts_add (s : SSt) (v : Nat) : clEnts (clAdd s v) = clEnts s ++ [v] := by
  simp [clEnts, clAdd, List.filterMap_append, clId]

theorem clId_ren (π : Nat → Nat) : ∀ t : List Val, clId (t.map (Val.ren π)) = (clId t).map π
  | [] => rfl
  | [x] => by cases x <;> rfl
  | a :: _ :: _ => by cases a <;> rfl

theorem filterMap_clId_ren (π : Nat → Nat) : ∀ R : List (List Val),
    (R.map (List.map (Val.ren π))).filterMap clId = (R.filterMap clId).map π
  | [] => rfl
  | t :: R => by
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, clId_ren]
    cases clId t <;> simp [filterMap_clId_ren π R]

theorem clEnts_ren (π : Nat → Nat) (s : SSt) : clEnts (s.ren π) = (clEnts s).map π :=
  filterMap_clId_ren π (s VR)

theorem obsResp_cl {srt : List Nat → List Nat} (hs : ListFn srt) : ObsResp (SCl srt) := by
  intro q s t a h
  left
  show SOut.seq ((srt (clEnts s)).map _) = SOut.seq ((srt (clEnts t)).map _)
  rw [hs.1 _ _ (clEnts_seteq h)]

/-! ## A listing function: increasing in `<` -/

theorem bnd_le_of : ∀ {l : List Nat} {b : Nat}, (∀ x ∈ l, x < b) → bnd l ≤ max b 1
  | [], b, _ => by unfold bnd; exact Nat.le_max_right b 1
  | y :: l, b, h => by
    have ih := bnd_le_of (l := l) (b := b) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hy := h y List.mem_cons_self
    unfold bnd at ih ⊢
    simp only [List.foldr_cons]
    omega

theorem bnd_pos (l : List Nat) : 1 ≤ bnd l := by unfold bnd; omega

theorem bnd_seteq {l l' : List Nat} (h : SetEq l l') : bnd l = bnd l' := by
  have h1 := bnd_le_of (l := l) (b := bnd l') (fun x hx => lt_bnd ((h x).1 hx))
  have h2 := bnd_le_of (l := l') (b := bnd l) (fun x hx => lt_bnd ((h x).2 hx))
  have := bnd_pos l; have := bnd_pos l'
  omega

def srtLt (l : List Nat) : List Nat := (List.range (bnd l)).filter (fun x => decide (x ∈ l))

theorem listFn_lt : ListFn srtLt := by
  refine ⟨fun l l' h => ?_, fun l => ⟨fun x => ?_, ?_⟩⟩
  · unfold srtLt
    rw [bnd_seteq h]
    apply List.filter_congr
    intro x _
    exact decide_eq_decide.2 (h x)
  · simp only [srtLt, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨lt_bnd h, h⟩⟩
  · exact List.Nodup.sublist List.filter_sublist List.nodup_range

/-- Non-vacuity: `S_cl^<` is not equivariant (its `list` moves under a swap). -/
theorem cl_not_equivariant :
    (SCl srtLt).obs () ((clAdd (clAdd (fun _ => []) 7) 8).ren (swapF 7 8)) [] ≠
      SOut.ren (swapF 7 8) ((SCl srtLt).obs () (clAdd (clAdd (fun _ => []) 7) 8) []) := by
  intro h
  simp only [SCl, SOut.ren] at h
  injection h with h'
  revert h'
  decide

/-! ## An allocator minting above a bound -/

def AllocB (B : Nat) : Allocator where
  mc := fun σ _ ops => (List.range ((ops.map MetaOpR.nMints).sum)).map
    (max B (bnd (σ.alloc ++ live L0 σ.F ++ litsR ops)) + ·)
  inv := fun σ p o args w e =>
    max B (bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w)) + (reqsOf σ p o args w).idxOf e

theorem notin_of_ge {L : List Nat} {x : Nat} (hx : bnd L ≤ x) : x ∉ L := fun h => by
  have := lt_bnd h; omega

theorem ge_max (B b n : Nat) : b ≤ max B b + n := by have := Nat.le_max_right B b; omega

theorem admAlloc_B (B : Nat) : AdmAlloc (AllocB B) := by
  refine ⟨fun σ p ops => ?_, fun σ p o args w h => ?_⟩
  · rw [admissibleMR_iff]
    refine ⟨⟨?_, fun z hz => ?_⟩, by simp [AllocB]⟩
    · rw [AllocB, List.Nodup, List.pairwise_map]; exact List.nodup_range.imp (fun h1 h2 => h1 (by omega))
    simp only [AllocB, List.mem_map] at hz
    obtain ⟨n, _, rfl⟩ := hz
    have hn := notin_of_ge (ge_max B (bnd (σ.alloc ++ live L0 σ.F ++ litsR ops)) n)
    simp only [List.mem_append, not_or] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2⟩
  · obtain ⟨code, hop, _, _, _, _, hadm⟩ := invoke_inadmissible_iff.1 h
    have hT : reqsOf σ p o args w = Tof code p args w σ.F := by simp [reqsOf, hop]
    have hz : zsOf code p args w ((AllocB B).inv σ p o args w) σ.F =
        (Tof code p args w σ.F).map (fun e => max B (bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w)) +
          (Tof code p args w σ.F).idxOf e) := by
      simp only [zsOf, Zof, List.map_map, AllocB, hT]; rfl
    have hnd : (Tof code p args w σ.F).Nodup := by
      unfold Tof mintReqs; exact nodup_dedup _
    have : admissible L0 σ (litsI o args w) (zsOf code p args w ((AllocB B).inv σ p o args w) σ.F) = true := by
      rw [admissible_iff, hz]
      refine ⟨nodup_map_idxOf _ hnd, fun z hz' => ?_⟩
      simp only [List.mem_map] at hz'
      obtain ⟨e, _, rfl⟩ := hz'
      have hn := notin_of_ge (ge_max B (bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w))
        ((Tof code p args w σ.F).idxOf e))
      simp only [List.mem_append, not_or] at hn
      exact ⟨hn.1.1, hn.1.2, hn.2⟩
    rw [this] at hadm; cases hadm

/-! ## Allocation invariant -/

/-- every allocated Ident is genesis or `≥ B` -/
def AInv (B : Nat) (σ : St) : Prop := ∀ i ∈ σ.alloc, i ∈ genesisIds ∨ B ≤ i

theorem core9_ok {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V : List Nat} {F' : List FactL}
    {alloc : List Nat} {Z Z' : List (Nat × List Val × Nat)} {outs outs' : List (List (List Val))} {σ' : St}
    (h : core9 wsh tb allA ff fr H I B V F' alloc Z outs = .ok σ' Z' outs') : σ' = ⟨F', alloc⟩ := by
  unfold core9 at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  injection h with h1
  exact h1.symm

theorem invoke_ok_alloc {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : invoke L0 σ p o args w zf = .ok σ' Z outs) : ∀ x ∈ σ'.alloc, x ∈ σ.alloc ∨ ∃ e, x = zf e := by
  cases hop : findOp σ.F o with
  | none => simp [invoke, hop] at h
  | some code =>
    rw [invoke_core code p o args w zf σ hop] at h
    have := core9_ok h
    subst this
    intro x hx
    rcases List.mem_append.1 hx with h1 | h1
    · exact Or.inl h1
    · right
      simp only [zsOf, Zof, List.map_map, List.mem_map, Function.comp_apply] at h1
      obtain ⟨e, _, rfl⟩ := h1
      exact ⟨e, rfl⟩

theorem allocB_step {B : Nat} {σ σ' : St} {κ : Commit} {outs : Outs} (hI : AInv B σ)
    (h : runC mrunR (AllocB B) σ κ = some (σ', outs)) : AInv B σ' := by
  cases κ with
  | inv p o args w =>
    simp only [runC] at h
    split at h
    · rename_i σ1 Z o1 hok
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      intro i hi
      rcases invoke_ok_alloc hok i hi with h1 | ⟨e, rfl⟩
      · exact hI i h1
      · right; simp only [AllocB]; have := Nat.le_max_left B (bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w)); omega
    · cases h
  | mc p ops =>
    simp only [runC] at h
    split at h
    · rename_i σ1 M hM
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      obtain ⟨ops', -, hmc, hMM, -⟩ := metaCommitR_ok hM
      obtain ⟨ws, hws, rfl, hMeq, -, -⟩ := metaCommit_ok hmc
      intro i hi
      rw [show (State.alloc ⟨ws.F, ws.alloc⟩ : List Nat) = ws.alloc from rfl, applyOps_alloc hws,
        List.mem_append] at hi
      rcases hi with h1 | h1
      · exact hI i h1
      · right
        rw [← hMeq, hMM] at h1
        simp only [AllocB, List.mem_map] at h1
        obtain ⟨n, _, rfl⟩ := h1
        have := Nat.le_max_left B (bnd (σ.alloc ++ live L0 σ.F ++ litsR ops)); omega
    · cases h

theorem runScript_pres {A : Allocator} {slots : List (Nat × Nat × Nat)} (P : St → Prop)
    (hP : ∀ σ κ σ' outs, P σ → runC mrunR A σ κ = some (σ', outs) → P σ') :
    ∀ (cs : List SCommit) (σ : St) (θ θf : Theta) (σf : St), P σ →
      runScript mrunR A slots σ θ cs = some (θf, σf) → P σf := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θf σf hσ h
    simp only [runScript, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hσ
  | cons c cs ih =>
    intro σ θ θf σf hσ h
    simp only [runScript] at h
    split at h
    · cases h
    generalize SCommit.ren (instS slots θ) c = c' at h
    cases c' with
    | mc p ops =>
      simp only at h
      split at h
      · rename_i σ1 M hM
        exact ih _ _ _ _ (hP σ (.mc p ops) σ1 [] hσ (by simp only [runC, hM])) h
      · cases h
    | inv p o args w =>
      simp only at h
      split at h
      · rename_i σ1 Z outs hI
        exact ih _ _ _ _ (hP σ (.inv p o args w) σ1 outs hσ (by simp only [runC, hI])) h
      · cases h

theorem good_step {B : Nat} {σ σ' : St} {κ : Commit} {outs : Outs} (h : Reachable σ ∧ AInv B σ)
    (hr : runC mrunR (AllocB B) σ κ = some (σ', outs)) : Reachable σ' ∧ AInv B σ' :=
  ⟨h.1.step (step_of_admC (admC_of_runC hr)), allocB_step h.2 hr⟩

theorem kreach_good {B : Nat} {τ : Mode} {pK : Nat} {VK : List Nat} {σ₀ σ : St} (h0 : Reachable σ₀ ∧ AInv B σ₀)
    (h : KReach mrunR (AllocB B) τ pK VK σ₀ σ) : Reachable σ ∧ AInv B σ := by
  induction h with
  | refl => exact h0
  | step _ _ hr ih => exact good_step ih hr

theorem map_fix {f : Val → Val} : ∀ {l : List Val}, (∀ v ∈ l, f v = v) → l.map f = l
  | [], _ => rfl
  | v :: l, h => by
    rw [List.map_cons, h v List.mem_cons_self, map_fix (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem two_elems {l : List Nat} {a b : Nat} (hnd : l.Nodup) (hS : SetEq l [a, b]) (hab : a ≠ b) :
    l = [a, b] ∨ l = [b, a] := by
  have hp : l.Perm [a, b] := (List.perm_ext_iff_of_nodup hnd (by simp [hab])).2 hS
  have hlen := hp.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hx := (hS x).1 (by simp)
    have hy := (hS y).1 (by simp)
    have hxy : x ≠ y := by simp at hnd; exact hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  · simp at hlen

/-! ## MC-T10c -/

section Main
variable {srt : List Nat → List Nat} {K : Tmpl (SCl srt)} {B : Nat} {θ : Theta} {σ₀ : St}

/-- One `addVertex` from any K-reachable state (A3(a) with the allocator's own
choice, ν = strict; A2). -/
theorem add_step {κ : Kap} (hK : AccK mrunR .frozen κ .strict genesis (SCl srt) K)
    (h3 : A3 K θ .strict (KReach mrunR (AllocB B) .frozen K.pK (K.VKθ θ) σ₀))
    (h2 : A2 K θ mrunR (AllocB B) .frozen (KReach mrunR (AllocB B) .frozen K.pK (K.VKθ θ) σ₀))
    {σ : St} (hσ : KReach mrunR (AllocB B) .frozen K.pK (K.VKθ θ) σ₀ σ) :
    ∃ σ', KReach mrunR (AllocB B) .frozen K.pK (K.VKθ θ) σ₀ σ' ∧
      ∃ v, v ∉ clEnts (K.alpha θ σ) ∧ SEq (clAdd (K.alpha θ σ) v) (K.alpha θ σ') := by
  have hv0 : bnd (clEnts (K.alpha θ σ)) ∉ clEnts (K.alpha θ σ) := fun h => by have := lt_bnd h; omega
  have hA := (h3 σ hσ () [] rfl (fun i hi => by simp [argIds] at hi)).1
    ⟨_, _, rfl, _, hv0, rfl⟩ 0 trivial
    ((AllocB B).inv σ 0 (K.inst θ (K.tau ())) (K.inp () []) (K.WK θ σ () []))
  rcases hA with ⟨σ', Z, outs, hok⟩ | hin | ⟨hν, -⟩
  · have hrun : runC mrunR (AllocB B) σ (.inv 0 (K.inst θ (K.tau ())) (K.inp () []) (K.WK θ σ () [])) =
        some (σ', outs) := by simp only [runC, hok]
    refine ⟨σ', KReach.step (κ := .inv 0 (K.inst θ (K.tau ())) (K.inp () []) (K.WK θ σ () [])) hσ trivial hrun, ?_⟩
    have hA2 := h2 σ hσ (.inv 0 (K.inst θ (K.tau ())) (K.inp () []) (K.WK θ σ () [])) σ' outs trivial hrun
    have hrz := hA2.2.2 () [] ⟨0, K.WK θ σ () [], rfl⟩
    obtain ⟨-, s', ret, hops, hseq, -⟩ := hA2.2.1 () [] hrz
    obtain ⟨-, v, hv, heq⟩ := hops
    injection heq with hs' _
    subst hs'
    exact ⟨v, hv, hseq⟩
  · exact absurd hin ((admAlloc_B B).2 _ _ _ _ _)
  · cases hν

end Main

/-- **MC-T10c.** For every listing order and every κ, `S_cl^≺` is not accommodated
(frozen, strict, from genesis) on Model-C4.4. -/
theorem not_acc_cl {srt : List Nat → List Nat} (hs : ListFn srt) (κ : Kap) :
    ¬ Acc mrunR .frozen κ .strict genesis (SCl srt) := by
  rintro ⟨K, hK⟩
  -- every Ident written in K
  let Kids : List Nat := K.script.flatMap scIds ++ K.VK ++ Query.idents (K.Q ()) ++
    (K.inpQ () []).filterMap Val.ident?
  let B := bnd Kids
  obtain ⟨θ, σ₀, hI, hA0, hA1, hA2, hA3, hA4, hA5, -⟩ := hK (AllocB B) (admAlloc_B B)
  have hg0 : Reachable σ₀ ∧ AInv B σ₀ :=
    runScript_pres (A := AllocB B) (slots := K.slots) (fun σ => Reachable σ ∧ AInv B σ)
      (fun σ κ σ' outs h hr => good_step h hr) K.script genesis [] θ σ₀
      ⟨reachable_genesis, fun i hi => Or.inl hi⟩ hI
  -- ents(α σ₀) = ∅ (A0(ii))
  have he0 : clEnts (K.alpha θ σ₀) = [] := by
    obtain ⟨π₀, -, h⟩ := hA0.init
    have : K.alpha θ σ₀ VR = [] := (h VR).nil_iff.2 rfl
    simp [clEnts, this]
  -- two addVertex steps
  obtain ⟨σ₁, hσ₁, v1, -, hs1⟩ := add_step (κ := κ) hK hA3 hA2 (KReach.refl)
  obtain ⟨σ₂, hσ₂, v2, hv2, hs2⟩ := add_step (κ := κ) hK hA3 hA2 hσ₁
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
  have hg2 := kreach_good hg0 hσ₂
  have hbig : ∀ v ∈ clEnts (K.alpha θ σ₂), v ∉ genesisIds ∧ B ≤ v := by
    intro v hv
    obtain ⟨⟨h, -, vs, hvs, hid⟩, hrel⟩ := hA1.ents σ₂ hσ₂ v hv
    have hf : Fact.user h vs ∈ σ₂.F := mem_rows.1 hvs
    have hval : v ∈ (Fact.user h vs : FactL).vals := List.mem_filterMap.2 ⟨.id v, hid, rfl⟩
    have hng : v ∉ genesisIds := by
      rcases Quintessence.C44.inv_ent hg2.1 _ hf rfl v hval with ⟨q, m, s, hr⟩ | ⟨hng, -⟩
      · have := (Quintessence.C44.defined_of_present hg2.1).1 _ _ _ _ hr
        rw [hrel] at this; cases this
      · exact hng
    have hal : v ∈ σ₂.alloc := Quintessence.C44.inv_id hg2.1 v
      (List.mem_flatMap.2 ⟨_, hf, by simp only [Fact.idents]; exact List.mem_cons_of_mem _ hval⟩)
    rcases hg2.2 v hal with h | h
    · exact absurd h hng
    · exact ⟨hng, h⟩
  have h1 := hbig v1 ((hE2 v1).2 (by simp))
  have h2 := hbig v2 ((hE2 v2).2 (by simp))
  -- the transposition
  let π := swapF v1 v2
  have hp := swapF_perm h1.1 h2.1
  have fixLt : ∀ x, x < B → π x = x := by
    intro x hx
    have a1 : x ≠ v1 := by omega
    have a2 : x ≠ v2 := by omega
    simp [π, swapF, a1, a2]
  have hKids : ∀ x ∈ Kids, π x = x := fun x hx => fixLt x (lt_bnd hx)
  have hKF : KFix K π := by
    refine ⟨fun c hc x hx => hKids x ?_, fun x hx => hKids x ?_, fun q x hx => hKids x ?_⟩
    · simp only [Kids, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inl ⟨c, hc, hx⟩))
    · simp only [Kids, List.mem_append]; exact Or.inl (Or.inl (Or.inr hx))
    · cases q; simp only [Kids, List.mem_append]; exact Or.inl (Or.inr hx)
  have hin : K.inpQ () (([] : List Val).map (Val.ren π)) = (K.inpQ () []).map (Val.ren π) := by
    rw [List.map_nil]
    refine (map_fix (fun v hv => ?_)).symm
    cases v with
    | id i =>
      show Val.id (π i) = Val.id i
      rw [hKids i (by simp only [Kids, List.mem_append]; exact Or.inr (List.mem_filterMap.2 ⟨.id i, hv, rfl⟩))]
    | _ => rfl
  have hfix : ∀ i ∈ (genesis : St).alloc ++ genesisIds, π i = i := fun i hi => by
    rcases List.mem_append.1 hi with h | h <;> exact hp.2.2 i h
  have key := thG_obs_clean hK (obsResp_cl hs) (admAlloc_B B) hI hσ₂ ⟨hp.1, hp.2.1⟩ hfix
    (genesis_fix hp.2.2) hKF () [] hin rfl (fun i hi => by simp [argIds] at hi)
  change OutEq (SOut.seq ((srt (clEnts ((K.alpha θ σ₂).ren π))).map (fun v => [Val.id v])))
    (SOut.ren π (SOut.seq ((srt (clEnts (K.alpha θ σ₂))).map (fun v => [Val.id v])))) at key
  have hsw : SetEq ((clEnts (K.alpha θ σ₂)).map π) (clEnts (K.alpha θ σ₂)) := by
    have hm := SetEq.map π hE2
    have e : [v1, v2].map π = [v2, v1] := by simp [π, swapF, hne, Ne.symm hne]
    rw [e] at hm
    intro x
    rw [hm x, hE2 x]
    simp [or_comm]
  rw [clEnts_ren, hs.1 _ _ hsw] at key
  rcases two_elems (hs.2 _).2 (SetEq.trans (hs.2 _).1 hE2) hne with e | e <;>
    rw [e] at key <;> simp [OutEq, SOut.ren, renLL, Val.ren, π, swapF, hne, Ne.symm hne] at key

/-- **MC-T10c for `≺ = <`.** -/
theorem not_acc_cl_lt (κ : Kap) : ¬ Acc mrunR .frozen κ .strict genesis (SCl srtLt) :=
  not_acc_cl listFn_lt κ

end Quintessence.C44.ThG
