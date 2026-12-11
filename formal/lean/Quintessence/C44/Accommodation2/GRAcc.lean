import Quintessence.C44.Accommodation2.GRSpec

/-!
# MC-T20 `acc_gr`: `S_GR` is accommodated by `K_gr` on Model-C4.4 (F-015)

Status: **Machine-checked.**

`acc_gr : Acc mrunR .frozen .strict .strict genesis SGR`, i.e.
`A^{frozen, strictly-transparent, strict}(F₄.₄, M, σ_g, S_GR)` via the template `KGr`
(documented in `GRDefs.lean`), with every clause: the script succeeds, A0(ii)–(v),
A1(i)–(iv), A2, A3(a)–(c), A4, A5, T1 (with the entity column `j_E = (Vtx, 0)`), T2
(both invariants by own **state** constraints `C1`, `C2`), `V_K = V_S = {Vtx, Edge}`,
and the label maps are disjoint; **for every admissible allocator**.

As in F-013, every condition is first proved over the choice-free relations
(`C44.Steps σ₀` and `AdmC`): `a1_core`, `a2_core`, `a3_core`, `a4_core`, `a5_core`,
`t1_core`. Only `ok` outcomes of `invoke`/`metaCommitR` and the invariant lemmas of
Model-C4.4 are used.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.AccGR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc (pK srt_str AdmC admC_of_runC step_of_admC steps_of_kreach rows_setEq)
open Quintessence.C44.Acc2

/-! ## The template -/

/-- Script slot names (E-Slot), disjoint from the batch-internal slots `1000`, `1001`
and from every literal of the script. -/
def SV : Nat := 3000
def SE : Nat := 3001
def SAV : Nat := 3002
def SRV : Nat := 3003
def SAE : Nat := 3004
def SRE : Nat := 3005
def SC1 : Nat := 3006
def SC2 : Nat := 3007
def gslots : List (Nat × Nat × Nat) :=
  [(SV, 0, 0), (SE, 0, 1), (SAV, 0, 2), (SRV, 0, 3), (SAE, 0, 4), (SRE, 0, 5), (SC1, 0, 6), (SC2, 0, 7)]

def gTau : GOp → Nat
  | .addVertex => SAV
  | .removeVertex => SRV
  | .addEdge => SAE
  | .removeEdge => SRE

def gQ : GOb → Query
  | .vertices => qVerts SV
  | .label => qLabel SV
  | .outEdges => qOutE SE

def gRz (θ : Theta) (σ : St) : Commit → Option (GOp × List Val)
  | .inv _ o args _ =>
    if o = instS gslots θ SAV then some (.addVertex, args)
    else if o = instS gslots θ SRV then some (.removeVertex, args)
    else if o = instS gslots θ SAE then some (.addEdge, args)
    else if o = instS gslots θ SRE then some (.removeEdge, args)
    else none
  | .mc .. => none

def gLam : GOp → Nat → Res Formula Query → Prop
  | .addVertex, _, _ => False
  | _, 0, r => r = .fail absentL
  | _, _, _ => False

def gDecO : GOp → Dec
  | .addVertex => .comp .single (.out 0)
  | _ => .unit

/-- **`K_gr`.** -/
def KGr : Tmpl SGR where
  pK := pK
  script := [.mc pK scriptG]
  slots := gslots
  VK := [SV, SE]
  tau := gTau
  inp := fun _ a => a
  inpQ := fun _ a => a
  rz := gRz
  WK := fun _ _ _ _ => []
  Q := gQ
  decQ := fun _ => .set
  decO := gDecO
  alpha := fun θ σ r => if r = VTX then rows σ.F (instS gslots θ SV)
    else if r = EDGE then rows σ.F (instS gslots θ SE) else []
  lam := gLam
  LamW := fun r => r = .malformed
  eta := fun r => if r = VTX then SV else SE
  entCol := some (VTX, 0)

def thG (v e aV rV aE rE c1 c2 : Nat) : Theta := [[some v, some e, some aV, some rV, some aE, some rE, some c1, some c2]]

section Basic
variable {v e aV rV aE rE c1 c2 : Nat}

theorem VK_eq : KGr.VKθ (thG v e aV rV aE rE c1 c2) = [v, e] := rfl
theorem VS_eq : KGr.VS (thG v e aV rV aE rE c1 c2) = [v, e] := rfl
theorem alphaV (σ : St) : KGr.alpha (thG v e aV rV aE rE c1 c2) σ VTX = rows σ.F v := rfl
theorem alphaE (σ : St) : KGr.alpha (thG v e aV rV aE rE c1 c2) σ EDGE = rows σ.F e := rfl
theorem alphaO (σ : St) {r : Nat} (h0 : r ≠ VTX) (h1 : r ≠ EDGE) :
    KGr.alpha (thG v e aV rV aE rE c1 c2) σ r = [] := by
  show (if r = VTX then _ else if r = EDGE then _ else []) = []
  rw [if_neg h0, if_neg h1]

theorem tau_inst (o : GOp) : KGr.inst (thG v e aV rV aE rE c1 c2) (KGr.tau o) =
    match o with | .addVertex => aV | .removeVertex => rV | .addEdge => aE | .removeEdge => rE := by
  cases o <;> rfl

theorem rz_inv (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) :
    KGr.rz (thG v e aV rV aE rE c1 c2) σ (.inv p o args w) =
      if o = aV then some (.addVertex, args) else if o = rV then some (.removeVertex, args)
      else if o = aE then some (.addEdge, args) else if o = rE then some (.removeEdge, args) else none := rfl

theorem rz_mc (σ : St) (p : Nat) (ops : List MetaOpR) :
    KGr.rz (thG v e aV rV aE rE c1 c2) σ (.mc p ops) = none := rfl

/-- `α` reads `Vtx`/`Edge` rows; equal rows give `SEq` states. -/
theorem alpha_seq {σ σ' : St} (hv : SetEq (rows σ'.F v) (rows σ.F v)) (he : SetEq (rows σ'.F e) (rows σ.F e)) :
    SEq (KGr.alpha (thG v e aV rV aE rE c1 c2) σ') (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) := by
  intro r
  by_cases h0 : r = VTX
  · subst h0; exact hv
  by_cases h1 : r = EDGE
  · subst h1; exact he
  rw [alphaO _ h0 h1, alphaO _ h0 h1]; exact SetEq.refl _

theorem ents_alpha {σ : St} (hK : GF v e aV rV aE rE σ.F) {x : Nat} :
    x ∈ gEnts (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) ↔ ∃ l, [Val.id x, l] ∈ rows σ.F v := by
  rw [mem_gEnts, alphaV]
  constructor
  · rintro ⟨t, ht, h0⟩
    obtain ⟨i, l, rfl⟩ := hK.typV t ht
    simp at h0; subst h0
    exact ⟨_, ht⟩
  · rintro ⟨l, h⟩
    exact ⟨_, h, rfl⟩

theorem ents_seq {s s' : SSt} (h : SEq s s') {x : Nat} : x ∈ gEnts s ↔ x ∈ gEnts s' := by
  rw [mem_gEnts, mem_gEnts]
  constructor
  · rintro ⟨t, ht, h0⟩; exact ⟨t, (h VTX t).1 ht, h0⟩
  · rintro ⟨t, ht, h0⟩; exact ⟨t, (h VTX t).2 ht, h0⟩

end Basic

/-! ## The script, for every admissible allocator -/

theorem slots_ok : slotsOK gslots [] (SCommit.idents (.mc pK scriptG)) = true := by decide

theorem script_ren : SCommit.ren (instS gslots []) (.mc pK scriptG) = .mc pK scriptG := rfl

theorem instantiate_KGr {A : Allocator} (hA : AdmAlloc A) :
    ∃ v e aV rV aE rE c1 c2, GdG v e aV rV aE rE c1 c2 ∧
      metaCommitR genesis pK scriptG [v, e, aV, rV, aE, rE, c1, c2] =
        .ok (σG v e aV rV aE rE c1 c2) [v, e, aV, rV, aE, rE, c1, c2] ∧
      instantiate mrunR genesis KGr A = some (thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2) := by
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hM, hg, hrun⟩ := scriptG_run (hA.1 genesis pK scriptG)
  refine ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hM ▸ hrun, ?_⟩
  unfold instantiate
  simp only [KGr, runScript, slots_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren]
  show (match mrunR genesis pK scriptG (A.mc genesis pK scriptG) with
    | .ok σ' M => runScript mrunR A gslots σ' ([] ++ [M.map some]) []
    | _ => none) = _
  unfold mrunR
  rw [hrun, hM]
  rfl

theorem ws_false {code : Code Formula Query} (hW : code.Wsig = []) {args : List Val} {x : Nat × List Val}
    {w : List (Nat × List Val)} : wellShaped code args (x :: w) = false := by
  simp [wellShaped, hW]

theorem progS_v {v e : Nat} {F : List FactL} (hve : v ≠ e) : progS F [v, e] (.pre v) = rows F v := by simp [progS]
theorem progS_e {v e : Nat} {F : List FactL} : progS F [v, e] (.pre e) = rows F e := by simp [progS]

/-! ## The conditions, over the choice-free relations -/

section Core
variable {v e aV rV aE rE c1 c2 : Nat} (hg : GdG v e aV rV aE rE c1 c2)
  (hr0 : Reachable (σG v e aV rV aE rE c1 c2))
include hg hr0

abbrev R0 (v e aV rV aE rE c1 c2 : Nat) : St → Prop := fun σ => Steps (σG v e aV rV aE rE c1 c2) σ

/-- **A2** for every admitted commit (any principal, any choice). -/
theorem a2_core : ∀ σ, R0 v e aV rV aE rE c1 c2 σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    (KGr.rz (thG v e aV rV aE rE c1 c2) σ κ = none →
      SEq (KGr.alpha (thG v e aV rV aE rE c1 c2) σ') (KGr.alpha (thG v e aV rV aE rE c1 c2) σ)) ∧
    (∀ o arg, KGr.rz (thG v e aV rV aE rE c1 c2) σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, SGR.ops o (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) arg (.ok s' ret) ∧
        SEq s' (KGr.alpha (thG v e aV rV aE rE c1 c2) σ') ∧
        (KGr.IsTau (thG v e aV rV aE rE c1 c2) κ o arg → OutEq ((KGr.decO o).runO outs) ret)) ∧
    (∀ o arg, KGr.IsTau (thG v e aV rV aE rE c1 c2) κ o arg →
      KGr.rz (thG v e aV rV aE rE c1 c2) σ κ = some (o, arg)) := by
  intro σ hs κ σ' outs hκ
  have hS := ginv hg hr0 hs
  have hK := hS.K
  obtain ⟨hve, d1, d2, d3, d4, d5, d6⟩ := gd_ne hg
  have hd : aV ≠ rV ∧ aV ≠ aE ∧ aV ≠ rE ∧ rV ≠ aE ∧ rV ≠ rE ∧ aE ≠ rE := ⟨d1, d2, d3, d4, d5, d6⟩
  cases κ with
  | mc p ops =>
    obtain ⟨⟨M, h⟩, _⟩ := hκ
    refine ⟨fun _ => alpha_seq (rows_setEq (Acc.meta_rows h v)) (rows_setEq (Acc.meta_rows h e)),
      fun o arg h => (by rw [rz_mc] at h; cases h), fun o arg ⟨_, _, h⟩ => (by cases h)⟩
  | inv p o args w =>
    obtain ⟨zf, Z, h⟩ := hκ
    -- the reverse clause (`IsTau ⇒ rz`), for every case
    have htau : ∀ o' arg, KGr.IsTau (thG v e aV rV aE rE c1 c2) (.inv p o args w) o' arg →
        KGr.rz (thG v e aV rV aE rE c1 c2) σ (.inv p o args w) = some (o', arg) := by
      rintro o' arg ⟨p', w', he⟩
      simp only [Commit.inv.injEq] at he
      obtain ⟨_, ho, ha, _⟩ := he
      subst ha
      rw [rz_inv]
      cases o'
      · have ho' : o = aV := ho; rw [ho', if_pos rfl]
      · have ho' : o = rV := ho; rw [ho', if_neg (Ne.symm d1), if_pos rfl]
      · have ho' : o = aE := ho; rw [ho', if_neg (Ne.symm d2), if_neg (Ne.symm d4), if_pos rfl]
      · have ho' : o = rE := ho; rw [ho', if_neg (Ne.symm d3), if_neg (Ne.symm d5), if_neg (Ne.symm d6), if_pos rfl]
    refine ⟨?_, ?_, htau⟩
    · intro hrz
      rcases gr_effect hS hd h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨n1, n2, n3, n4, hv, he⟩
      · rw [rz_inv] at hrz; simp at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d1] at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d2, Ne.symm d4] at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d3, Ne.symm d5, Ne.symm d6] at hrz
      · exact alpha_seq (rows_setEq hv) (rows_setEq he)
    · intro o' arg hrz
      rcases gr_effect hS hd h with ⟨ho, l, rfl, rfl, hz, rfl, rfl⟩ |
        ⟨ho, x, rfl, rfl, hx, hp, rfl, rfl⟩ | ⟨ho, a, l, b, rfl, rfl, ha, hb, hp, rfl, rfl⟩ |
        ⟨ho, a, l, b, rfl, rfl, ha, hb, hp, rfl, rfl⟩ | ⟨n1, n2, n3, n4, _, _⟩
      · subst o; rw [rz_inv] at hrz; simp at hrz; obtain ⟨rfl, rfl⟩ := hrz
        have hzn : zf (0, []) ∉ gEnts (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) := by
          rw [ents_alpha hK]
          rintro ⟨l', hl'⟩
          exact hz (inv_id hS.R _ (live_of_row (mem_rows.1 hl') (by simp)))
        refine ⟨by simp [argIds, Val.ident?], _, .val (.id (zf (0, []))),
          ⟨l, rfl, _, hzn, _, rfl, fun t => ?_, fun r hr => ?_⟩, SEq.refl _, fun _ => rfl⟩
        · rw [alphaV, alphaV]; exact rows_addV_v p l zf
        · simp only [List.mem_singleton] at hr
          by_cases h1 : r = EDGE
          · subst h1; rw [alphaE, alphaE]; exact fun t => rows_addV_e p l zf hK.ve
          · rw [alphaO _ hr h1, alphaO _ hr h1]; exact SetEq.refl _
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d1] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simpa [argIds, Val.ident?] using hx, _, .unit,
          ⟨x, rfl, Or.inr ⟨(ents_alpha hK).2 hp, _, rfl, fun t => ?_, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · rw [alphaV, alphaV]; exact rows_remV_v p x zf hK
        · rw [alphaE, alphaE]; exact rows_remV_e p x zf hK
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [alphaO _ hr.1 hr.2, alphaO _ hr.1 hr.2]; exact SetEq.refl _
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d2, Ne.symm d4] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simp [argIds, Val.ident?, ha, hb], _, .unit,
          ⟨a, l, b, rfl, Or.inr ⟨(ents_alpha hK).2 hp.1, (ents_alpha hK).2 hp.2, _, rfl, fun t => ?_,
            fun r hr => ?_⟩⟩, SEq.refl _, fun _ => rfl⟩
        · rw [alphaE, alphaE]; exact rows_addE_e p a b l zf
        · simp only [List.mem_singleton] at hr
          by_cases h1 : r = VTX
          · subst h1; rw [alphaV, alphaV]; exact fun t => rows_addE_v p a b l zf hK.ve
          · rw [alphaO _ h1 hr, alphaO _ h1 hr]; exact SetEq.refl _
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d3, Ne.symm d5, Ne.symm d6] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simp [argIds, Val.ident?, ha, hb], _, .unit,
          ⟨a, l, b, rfl, Or.inr ⟨by rw [alphaE]; exact hp, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · rw [alphaE, alphaE]; exact rows_remE p a b l zf
        · simp only [List.mem_singleton] at hr
          by_cases h1 : r = VTX
          · subst h1; rw [alphaV, alphaV]; exact fun t => rows_remE_v p a b l zf hK.ve
          · rw [alphaO _ h1 hr, alphaO _ h1 hr]; exact SetEq.refl _
      · rw [rz_inv] at hrz; simp [n1, n2, n3, n4] at hrz

/-- **A5** (new entities only by `addVertex`), from A2: `ents` is `SEq`-invariant. -/
theorem a5_core : ∀ σ, R0 v e aV rV aE rE c1 c2 σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    ∀ x ∈ SGR.ents (KGr.alpha (thG v e aV rV aE rE c1 c2) σ'), x ∉ SGR.ents (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) →
      ∃ o arg s' ret, KGr.rz (thG v e aV rV aE rE c1 c2) σ κ = some (o, arg) ∧
        SGR.ops o (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) arg (.ok s' ret) ∧
        SEq s' (KGr.alpha (thG v e aV rV aE rE c1 c2) σ') ∧ x ∈ SGR.ents s' := by
  intro σ hs κ σ' outs hκ x hx hn
  obtain ⟨h1, h2, _⟩ := a2_core hg hr0 σ hs κ σ' outs hκ
  cases hrz : KGr.rz (thG v e aV rV aE rE c1 c2) σ κ with
  | none => exact absurd ((ents_seq (h1 hrz)).1 hx) hn
  | some oa =>
    obtain ⟨o, arg⟩ := oa
    obtain ⟨_, s', ret, hop, hseq, _⟩ := h2 o arg hrz
    exact ⟨o, arg, s', ret, rfl, hop, hseq, (ents_seq hseq).2 hx⟩

variable {reach : St → Prop} (hR : ∀ σ, reach σ → R0 v e aV rV aE rE c1 c2 σ)
include hR

/-- **A3** (a)–(c), for every principal and every allocator choice. -/
theorem a3_core : A3 KGr (thG v e aV rV aE rE c1 c2) .strict reach := by
  intro σ hs o arg hsort hids
  have hS := ginv hg hr0 (hR σ hs)
  have hK := hS.K
  have hsig : SGR.Sigma (KGr.alpha (thG v e aV rV aE rE c1 c2) σ) := sigma_of
    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact alphaO σ hr.1 hr.2)
    hK.typV hK.typE hK.fn hK.ends
  rw [show KGr.WK (thG v e aV rV aE rE c1 c2) σ o arg = [] from rfl,
    show KGr.inp o arg = arg from rfl]
  -- malformed for any non-empty witness list
  have hmal : ∀ {code : Code Formula Query} {o' : Nat}, findOp σ.F o' = some code → code.Wsig = [] →
      ∀ p x w zf, invoke L0 σ p o' arg (x :: w) zf = .malformed :=
    fun hop hW p x w zf => invoke_eq_malformed hop (ws_false hW)
  cases o with
  | addVertex =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨l, rfl⟩ := srt_str ha
    refine ⟨fun _ p _ zf => ?_, fun ℓ hf => ?_⟩
    · cases hadm : admissible L0 σ (litsI aV [.str l] []) [zf (0, [])]
      · exact Or.inr (Or.inl (invoke_addV_inadm p l zf hK hadm))
      · exact Or.inl ⟨_, _, _, invoke_addV p l zf hK hadm⟩
    · obtain ⟨_, _, _, _, _, h, _⟩ := hf; cases h
  | removeVertex =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨x, rfl⟩ := srt_id ha
    have hx : x ∈ σ.alloc := hids x (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
      rcases h with ⟨_, h⟩ | ⟨hx', _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_remV_present p x zf hK ((ents_alpha hK).1 hx') hx⟩
    · obtain ⟨x', he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
      rcases h with ⟨hab, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have hf' : ∀ p zf, invoke L0 σ p rV [.id x] [] zf = .fail absentL :=
          fun p zf => invoke_remV_absent p x zf hK (fun h => hab ((ents_alpha hK).2 h)) hx
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf' p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf' p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opRV rfl p y w zf))
      · cases h
  | addEdge =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 hsort
    obtain ⟨a', rfl⟩ := srt_id ha
    obtain ⟨l, rfl⟩ := srt_str hb
    obtain ⟨b', rfl⟩ := srt_id hc
    have ha' : a' ∈ σ.alloc := hids a' (by simp [argIds, Val.ident?])
    have hb' : b' ∈ σ.alloc := hids b' (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨_, _, _, he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨h1, h2, _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_addE_ok p a' b' l zf hK ⟨(ents_alpha hK).1 h1, (ents_alpha hK).1 h2⟩ ha' hb'⟩
    · obtain ⟨_, _, _, he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨hab, hl⟩ | ⟨_, _, _, h, _⟩
      · cases hl
        have hf' : ∀ p zf, invoke L0 σ p aE [.id a', .str l, .id b'] [] zf = .fail absentL :=
          fun p zf => invoke_addE_absent p a' b' l zf hK
            (fun h => hab ⟨(ents_alpha hK).2 h.1, (ents_alpha hK).2 h.2⟩) ha' hb'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf' p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf' p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opAE rfl p y w zf))
      · cases h
  | removeEdge =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 hsort
    obtain ⟨a', rfl⟩ := srt_id ha
    obtain ⟨l, rfl⟩ := srt_str hb
    obtain ⟨b', rfl⟩ := srt_id hc
    have ha' : a' ∈ σ.alloc := hids a' (by simp [argIds, Val.ident?])
    have hb' : b' ∈ σ.alloc := hids b' (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨_, _, _, he, h⟩ := hok
      simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨h1, _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_remE_present p a' b' l zf hK (by rw [alphaE] at h1; exact h1) ha' hb'⟩
    · obtain ⟨_, _, _, he, h⟩ := hf
      simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rcases h with ⟨hab, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have hf' : ∀ p zf, invoke L0 σ p rE [.id a', .str l, .id b'] [] zf = .fail absentL :=
          fun p zf => invoke_remE_absent p a' b' l zf hK (by rw [alphaE] at hab; exact hab) ha' hb'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf' p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf' p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opRE rfl p y w zf))
      · cases h

/-- **A4** (`vertices`, `label`, `outEdges`). -/
theorem a4_core : A4 KGr (thG v e aV rV aE rE c1 c2) reach := by
  intro σ hs q arg hsort hids
  have hK := (ginv hg hr0 (hR σ hs)).K
  rw [VK_eq, show ∀ R, (KGr.decQ q).runQ R = .set (dedup R) from fun _ => rfl,
    show KGr.inpQ q arg = arg from rfl]
  cases q with
  | vertices =>
    rw [show Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .vertices) = qVerts v from rfl]
    show SetEq _ _
    intro t
    rw [mem_dedup, mem_qVerts, progS_v hK.ve]
    show _ ↔ t ∈ (gEnts _).map _
    rw [List.mem_map]
    constructor
    · rintro ⟨y, l, hy, hl, hm, rfl⟩
      obtain ⟨i, rfl⟩ := srt_id hy
      exact ⟨i, (ents_alpha hK).2 ⟨l, hm⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨l, hl⟩ := (ents_alpha hK).1 hi
      obtain ⟨_, l', he⟩ := hK.typV _ hl
      simp only [List.cons.injEq] at he
      obtain ⟨_, rfl, _⟩ := he
      exact ⟨_, _, rfl, rfl, hl, rfl⟩
  | label =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨x, rfl⟩ := srt_id ha
    rw [show Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .label) = qLabel v from rfl]
    show SetEq _ _
    intro t
    rw [mem_dedup, mem_qLabel, progS_v hK.ve]
    show _ ↔ t ∈ (KGr.alpha (thG v e aV rV aE rE c1 c2) σ VTX).filterMap _
    rw [alphaV, List.mem_filterMap]
    simp only [obsParams, List.getD_cons_zero]
    constructor
    · rintro ⟨l, _, hm, rfl, _⟩
      exact ⟨_, hm, by simp⟩
    · rintro ⟨r, hr, he⟩
      obtain ⟨i, l, rfl⟩ := hK.typV r hr
      simp only [List.getD_cons_zero, List.getD_cons_succ] at he
      split at he
      · rename_i hix
        cases he
        refine ⟨.str l, rfl, by rw [← hix]; exact hr, rfl, rfl⟩
      · cases he
  | outEdges =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨x, rfl⟩ := srt_id ha
    rw [show Query.ren (KGr.inst (thG v e aV rV aE rE c1 c2)) (KGr.Q .outEdges) = qOutE e from rfl]
    show SetEq _ _
    intro t
    rw [mem_dedup, mem_qOutE, progS_e]
    show _ ↔ t ∈ (KGr.alpha (thG v e aV rV aE rE c1 c2) σ EDGE).filterMap _
    rw [alphaE, List.mem_filterMap]
    simp only [obsParams, List.getD_cons_zero]
    constructor
    · rintro ⟨l, w, _, _, hm, rfl, _⟩
      exact ⟨_, hm, by simp⟩
    · rintro ⟨r, hr, he⟩
      obtain ⟨i, l, j, rfl⟩ := hK.typE r hr
      simp only [List.getD_cons_zero, List.getD_cons_succ] at he
      split at he
      · rename_i hix
        cases he
        refine ⟨.str l, .id j, rfl, rfl, by rw [← hix]; exact hr, rfl, rfl⟩
      · cases he

/-- **A1** (i)–(iv). -/
theorem a1_core : A1 KGr (thG v e aV rV aE rE c1 c2) genesis reach where
  local_ := by
    intro σ σ' h
    exact (alpha_seq (fun t => (h v (by simp [VK_eq]) t).symm) (fun t => (h e (by simp [VK_eq]) t).symm)).symm
  defined := by
    intro σ hs
    have hK := (ginv hg hr0 (hR σ hs)).K
    exact sigma_of
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact alphaO σ hr.1 hr.2)
      hK.typV hK.typE hK.fn hK.ends
  equiv := by
    intro π hP hfix σ r
    show SetEq (if r = VTX then rows (σ.F.map (Fact.ren π)) (π v)
        else if r = EDGE then rows (σ.F.map (Fact.ren π)) (π e) else [])
      (renLL π (if r = VTX then rows σ.F v else if r = EDGE then rows σ.F e else []))
    split
    · rw [rows_ren hP.1]; exact SetEq.refl _
    · split
      · rw [rows_ren hP.1]; exact SetEq.refl _
      · exact SetEq.refl _
  ents := by
    intro σ hs x hx
    have hs' := hR σ hs
    have hS := ginv hg hr0 hs'
    obtain ⟨l, hl⟩ := (ents_alpha hS.K).1 hx
    refine ⟨⟨v, by simp [VK_eq], _, hl, by simp⟩, ?_⟩
    cases hrel : relOf σ.F x with
    | none => rfl
    | some qms =>
      obtain ⟨q, m, s⟩ := qms
      exact absurd rfl (vnorel hg hr0 hs' x l hl x q m s ((relOf_iff (inv_uniq hS.R)).1 hrel))

/-- **T1** (`η(Vtx) = Vtx`, `η(Edge) = Edge`, entity column `(Vtx, 0)`). -/
theorem t1_core : T1 KGr (thG v e aV rV aE rE c1 c2) reach where
  inj := by rw [VS_eq]; simp [(gd_ne hg).1]
  sub := by rw [VS_eq, VK_eq]; intro h hh; exact hh
  rel := by
    intro σ _ r hr
    simp only [SGR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact SetEq.refl _
    · exact SetEq.refl _
  ent := by
    intro E j h
    simp only [KGr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [SGR], fun σ _ x => ?_⟩
    show x ∈ gEnts _ ↔ _
    rw [mem_gEnts, alphaV]
    rfl
  entNeeded := fun _ => rfl

end Core

/-! ## A0, T2, labels -/

theorem a0_gr {v e aV rV aE rE c1 c2 : Nat} (hg : GdG v e aV rV aE rE c1 c2) :
    A0 KGr (thG v e aV rV aE rE c1 c2) genesis (σG v e aV rV aE rE c1 c2) .frozen .strict where
  init := by
    refine ⟨id, ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩, fun r => ?_⟩
    show SetEq (if r = VTX then rows (FG v e aV rV aE rE c1 c2) v
      else if r = EDGE then rows (FG v e aV rV aE rE c1 c2) e else []) (renLL id [])
    have h1 : rows (FG v e aV rV aE rE c1 c2) v = [] := by simp [FG, rows]
    have h2 : rows (FG v e aV rV aE rE c1 c2) e = [] := by simp [FG, rows]
    rw [h1, h2]
    split
    · exact SetEq.refl _
    · split <;> exact SetEq.refl _
  vk := by
    intro h hh
    rw [VK_eq] at hh
    have h7 := hg.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h7
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · refine ⟨⟨[.ident, .str], by simp [σG, FG, KGr]⟩, by simp [σG], ?_⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
    · refine ⟨⟨[.ident, .str, .ident], by simp [σG, FG, KGr]⟩, by simp [σG], ?_⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
  seals := by
    intro h hh o ho
    rw [VK_eq] at hh
    have h7 := hg.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h7
    have hgen : ∀ x, 7 ≤ x → x ∉ (genesis : St).alloc := by
      intro x hx; simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    simp only [σG, FG, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Fact.seal.injEq] at ho
    rcases ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hgen _ h7.2.2.1, pK, codeAddV v, by simp [σG, FG]⟩
    · exact ⟨hgen _ h7.2.2.2.1, pK, codeRemV v e, by simp [σG, FG]⟩
    · exact ⟨hgen _ h7.2.2.2.1, pK, codeRemV v e, by simp [σG, FG]⟩
    · exact ⟨hgen _ h7.2.2.2.2.1, pK, codeAddE v e, by simp [σG, FG]⟩
    · exact ⟨hgen _ h7.2.2.2.2.2.1, pK, codeRemE e, by simp [σG, FG]⟩
  strictG := by
    intro _ g a b H k b0 b1 rev hm
    simp [σG, FG] at hm

/-- **T2**: `Inv_GR(1)` by the own state constraint `C1`, `Inv_GR(2)` by `C2`. -/
theorem t2_gr {v e aV rV aE rE c1 c2 : Nat} :
    T2 KGr (thG v e aV rV aE rE c1 c2) (σG v e aV rV aE rE c1 c2) := by
  intro I hI
  simp only [SGR, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl
  · have hren : Formula.ren (KGr.etaF (thG v e aV rV aE rE c1 c2)) (c1F (.pre VTX)) = c1F (.pre v) := rfl
    refine ⟨c1, c1F (.post v), by simp [σG, FG, KGr], ?_, ?_, Or.inl ⟨rfl, fun F hF => ?_⟩⟩
    · intro h hh; rw [VK_eq]; simp [scope, L0, c1F, Formula.refs, Ref.head] at hh; simp [hh]
    · intro h hh; rw [hren] at hh; simpa [scope, L0, c1F, Formula.refs, Ref.head] using hh
    · rw [hren]; unfold holdsPlain
      exact eval_c1.2 (eval_c1.1 hF)
  · have hren : Formula.ren (KGr.etaF (thG v e aV rV aE rE c1 c2)) (c2F (.pre VTX) (.pre EDGE)) =
        c2F (.pre v) (.pre e) := rfl
    refine ⟨c2, c2F (.post v) (.post e), by simp [σG, FG, KGr], ?_, ?_, Or.inl ⟨rfl, fun F hF => ?_⟩⟩
    · intro h hh; rw [VK_eq]; simp [scope, L0, c2F, Formula.refs, Ref.head] at hh
      rcases hh with rfl | rfl <;> simp
    · intro h hh; rw [hren] at hh; simpa [scope, L0, c2F, Formula.refs, Ref.head] using hh
    · rw [hren]; unfold holdsPlain
      exact eval_c2.2 (eval_c2.1 hF)

theorem lam_gr : KGr.lamDisjoint := by
  refine ⟨fun o ℓ ℓ' r hne h1 h2 => ?_, fun o ℓ r hw hl => ?_⟩
  · cases o <;> rcases ℓ with _ | ℓ <;> rcases ℓ' with _ | ℓ' <;> simp_all [KGr, gLam]
  · cases o <;> rcases ℓ with _ | ℓ <;> simp_all [KGr, gLam]

theorem strict_gr {v e aV rV aE rE c1 c2 : Nat} :
    SetEq (KGr.VKθ (thG v e aV rV aE rE c1 c2)) (KGr.VS (thG v e aV rV aE rE c1 c2)) := by
  rw [VK_eq, VS_eq]; exact SetEq.refl _

/-! ## MC-T20 -/

/-- **MC-T20 (`acc_gr`)**: `A^{frozen, strictly-transparent, strict}(F₄.₄, M, σ_g, S_GR)`
via `K_gr`, on Model-C4.4 (`mrunR` = `metaCommitR`), for every admissible allocator. -/
theorem acc_gr : Acc mrunR .frozen .strict .strict genesis SGR := by
  refine ⟨KGr, fun A hA => ?_⟩
  obtain ⟨v, e, aV, rV, aE, rE, c1, c2, hg, hrun, hI⟩ := instantiate_KGr hA
  have hr0 : Reachable (σG v e aV rV aE rE c1 c2) := Steps.single (.mc pK _ _ hrun)
  have hsub : ∀ σ, KReach mrunR A .frozen KGr.pK (KGr.VKθ (thG v e aV rV aE rE c1 c2))
      (σG v e aV rV aE rE c1 c2) σ → R0 v e aV rV aE rE c1 c2 σ := fun σ h => steps_of_kreach h
  refine ⟨thG v e aV rV aE rE c1 c2, σG v e aV rV aE rE c1 c2, hI, a0_gr hg, a1_core hg hr0 hsub, ?_,
    a3_core hg hr0 hsub, a4_core hg hr0 hsub, ?_, fun _ => ⟨t1_core hg hr0 hsub, t2_gr⟩, fun _ => strict_gr, lam_gr⟩
  · intro σ hσ κ σ' outs _ hrun'
    exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')
  · intro σ hσ κ σ' outs _ hrun'
    exact a5_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C44.AccGR
