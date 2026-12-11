import Quintessence.C44.Accommodation2.TBInv

/-!
# MC-T21-style `acc_tb`: `S_TB` is accommodated by `K_tb` on Model-C4.4 (F-015) — conditions

Status: **Machine-checked.** The template `KTB` (§3.6 style; `V_K = {Row, Total}`,
`V_S = {Row}`, transparent, not strictly), `rid` (row entities are never registered
heads), and A0–A5, T1, T2, the label maps, over the choice-free relations
(`Steps σ₀`, `AdmC`), hence for every state-based and history-based allocator.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.Acc2

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc

/-! ## Entities -/

theorem mem_tbEnts {s : SSt} {x : Nat} : x ∈ tbEnts s ↔ ∃ t ∈ s ROW, t[0]? = some (.id x) := by
  unfold tbEnts
  rw [List.mem_filterMap]
  apply exists_congr; intro t
  apply and_congr Iff.rfl
  match t with
  | [] => simp
  | a :: l => cases a <;> simp

theorem ents_seq {s s' : SSt} (h : SEq s s') {x : Nat} : x ∈ tbEnts s ↔ x ∈ tbEnts s' := by
  rw [mem_tbEnts, mem_tbEnts]
  constructor
  · rintro ⟨t, ht, h0⟩; exact ⟨t, (h ROW t).1 ht, h0⟩
  · rintro ⟨t, ht, h0⟩; exact ⟨t, (h ROW t).2 ht, h0⟩

theorem mem_live_row {F : List FactL} {h : Nat} {t : List Val} {i : Nat} (hm : t ∈ rows F h)
    (hi : Val.id i ∈ t) : i ∈ live L0 F :=
  List.mem_flatMap.2 ⟨.user h t, mem_rows.1 hm, by
    simp only [Fact.idents, List.mem_cons, List.mem_filterMap]; exact Or.inr ⟨.id i, hi, rfl⟩⟩

theorem adm_one {σ : St} {ls : List Nat} {z : Nat} (h : admissible L0 σ ls [z] = true) :
    z ∉ σ.alloc ∧ z ∉ live L0 σ.F := by
  simp only [admissible, fresh, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_append, not_or] at h
  exact ⟨h.2.1.1, h.2.1.2⟩

/-! ## `rid`: row entities are never registered heads -/

section Rid
variable {R T oI oU oD g1 g2 g3 : Nat}

theorem rid (hg : GdTB [R, T, oI, oU, oD, g1, g2, g3]) (hr0 : Reachable (σ0T R T oI oU oD g1 g2 g3)) {σ : St}
    (hs : Steps (σ0T R T oI oU oD g1 g2 g3) σ) :
    ∀ t ∈ rows σ.F R, ∀ i, Val.id i ∈ t → ∀ q m s, Fact.rel i q m s ∉ σ.F := by
  induction hs with
  | refl => intro t ht; simp [σTB, FTB, rows] at ht
  | @tail σ1 σ2 hs1 st ih =>
    obtain ⟨hR1, hK, hsR, hsT⟩ := tinv hg hr0 hs1
    obtain ⟨_, n12, n13, n23⟩ := gd_ne hg
    cases st with
    | inv p o args w zf Z outs h =>
      have hrel := fun {i q m s} => rel_invoke (r := i) (q := q) (m := m) (s := s) h
      rcases tb_effect hK hsR hsT ⟨n12, n13, n23⟩ h with
        ⟨_, k, d, _, _, _, hadm, he, _⟩ | ⟨_, x, d, k0, v0, _, _, _, hp, he, _⟩ |
        ⟨_, x, k0, v0, _, _, _, hp, he, _⟩ | ⟨_, _, _, hu, _⟩
      · intro t ht i hi q m s hm
        rw [hrel] at hm
        rw [he] at ht
        rcases (rowsR_ins p k d zf σ1.F hK t).1 ht with ht | rfl
        · exact ih t ht i hi q m s hm
        · simp at hi; subst hi
          exact (adm_one hadm).1 ((inv_meta.1 σ1 hR1).1 _ _ _ _ hm).2
      · intro t ht i hi q m s hm
        rw [hrel] at hm
        rw [he] at ht
        rcases (rowsR_upd p x zf σ1.F hK hp d t).1 ht with ⟨ht, _⟩ | rfl
        · exact ih t ht i hi q m s hm
        · simp at hi; rw [hi] at hm
          exact ih _ hp x (by simp) q m s hm
      · intro t ht i hi q m s hm
        rw [hrel] at hm
        rw [he] at ht
        exact ih t ((rowsR_del p x zf σ1.F hK t).1 ht).1 i hi q m s hm
      · intro t ht i hi q m s hm
        rw [hrel] at hm
        exact ih t (mem_rows.2 ((hu t).1 (mem_rows.1 ht))) i hi q m s hm
    | mc p ops M h =>
      intro t ht i hi q m s hm
      have ht1 : t ∈ rows σ1.F R := mem_rows.2 ((meta_rows h R t).1 (mem_rows.1 ht))
      rcases rel_new_meta h hm with h1 | h1
      · exact ih t ht1 i hi q m s h1
      · obtain ⟨_, _, _, _, hadm⟩ := metaCommitR_ok h
        exact ((admissibleMR_iff.1 hadm).1.2 i h1).2.1 (mem_live_row ht1 hi)

end Rid

/-! ## The template -/

def SR : Nat := 2000
def ST : Nat := 2001
def SI : Nat := 2002
def SU : Nat := 2003
def SD : Nat := 2004
def tslots : List (Nat × Nat × Nat) :=
  [(SR, 0, 0), (ST, 0, 1), (SI, 0, 2), (SU, 0, 3), (SD, 0, 4), (2005, 0, 5), (2006, 0, 6), (2007, 0, 7)]

def tTau : TBOp → Nat
  | .insert => SI
  | .update => SU
  | .delete => SD

def tQ : TBOb → Query
  | .lookup => qLookup SR
  | .total => qTotal ST

def tRz (θ : Theta) (σ : St) : Commit → Option (TBOp × List Val)
  | .inv _ o args _ =>
    if o = instS tslots θ SI then some (.insert, args)
    else if o = instS tslots θ SU then some (.update, args)
    else if o = instS tslots θ SD then some (.delete, args)
    else none
  | .mc .. => none

def tLam : TBOp → Nat → Res Formula Query → Prop
  | .insert, 0, r => r = .fail dupL
  | .update, 1, r => r = .fail absentL
  | .delete, 1, r => r = .fail absentL
  | _, _, _ => False

def tDecO : TBOp → Dec
  | .insert => .comp .single (.out 0)
  | _ => .unit

def tDecQ : TBOb → Dec
  | .lookup => .set
  | .total => .single

/-- **`K_tb`.** -/
def KTB : Tmpl STB where
  pK := pK
  script := [.mc pK scriptTB]
  slots := tslots
  VK := [SR, ST]
  tau := tTau
  inp := fun _ a => a
  inpQ := fun _ a => a
  rz := tRz
  WK := fun _ _ _ _ => []
  Q := tQ
  decQ := tDecQ
  decO := tDecO
  alpha := fun θ σ r => if r = ROW then rows σ.F (instS tslots θ SR) else []
  lam := tLam
  LamW := fun r => r = .malformed
  eta := fun _ => SR
  entCol := some (ROW, 0)

def thT (R T oI oU oD g1 g2 g3 : Nat) : Theta := [[some R, some T, some oI, some oU, some oD, some g1, some g2, some g3]]

section Basic
variable {R T oI oU oD g1 g2 g3 : Nat}

theorem VK_eq : KTB.VKθ (thT R T oI oU oD g1 g2 g3) = [R, T] := rfl
theorem VS_eq : KTB.VS (thT R T oI oU oD g1 g2 g3) = [R] := rfl
theorem alphaR (σ : St) : KTB.alpha (thT R T oI oU oD g1 g2 g3) σ ROW = rows σ.F R := rfl
theorem alphaO (σ : St) {r : Nat} (h0 : r ≠ ROW) : KTB.alpha (thT R T oI oU oD g1 g2 g3) σ r = [] := by
  show (if r = ROW then _ else []) = []
  rw [if_neg h0]

theorem rz_inv (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) :
    KTB.rz (thT R T oI oU oD g1 g2 g3) σ (.inv p o args w) =
      if o = oI then some (.insert, args) else if o = oU then some (.update, args)
      else if o = oD then some (.delete, args) else none := rfl

theorem rz_mc (σ : St) (p : Nat) (ops : List MetaOpR) : KTB.rz (thT R T oI oU oD g1 g2 g3) σ (.mc p ops) = none := rfl

theorem alpha_seq {σ σ' : St} (h : SetEq (rows σ'.F R) (rows σ.F R)) :
    SEq (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ') (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) := by
  intro r
  by_cases h0 : r = ROW
  · subst h0; exact h
  · rw [alphaO _ h0, alphaO _ h0]; exact SetEq.refl _

theorem ents_alpha {σ : St} {F : List FactL} (hF : σ.F = F) (hT : Typ3 (rows F R)) {x : Nat} :
    x ∈ tbEnts (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) ↔ ∃ k v, [Val.id x, .str k, .int v] ∈ rows F R := by
  rw [mem_tbEnts, alphaR, hF]
  constructor
  · rintro ⟨t, ht, h0⟩
    obtain ⟨i, k, v, rfl⟩ := hT t ht
    simp at h0; subst h0
    exact ⟨_, _, ht⟩
  · rintro ⟨k, v, h⟩
    exact ⟨_, h, rfl⟩

end Basic

theorem slots_ok : slotsOK tslots [] (SCommit.idents (.mc pK scriptTB)) = true := by decide

theorem script_ren : SCommit.ren (instS tslots []) (.mc pK scriptTB) = .mc pK scriptTB := rfl

theorem instantiate_KTB {A : Allocator} (hA : AdmAlloc A) :
    ∃ R T oI oU oD g1 g2 g3, GdTB [R, T, oI, oU, oD, g1, g2, g3] ∧
      metaCommitR genesis pK scriptTB [R, T, oI, oU, oD, g1, g2, g3] =
        .ok (σTB R T oI oU oD g1 g2 g3) [R, T, oI, oU, oD, g1, g2, g3] ∧
      instantiate mrunR genesis KTB A = some (thT R T oI oU oD g1 g2 g3, σTB R T oI oU oD g1 g2 g3) := by
  obtain ⟨R, T, oI, oU, oD, g1, g2, g3, hM, hg, hrun⟩ := script_runTB (hA.1 genesis pK scriptTB)
  refine ⟨R, T, oI, oU, oD, g1, g2, g3, hM ▸ hg, hM ▸ hrun, ?_⟩
  unfold instantiate
  simp only [KTB, runScript, slots_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren]
  show (match mrunR genesis pK scriptTB (A.mc genesis pK scriptTB) with
    | .ok σ' M => runScript mrunR A tslots σ' ([] ++ [M.map some]) []
    | _ => none) = _
  unfold mrunR
  rw [hrun, hM]
  rfl

theorem ws_false {code : Code Formula Query} (hW : code.Wsig = []) {args : List Val} {x : Nat × List Val}
    {w : List (Nat × List Val)} : wellShaped code args (x :: w) = false := by
  simp [wellShaped, hW]

/-- `noDup` from typed rows. -/
theorem nodup_srt {X : List (List Val)} (hT : Typ3 X) {k : Str} :
    (¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ X) ↔ ¬ ∃ r v, [r, .str k, v] ∈ X := by
  apply not_congr
  constructor
  · rintro ⟨r, v, _, _, h⟩; exact ⟨r, v, h⟩
  · rintro ⟨r, v, h⟩
    obtain ⟨i, a, b, e⟩ := hT _ h
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, _, rfl, _⟩ := e
    exact ⟨_, _, rfl, rfl, h⟩

theorem dedup_single {l : List (List Val)} {a : List Val} (h : ∀ t, t ∈ l ↔ t = a) : dedup l = [a] := by
  have hp : (dedup l).Perm [a] := by
    apply (List.perm_ext_iff_of_nodup (nodup_dedup _) (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩)).2
    intro t; rw [mem_dedup, h, List.mem_singleton]
  exact List.perm_singleton.1 hp

/-! ## The conditions, over the choice-free relations -/

section Core
variable {R T oI oU oD g1 g2 g3 : Nat} (hg : GdTB [R, T, oI, oU, oD, g1, g2, g3])
  (hr0 : Reachable (σ0T R T oI oU oD g1 g2 g3))
include hg hr0

abbrev R0 (R T oI oU oD g1 g2 g3 : Nat) : St → Prop := fun σ => Steps (σ0T R T oI oU oD g1 g2 g3) σ

/-- **A2** for every admitted commit (any principal, any choice). -/
theorem a2_core : ∀ σ, R0 R T oI oU oD g1 g2 g3 σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    (KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ = none →
      SEq (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ') (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ)) ∧
    (∀ o arg, KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, STB.ops o (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) arg (.ok s' ret) ∧
        SEq s' (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ') ∧
        (KTB.IsTau (thT R T oI oU oD g1 g2 g3) κ o arg → OutEq ((KTB.decO o).runO outs) ret)) ∧
    (∀ o arg, KTB.IsTau (thT R T oI oU oD g1 g2 g3) κ o arg →
      KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ = some (o, arg)) := by
  intro σ hs κ σ' outs hκ
  obtain ⟨hR, hK, hsR, hsT⟩ := tinv hg hr0 hs
  obtain ⟨hRT, d1, d2, d3⟩ := gd_ne hg
  cases κ with
  | mc p ops =>
    obtain ⟨⟨M, h⟩, _⟩ := hκ
    exact ⟨fun _ => alpha_seq (rows_setEq (Acc.meta_rows h R)),
      fun o arg h => (by rw [rz_mc] at h; cases h), fun o arg ⟨_, _, h⟩ => (by cases h)⟩
  | inv p o args w =>
    obtain ⟨zf, Z, h⟩ := hκ
    have htau : ∀ o' arg, KTB.IsTau (thT R T oI oU oD g1 g2 g3) (.inv p o args w) o' arg →
        KTB.rz (thT R T oI oU oD g1 g2 g3) σ (.inv p o args w) = some (o', arg) := by
      rintro o' arg ⟨p', w', he⟩
      simp only [Commit.inv.injEq] at he
      obtain ⟨_, ho, ha, _⟩ := he
      subst ha
      rw [rz_inv]
      cases o'
      · have ho' : o = oI := ho; rw [ho', if_pos rfl]
      · have ho' : o = oU := ho; rw [ho', if_neg (Ne.symm d1), if_pos rfl]
      · have ho' : o = oD := ho; rw [ho', if_neg (Ne.symm d2), if_neg (Ne.symm d3), if_pos rfl]
    refine ⟨?_, ?_, htau⟩
    · intro hrz
      rcases tb_effect hK hsR hsT ⟨d1, d2, d3⟩ h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨n1, n2, n3, hu, _⟩
      · rw [rz_inv] at hrz; simp at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d1] at hrz
      · rw [rz_inv] at hrz; simp [Ne.symm d2, Ne.symm d3] at hrz
      · exact alpha_seq (rows_setEq hu)
    · intro o' arg hrz
      rcases tb_effect hK hsR hsT ⟨d1, d2, d3⟩ h with ⟨ho, k, d, rfl, rfl, hnk, hadm, rfl, rfl⟩ |
        ⟨ho, x, d, k0, v0, rfl, rfl, hx, hp, rfl, rfl⟩ | ⟨ho, x, k0, v0, rfl, rfl, hx, hp, rfl, rfl⟩ |
        ⟨n1, n2, n3, _, _⟩
      · subst o; rw [rz_inv] at hrz; simp at hrz; obtain ⟨rfl, rfl⟩ := hrz
        have hzn : zf (0, []) ∉ tbEnts (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) := by
          rw [ents_alpha rfl hK.typR]
          rintro ⟨k', v', hm⟩
          exact (adm_one hadm).2 (mem_live_row hm (by simp))
        refine ⟨by simp [argIds, Val.ident?], _, .val (.id (zf (0, []))),
          ⟨.str k, .int d, rfl, Or.inr ⟨(nodup_srt hK.typR).1 hnk, _, _, hzn, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · exact rowsR_ins p k d zf σ.F hK t
        · rw [alphaO _ hr, alphaO _ hr]; exact SetEq.refl _
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d1] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simpa [argIds, Val.ident?] using hx, _, .unit,
          ⟨.id x, .int d, rfl, Or.inr ⟨⟨_, _, hp⟩, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · show t ∈ rows _ R ↔ _
          rw [rowsR_upd p x zf σ.F hK hp d t]
          apply or_congr Iff.rfl
          constructor
          · rintro rfl; exact ⟨_, _, hp, rfl⟩
          · rintro ⟨k, v, hm, rfl⟩
            have := (head_x_iff x σ.F hK hp hm).1 rfl
            simp only [List.cons.injEq] at this
            rw [this.2.1]
        · rw [alphaO _ hr, alphaO _ hr]; exact SetEq.refl _
      · subst o; rw [rz_inv] at hrz; simp [Ne.symm d2, Ne.symm d3] at hrz; obtain ⟨rfl, rfl⟩ := hrz
        refine ⟨by simpa [argIds, Val.ident?] using hx, _, .unit,
          ⟨.id x, rfl, Or.inr ⟨⟨_, _, hp⟩, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · exact rowsR_del p x zf σ.F hK t
        · rw [alphaO _ hr, alphaO _ hr]; exact SetEq.refl _
      · rw [rz_inv] at hrz; simp [n1, n2, n3] at hrz

/-- **A5** from A2 (`ents` is `SEq`-invariant). -/
theorem a5_core : ∀ σ, R0 R T oI oU oD g1 g2 g3 σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    ∀ x ∈ STB.ents (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ'), x ∉ STB.ents (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) →
      ∃ o arg s' ret, KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ = some (o, arg) ∧
        STB.ops o (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ) arg (.ok s' ret) ∧
        SEq s' (KTB.alpha (thT R T oI oU oD g1 g2 g3) σ') ∧ x ∈ STB.ents s' := by
  intro σ hs κ σ' outs hκ x hx hn
  obtain ⟨h1, h2, _⟩ := a2_core hg hr0 σ hs κ σ' outs hκ
  cases hrz : KTB.rz (thT R T oI oU oD g1 g2 g3) σ κ with
  | none => exact absurd ((ents_seq (h1 hrz)).1 hx) hn
  | some oa =>
    obtain ⟨o, arg⟩ := oa
    obtain ⟨_, s', ret, hop, hseq, _⟩ := h2 o arg hrz
    exact ⟨o, arg, s', ret, rfl, hop, hseq, (ents_seq hseq).2 hx⟩

variable {reach : St → Prop} (hR : ∀ σ, reach σ → R0 R T oI oU oD g1 g2 g3 σ)
include hR

/-- **A3** (a)–(c), for every principal and every allocator choice. -/
theorem a3_core : A3 KTB (thT R T oI oU oD g1 g2 g3) .strict reach := by
  intro σ hs o arg hsort hids
  obtain ⟨_, hK, _, _⟩ := tinv hg hr0 (hR σ hs)
  obtain ⟨F, alloc⟩ := σ
  rw [show KTB.WK (thT R T oI oU oD g1 g2 g3) ⟨F, alloc⟩ o arg = [] from rfl, show KTB.inp o arg = arg from rfl]
  have hmal : ∀ {code : Code Formula Query} {o' : Nat}, findOp F o' = some code → code.Wsig = [] →
      ∀ p x w zf, invoke L0 ⟨F, alloc⟩ p o' arg (x :: w) zf = .malformed :=
    fun hop hW p x w zf => invoke_eq_malformed (σ := ⟨F, alloc⟩) hop (ws_false hW)
  cases o with
  | insert =>
    obtain ⟨k, d, rfl⟩ := args_si hsort
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨k', d', he, h⟩ := hok
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨hnk, _⟩
      · cases h
      rcases invoke_ins_any hK alloc p k d zf ((nodup_srt hK.typR).2 hnk) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · obtain ⟨k', d', he, h⟩ := hf
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      rcases h with ⟨hdup, hl⟩ | ⟨_, _, _, _, h, _⟩
      · cases hl
        have hdup' : ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R :=
          Classical.byContradiction fun hc => (nodup_srt hK.typR).1 hc hdup
        have hf : ∀ p zf, invoke L0 ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .fail dupL :=
          fun p zf => invoke_ins_dup hK alloc p k d zf hdup'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons x w => exact Or.inr (Or.inr (hmal hK.opI rfl p x w zf))
      · cases h
  | update =>
    obtain ⟨x, d, rfl⟩ := args_ii hsort
    have hx : x ∈ alloc := hids x (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', d', he, h⟩ := hok
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      rcases h with ⟨_, h⟩ | ⟨⟨k, v, hm⟩, _⟩
      · cases h
      obtain ⟨i, a, b, e⟩ := hK.typR _ hm
      simp only [List.cons.injEq] at e; obtain ⟨_, rfl, rfl, _⟩ := e
      exact Or.inl ⟨_, _, _, invoke_upd p x zf F hK alloc d hx hm⟩
    · obtain ⟨x', d', he, h⟩ := hf
      simp only [List.cons.injEq, and_true] at he; obtain ⟨rfl, rfl⟩ := he
      rcases h with ⟨habs, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have hf : ∀ p zf, invoke L0 ⟨F, alloc⟩ p oU [.id x, .int d] [] zf = .fail absentL :=
          fun p zf => invoke_upd_absent p x zf F hK alloc d hx habs
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opU rfl p y w zf))
      · cases h
  | delete =>
    obtain ⟨x, rfl⟩ := args_i hsort
    have hx : x ∈ alloc := hids x (by simp [argIds, Val.ident?])
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ hf => ?_⟩
    · obtain ⟨x', he, h⟩ := hok
      simp only [List.cons.injEq, and_true] at he; subst he
      rcases h with ⟨_, h⟩ | ⟨⟨k, v, hm⟩, _⟩
      · cases h
      obtain ⟨i, a, b, e⟩ := hK.typR _ hm
      simp only [List.cons.injEq] at e; obtain ⟨_, rfl, rfl, _⟩ := e
      exact Or.inl ⟨_, _, _, invoke_del p x zf F hK alloc hx hm⟩
    · obtain ⟨x', he, h⟩ := hf
      simp only [List.cons.injEq, and_true] at he; subst he
      rcases h with ⟨habs, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have hf : ∀ p zf, invoke L0 ⟨F, alloc⟩ p oD [.id x] [] zf = .fail absentL :=
          fun p zf => invoke_del_absent p x zf F hK alloc hx habs
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons y w => exact Or.inr (Or.inr (hmal hK.opD rfl p y w zf))
      · cases h

/-- **A4** (`lookup`, `total`). -/
theorem a4_core : A4 KTB (thT R T oI oU oD g1 g2 g3) reach := by
  intro σ hs q arg hsort hids
  obtain ⟨_, hK, _, _⟩ := tinv hg hr0 (hR σ hs)
  cases q with
  | lookup =>
    have : ∃ k : Str, arg = [.str k] := by
      match arg, hsort with
      | [a], h =>
        simp [STB, sortsMatch] at h
        obtain ⟨k, rfl⟩ := srt_str h
        exact ⟨k, rfl⟩
      | [], h => simp [STB, sortsMatch] at h
      | _ :: _ :: _, h => simp [STB, sortsMatch] at h
    obtain ⟨k, rfl⟩ := this
    rw [show Query.ren (KTB.inst (thT R T oI oU oD g1 g2 g3)) (KTB.Q .lookup) = qLookup R from rfl, VK_eq]
    show SetEq (dedup _) (tbLookup (.str k) (rows σ.F R))
    intro t
    rw [mem_dedup, tbLookup, mem_dedup, mem_qLookup (k := k) rfl, List.mem_filterMap]
    constructor
    · rintro ⟨r, v, _, _, hm, rfl⟩
      refine ⟨[r, .str k, v], by simpa [progS] using hm, by simp⟩
    · rintro ⟨u, hu, he⟩
      obtain ⟨i, a, b, rfl⟩ := hK.typR u hu
      simp only at he
      split at he
      · rename_i hak
        cases he
        refine ⟨.id i, .int b, rfl, rfl, ?_, rfl⟩
        rw [← hak]; simpa [progS] using hu
      · cases he
  | total =>
    have harg : arg = [] := by
      cases arg with
      | nil => rfl
      | cons a l => simp [STB, sortsMatch] at hsort
    subst harg
    rw [show Query.ren (KTB.inst (thT R T oI oU oD g1 g2 g3)) (KTB.Q .total) = qTotal T from rfl, VK_eq]
    have hmem : ∀ t, t ∈ evalQ (qTotal T) (progS σ.F [R, T]) (obsParams (KTB.inpQ .total [])) ↔
        t = [.int (sumSet vOf (rows σ.F R))] := by
      intro t
      rw [mem_qTotal, progS_T]
      constructor
      · rintro ⟨z, hz, rfl⟩; rw [(totOr0_iff hK.typT hK.tot z).1 hz]
      · rintro rfl; exact ⟨_, (totOr0_iff hK.typT hK.tot _).2 rfl, rfl⟩
    show OutEq (Dec.runQ .single (evalQ (qTotal T) (progS σ.F [R, T]) (obsParams (KTB.inpQ .total []))))
      (.val (.int (sumSet vOf (rows σ.F R))))
    simp only [Dec.runQ, Dec.run, dedup_single hmem, DV.toOut]
    rfl

/-- **A1** (i)–(iv). -/
theorem a1_core : A1 KTB (thT R T oI oU oD g1 g2 g3) genesis reach where
  local_ := by
    intro σ σ' h r
    by_cases h0 : r = ROW
    · subst h0; exact h R (by simp [VK_eq])
    · rw [alphaO _ h0, alphaO _ h0]; exact SetEq.refl _
  defined := by
    intro σ hs
    obtain ⟨_, hK, _, _⟩ := tinv hg hr0 (hR σ hs)
    refine ⟨fun r hr => alphaO σ (by simpa [STB] using hr), fun r hr t ht => ?_, fun I hI => ?_⟩
    · have hr' : r = ROW := by simpa [STB] using hr
      subst hr'
      obtain ⟨i, a, b, rfl⟩ := hK.typR t ht
      rfl
    · simp only [STB, List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl
      · exact eval_inv1F_iff.2 hK.fn
      · exact eval_inv2F_iff.2 hK.key
  equiv := by
    intro π hP hfix σ r
    show SetEq (if r = ROW then rows (σ.F.map (Fact.ren π)) (π R) else [])
      (renLL π (if r = ROW then rows σ.F R else []))
    split
    · rw [rows_ren hP.1]; exact SetEq.refl _
    · exact SetEq.refl _
  ents := by
    intro σ hs e he
    have hst := hR σ hs
    obtain ⟨_, hK, _, _⟩ := tinv hg hr0 hst
    obtain ⟨k, v, hm⟩ := (ents_alpha rfl hK.typR).1 he
    refine ⟨⟨R, by simp [VK_eq], _, hm, by simp⟩, ?_⟩
    cases hr : relOf σ.F e with
    | none => rfl
    | some x => exact absurd (relOf_mem hr) (rid hg hr0 hst _ hm e (by simp) _ _ _)

/-- **T1** (`η(Row) = Row`, entity column `(Row, 0)`). -/
theorem t1_core : T1 KTB (thT R T oI oU oD g1 g2 g3) reach where
  inj := by rw [VS_eq]; simp
  sub := by rw [VS_eq, VK_eq]; intro h hh; simp at hh; simp [hh]
  rel := by
    intro σ _ r hr
    have hr' : r = ROW := by simpa [STB] using hr
    subst hr'
    exact SetEq.refl _
  ent := by
    intro E j h
    simp only [KTB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [STB], fun σ _ x => mem_tbEnts⟩
  entNeeded := fun _ => rfl

end Core

/-! ## A0, T2, labels -/

theorem a0_tb {R T oI oU oD g1 g2 g3 : Nat} (hg : GdTB [R, T, oI, oU, oD, g1, g2, g3]) :
    A0 KTB (thT R T oI oU oD g1 g2 g3) genesis (σTB R T oI oU oD g1 g2 g3) .frozen .strict where
  init := by
    refine ⟨id, ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩, fun r => ?_⟩
    show SetEq (if r = ROW then rows (FTB R T oI oU oD g1 g2 g3) R else []) (renLL id [])
    split
    · simp [FTB, rows]; exact SetEq.refl _
    · exact SetEq.refl _
  vk := by
    intro h hh
    rw [VK_eq] at hh
    have h7 := hg.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · refine ⟨⟨[.ident, .str, .int], by simp [σTB, FTB, KTB]⟩, by simp [σTB], ?_⟩
      have := h7 h (by simp)
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
    · refine ⟨⟨[.int], by simp [σTB, FTB, KTB]⟩, by simp [σTB], ?_⟩
      have := h7 h (by simp)
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
  seals := by
    intro h hh o ho
    rw [VK_eq] at hh
    have h7 := hg.2
    have hno : o = oI ∨ o = oU ∨ o = oD := by
      simp only [σTB, FTB, List.mem_cons, List.not_mem_nil, or_false, Fact.seal.injEq, reduceCtorEq,
        false_or, or_false] at ho
      rcases ho with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      all_goals simp [h]
    have ho7 : 7 ≤ o := by rcases hno with rfl | rfl | rfl <;> exact h7 _ (by simp)
    refine ⟨by simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
    rcases hno with rfl | rfl | rfl
    · exact ⟨pK, codeIns R T, by simp [σTB, FTB]⟩
    · exact ⟨pK, codeUpd R T, by simp [σTB, FTB]⟩
    · exact ⟨pK, codeDel R T, by simp [σTB, FTB]⟩
  strictG := by
    intro _ g a b H k b0 b1 rev hm
    simp only [σTB, FTB, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm

/-- **T2**: `Inv_TB(1)`, `Inv_TB(2)` by the own state constraints `C1`, `C2`. -/
theorem t2_tb {R T oI oU oD g1 g2 g3 : Nat} : T2 KTB (thT R T oI oU oD g1 g2 g3) (σTB R T oI oU oD g1 g2 g3) := by
  intro I hI
  simp only [STB, List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl
  · have hren : Formula.ren (KTB.etaF (thT R T oI oU oD g1 g2 g3)) (inv1F .pre ROW) = inv1F .pre R := rfl
    refine ⟨g1, C1 R, by simp [σTB, FTB, KTB], ?_, ?_, Or.inl ⟨rfl, fun F hF => ?_⟩⟩
    · intro h hh; rw [VK_eq]; simp [scope, L0, C1, inv1F, at3, Formula.refs, Ref.head] at hh; simp [hh]
    · intro h hh; rw [hren] at hh; simpa [scope, L0, C1, inv1F, at3, Formula.refs, Ref.head] using hh
    · rw [hren]; unfold holdsPlain
      exact eval_inv1F_iff.2 (eval_inv1F_iff.1 hF)
  · have hren : Formula.ren (KTB.etaF (thT R T oI oU oD g1 g2 g3)) (inv2F .pre ROW) = inv2F .pre R := rfl
    refine ⟨g2, C2 R, by simp [σTB, FTB, KTB], ?_, ?_, Or.inl ⟨rfl, fun F hF => ?_⟩⟩
    · intro h hh; rw [VK_eq]; simp [scope, L0, C2, inv2F, at3, Formula.refs, Ref.head] at hh; simp [hh]
    · intro h hh; rw [hren] at hh; simpa [scope, L0, C2, inv2F, at3, Formula.refs, Ref.head] using hh
    · rw [hren]; unfold holdsPlain
      exact eval_inv2F_iff.2 (eval_inv2F_iff.1 hF)

theorem lam_tb : KTB.lamDisjoint := by
  refine ⟨fun o ℓ ℓ' r hne h1 h2 => ?_, fun o ℓ r hw hl => ?_⟩
  · cases o <;> simp only [KTB, tLam] at h1 h2 <;> (split at h1 <;> split at h2) <;> simp_all
  · simp only [KTB] at hw; subst hw
    cases o <;> simp only [KTB, tLam] at hl <;> split at hl <;> simp_all

end Quintessence.C44.Acc2
