import Quintessence.C44.Accommodation2.TRRun

/-!
# `K_tr`: the template, and its instantiation under every admissible allocator (F-015)

Status: **Machine-checked** (`tr_installR`, `tr_init_all`, `instantiate_KTR`, `lam_KTR`, `vs_KTR`).

**Template `K_tr`** (FS-14's eleven components plus T1's head map):
* `pK = 1`; script `[κ₁ = batchTR (meta-commit), κ₂ = invoke(⟨1,4⟩, [], [])]`;
  slots `Node = ⟨1,1⟩, Root = ⟨1,2⟩, Child = ⟨1,3⟩, init = ⟨1,4⟩, ins = ⟨1,5⟩,
  del = ⟨1,6⟩, mv = ⟨1,7⟩, root = ⟨2,1⟩` (0-based in Lean: `(0, j)`, `(1, 0)`);
* `V_K = V_S = {Node, Root, Child}` (so even `κ = strictly transparent` would hold for
  the `V_K = V_S` clause), `η = id` on `τ_TR`, entity column `(Node, 0)`;
* `τ(insertChild) = ins`, `τ(deleteLeaf) = del`, `τ(move) = mv`; `in` = identity; `W_K ≡ ∅`
  (every guard, including the cycle check, is witness-free);
* `rz`: an admitted invocation of `ins`/`del`/`mv` ↦ that operation on its `args`;
  everything else (including any `init`) ↦ `stutter`;
* `Q_children = {(i, y) : Child($1, i, y)}` with `dec = seq(0)`; `Q_label = {l : Node($1, l)}`
  with `dec = set`; `Q_parent = {p : ∃i. Child(p, i, $1)}` with `dec = set`;
* `dec_insertChild = single ∘ out(0)` (the `Out` query returns `z₀()`), others `unit`;
* `λ`: each §3.4 failure label ↦ `{fail("<label>")}`; `Λ_w = {malformed}`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc2

def SN : Nat := 2000
def SR : Nat := 2001
def SC : Nat := 2002
def SINIT : Nat := 2003
def SINS : Nat := 2004
def SDEL : Nat := 2005
def SMV : Nat := 2006
def SROOT : Nat := 2007

def trSlots : List (Nat × Nat × Nat) :=
  [(SN, 0, 0), (SR, 0, 1), (SC, 0, 2), (SINIT, 0, 3), (SINS, 0, 4), (SDEL, 0, 5), (SMV, 0, 6), (SROOT, 1, 0)]

def trTau : TROp → Nat
  | .insertChild => SINS
  | .deleteLeaf => SDEL
  | .move => SMV

def trQ : TROb → Query
  | .children => ⟨[(1, .int), (2, .ident)], [.var 1, .var 2], .rel (.pre SC) [.arg 0, .var 1, .var 2]⟩
  | .label => ⟨[(1, .str)], [.var 1], .rel (.pre SN) [.arg 0, .var 1]⟩
  | .parent => ⟨[(0, .ident), (1, .int)], [.var 0], .rel (.pre SC) [.var 0, .var 1, .arg 0]⟩

def trDecQ : TROb → Dec
  | .children => .seq 0
  | _ => .set

def trDecO : TROp → Dec
  | .insertChild => .comp .single (.out 0)
  | _ => .unit

def trRz (θ : Theta) (σ : St) : Commit → Option (TROp × List Val)
  | .inv _ o args _ =>
    if o = instS trSlots θ SINS then some (.insertChild, args)
    else if o = instS trSlots θ SDEL then some (.deleteLeaf, args)
    else if o = instS trSlots θ SMV then some (.move, args) else none
  | .mc .. => none

def trLam : TROp → Nat → Res Formula Query → Prop
  | .insertChild, 0, r => r = .fail absentL
  | .insertChild, 1, r => r = .fail badPosL
  | .deleteLeaf, 0, r => r = .fail absentL
  | .deleteLeaf, 2, r => r = .fail isRootL
  | .deleteLeaf, 3, r => r = .fail notLeafL
  | .move, 0, r => r = .fail absentL
  | .move, 2, r => r = .fail isRootL
  | .move, 4, r => r = .fail cycleL
  | .move, 1, r => r = .fail badPosL
  | _, _, _ => False

def trEta (r : Nat) : Nat := if r = NODE then SN else if r = ROOT then SR else SC

/-- **`K_tr`** for `S_TR`. -/
def KTR : Tmpl STR where
  pK := pK
  script := [.mc pK batchTR, .inv pK SINIT [] []]
  slots := trSlots
  VK := [SN, SR, SC]
  tau := trTau
  inp := fun _ a => a
  inpQ := fun _ a => a
  rz := trRz
  WK := fun _ _ _ _ => []
  Q := trQ
  decQ := trDecQ
  decO := trDecO
  alpha := fun θ σ r => if r = NODE then rows σ.F (instS trSlots θ SN)
    else if r = ROOT then rows σ.F (instS trSlots θ SR)
    else if r = CHILD then rows σ.F (instS trSlots θ SC) else []
  lam := trLam
  LamW := fun r => r = .malformed
  eta := trEta
  entCol := some (NODE, 0)

/-! ## Transport of the installation batch -/

/-- Side conditions on the allocator's choice for `κ₁`. -/
def GdTR (M : List Nat) : Prop := M.Nodup ∧ (∀ m ∈ M, 7 ≤ m) ∧ M.length = 15

theorem nMints_batch : (batchTR.map MetaOpR.nMints).sum = 15 := rfl

theorem tr_install_all {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat}
    (hg : GdTR [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8]) :
    metaCommit L0 genesis pK (opsTR n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
      .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8] :=
  script_transport hg.1 hg.2.1 tr_install7 rfl rfl

theorem tr_installR {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat}
    (hadm : admissibleMR genesis batchTR [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8] = true) :
    metaCommitR genesis pK batchTR [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8] =
      .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8] := by
  obtain ⟨hnd, h7, -⟩ := adm_genesis hadm
  unfold metaCommitR
  rw [hadm]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [resolve_batchTR]
  exact tr_install_all ⟨hnd, h7, rfl⟩

/-! ## Transport of `κ₂ = invoke(init)` -/

theorem findOp_init7 : findOp (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21).F 10 = some (codeInit 7 8) := by decide

theorem Tof_init7 :
    Tof (codeInit 7 8) pK [] [] (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21).F = [(0, [])] := by decide

section Init
variable {n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat}

abbrev ML (n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat) : List Nat :=
  [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8]

theorem σ0_ren (z : Nat) : State.ren (zetaL (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 ++ [z]))
    (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) = σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 := rfl

theorem σ0_ren' : State.ren (zetaL (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8))
    (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) = σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 := rfl

theorem σ1_ren (z : Nat) : State.ren (zetaL (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 ++ [z]))
    (σ1tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22) = σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z := rfl

theorem findOp_init (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8)) :
    findOp (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F oI = some (codeInit n r) := by
  have hπ := zetaL_inj hg.1 hg.2.1
  have h := findOp_ren hπ (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21).F 10
  rw [findOp_init7] at h
  rw [← σ0_ren']
  exact h

theorem Tof_init (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8)) :
    Tof (codeInit n r) pK [] [] (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F = [(0, [])] := by
  have hπ := zetaL_inj hg.1 hg.2.1
  have h := Tof_ren hπ (codeInit 7 8) pK [] [] (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21).F
  rw [Tof_init7] at h
  exact h

/-- An admissible choice for `κ₂` mints a fresh root. -/
theorem init_fresh (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8)) {zf : Nat × List Val → Nat}
    (hne : invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf ≠ .inadmissible) :
    zf (0, []) ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc := by
  intro hz
  apply hne
  apply invoke_eq_inadm (findOp_init hg) rfl (tooBig_zero rfl _) rfl rfl
  have : zsOf (codeInit n r) pK [] [] zf (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F = [zf (0, [])] := by
    simp [zsOf, Zof, Tof_init hg]
  rw [this]
  cases h : admissible L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (litsI oI [] []) [zf (0, [])]
  · rfl
  · exact absurd hz ((admissible_iff.1 h).2 (zf (0, [])) (List.mem_singleton_self _)).1

/-- **`κ₂` is admitted for every admissible choice**, with post-state `σ1tr … z`. -/
theorem tr_init_all (hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8)) {zf : Nat × List Val → Nat}
    (hne : invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf ≠ .inadmissible) :
    invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] [] zf =
      .ok (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 (zf (0, []))) [(0, [], zf (0, []))] [] := by
  have hz := init_fresh hg hne
  have hz' : zf (0, []) ∉ genesisIds ++ ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 := hz
  have hz7 : 7 ≤ zf (0, []) ∧ zf (0, []) ∉ ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 := by
    refine ⟨?_, fun h => hz' (List.mem_append_right _ h)⟩
    have h1 : zf (0, []) ∉ genesisIds := fun h => hz' (List.mem_append_left _ h)
    generalize zf (0, []) = a at h1
    simp only [genesisIds, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    omega
  have hnd : (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 ++ [zf (0, [])]).Nodup :=
    List.nodup_append.2 ⟨hg.1, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩,
      fun a ha b hb e => by rw [List.mem_singleton] at hb; subst hb; subst e; exact hz7.2 ha⟩
  have h7 : ∀ m ∈ ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 ++ [zf (0, [])], 7 ≤ m := by
    intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hg.2.1 m hm
    · rw [List.mem_singleton] at hm; subst hm; exact hz7.1
  have hπ := zetaL_inj hnd h7
  have h := invoke_ren hπ (zetaL_gen _) (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) pK 10 [] [] (zf0 22) zf
    (fun code hop e he => by
      rw [findOp_init7] at hop; cases hop
      rw [Tof_init7] at he
      simp only [List.mem_singleton] at he; subst he
      rfl)
  rw [tr_init7] at h
  simp only [Res.ren, List.map_cons, List.map_nil] at h
  rw [σ0_ren, σ1_ren] at h
  have e1 : zetaL (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 ++ [zf (0, [])]) 10 = oI := rfl
  have e2 : zetaL (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 ++ [zf (0, [])]) 22 = zf (0, []) := rfl
  rw [e1, e2] at h
  exact h

end Init

/-! ## Instantiation under every admissible allocator -/

def thTR (M : List Nat) (z : Nat) : Theta := [M.map some, [some z]]

theorem slots_ok1 : slotsOK trSlots [] (SCommit.idents (.mc pK batchTR)) = true := by decide

theorem script_ren1 : SCommit.ren (instS trSlots []) (.mc pK batchTR) = .mc pK batchTR := rfl

theorem instantiate_KTR {A : Allocator} (hA : AdmAlloc A) :
    ∃ n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z,
      GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      z ∉ (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).alloc ∧
      metaCommitR genesis pK batchTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) =
        .ok (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) ∧
      invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) =
        .ok (σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) [(0, [], z)] [] ∧
      instantiate mrunR genesis KTR A =
        some (thTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) z, σ1tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z) := by
  have hadm := hA.1 genesis pK batchTR
  obtain ⟨hnd, h7, hl⟩ := adm_genesis hadm
  rw [nMints_batch] at hl
  match hM : A.mc genesis pK batchTR, hl, hnd, h7, hadm with
  | [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8], _, hnd, h7, hadm =>
    have hg : GdTR (ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := ⟨hnd, h7, rfl⟩
    have hrun := tr_installR hadm
    have hne := hA.2 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
    have hinv := tr_init_all hg hne
    refine ⟨n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8, _, hg, init_fresh hg hne, hrun, hinv, ?_⟩
    unfold instantiate
    simp only [KTR, runScript, slots_ok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren1]
    show (match mrunR genesis pK batchTR (A.mc genesis pK batchTR) with
      | .ok σ' M => runScript mrunR A trSlots σ' ([] ++ [M.map some]) [.inv pK SINIT [] []]
      | _ => none) = _
    unfold mrunR
    rw [hM, hrun]
    simp only [runScript]
    rw [show slotsOK trSlots ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some])
        (SCommit.idents (.inv pK SINIT [] [])) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    show (match invoke L0 (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []
        (A.inv (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) pK oI [] []) with
      | .ok σ' Z _ => runScript mrunR A trSlots σ'
          ([] ++ [(ML n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).map some] ++
            [clauseIds Z (((findOp (σ0tr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8).F oI).map
              (fun (c : Code Formula Query) => c.N.length)).getD 0)]) []
      | _ => none) = _
    rw [hinv, findOp_init hg]
    rfl

/-! ## Template side conditions -/

theorem labels_distinct : absentL ≠ badPosL ∧ absentL ≠ isRootL ∧ absentL ≠ notLeafL ∧ absentL ≠ cycleL ∧
    badPosL ≠ isRootL ∧ badPosL ≠ notLeafL ∧ badPosL ≠ cycleL ∧ isRootL ≠ notLeafL ∧ isRootL ≠ cycleL ∧
    notLeafL ≠ cycleL := by decide

/-- **C-14-TMPL `lamDisjoint`** for `K_tr`. -/
theorem lam_KTR : KTR.lamDisjoint := by
  refine ⟨fun o ℓ ℓ' r hne h1 h2 => ?_, fun o ℓ r hw h => ?_⟩
  · have hd := labels_distinct
    cases o <;> simp only [KTR, trLam] at h1 h2 <;>
      (repeat' split at h1) <;> (repeat' split at h2) <;> simp_all
  · simp only [KTR] at hw; subst hw
    cases o <;> simp only [KTR, trLam] at h <;> (repeat' split at h) <;> simp_all

/-- **Strict `V_K = V_S`** for `K_tr` (as lists, for every `θ`). -/
theorem vs_KTR (θ : Theta) : KTR.VKθ θ = KTR.VS θ := rfl

end Quintessence.C44.AccTR
