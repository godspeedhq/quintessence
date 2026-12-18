import Quintessence.C5.Vec5
import Quintessence.C5.ObsGen
import Quintessence.C45.Responses
import Quintessence.C45.Acc.SlotAlpha

/-!
# MC-T28 (released responses), meta half, on C-5's machine (phase 8, RC-12 / RC-30)

Status: **Machine-checked.** Spec: `foundations/candidates/C-5.4.md` (FS-6 and MC-T28 unchanged
from C-4.12: `install(I)`, `I` a set of operation indices, C-4.5 S1).

**History (spec issue 31).** Up to phase 7 `C5/Core.lean`'s `metaCommit` returned
`install(C′)` with `C′` the failing guards' **Idents** (C-4.4's label). Phase 7 proved the
counterexample `Resp.install_label_choice_dep5` (commit bd9e855, recorded in `RECHECK.md`): on
that model MC-T28(b)'s meta half was false. Phase 8 repaired the model (`Core.guardIdx`,
`metaCommit` returns `install(guardIdx C′ 0 ops)`, as C-4.12's `C45.metaCommit5`); the same
scenario now gives the **same** label for both choices (`install_label_choice_indep5`).

Port of `C412/Resp.lean` / `C413/RespE.lean` (meta half and MC-T28(c) vectors):

* `respOf5` (FS-16.2 response projection into C-4.5's `MResp`; neither `MRes` nor `MResp` has a
  field of type `State` or an `alloc` list: audit `resp-no-alloc`, MC-T28(c), by inspection);
* `LRen.mres_fail`, `LRen.mres_isFail`: renaming fixes every failure (the labels carry no Ident);
* **`resp_idents_alloc_meta5`** (MC-T28(a), meta-commits, every logic, every state);
* `relabel_meta5`, **`fail_label_choice_indep_meta5`** (MC-T28(b), meta half, every logic with a
  meta-compatible fixing renaming for each `PermFixGen` permutation, every state with
  `Gen ⊆ Alloc`); **`fail_label_choice_indep_meta_L5E`** (on `L5 H (cost5 H)`, every `H`, no
  hypothesis);
* vectors (B-T28c): `install_label_indices5` (a two-op batch fails with `install [1]`, no Ident),
  `s1_no_remint5`, `fail_meta_instance5`, `install_label_choice_indep5`.

Not ported here: the invocation half of MC-T28(a)/(b) and the observer clause (RC-12 remains
partial).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C5.Resp
open Quintessence.C43 (Val Srt Str Ref PH SELF Kind Mode Struct genesisIds PermFixGen)
open Quintessence.C45 (MResp permOf permOf_fix permOf_perm le_foldr_max)
open Quintessence.C5.Vec (Lv St tt ρG ρG_step)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## Response projection -/

/-- A meta-commit result is a failure unless it is `ok`. -/
def MRes.isFail : MRes Fm Qm → Bool
  | .ok .. => false
  | _ => true

/-- **FS-16.2 response projection** of a C-5 meta-commit result (C-4.5's `MResp`). -/
def respOf5 : MRes Fm Qm → MResp
  | .ok _ M => .okM M
  | .unauthorized i => .unauthorized i
  | .install I => .install I
  | .inadmissible => .inadmissible

theorem respOf5_isFail (r : MRes Fm Qm) : (respOf5 r).isFail = MRes.isFail r := by
  cases r <;> rfl

/-! ## Renaming fixes failures -/

namespace LRen
variable {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π)

theorem mres_fail {r : MRes Fm Qm} (h : MRes.isFail r = true) : R.mres r = r := by
  cases r with
  | ok => simp [MRes.isFail] at h
  | _ => rfl

theorem mres_isFail (r : MRes Fm Qm) : MRes.isFail (R.mres r) = MRes.isFail r := by
  cases r <;> rfl

end LRen

/-! ## MC-T28(a), meta-commits -/

/-- **MC-T28(a), meta-commits** (every logic, every state): a failure response carries no
Ident; an `ok(M)` response's Idents are in `Alloc_σ′`. -/
theorem resp_idents_alloc_meta5 (L : Logic5 Fm Qm) (σ : State Fm Qm) (p : Nat)
    (ops : List (MetaOpP Fm Qm)) (M : List Nat) :
    ((respOf5 (metaCommitP L σ p ops M)).isFail = true →
      (respOf5 (metaCommitP L σ p ops M)).idents = []) ∧
    (∀ σ' M', metaCommitP L σ p ops M = .ok σ' M' →
      ∀ x ∈ (respOf5 (metaCommitP L σ p ops M)).idents, x ∈ σ'.alloc) := by
  refine ⟨fun hf => ?_, fun σ' M' h x hx => ?_⟩
  · revert hf; cases metaCommitP L σ p ops M <;> simp [respOf5, MResp.idents, MResp.isFail]
  · rw [h] at hx
    simp only [respOf5, MResp.idents] at hx
    obtain ⟨ops', -, hc, -, -⟩ := G.metaCommitP_ok h
    obtain ⟨ws, hws, hσ, hM, -, -⟩ := G.metaCommit_ok hc
    rw [hσ, G.applyOps_alloc hws]
    exact List.mem_append_right _ (hM ▸ hx)

/-! ## MC-T28(b), meta half -/

/-- A logic has **fixing renamings** when every permutation fixing `Gen` has a meta-compatible
renaming that fixes the syntax whose Idents it fixes (`L₅` with E₅: `renL5E`). -/
def HasRen (L : Logic5 Fm Qm) : Prop :=
  ∀ π : Nat → Nat, PermFixGen π → ∃ R : LRen L π, R.FixOK ∧ R.MetaOK

theorem relabel_meta5 {L : Logic5 Fm Qm} (hR : HasRen L) {σ : State Fm Qm}
    (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p : Nat) {ops : List (MetaOpP Fm Qm)} {M N : List Nat}
    (hadm : admissibleMP L σ ops M = true) (hN : N.Nodup) (hlen : M.length = N.length)
    (hNf : ∀ b ∈ N, b ∉ σ.alloc ++ live L σ.F ++ litsP L ops) (hd : ∀ a ∈ M, ∀ b ∈ N, a ≠ b) :
    ∃ ρ : MRes Fm Qm → MRes Fm Qm, (∀ r, MRes.isFail (ρ r) = MRes.isFail r) ∧
      (∀ r, MRes.isFail r = true → ρ r = r) ∧ metaCommitP L σ p ops N = ρ (metaCommitP L σ p ops M) := by
  obtain ⟨⟨hMN, hA⟩, -⟩ := G.admissibleMP_iff.1 hadm
  have hP : PermFixGen (permOf M N) := permOf_perm _ _
    (fun a ha hg => (hA a ha).1 (hGA _ hg))
    (fun b hb hg => hNf b hb (List.mem_append_left _ (List.mem_append_left _ (hGA _ hg))))
  have hfix : ∀ i ∈ σ.alloc ++ live L σ.F ++ litsP L ops, permOf M N i = i := by
    intro i hi
    refine permOf_fix _ _ _ (fun h => ?_) (fun h => hNf i h hi)
    obtain ⟨a1, a2, a3⟩ := hA i h
    simp only [List.mem_append] at hi
    rcases hi with (h' | h') | h' <;> contradiction
  obtain ⟨R, hF, hM⟩ := hR _ hP
  have := LRen.mintRenamingMeta hF hM hP.1 hP.2.2 σ p ops M hfix
  rw [Quintessence.C45.Acc.permOf_onto hMN hN hlen hd] at this
  exact ⟨R.mres, LRen.mres_isFail R, fun r h => LRen.mres_fail R h, this⟩

/-- **MC-T28(b), meta half** (`fail_label_choice_indep`, meta-commits): for every state with
`Gen ⊆ Alloc` and any two admissible mint lists, if the first gives a failure, the second gives
the **same** failure (equal results, so equal `install(I)` / `unauthorized(i)` payloads). -/
theorem fail_label_choice_indep_meta5 {L : Logic5 Fm Qm} (hR : HasRen L) {σ : State Fm Qm}
    (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p : Nat) (ops : List (MetaOpP Fm Qm)) {M M' : List Nat}
    (h1 : admissibleMP L σ ops M = true) (h2 : admissibleMP L σ ops M' = true)
    (hf : MRes.isFail (metaCommitP L σ p ops M) = true) :
    metaCommitP L σ p ops M' = metaCommitP L σ p ops M := by
  obtain ⟨⟨hN1, hA1⟩, hl1⟩ := G.admissibleMP_iff.1 h1
  obtain ⟨⟨hN2, hA2⟩, hl2⟩ := G.admissibleMP_iff.1 h2
  let B := σ.alloc ++ live L σ.F ++ litsP L ops ++ M ++ M'
  let N0 := B.foldr max 0 + 1
  have hB : ∀ a ∈ B, a < N0 := fun a ha => by
    have := le_foldr_max B a ha; simp only [N0]; omega
  let N := (List.range M.length).map (N0 + ·)
  have hNN : N.Nodup := List.pairwise_map.2 (List.nodup_range.imp (fun hab e => hab (by omega)))
  have hNge : ∀ b ∈ N, N0 ≤ b := fun b hb => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb; omega
  have hNB : ∀ b ∈ N, b ∉ B := fun b hb h => by have := hB b h; have := hNge b hb; omega
  have hNf : ∀ b ∈ N, b ∉ σ.alloc ++ live L σ.F ++ litsP L ops :=
    fun b hb h => hNB b hb (List.mem_append_left _ (List.mem_append_left _ h))
  have hlen1 : M.length = N.length := by simp [N]
  have hlen2 : M'.length = N.length := by simp [N]; omega
  obtain ⟨ρ1, -, hfix1, r1⟩ := relabel_meta5 hR hGA p h1 hNN hlen1 hNf
    (fun a ha b hb e => hNB b hb (e ▸ List.mem_append_left _ (List.mem_append_right _ ha)))
  obtain ⟨ρ2, hpres2, hfix2, r2⟩ := relabel_meta5 hR hGA p h2 hNN hlen2 hNf
    (fun a ha b hb e => hNB b hb (e ▸ List.mem_append_right _ ha))
  rw [hfix1 _ hf] at r1
  rw [r1] at r2
  have hf' : MRes.isFail (metaCommitP L σ p ops M') = true := by
    rw [← hpres2, ← r2]; exact hf
  rw [r2, hfix2 _ hf']

/-- `L₅` with E₅ has fixing renamings (every `H`). -/
theorem hasRen_L5E (H : Str → Str) : HasRen (L5 H (cost5 H)) :=
  fun π hP => ⟨renL5E hP.1 H, fixOK_L5 hP.1 H _ _, metaOK_L5E hP.1 H⟩

/-- **MC-T28(b), meta half, on C-5's L₅ machine with E₅**, every `H`, no hypothesis. -/
theorem fail_label_choice_indep_meta_L5E (H : Str → Str) {σ : State Formula Query}
    (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p : Nat) (ops : List (MetaOpP Formula Query)) {M M' : List Nat}
    (h1 : admissibleMP (L5 H (cost5 H)) σ ops M = true) (h2 : admissibleMP (L5 H (cost5 H)) σ ops M' = true)
    (hf : MRes.isFail (metaCommitP (L5 H (cost5 H)) σ p ops M) = true) :
    metaCommitP (L5 H (cost5 H)) σ p ops M' = metaCommitP (L5 H (cost5 H)) σ p ops M :=
  fail_label_choice_indep_meta5 (hasRen_L5E H) hGA p ops h1 h2 hf

/-- On reachable states `Gen ⊆ Alloc` (FS¹¹'s MC-T28(b) premise holds). -/
theorem gen_alloc5 {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ i ∈ genesisIds, i ∈ σ.alloc :=
  fun i hi => (G.good_reachable h).gen i hi

/-! ## MC-T28(a), observer clause (repaired), on `L5 H cost` -/

theorem rows_mem {F : List (Fact Fm Qm)} {h : Nat} {vs : List Val} (hv : vs ∈ rows F h) :
    Fact.user h vs ∈ F := by
  unfold rows at hv
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hv
  cases f with
  | user h' vs' =>
    by_cases hh : h' = h
    · subst hh; simp at he; subst he; exact hf
    · simp [hh] at he
  | _ => simp at he

/-- **MC-T28(a), observer clause (repaired), on C-5** (C-4.12 `obs_idents_allocE`): on a reachable
state, for read set, query and arguments whose Idents are allocated, every Ident in the observer
answer is allocated. Every `H`, every cost parameter; `Rel` arguments included. -/
theorem obs_idents_alloc5 (H : Str → Str) (cost : Formula → Struct → Params → Nat)
    {σ : State Formula Query} (hR : Reachable (L5 H cost) σ) (Rd : List Nat) (hRd : ∀ h ∈ Rd, h ∈ σ.alloc)
    (q : Query) (hq : ∀ i ∈ Query.idents q, i ∈ σ.alloc) (args : List AVal)
    (ha : ∀ a ∈ args, ∀ i ∈ a.idents, i ∈ σ.alloc) :
    ∀ t ∈ observe (L5 H cost) σ Rd q args, ∀ x ∈ Quintessence.C45.valIds t, x ∈ σ.alloc := by
  intro t ht x hx
  refine Classical.byContradiction fun hxA => ?_
  have hG := G.good_reachable hR
  have hlive := G.inv_id hR
  obtain ⟨y, hy⟩ := Quintessence.C45.exists_fresh
    (σ.alloc ++ (observe (L5 H cost) σ Rd q args).flatMap Quintessence.C45.valIds ++ [x])
  have hyA : y ∉ σ.alloc := fun h => hy (List.mem_append_left _ (List.mem_append_left _ h))
  have hyans : y ∉ (observe (L5 H cost) σ Rd q args).flatMap Quintessence.C45.valIds :=
    fun h => hy (List.mem_append_left _ (List.mem_append_right _ h))
  have hP : PermFixGen (Quintessence.C43.swapF x y) :=
    Quintessence.C43.swapF_perm (fun h => hxA (hG.gen _ h)) (fun h => hyA (hG.gen _ h))
  have hfix : ∀ i ∈ σ.alloc, Quintessence.C43.swapF x y i = i := by
    intro i hi
    have h1 : i ≠ x := fun e => hxA (e ▸ hi)
    have h2 : i ≠ y := fun e => hyA (e ▸ hi)
    simp [Quintessence.C43.swapF, h1, h2]
  have hout : ∀ i, i ∉ σ.alloc → Quintessence.C43.swapF x y i ∉ σ.alloc := by
    intro i hi
    unfold Quintessence.C43.swapF
    split
    · exact hyA
    · split
      · exact hxA
      · exact hi
  have hrowA : ∀ h vs, vs ∈ rows σ.F h → h ∈ σ.alloc ∧ ∀ i ∈ vs.filterMap Val.ident?, i ∈ σ.alloc := by
    intro h vs hv
    have hm := rows_mem hv
    refine ⟨hlive h (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_self ..⟩), fun i hi => ?_⟩
    exact hlive i (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ hi⟩)
  have hrows0 : ∀ h, h ∉ σ.alloc → rows σ.F h = [] := by
    intro h hh
    match he : rows σ.F h with
    | [] => rfl
    | vs :: _ => exact absurd (hrowA h vs (he ▸ List.mem_cons_self ..)).1 hh
  have hrowsπ : ∀ h, rows σ.F (Quintessence.C43.swapF x y h) = rows σ.F h := by
    intro h
    by_cases hh : h ∈ σ.alloc
    · rw [hfix h hh]
    · rw [hrows0 h hh, hrows0 _ (hout h hh)]
  have hrowsR : ∀ h, Quintessence.C43.renLL (Quintessence.C43.swapF x y) (rows σ.F h) = rows σ.F h := by
    intro h
    unfold Quintessence.C43.renLL
    exact map_self5 fun vs hv => vals_fix5 fun i hi => hfix i ((hrowA h vs hv).2 i hi)
  have hF : RowsRel (Quintessence.C43.swapF x y) σ.F σ.F := by
    intro h; rw [hrowsπ, hrowsR]; exact Quintessence.C43.SetEq.refl _
  have hargs : args.map (AVal.ren (Quintessence.C43.swapF x y)) = args := by
    refine map_self5 fun a hav => ?_
    cases a with
    | atom v => exact congrArg AVal.atom (Quintessence.C5.Val.ren_fix5 fun i hi => hfix i (ha _ hav i hi))
    | rel R =>
      refine congrArg AVal.rel ?_
      unfold Quintessence.C43.renLL
      refine map_self5 fun vs hvs => vals_fix5 fun i hi => hfix i (ha _ hav i ?_)
      simp only [AVal.idents, List.mem_filterMap, List.mem_flatten] at hi ⊢
      obtain ⟨v, hv, hvi⟩ := hi
      exact ⟨v, ⟨vs, hvs, hv⟩, hvi⟩
  have hA : PRelS (Quintessence.C43.swapF x y) (obsParams args) (obsParams args) := by
    have := PRelS.ofRen hP.1 (obsParams args)
    rwa [obsParams_ren, hargs] at this
  have key := observe_generic H cost hP.1 hF Rd q hA
  rw [map_self5 fun h hh => hfix h (hRd h hh), Query.ren_fixI5 q fun i hi => hfix i (hq i hi)] at key
  have hmem : t.map (Val.ren (Quintessence.C43.swapF x y)) ∈ observe (L5 H cost) σ Rd q args :=
    (key _).2 (List.mem_map.2 ⟨t, ht, rfl⟩)
  have hyv := Quintessence.C45.valIds_ren (ζ := Quintessence.C43.swapF x y) hx
  have hsx : Quintessence.C43.swapF x y x = y := by simp [Quintessence.C43.swapF]
  rw [hsx] at hyv
  exact hyans (List.mem_flatMap.2 ⟨_, hmem, hyv⟩)

/-! ## Vectors (B-T28c), on `L5 Hs (cost5 Hs)` -/

/-- A guard that is false at install time: `∃x:Ident. #7^post(x)` with relation 7 empty. -/
def post7 : Formula := .ex 0 .ident (.rel (.post 7) [.var 0])

/-- **Replaces phase 7's counterexample `install_label_choice_dep5`.** From the reachable `ρG`,
principal 2 installs a guard that is false at install time; the two admissible choices `[9]` and
`[10]` now give the **same** result `install [0]` (operation index 0, no Ident). -/
theorem install_label_choice_indep5 :
    Reachable Lv ρG ∧ (∀ i ∈ genesisIds, i ∈ ρG.alloc) ∧
    admissibleMP Lv ρG [.installGuard post7 (.lit 8)] [9] = true ∧
    admissibleMP Lv ρG [.installGuard post7 (.lit 8)] [10] = true ∧
    metaCommitP Lv ρG 2 [.installGuard post7 (.lit 8)] [9] = .install [0] ∧
    metaCommitP Lv ρG 2 [.installGuard post7 (.lit 8)] [10] = .install [0] :=
  ⟨.tail (.refl _) (.mc 1 _ _ ρG_step), by decide, rfl, rfl, rfl, rfl⟩

/-- R6 §3.1-style batch on C-5: a registration, then a guard that fails the installation check. -/
def kappa5 : List (MetaOpP Formula Query) := [.register [[.int]] .owner, .installGuard post7 (.lit 8)]

/-- **`install_label_indices` on C-5**: the batch fails with `install([1])` (FS `{2}`, Lean
0-based), and the response carries no Ident. -/
theorem install_label_indices5 :
    admissibleMP Lv ρG kappa5 [9, 10] = true ∧
    metaCommitP Lv ρG 2 kappa5 [9, 10] = .install [1] ∧
    respOf5 (metaCommitP Lv ρG 2 kappa5 [9, 10]) = .install [1] ∧
    (respOf5 (metaCommitP Lv ρG 2 kappa5 [9, 10])).idents = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`s1_no_remint` on C-5**: Ident 10, minted by the failed commit, is minted again by the next
commit, and the failed response revealed none of the second response's Idents. -/
theorem s1_no_remint5 :
    metaCommitP Lv ρG 2 [.register [[.int]] .owner] [10] =
      .ok ⟨ρG.F ++ [.rel 10 2 .owner [.int]], ρG.alloc ++ [10]⟩ [10] ∧
    (∀ i ∈ (respOf5 (metaCommitP Lv ρG 2 kappa5 [9, 10])).idents,
      i ∉ (respOf5 (metaCommitP Lv ρG 2 [.register [[.int]] .owner] [10])).idents) := by
  refine ⟨rfl, ?_⟩
  intro i hi; simp [install_label_indices5.2.2.2] at hi

/-- Non-vacuity of `fail_label_choice_indep_meta_L5E`: at the reachable `ρG`, `kappa5` with the
admissible lists `[9, 10]` and `[11, 12]` fails, and the theorem gives equal results. -/
theorem fail_meta_instance5 :
    Reachable Lv ρG ∧ admissibleMP Lv ρG kappa5 [9, 10] = true ∧
    admissibleMP Lv ρG kappa5 [11, 12] = true ∧
    MRes.isFail (metaCommitP Lv ρG 2 kappa5 [9, 10]) = true ∧
    metaCommitP Lv ρG 2 kappa5 [11, 12] = metaCommitP Lv ρG 2 kappa5 [9, 10] := by
  have hR : Reachable Lv ρG := .tail (.refl _) (.mc 1 _ _ ρG_step)
  have hf : MRes.isFail (metaCommitP Lv ρG 2 kappa5 [9, 10]) = true := by
    rw [install_label_indices5.2.1]; rfl
  exact ⟨hR, rfl, rfl, hf, fail_label_choice_indep_meta_L5E _ (gen_alloc5 hR) 2 kappa5 rfl rfl hf⟩

end Quintessence.C5.Resp
