import Quintessence.C44.Accommodation.KMapHist

/-!
# Accommodation of the visible structures (F-015): shared infrastructure

Status: **Machine-checked.** Template-independent lemmas used by the `S_TB`,
`S_GR` and `S_TR` developments and by Th-G. Everything here is stated over
Model-C4.4's choice-free relations (`Steps`, `AdmC`) and uses only `.ok`
outcomes of `invoke`/`metaCommit` and `metaCommit_ren`, so it is meant to transfer
to Model-C4.5 unchanged (no install labels, no meta responses).

* `zetaL M`: an injective renaming fixing `Gen` that sends `7, 8, …, 6 + |M|` to
  the entries of `M` (generalises F-013's `zeta`); `script_transport`.
* `invoke_eq_ok`, `invoke_eq_fail`, `invoke_eq_inadm`: `invoke` from its pieces.
* `vetoB_nil'`, `vetoV_nil'`, `IOf_nil'`: no veto / no dead Ident, generically.
* `rel_new_meta`: a meta-commit only adds `REL` facts for the Idents it mints.
* `guard_persist`: own guards on a frozen head persist along every run.
* domain helpers (`mem_dom_arg`, `mem_dom_const`, `mem_dom_mint`), `tuples_three`.
* sums over sets (`sumI_perm`, `sumSet`).
-/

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

/-! ## Script renaming -/

def sumN : List Nat → Nat
  | [] => 0
  | a :: l => a + sumN l

theorem le_sumN : ∀ {M : List Nat} {a : Nat}, a ∈ M → a ≤ sumN M
  | [], _, h => by cases h
  | b :: l, a, h => by
    simp only [List.mem_cons] at h
    simp only [sumN]
    rcases h with rfl | h
    · omega
    · have := le_sumN h; omega

/-- `7 + i ↦ M[i]` for `i < |M|`; the identity on `Gen`; a shift above `M` elsewhere. -/
def zetaL (M : List Nat) (x : Nat) : Nat :=
  if h : 7 ≤ x ∧ x - 7 < M.length then M[x - 7] else if x ≤ 6 then x else x + sumN M + 1

theorem nodup_getElem_inj : ∀ {l : List Nat} (hl : l.Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length),
    l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | a :: l, hl, i, j, hi, hj, h => by
    rw [List.nodup_cons] at hl
    match i, j with
    | 0, 0 => rfl
    | 0, j + 1 =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
      exact absurd (h ▸ List.getElem_mem (by simpa using hj)) hl.1
    | i + 1, 0 =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
      exact absurd (h ▸ List.getElem_mem (by simpa using hi)) hl.1
    | i + 1, j + 1 =>
      simp only [List.getElem_cons_succ] at h
      have := nodup_getElem_inj hl.2 (by simpa using hi) (by simpa using hj) h
      omega

theorem zetaL_inj {M : List Nat} (hnd : M.Nodup) (h7 : ∀ m ∈ M, 7 ≤ m) :
    ∀ a b, zetaL M a = zetaL M b → a = b := by
  intro a b h
  have hm : ∀ (i : Nat) (hi : i < M.length), 7 ≤ M[i] ∧ M[i] ≤ sumN M :=
    fun i hi => ⟨h7 _ (List.getElem_mem hi), le_sumN (List.getElem_mem hi)⟩
  unfold zetaL at h
  by_cases ha : 7 ≤ a ∧ a - 7 < M.length <;> by_cases hb : 7 ≤ b ∧ b - 7 < M.length
  · rw [dif_pos ha, dif_pos hb] at h
    have := nodup_getElem_inj hnd _ _ h; omega
  · rw [dif_pos ha, dif_neg hb] at h
    have := hm _ ha.2
    by_cases hb6 : b ≤ 6
    · rw [if_pos hb6] at h; omega
    · rw [if_neg hb6] at h; omega
  · rw [dif_neg ha, dif_pos hb] at h
    have := hm _ hb.2
    by_cases ha6 : a ≤ 6
    · rw [if_pos ha6] at h; omega
    · rw [if_neg ha6] at h; omega
  · rw [dif_neg ha, dif_neg hb] at h
    by_cases ha6 : a ≤ 6 <;> by_cases hb6 : b ≤ 6
    · rw [if_pos ha6, if_pos hb6] at h; omega
    · rw [if_pos ha6, if_neg hb6] at h; omega
    · rw [if_neg ha6, if_pos hb6] at h; omega
    · rw [if_neg ha6, if_neg hb6] at h; omega

theorem zetaL_gen (M : List Nat) : ∀ i ∈ genesisIds, zetaL M i = i := by
  intro i hi
  simp only [genesisIds, List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold zetaL
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem zetaL_range (M : List Nat) : (List.range' 7 M.length).map (zetaL M) = M := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range']
    unfold zetaL
    rw [dif_pos ⟨by omega, by simpa using h1⟩]
    simp

theorem genesis_renL (M : List Nat) : State.ren (zetaL M) (genesis : St) = genesis := by
  show (⟨[], genesisIds.map (zetaL M)⟩ : St) = ⟨[], genesisIds⟩
  have : genesisIds.map (zetaL M) = genesisIds := by
    conv => rhs; rw [← List.map_id genesisIds]
    exact List.map_congr_left (fun i hi => zetaL_gen M i hi)
  rw [this]

/-- **Script transport.** A concrete installation batch (minting `7, 8, …`) gives the
same batch for every admissible choice `M`, by renaming along `zetaL M`. -/
theorem script_transport {M : List Nat} (hnd : M.Nodup) (h7 : ∀ m ∈ M, 7 ≤ m)
    {ops7 opsM : List (MetaOp Formula Query)} {σ7 σM : St} {p : Nat}
    (hrun : metaCommit L0 genesis p ops7 = .ok σ7 (List.range' 7 M.length))
    (hops : ops7.map (MetaOp.ren (zetaL M)) = opsM) (hσ : State.ren (zetaL M) σ7 = σM) :
    metaCommit L0 genesis p opsM = .ok σM M := by
  have hm := metaCommit_ren (zetaL_inj hnd h7) (zetaL_gen M) genesis p ops7
  rw [genesis_renL, hops, hrun] at hm
  rw [hm]
  simp only [MRes.ren, hσ, zetaL_range]

/-- Shape of an admissible choice at genesis. -/
theorem adm_genesis {ops : List MetaOpR} {M : List Nat} (h : admissibleMR genesis ops M = true) :
    M.Nodup ∧ (∀ m ∈ M, 7 ≤ m) ∧ M.length = (ops.map MetaOpR.nMints).sum := by
  obtain ⟨⟨hnd, hfr⟩, hlen⟩ := admissibleMR_iff.1 h
  refine ⟨hnd, fun z hz => ?_, hlen⟩
  have := (hfr z hz).1
  simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  omega

/-! ## `invoke` from its pieces -/

section Inv
variable {code : Code Formula Query} {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
  {zf : Nat × List Val → Nat}

theorem invoke_eq_ok (hop : findOp σ.F o = some code) (hw : wellShaped code args w = true)
    (htb : tooBig code σ.F args w = false)
    (hA : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true)
    (hff : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (hadm : admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) = true)
    (hH : HOf code p o args w zf σ.F = []) (hI : IOf code p args w zf σ.F = [])
    (hB : BOf code p o args w zf σ.F = []) (hV : VOf code p o args w zf σ.F = []) :
    invoke L0 σ p o args w zf = .ok ⟨FpOf code p args w zf σ.F, σ.alloc ++ zsOf code p args w zf σ.F⟩
      (Zof code p args w zf σ.F) (outsOf code p args w zf σ.F) := by
  rw [invoke_core code p o args w zf σ hop]
  simp [core9, hw, htb, hA, hff, hadm, hH, hI, hB, hV]

theorem invoke_eq_fail (hop : findOp σ.F o = some code) (hw : wellShaped code args w = true)
    (htb : tooBig code σ.F args w = false)
    (hA : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true) {l : Str}
    (hff : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = some l) :
    invoke L0 σ p o args w zf = .fail l := by
  rw [invoke_core code p o args w zf σ hop]
  simp [core9, hw, htb, hA, hff]

theorem invoke_eq_inadm (hop : findOp σ.F o = some code) (hw : wellShaped code args w = true)
    (htb : tooBig code σ.F args w = false)
    (hA : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true)
    (hff : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (hadm : admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) = false) :
    invoke L0 σ p o args w zf = .inadmissible := by
  rw [invoke_core code p o args w zf σ hop]
  simp [core9, hw, htb, hA, hff, hadm]

theorem invoke_eq_malformed (hop : findOp σ.F o = some code) (hw : wellShaped code args w = false) :
    invoke L0 σ p o args w zf = .malformed := by
  rw [invoke_core code p o args w zf σ hop, hw]; rfl

theorem tooBig_zero (hb : code.β = (0, 0, 0)) (F : List FactL) : tooBig code F args [] = false := by
  simp [tooBig, hb, wCells, dedup]

end Inv

theorem touches_iff {sc : List Nat} {Δ : List FactL} : touches sc Δ = true ↔ ∃ f ∈ Δ, f.head ∈ sc := by
  simp [touches, List.any_eq_true]

/-- No budget veto when every triggered guard is an own guard. -/
theorem vetoB_nil' {F F' dm dp : List FactL} {p o : Nat}
    (h : ∀ c q g κ, Fact.guard c q g κ ∈ F → touches (scope L0 κ) (dm ++ dp) = true → g = SELF) :
    vetoB L0 F F' dm dp p o = [] := by
  unfold vetoB
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro x hx
    obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
    simp [budgetHit, h _ _ _ _ hm ht]

/-- No violation veto when every triggered guard is an own guard that holds. -/
theorem vetoV_nil' {F F' dm dp : List FactL} {p o : Nat}
    (h : ∀ c q g κ, Fact.guard c q g κ ∈ F → touches (scope L0 κ) (dm ++ dp) = true →
      g = SELF ∧ eval κ (conS F F' dm dp) (conParams p o) = true) :
    vetoV L0 F F' dm dp p o = [] := by
  unfold vetoV
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro x hx
    obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
    obtain ⟨h1, h2⟩ := h _ _ _ _ hm ht
    simp [violHit, budgetHit, h1, L0, h2]

theorem IOf_nil' {code : Code Formula Query} {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {F : List FactL}
    (h : ∀ f ∈ dpOf code p args w zf F, ∀ i ∈ f.vals, i ∈ liveRd code.Rd F ∨ i ∈ zsOf code p args w zf F) :
    IOf code p args w zf F = [] := by
  unfold IOf
  rw [dedup_eq_nil, List.filter_eq_nil_iff]
  intro i hi
  obtain ⟨f, hf, hi⟩ := List.mem_flatMap.1 hi
  rcases h f hf i hi with h | h <;> simp [h]

/-! ## Meta-commits add `REL` facts only for minted Idents -/

theorem rel_new_meta {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M : List Nat}
    (h : metaCommitR σ p ops M = .ok σ' M) {r q : Nat} {m : Mode} {s : List Srt}
    (hr : Fact.rel r q m s ∈ σ'.F) : Fact.rel r q m s ∈ σ.F ∨ r ∈ M := by
  obtain ⟨ops', _, hmc, _, _⟩ := metaCommitR_ok h
  obtain ⟨ws, hws, rfl, hM, _⟩ := metaCommit_ok hmc
  have key := applyOps_mem (p := p)
    (P := fun ws => ∀ r q m s, Fact.rel r q m s ∈ ws.F → Fact.rel r q m s ∈ σ.F ∨ r ∈ ops'.flatMap MetaOp.mints)
    ops' (fun ws op ws' hop hP h1 => by
      intro r q m s hr
      rcases applyOp_new h1 _ hr with h2 | h2
      · exact hP _ _ _ _ h2
      · refine Or.inr (List.mem_flatMap.2 ⟨op, hop, ?_⟩)
        cases op with
        | register rs sorts mode =>
          simp only [opFacts, List.mem_map] at h2
          obtain ⟨e, he, he'⟩ := h2
          simp only [Fact.rel.injEq] at he'
          obtain ⟨rfl, -, -, -⟩ := he'
          exact (List.of_mem_zip he).1
        | _ => simp [opFacts] at h2)
    ops' (fun _ h => h) ⟨σ.F, σ.alloc, [], []⟩ 0 ws (fun r q m s h => Or.inl h) hws r q m s hr
  rw [hM]; exact key

/-! ## Own guards on a frozen head persist -/

theorem guard_persist {σ₀ σ : St} (hr0 : Reachable σ₀) {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ₀.F) (hs : Steps σ₀ σ) {c q : Nat} {κ : Formula}
    (hg : Fact.guard c q SELF κ ∈ σ₀.F) (hsc : h ∈ scope L0 κ) : Fact.guard c q SELF κ ∈ σ.F := by
  induction hs with
  | refl => exact hg
  | @tail σ1 σ2 hs1 st ih =>
    have hR1 := reachable_steps hr0 hs1
    have hrel1 := (frozen_steps hr0 hrel hs1).1
    exact ((inv_frozen hR1 st hrel1).2.1 c q κ hsc).2 ih

/-! ## Domain helpers -/

theorem mem_dom_arg {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {i : Nat}
    (hi : i ∈ φ.args ++ Terms.args ts) (hok : domOK (P.args.getD i .bot) = true) :
    P.args.getD i .bot ∈ dom φ ts S P := by
  unfold dom
  rw [mem_dedup, List.mem_filter]
  refine ⟨?_, hok⟩
  apply List.mem_append_right
  unfold mvals
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_map.2 ⟨i, hi, rfl⟩

theorem mem_dom_const {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {v : Val}
    (hv : v ∈ φ.consts ++ Terms.consts ts) (hok : domOK v = true) : v ∈ dom φ ts S P := by
  unfold dom
  rw [mem_dedup, List.mem_filter]
  refine ⟨?_, hok⟩
  apply List.mem_append_left; apply List.mem_append_right; exact hv

theorem mem_dom_mint {φ : Formula} {ts : List Term} {S : Struct} {P : Params} {j : Nat} {t : List Val} {z : Nat}
    (hj : j ∈ φ.mints ++ Terms.mints ts) (hz : (j, t, z) ∈ P.minted) : Val.id z ∈ dom φ ts S P := by
  unfold dom
  rw [mem_dedup, List.mem_filter]
  refine ⟨?_, rfl⟩
  apply List.mem_append_right
  unfold mvals
  apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨(j, t, z), List.mem_filter.2 ⟨hz, by simp⟩, rfl⟩⟩

theorem tuples_three {D : List Val} {N : Nat} {s1 s2 s3 : Srt} {a : List Val} :
    a ∈ tuples D N [s1, s2, s3] ↔ ∃ v1 ∈ domS D N s1, ∃ v2 ∈ domS D N s2, ∃ v3 ∈ domS D N s3, a = [v1, v2, v3] := by
  simp only [tuples, List.mem_flatMap, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨v1, h1, b, ⟨v2, h2, c, ⟨v3, h3, d, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨v1, h1, v2, h2, v3, h3, rfl⟩
  · rintro ⟨v1, h1, v2, h2, v3, h3, rfl⟩
    exact ⟨v1, h1, [v2, v3], ⟨v2, h2, [v3], ⟨v3, h3, [], rfl, rfl⟩, rfl⟩, rfl⟩

theorem domS_s {D : List Val} {N : Nat} {s : Srt} (hs : s ≠ .num) {v : Val} :
    v ∈ domS D N s ↔ v ∈ D ∧ v.srt? = some s := by
  simp [domS, hs, List.mem_filter]

theorem srt_id {v : Val} (h : v.srt? = some .ident) : ∃ i, v = .id i := by
  cases v <;> simp [Val.srt?] at h ⊢

theorem srt_int {v : Val} (h : v.srt? = some .int) : ∃ z, v = .int z := by
  cases v <;> simp [Val.srt?] at h ⊢

/-! ## Sums over sets -/

theorem sumI_append : ∀ (a b : List Int), sumI (a ++ b) = sumI a + sumI b
  | [], b => by simp [sumI]
  | x :: a, b => by simp only [List.cons_append, sumI, sumI_append a b]; omega

theorem sumI_perm {a b : List Int} (h : a.Perm b) : sumI a = sumI b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumI, ih]
  | swap x y l => simp only [sumI]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumI_map_ite {α : Type} (p : α → Bool) (f : α → Int) : ∀ l : List α,
    sumI (l.map (fun a => if p a then f a else 0)) = sumI ((l.filter p).map f)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, sumI, List.filter_cons]
    cases p a <;> simp [sumI, sumI_map_ite p f l]

/-- `Σ_{t ∈ set(l)} f t`. -/
def sumSet (f : List Val → Int) (l : List (List Val)) : Int := sumI ((dedup l).map f)

theorem sumSet_congr {f : List Val → Int} {l1 l2 : List (List Val)} (h : SetEq l1 l2) :
    sumSet f l1 = sumSet f l2 :=
  sumI_perm ((dedup_perm h).map f)

theorem dedup_of_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) : (dedup l).Perm l :=
  (List.perm_ext_iff_of_nodup (nodup_dedup _) h).2 (fun _ => mem_dedup)

theorem sumSet_nodup {f : List Val → Int} {l : List (List Val)} (h : l.Nodup) :
    sumSet f l = sumI (l.map f) :=
  sumI_perm ((dedup_of_nodup h).map f)

theorem sumSet_nil (f : List Val → Int) : sumSet f [] = 0 := rfl

/-- Adding one new element. -/
theorem sumSet_add {f : List Val → Int} {l l' : List (List Val)} {x : List Val}
    (hx : x ∉ l) (h : ∀ t, t ∈ l' ↔ t ∈ l ∨ t = x) : sumSet f l' = sumSet f l + f x := by
  have h1 : SetEq l' (dedup l ++ [x]) := fun t => by
    rw [h, List.mem_append, mem_dedup, List.mem_singleton]
  have hnd : (dedup l ++ [x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_dedup _, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb e
    rw [List.mem_singleton] at hb
    subst hb; subst e
    exact hx (mem_dedup.1 ha)
  rw [sumSet_congr h1, sumSet_nodup hnd, List.map_append, sumI_append]
  simp [sumSet, sumI]

/-- Removing one element. -/
theorem sumSet_remove {f : List Val → Int} {l l' : List (List Val)} {x : List Val}
    (hx : x ∈ l) (h : ∀ t, t ∈ l' ↔ t ∈ l ∧ t ≠ x) : sumSet f l = sumSet f l' + f x := by
  apply sumSet_add (l := l') (l' := l)
  · intro hm; exact ((h x).1 hm).2 rfl
  · intro t
    rw [h]
    by_cases e : t = x
    · subst e; simp [hx]
    · simp [e]

end Quintessence.C44.Acc2
