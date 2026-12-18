import Quintessence.C5.Resp5

/-!
# MC-T28 (released responses), invocation half, on C-5's machine (phase 9, RC-12)

Status: **Machine-checked.** Spec: `foundations/candidates/C-5.4.md` (MC-T28 unchanged from C-4.12;
FS-7 with `Rel` arguments, Δ4). Port of C-4.12's `C45/Responses.lean` / `C413/RespE.lean`
invocation half onto C-5's `invoke`, **generic in the logic** (any logic with fixing renamings,
`Resp.HasRen`), with the L₅/E₅ instance at the end.

* `respOfI5` (FS-16.2 response projection of an invocation result into C-4.5's `Resp`; `Resp.ok`
  carries `Z` and `outs` only, no state: audit `resp-no-alloc` by inspection);
* `invoke_zf_congr5` (an invocation depends on the allocator choice only on the step-6 requests),
  `core9_*5` (shapes of step-9 results), `idents_res5`, `res_fail_fix5`;
* `invoke_label_generic5` (every response Ident is in `Gen ∪ Alloc ∪ live(F) ∪ lits(κ) ∪ zs`, every
  state; the swap argument of C-4.5 with C-5's `LRen.mintRenaming`), `invoke_fail_label_bound5`;
* **`resp_idents_alloc_inv5`** (MC-T28(a), invocations, reachable σ): failure Idents are in
  `Alloc_σ`, `ok` Idents in `Alloc_σ′`;
* `relabel5`, **`fail_label_choice_indep_inv5`** (MC-T28(b), invocations, every state with
  `Gen ⊆ Alloc`, two admissible choices: if the first fails, the two results are **equal**; C-4.12
  states `ResEquiv`, which equality implies, `ResEquiv5_of_eq`);
* L₅/E₅: **`resp_idents_alloc_inv_L5E`**, **`fail_label_choice_indep_inv_L5E`** (every `H`, no
  hypothesis); non-vacuity `fail_inv_instance5` (a budget veto at the reachable `ρE2` is the same
  for two admissible choices).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C5.Resp
open Quintessence.C43 (Val Srt Str Ref PH Kind Mode Struct genesisIds PermFixGen dedup SetEq LRel renLL
  swapF swapF_perm mem_dedup)
open Quintessence.C45 (Resp valIds permOf permOf_fix permOf_perm permOf_map le_foldr_max exists_fresh)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## Response projection -/

/-- **FS-16.2 response projection** of a C-5 invocation result (C-4.5's `Resp`). -/
def respOfI5 : Res Fm Qm → Resp
  | .ok _ Z outs => .ok Z outs
  | .unknown => .unknown
  | .malformed => .malformed
  | .tooLarge => .tooLarge
  | .forged => .forged
  | .fail l => .fail l
  | .inadmissible => .inadmissible
  | .sealed H => .sealed H
  | .dead I => .dead I
  | .veto B V => .veto B V

theorem lrel_refl5 {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, LRel R l l
  | [] => .nil
  | a :: l => .cons (h a) (lrel_refl5 h l)

/-- Equal results are `ResEquiv5`-equivalent. -/
theorem ResEquiv5_of_eq : ∀ r : Res Fm Qm, ResEquiv5 r r
  | .ok σ Z o => ⟨SetEq.refl _, SetEq.refl _, SetEq.refl _, lrel_refl5 (fun _ => SetEq.refl _) _⟩
  | .unknown | .malformed | .tooLarge | .forged | .inadmissible => trivial
  | .fail _ => rfl
  | .sealed _ => SetEq.refl _
  | .dead _ => SetEq.refl _
  | .veto _ _ => ⟨SetEq.refl _, SetEq.refl _⟩

/-! ## Choice congruence -/

theorem zsOf_eq5 (L : Logic5 Fm Qm) (code : Code Fm Qm) (p : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (F : List (Fact Fm Qm)) :
    zsOf L code p args w zf F = (Tof L code p args w F).map zf := by
  simp [zsOf, Zof]

/-- **`invoke_zf_congr`** on C-5: the result depends on the choice only on the requests. -/
theorem invoke_zf_congr5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf zf' : Nat × List Val → Nat} {code : Code Fm Qm}
    (hop : findOp σ.F o = some code) (h : ∀ e ∈ Tof L code p args w σ.F, zf e = zf' e) :
    invoke L σ p o args w zf = invoke L σ p o args w zf' := by
  have hZ : Zof L code p args w zf σ.F = Zof L code p args w zf' σ.F := by
    unfold Zof; exact List.map_congr_left (fun e he => by rw [h e he])
  have hzs : zsOf L code p args w zf σ.F = zsOf L code p args w zf' σ.F := by unfold zsOf; rw [hZ]
  have hP1 : P1of L code p args w zf σ.F = P1of L code p args w zf' σ.F := by unfold P1of; rw [hZ]
  have hdel : delOf L code p args w zf σ.F = delOf L code p args w zf' σ.F := by unfold delOf; rw [hP1]
  have hins : insOf L code p args w zf σ.F = insOf L code p args w zf' σ.F := by unfold insOf; rw [hP1]
  have hFp : FpOf L code p args w zf σ.F = FpOf L code p args w zf' σ.F := by unfold FpOf; rw [hdel, hins]
  have hdm : dmOf L code p args w zf σ.F = dmOf L code p args w zf' σ.F := by unfold dmOf; rw [hFp]
  have hdp : dpOf L code p args w zf σ.F = dpOf L code p args w zf' σ.F := by unfold dpOf; rw [hFp]
  have hH : HOf L code p o args w zf σ.F = HOf L code p o args w zf' σ.F := by unfold HOf; rw [hdm, hdp]
  have hI : IOf L code p args w zf σ.F = IOf L code p args w zf' σ.F := by unfold IOf; rw [hdp, hzs]
  have hB : BOf L code p o args w zf σ.F = BOf L code p o args w zf' σ.F := by unfold BOf; rw [hFp, hdm, hdp]
  have hV : VOf L code p o args w zf σ.F = VOf L code p o args w zf' σ.F := by unfold VOf; rw [hFp, hdm, hdp]
  have ho : outsOf L code p args w zf σ.F = outsOf L code p args w zf' σ.F := by unfold outsOf; rw [hFp, hP1]
  rw [invoke_core L code p o args w zf σ hop, invoke_core L code p o args w zf' σ hop, hzs, hH, hI, hB, hV,
    hFp, hZ, ho]

/-! ## Shapes of `core9` results -/

section Core9
variable {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V : List Nat} {F' : List (Fact Fm Qm)}
  {al : List Nat} {Z : List (Nat × List Val × Nat)} {o : List (List (List Val))}

theorem core9_allA5 (h : (respOfI5 (core9 wsh tb allA ff fr H I B V F' al Z o)).idents ≠ []) : allA = true := by
  cases allA
  · exfalso; apply h; unfold core9; cases wsh <;> cases tb <;> rfl
  · rfl

theorem core9_sealed5 {H' : List Nat} (h : core9 wsh tb allA ff fr H I B V F' al Z o = .sealed H') : H' = H := by
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem core9_dead5 {I' : List Nat} (h : core9 wsh tb allA ff fr H I B V F' al Z o = .dead I') : I' = I := by
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem core9_veto5 {B' V' : List Nat} (h : core9 wsh tb allA ff fr H I B V F' al Z o = .veto B' V') :
    B' = B ∧ V' = V := by
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, rfl⟩) | cases h

theorem core9_ok5 {σ' : State Fm Qm} {Z' : List (Nat × List Val × Nat)} {o' : List (List (List Val))}
    (h : core9 wsh tb allA ff fr H I B V F' al Z o = .ok σ' Z' o') : σ'.alloc = al ∧ Z' = Z ∧ o' = o := by
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, rfl, rfl⟩) | cases h

end Core9

/-! ## Renaming and response Idents -/

theorem valIds_ren5 (π : Nat → Nat) (vs : List Val) : valIds (vs.map (Val.ren π)) = (valIds vs).map π :=
  Quintessence.C43.filterMap_ident_ren π vs

namespace LRen
variable {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π)

theorem idents_res5 (r : Res Fm Qm) : (respOfI5 (R.res r)).idents = (respOfI5 r).idents.map π := by
  cases r with
  | ok σ Z outs =>
    simp only [respOfI5, Quintessence.C5.LRen.res, Resp.idents, List.map_append, List.flatMap_map, List.map_flatMap, Zg5,
      valIds_ren5, renLL, List.map_cons, List.map_nil]
  | _ => simp [respOfI5, Quintessence.C5.LRen.res, Resp.idents]

theorem res_isFail5 (r : Res Fm Qm) : (respOfI5 (R.res r)).isFail = (respOfI5 r).isFail := by
  cases r <;> rfl

theorem res_fail_fix5 {r : Res Fm Qm} (hf : (respOfI5 r).isFail = true)
    (h : ∀ x ∈ (respOfI5 r).idents, π x = x) : R.res r = r := by
  cases r with
  | ok => simp [respOfI5, Resp.isFail] at hf
  | sealed H =>
    simp only [respOfI5, Resp.idents] at h
    simp only [Quintessence.C5.LRen.res, map_self5 fun x hx => h x hx]
  | dead I =>
    simp only [respOfI5, Resp.idents] at h
    simp only [Quintessence.C5.LRen.res, map_self5 fun x hx => h x hx]
  | veto B V =>
    simp only [respOfI5, Resp.idents, List.mem_append] at h
    simp only [Quintessence.C5.LRen.res, map_self5 fun x hx => h x (Or.inl hx), map_self5 fun x hx => h x (Or.inr hx)]
  | _ => rfl

end LRen

/-! ## Direct bounds -/

theorem head_mem_idents5 (L : Logic5 Fm Qm) (f : Fact Fm Qm) : f.head ∈ Fact.idents L f := by
  cases f <;> simp [Fact.head, Fact.idents]

theorem op_idents_live5 {L : Logic5 Fm Qm} {F : List (Fact Fm Qm)} {o : Nat} {code : Code Fm Qm}
    (h : findOp F o = some code) : o ∈ live L F ∧ ∀ x ∈ code.W, x ∈ live L F := by
  obtain ⟨q, hq⟩ := findOp_mem h
  refine ⟨List.mem_flatMap.2 ⟨_, hq, by simp [Fact.idents]⟩, fun x hx => ?_⟩
  exact List.mem_flatMap.2 ⟨_, hq, by simp [Fact.idents, Code.idents, hx]⟩

theorem mem_deltaFacts5 {L : Logic5 Fm Qm} {code : Code Fm Qm} {E : List (Nat × Qm)} {S : Struct}
    {P : Params} {f : Fact Fm Qm} (h : f ∈ deltaFacts L code E S P) :
    ∃ e ∈ E, e.1 ∈ code.W ∧ ∃ vs, f = .user e.1 vs := by
  unfold deltaFacts at h
  obtain ⟨e, he, hf⟩ := List.mem_flatMap.1 h
  obtain ⟨he, hw⟩ := List.mem_filter.1 he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨vs, _, rfl⟩ := List.mem_map.1 hf
  exact ⟨e, he, hw.1, vs, rfl⟩

theorem HOf_live5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {code : Code Fm Qm}
    (hop : findOp σ.F o = some code) : ∀ x ∈ HOf L code p o args w zf σ.F, x ∈ live L σ.F := by
  intro x hx
  unfold HOf at hx
  obtain ⟨hx, _⟩ := List.mem_filter.1 (mem_dedup.1 hx)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_append.1 hf with hf | hf
  · exact List.mem_flatMap.2 ⟨f, (List.mem_filter.1 hf).1, head_mem_idents5 L f⟩
  · obtain ⟨hf1, hf2⟩ := List.mem_filter.1 hf
    simp only [decide_eq_true_eq] at hf2
    unfold FpOf at hf1
    rcases mem_applyΔ5.1 hf1 with ⟨h1, _⟩ | h1
    · exact absurd h1 hf2
    · obtain ⟨e, _, hw, vs, rfl⟩ := mem_deltaFacts5 h1
      exact (op_idents_live5 hop).2 _ hw

theorem veto_live5 {L : Logic5 Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c : Nat}
    (h : c ∈ vetoB L F F' dm dp p o ∨ c ∈ vetoV L F F' dm dp p o) : c ∈ live L F := by
  have key : ∀ e ∈ trig L F dm dp, e.1 ∈ live L F := by
    intro e he
    unfold trig at he
    obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.1 he
    cases f with
    | guard c' q g κ =>
      simp only at hfe
      split at hfe
      · cases hfe; exact List.mem_flatMap.2 ⟨_, hf, by simp [Fact.idents]⟩
      · cases hfe
    | _ => cases hfe
  rcases h with h | h
  · unfold vetoB at h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_dedup.1 h)
    exact key e (List.mem_filter.1 he).1
  · unfold vetoV at h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_dedup.1 h)
    exact key e (List.mem_filter.1 he).1

theorem IOf_not_zs5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {p : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {code : Code Fm Qm} :
    ∀ x ∈ IOf L code p args w zf σ.F, x ∉ zsOf L code p args w zf σ.F := by
  intro x hx
  unfold IOf at hx
  have := (List.mem_filter.1 (mem_dedup.1 hx)).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

theorem invoke_unknown5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (hop : findOp σ.F o = none) :
    invoke L σ p o args w zf = .unknown := by
  unfold invoke; rw [hop]

/-! ## Genericity -/

/-- **`invoke_label_generic`** on C-5 (every state, any logic with fixing renamings). -/
theorem invoke_label_generic5 {L : Logic5 Fm Qm} (hR : HasRen L) (σ : State Fm Qm) (p o : Nat)
    (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (code : Code Fm Qm)
    (hop : findOp σ.F o = some code) :
    ∀ x ∈ (respOfI5 (invoke L σ p o args w zf)).idents,
      x ∈ genesisIds ++ σ.alloc ++ live L σ.F ++ litsI o args w ++ zsOf L code p args w zf σ.F := by
  intro x hx
  refine Classical.byContradiction (fun hxA => ?_)
  generalize hr : invoke L σ p o args w zf = r at hx
  generalize hA : genesisIds ++ σ.alloc ++ live L σ.F ++ litsI o args w ++
    zsOf L code p args w zf σ.F = A at hxA
  obtain ⟨y, hy⟩ := exists_fresh (A ++ (respOfI5 r).idents ++ [x])
  have hyA : y ∉ A := fun h => hy (List.mem_append_left _ (List.mem_append_left _ h))
  have hyr : y ∉ (respOfI5 r).idents := fun h => hy (List.mem_append_left _ (List.mem_append_right _ h))
  have hxg : x ∉ genesisIds := fun h => hxA (by rw [← hA]; simp [h])
  have hyg : y ∉ genesisIds := fun h => hyA (by rw [← hA]; simp [h])
  have hfixA : ∀ i ∈ A, swapF x y i = i := by
    intro i hi
    have h1 : i ≠ x := fun e => hxA (e ▸ hi)
    have h2 : i ≠ y := fun e => hyA (e ▸ hi)
    simp [swapF, h1, h2]
  have hfix : ∀ i ∈ σ.alloc ++ live L σ.F ++ litsI o args w, swapF x y i = i := by
    intro i hi; apply hfixA; rw [← hA]; simp only [List.mem_append] at hi ⊢
    rcases hi with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
  have hP := swapF_perm hxg hyg
  obtain ⟨R, hF, -⟩ := hR _ hP
  have hm := LRen.mintRenaming hF hP.1 hP.2.2 σ p o args w zf (fun e => swapF x y (zf e)) hfix (fun e => rfl)
  have hc : invoke L σ p o args w (fun e => swapF x y (zf e)) = r := by
    rw [← hr]; refine invoke_zf_congr5 hop (fun e he => ?_)
    apply hfixA
    rw [← hA]
    refine List.mem_append_right _ ?_
    rw [zsOf_eq5]; exact List.mem_map.2 ⟨e, he, rfl⟩
  rw [hc, hr] at hm
  have hxy : swapF x y x = y := by simp [swapF]
  apply hyr
  have := LRen.idents_res5 R r
  rw [← hm] at this
  rw [this]
  exact List.mem_map.2 ⟨x, hx, hxy⟩

/-- Failure labels are bounded in every state. -/
theorem invoke_fail_label_bound5 {L : Logic5 Fm Qm} (hR : HasRen L) (σ : State Fm Qm) (p o : Nat)
    (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
    (hf : (respOfI5 (invoke L σ p o args w zf)).isFail = true) :
    ∀ x ∈ (respOfI5 (invoke L σ p o args w zf)).idents,
      x ∈ genesisIds ++ σ.alloc ++ live L σ.F ++ litsI o args w := by
  intro x hx
  cases hop : findOp σ.F o with
  | none => rw [invoke_unknown5 hop] at hx; simp [respOfI5, Resp.idents] at hx
  | some code =>
    have hg := invoke_label_generic5 hR σ p o args w zf code hop x hx
    have hcore := invoke_core L code p o args w zf σ hop
    cases hr : invoke L σ p o args w zf with
    | ok => rw [hr] at hf; simp [respOfI5, Resp.isFail] at hf
    | sealed H =>
      rw [hr] at hx hcore; simp only [respOfI5, Resp.idents] at hx
      rw [core9_sealed5 hcore.symm] at hx
      simp only [List.mem_append]; exact Or.inl (Or.inr (HOf_live5 hop x hx))
    | veto B V =>
      rw [hr] at hx hcore; simp only [respOfI5, Resp.idents] at hx
      obtain ⟨rfl, rfl⟩ := core9_veto5 hcore.symm
      simp only [List.mem_append]
      exact Or.inl (Or.inr (veto_live5 (List.mem_append.1 hx)))
    | dead I =>
      rw [hr] at hx hcore; simp only [respOfI5, Resp.idents] at hx
      have hI := core9_dead5 hcore.symm
      have hz := IOf_not_zs5 (σ := σ) x (hI ▸ hx)
      rcases List.mem_append.1 hg with h | h
      · exact h
      · exact absurd h hz
    | _ => rw [hr] at hx; simp [respOfI5, Resp.idents] at hx

/-! ## MC-T28(a), invocations -/

/-- **MC-T28(a), invocations** (reachable σ, any logic with fixing renamings): every Ident of a
failure response is in `Alloc_σ`; every Ident of an `ok` response is in `Alloc_σ′`. -/
theorem resp_idents_alloc_inv5 {L : Logic5 Fm Qm} (hR : HasRen L) {σ : State Fm Qm} (hRe : Reachable L σ)
    (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    (∀ x ∈ (respOfI5 (invoke L σ p o args w zf)).idents,
      (respOfI5 (invoke L σ p o args w zf)).isFail = true → x ∈ σ.alloc) ∧
    (∀ σ' Z outs, invoke L σ p o args w zf = .ok σ' Z outs →
      ∀ x ∈ (respOfI5 (invoke L σ p o args w zf)).idents, x ∈ σ'.alloc) := by
  cases hop : findOp σ.F o with
  | none =>
    rw [invoke_unknown5 hop]
    exact ⟨fun x hx => by simp [respOfI5, Resp.idents] at hx, fun _ _ _ h => by cases h⟩
  | some code =>
    have hcore := invoke_core L code p o args w zf σ hop
    have hbase : ∀ x ∈ (respOfI5 (invoke L σ p o args w zf)).idents,
        x ∈ genesisIds ++ σ.alloc ++ live L σ.F ++ litsI o args w → x ∈ σ.alloc := by
      intro x hx hxA
      have hall : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true := by
        rw [hcore] at hx; exact core9_allA5 (List.ne_nil_of_mem hx)
      simp only [List.mem_append] at hxA
      rcases hxA with ((h | h) | h) | h
      · exact gen_alloc5 hRe x h
      · exact h
      · exact G.inv_id hRe x h
      · rcases List.mem_cons.1 h with rfl | h
        · exact G.inv_id hRe _ (op_idents_live5 hop).1
        · simpa using List.all_eq_true.1 hall x h
    refine ⟨fun x hx hf => hbase x hx (invoke_fail_label_bound5 hR σ p o args w zf hf x hx), ?_⟩
    intro σ' Z outs hok x hx
    have hg := invoke_label_generic5 hR σ p o args w zf code hop x hx
    have hal := (core9_ok5 (hok ▸ hcore).symm).1
    rw [hal]
    rcases List.mem_append.1 hg with h | h
    · exact List.mem_append_left _ (hbase x hx h)
    · exact List.mem_append_right _ h

/-! ## MC-T28(b), invocations -/

/-- The choice `zf` is admissible (FS-0) for the invocation. -/
def AdmChoice5 (L : Logic5 Fm Qm) (σ : State Fm Qm) (p o : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) : Prop :=
  ∀ code, findOp σ.F o = some code → admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F) = true

/-- Relabelling a failing invocation's choice to fresh values gives the same result. -/
theorem relabel5 {L : Logic5 Fm Qm} (hR : HasRen L) {σ : State Fm Qm} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc)
    {p o : Nat} {args : List AVal} {w : List (Nat × List Val)} {code : Code Fm Qm}
    (hop : findOp σ.F o = some code) {zf g : Nat × List Val → Nat}
    (hadm : admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F) = true)
    (hgN : ((Tof L code p args w σ.F).map g).Nodup)
    (hgA : ∀ e ∈ Tof L code p args w σ.F, g e ∉ σ.alloc ++ live L σ.F ++ litsI o args w)
    (hgz : ∀ e ∈ Tof L code p args w σ.F, ∀ e' ∈ Tof L code p args w σ.F, zf e ≠ g e')
    (hf : (respOfI5 (invoke L σ p o args w zf)).isFail = true) :
    invoke L σ p o args w g = invoke L σ p o args w zf := by
  let T := Tof L code p args w σ.F
  obtain ⟨hN, hA⟩ := G.admissible_iff.1 hadm
  rw [zsOf_eq5] at hN hA
  have hzA : ∀ e ∈ T, zf e ∉ σ.alloc ++ live L σ.F ++ litsI o args w := by
    intro e he h
    obtain ⟨h1, h2, h3⟩ := hA _ (List.mem_map.2 ⟨e, he, rfl⟩)
    simp only [List.mem_append] at h
    rcases h with (h | h) | h <;> contradiction
  let ζ := permOf (T.map zf) (T.map g)
  have hP : PermFixGen ζ := permOf_perm _ _
    (fun a ha h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact hzA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
    (fun b hb h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      exact hgA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
  have hfixA : ∀ i ∈ σ.alloc ++ live L σ.F ++ litsI o args w, ζ i = i := by
    intro i hi
    refine permOf_fix _ _ _ (fun h => ?_) (fun h => ?_)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hzA e he hi
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hgA e he hi
  obtain ⟨R, hF, -⟩ := hR _ hP
  have hm := LRen.mintRenaming hF hP.1 hP.2.2 σ p o args w zf (fun e => ζ (zf e)) hfixA (fun _ => rfl)
  have hc : invoke L σ p o args w (fun e => ζ (zf e)) = invoke L σ p o args w g :=
    invoke_zf_congr5 hop (fun e he => permOf_map T zf g hN hgN hgz e he)
  rw [hc, LRen.res_fail_fix5 R hf (fun x hx => hfixA x ?_)] at hm
  · exact hm
  · have := invoke_fail_label_bound5 hR σ p o args w zf hf x hx
    simp only [List.mem_append] at this ⊢
    rcases this with ((h | h) | h) | h
    · exact Or.inl (Or.inl (hGA _ h))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- **MC-T28(b), invocations** (any logic with fixing renamings, every state with `Gen ⊆ Alloc`):
for two admissible choices, if the first gives a failure, the second gives the **same** result. -/
theorem fail_label_choice_indep_inv5 {L : Logic5 Fm Qm} (hR : HasRen L) {σ : State Fm Qm}
    (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    {zf zf' : Nat × List Val → Nat} (h1 : AdmChoice5 L σ p o args w zf) (h2 : AdmChoice5 L σ p o args w zf')
    (hf : (respOfI5 (invoke L σ p o args w zf)).isFail = true) :
    invoke L σ p o args w zf' = invoke L σ p o args w zf := by
  cases hop : findOp σ.F o with
  | none => rw [invoke_unknown5 hop, invoke_unknown5 hop]
  | some code =>
    let T := Tof L code p args w σ.F
    have hT : T.Nodup := by
      have := (G.admissible_iff.1 (h1 code hop)).1
      rw [zsOf_eq5] at this
      exact (List.pairwise_map.1 this).imp (fun h e => h (by rw [e]))
    let B := σ.alloc ++ live L σ.F ++ litsI o args w ++ T.map zf ++ T.map zf'
    let N0 := B.foldr max 0 + 1
    have hB : ∀ a ∈ B, a < N0 := fun a ha => by
      have := le_foldr_max B a ha; simp only [N0]; omega
    let g : Nat × List Val → Nat := fun e => N0 + T.idxOf e
    have hgN : (T.map g).Nodup := Quintessence.C43.P2.nodup_map_idxOf N0 hT
    have hgB : ∀ e ∈ T, g e ∉ B := fun e _ h => by have := hB _ h; simp only [g] at this; omega
    have hgA : ∀ e ∈ T, g e ∉ σ.alloc ++ live L σ.F ++ litsI o args w :=
      fun e he h => hgB e he (List.mem_append_left _ (List.mem_append_left _ h))
    have hgz : ∀ (z : Nat × List Val → Nat), (∀ e ∈ T, z e ∈ B) → ∀ e ∈ T, ∀ e' ∈ T, z e ≠ g e' :=
      fun z hz e he e' he' h => hgB e' he' (h ▸ hz e he)
    have r1 := relabel5 hR hGA hop (h1 code hop) hgN hgA
      (hgz zf (fun e he => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)))) hf
    have hf' : (respOfI5 (invoke L σ p o args w zf')).isFail = true := by
      have hfg : (respOfI5 (invoke L σ p o args w g)).isFail = true := by rw [r1]; exact hf
      let ζ := permOf (T.map zf') (T.map g)
      obtain ⟨hN', hA'⟩ := G.admissible_iff.1 (h2 code hop)
      rw [zsOf_eq5] at hN' hA'
      have hzA : ∀ e ∈ T, zf' e ∉ σ.alloc ++ live L σ.F ++ litsI o args w := by
        intro e he h
        obtain ⟨a1, a2, a3⟩ := hA' _ (List.mem_map.2 ⟨e, he, rfl⟩)
        simp only [List.mem_append] at h
        rcases h with (h | h) | h <;> contradiction
      have hP : PermFixGen ζ := permOf_perm _ _
        (fun a ha h => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
          exact hzA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
        (fun b hb h => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
          exact hgA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
      have hfixA : ∀ i ∈ σ.alloc ++ live L σ.F ++ litsI o args w, ζ i = i := by
        intro i hi
        refine permOf_fix _ _ _ (fun h => ?_) (fun h => ?_)
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hzA e he hi
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hgA e he hi
      obtain ⟨R, hF, -⟩ := hR _ hP
      have hm := LRen.mintRenaming hF hP.1 hP.2.2 σ p o args w zf' (fun e => ζ (zf' e)) hfixA (fun _ => rfl)
      rw [invoke_zf_congr5 hop (fun e he => permOf_map T zf' g hN' hgN
        (hgz zf' (fun e he => List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))) e he)] at hm
      rw [hm, LRen.res_isFail5 R] at hfg
      exact hfg
    have r2 := relabel5 hR hGA hop (h2 code hop) hgN hgA
      (hgz zf' (fun e he => List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))) hf'
    rw [← r2, r1]

/-! ## L₅/E₅ instances and non-vacuity -/

/-- **MC-T28(a), invocations, on C-5's L₅ machine with E₅** (every `H`, `Rel` arguments, no
hypothesis beyond reachability). -/
theorem resp_idents_alloc_inv_L5E (H : Str → Str) {σ : State Formula Query} (hRe : Reachable (L5 H (cost5 H)) σ)
    (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    (∀ x ∈ (respOfI5 (invoke (L5 H (cost5 H)) σ p o args w zf)).idents,
      (respOfI5 (invoke (L5 H (cost5 H)) σ p o args w zf)).isFail = true → x ∈ σ.alloc) ∧
    (∀ σ' Z outs, invoke (L5 H (cost5 H)) σ p o args w zf = .ok σ' Z outs →
      ∀ x ∈ (respOfI5 (invoke (L5 H (cost5 H)) σ p o args w zf)).idents, x ∈ σ'.alloc) :=
  resp_idents_alloc_inv5 (hasRen_L5E H) hRe p o args w zf

/-- **MC-T28(b), invocations, on C-5's L₅ machine with E₅** (every `H`, every state with
`Gen ⊆ Alloc`, in particular every reachable state, `gen_alloc5`). -/
theorem fail_label_choice_indep_inv_L5E (H : Str → Str) {σ : State Formula Query}
    (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    {zf zf' : Nat × List Val → Nat} (h1 : AdmChoice5 (L5 H (cost5 H)) σ p o args w zf)
    (h2 : AdmChoice5 (L5 H (cost5 H)) σ p o args w zf')
    (hf : (respOfI5 (invoke (L5 H (cost5 H)) σ p o args w zf)).isFail = true) :
    invoke (L5 H (cost5 H)) σ p o args w zf' = invoke (L5 H (cost5 H)) σ p o args w zf :=
  fail_label_choice_indep_inv5 (hasRen_L5E H) hGA p o args w h1 h2 hf

open Quintessence.C5.Vec (Lv ρE2 ρE2_reachable z11 z12) in
/-- **Non-vacuity** (C-4.12 `fail_inv_instanceE`): at the reachable `ρE2` (B-T8g-neg), the budget
veto is the same failure for two different admissible choices. -/
theorem fail_inv_instance5 :
    Reachable Lv ρE2 ∧ invoke Lv ρE2 3 8 [] [] z11 = .veto [10] [] ∧
    invoke Lv ρE2 3 8 [] [] z12 = .veto [10] [] :=
  ⟨ρE2_reachable, rfl, rfl⟩

end Quintessence.C5.Resp
