import Quintessence.C5.Perm
import Quintessence.C5.Mint

/-!
# RC-18 (fuel: MC-T14′(b, c)) and RC-16 (foreign verdict dependence, MC-T8′(b), state-local part)

Status: **Machine-checked** (phase 5), for every C-5 logic. Spec: `foundations/candidates/C-5.4.md`
FS-7 step 9 (Δ4: `π̄_c = ([], (), ∅, p, o)`, constraints see no arguments), §3.3 RC-16, RC-18.
C-4.12 originals: `C43/Targets.lean` (`fuel_exhaustion`), `C43/Sovereignty.lean` (`fuel_respected`,
`foreign_verdict_dependence`).

* `fuel_exhaustion5` — MC-T14′(c): steps 1–8 pass and a triggered granted guard has
  `cost > fuel_c` ⇒ `veto(B, V)` with `c ∈ B`; `fuel_exhaustion_L5E` with `E₅^{64}`;
* `fuel_respected5` — MC-T14′(b): in every admitted invocation every evaluated granted guard has
  `cost ≤ fuel_c` and holds, every evaluated own guard holds; `fuel_respected_L5E`;
* `foreign_verdict_dependence5` — MC-T8′(b) **given Inv-CONSENT's conclusion for the guard**
  (`grantOf F g = some e`, `scope(κ) ⊆ e.H`): two constraint structures agreeing (as sets) on every
  reference to a head in `H_g` give the same verdict and cost (any logic with `LSet`; L₅/E₅:
  `foreign_verdict_dependence_L5E`). The reachable form needs Inv-CONSENT on C-5's reachable
  states (C-4.12 `good_reachable`), **not ported**;
* `fuel_mint_invariant_L5E` — MC-T14′(d) (fuel invariance under minting): two allocator choices
  `zf′ = π ∘ zf` with π fixing `Alloc`, `live(F)` and `lits` give the same `veto(B, V)` (vetoed
  guard Idents are live, `vetoB_live5`), via RC-10's `mintRenaming_L5E`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq SELF mem_dedup GrantP genesisIds)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem mem_vetoB5 {L : Logic5 Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c q g : Nat} {κ : Fm}
    (hm : Fact.guard c q g κ ∈ F) (ht : touches (scope L κ) (dm ++ dp) = true)
    (hb : budgetHit L F F' dm dp p o g κ = true) : c ∈ vetoB L F F' dm dp p o := by
  unfold vetoB; rw [mem_dedup]
  exact List.mem_map.2 ⟨(c, g, κ), List.mem_filter.2 ⟨mem_trig5.2 ⟨q, hm, ht⟩, hb⟩, rfl⟩

theorem mem_vetoV5 {L : Logic5 Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c q g : Nat} {κ : Fm}
    (hm : Fact.guard c q g κ ∈ F) (ht : touches (scope L κ) (dm ++ dp) = true)
    (hb : violHit L F F' dm dp p o g κ = true) : c ∈ vetoV L F F' dm dp p o := by
  unfold vetoV; rw [mem_dedup]
  exact List.mem_map.2 ⟨(c, g, κ), List.mem_filter.2 ⟨mem_trig5.2 ⟨q, hm, ht⟩, hb⟩, rfl⟩

/-- **MC-T14′(c) (fuel exhaustion), every state, every logic.** If steps 1–8 pass and a triggered
granted guard `c` has `cost > fuel_c` (with `F′` step 7's post-state), the result is
`veto(B, V)` with `c ∈ B`. -/
theorem fuel_exhaustion5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {code : Code Fm Qm}
    (hop : findOp σ.F o = some code) (h2 : wellShaped code args w = true)
    (h3 : tooBig code σ.F args w = false)
    (h4 : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true)
    (h5 : firstFail L code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (h6 : admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F) = true)
    (h7 : HOf L code p o args w zf σ.F = []) (h8 : IOf L code p args w zf σ.F = [])
    {c q g : Nat} {κ : Fm} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF)
    (ht : touches (scope L κ) (dmOf L code p args w zf σ.F ++ dpOf L code p args w zf σ.F) = true)
    (hc : fuel σ.F g (deltaC (scope L κ) (dmOf L code p args w zf σ.F) (dpOf L code p args w zf σ.F)) <
      L.cost κ (conS σ.F (FpOf L code p args w zf σ.F) (dmOf L code p args w zf σ.F)
        (dpOf L code p args w zf σ.F)) (conParams p o)) :
    ∃ B V, invoke L σ p o args w zf = .veto B V ∧ c ∈ B := by
  have hB : c ∈ BOf L code p o args w zf σ.F := by
    unfold BOf
    refine mem_vetoB5 hm ht ?_
    simp only [budgetHit, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hg, hc⟩
  have hne : BOf L code p o args w zf σ.F ≠ [] := fun h => by rw [h] at hB; cases hB
  refine ⟨BOf L code p o args w zf σ.F, VOf L code p o args w zf σ.F, ?_, hB⟩
  rw [invoke_core L code p o args w zf σ hop]
  simp [core9, h2, h3, h4, h5, h6, h7, h8, hne]

/-- **MC-T14′(b) (fuel respected; Inv-CON), every state, every logic.** In every admitted
invocation, every evaluated granted guard has `cost ≤ fuel_c` and holds; every evaluated own guard
holds. -/
theorem fuel_respected5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) {c q g : Nat} {κ : Fm}
    (hm : Fact.guard c q g κ ∈ σ.F)
    (ht : touches (scope L κ) (σ.F.filter (fun f => decide (f ∉ σ'.F)) ++
      σ'.F.filter (fun f => decide (f ∉ σ.F))) = true) :
    (g ≠ SELF → L.cost κ (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) ≤
      fuel σ.F g (deltaC (scope L κ) (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F))))) ∧
    L.eval κ (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) = true := by
  obtain ⟨code, -, -, -, -, -, -, -, -, hBn, hVn, rfl, -, -⟩ := invoke_ok5 h
  have hB : c ∉ vetoB L σ.F (FpOf L code p args w zf σ.F) (dmOf L code p args w zf σ.F)
      (dpOf L code p args w zf σ.F) p o := by
    show c ∉ BOf L code p o args w zf σ.F
    rw [hBn]; simp
  have hV : c ∉ vetoV L σ.F (FpOf L code p args w zf σ.F) (dmOf L code p args w zf σ.F)
      (dpOf L code p args w zf σ.F) p o := by
    show c ∉ VOf L code p o args w zf σ.F
    rw [hVn]; simp
  have nb : budgetHit L σ.F (FpOf L code p args w zf σ.F) (dmOf L code p args w zf σ.F)
      (dpOf L code p args w zf σ.F) p o g κ = false := by
    cases e : budgetHit L σ.F (FpOf L code p args w zf σ.F) (dmOf L code p args w zf σ.F)
      (dpOf L code p args w zf σ.F) p o g κ
    · rfl
    · exact absurd (mem_vetoB5 hm ht e) hB
  have nv : violHit L σ.F (FpOf L code p args w zf σ.F) (dmOf L code p args w zf σ.F)
      (dpOf L code p args w zf σ.F) p o g κ = false := by
    cases e : violHit L σ.F (FpOf L code p args w zf σ.F) (dmOf L code p args w zf σ.F)
      (dpOf L code p args w zf σ.F) p o g κ
    · rfl
    · exact absurd (mem_vetoV5 hm ht e) hV
  simp only [violHit, nb, Bool.not_false, Bool.true_and, Bool.not_eq_false'] at nv
  refine ⟨fun hg => ?_, nv⟩
  simp only [budgetHit, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at nb
  rcases nb with nb | nb
  · exact absurd hg nb
  · exact nb

/-- **MC-T8′(b), state-local part.** For a guard `GUARD(c, q, g, κ)` with `g ≠ self` whose grant
`GRANT[g] = e` covers its scope (`scope(κ) ⊆ e.H`, Inv-CONSENT's conclusion), two constraint
structures that agree as sets on every reference to a head in `H_g`, with `π̄`s related by
`PRelS id`, give the same verdict and the same cost. -/
theorem foreign_verdict_dependence5 {L : Logic5 Fm Qm} (LS : LSet L) {κ : Fm} {e : GrantP}
    (hcons : ∀ x ∈ scope L κ, x ∈ e.H) {S S' : Struct} {P P' : Params}
    (hP : PRelS (@_root_.id Nat) P P')
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S' r) (S r)) :
    L.eval κ S' P' = L.eval κ S P ∧ L.cost κ S' P' = L.cost κ S P :=
  ⟨LS.eval κ (fun r hr => hag r (hcons _ (List.mem_map_of_mem hr))) hP,
   LS.cost κ (fun r hr => hag r (hcons _ (List.mem_map_of_mem hr))) hP⟩

/-! ## L₅ / E₅ instances -/

theorem fuel_exhaustion_L5E (H : Str → Str) {σ : State Formula Query} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h2 : wellShaped code args w = true)
    (h3 : tooBig code σ.F args w = false)
    (h4 : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true)
    (h5 : firstFail (L5 H (cost5 H)) code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (h6 : admissible (L5 H (cost5 H)) σ (litsI o args w) (zsOf (L5 H (cost5 H)) code p args w zf σ.F) = true)
    (h7 : HOf (L5 H (cost5 H)) code p o args w zf σ.F = []) (h8 : IOf (L5 H (cost5 H)) code p args w zf σ.F = [])
    {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF)
    (ht : touches (scope (L5 H (cost5 H)) κ)
      (dmOf (L5 H (cost5 H)) code p args w zf σ.F ++ dpOf (L5 H (cost5 H)) code p args w zf σ.F) = true)
    (hc : fuel σ.F g (deltaC (scope (L5 H (cost5 H)) κ) (dmOf (L5 H (cost5 H)) code p args w zf σ.F)
        (dpOf (L5 H (cost5 H)) code p args w zf σ.F)) <
      cost5 H κ (conS σ.F (FpOf (L5 H (cost5 H)) code p args w zf σ.F) (dmOf (L5 H (cost5 H)) code p args w zf σ.F)
        (dpOf (L5 H (cost5 H)) code p args w zf σ.F)) (conParams p o)) :
    ∃ B V, invoke (L5 H (cost5 H)) σ p o args w zf = .veto B V ∧ c ∈ B :=
  fuel_exhaustion5 hop h2 h3 h4 h5 h6 h7 h8 hm hg ht hc

theorem fuel_respected_L5E (H : Str → Str) {σ σ' : State Formula Query} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke (L5 H (cost5 H)) σ p o args w zf = .ok σ' Z outs) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F)
    (ht : touches (scope (L5 H (cost5 H)) κ) (σ.F.filter (fun f => decide (f ∉ σ'.F)) ++
      σ'.F.filter (fun f => decide (f ∉ σ.F))) = true) :
    (g ≠ SELF → cost5 H κ (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) ≤
      fuel σ.F g (deltaC (scope (L5 H (cost5 H)) κ) (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F))))) ∧
    eval H κ (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) = true :=
  fuel_respected5 h hm ht

theorem foreign_verdict_dependence_L5E (H : Str → Str) {κ : Formula} {e : GrantP}
    (hcons : ∀ x ∈ κ.refs.map Ref.head, x ∈ e.H) {S S' : Struct} {P P' : Params}
    (hP : PRelS (@_root_.id Nat) P P') (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S' r) (S r)) :
    eval H κ S' P' = eval H κ S P ∧ cost5 H κ S' P' = cost5 H κ S P :=
  foreign_verdict_dependence5 (L := L5 H (cost5 H)) (lsetL5E H) hcons hP hag

/-! ## MC-T14′(d): fuel invariance under minting -/

theorem vetoB_live5 {L : Logic5 Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o x : Nat}
    (hx : x ∈ vetoB L F F' dm dp p o) : x ∈ live L F := by
  unfold vetoB at hx; rw [mem_dedup] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨q, hm, -⟩ := mem_trig5.1 (List.mem_filter.1 he).1
  exact List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩

theorem vetoV_live5 {L : Logic5 Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o x : Nat}
    (hx : x ∈ vetoV L F F' dm dp p o) : x ∈ live L F := by
  unfold vetoV at hx; rw [mem_dedup] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨q, hm, -⟩ := mem_trig5.1 (List.mem_filter.1 he).1
  exact List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩

/-- A `veto(B, V)` result names only live guard Idents. -/
theorem invoke_veto_live5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {B V : List Nat}
    (h : invoke L σ p o args w zf = .veto B V) : (∀ x ∈ B, x ∈ live L σ.F) ∧ (∀ x ∈ V, x ∈ live L σ.F) := by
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
    · injection h with hB hV
      subst hB; subst hV
      exact ⟨fun x hx => vetoB_live5 hx, fun x hx => vetoV_live5 hx⟩
    · cases h

/-- **MC-T14′(d) (fuel invariance under minting) on L₅ with E₅** (RC-18): if two allocator choices
differ by a renaming π of the fresh Idents (π fixing `Alloc`, `live(F)` and the literal Idents),
the step-9 veto sets are the same. -/
theorem fuel_mint_invariant_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
    (hG : ∀ i ∈ genesisIds, π i = i) (H : Str → Str) (σ : State Formula Query) (p o : Nat)
    (args : List AVal) (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live (L5 H (cost5 H)) σ.F ++ litsI o args w, π i = i)
    (hzf : ∀ e, zf' e = π (zf e)) {B V : List Nat}
    (h : invoke (L5 H (cost5 H)) σ p o args w zf = .veto B V) :
    invoke (L5 H (cost5 H)) σ p o args w zf' = .veto B V := by
  rw [mintRenaming_L5E hπ hG H σ p o args w zf zf' hfix hzf, h]
  obtain ⟨hB, hV⟩ := invoke_veto_live5 h
  have fx : ∀ l : List Nat, (∀ x ∈ l, x ∈ live (L5 H (cost5 H)) σ.F) → l.map π = l := fun l hl =>
    (List.map_congr_left (fun x hx => hfix x (List.mem_append_left _ (List.mem_append_right _ (hl x hx))))).trans
      (List.map_id' l)
  show Res.veto (B.map π) (V.map π) = Res.veto B V
  rw [fx B hB, fx V hV]

end Quintessence.C5
