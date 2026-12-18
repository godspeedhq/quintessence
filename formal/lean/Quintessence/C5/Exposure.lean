import Quintessence.C5.Frozen

/-!
# RC-16 (MC-T8′(b) reachable form, MC-T8′(g)(ii) exposure bound) and RC-13 instances on L₅/E₅

Status: **Machine-checked** (phase 6). Spec: `foundations/candidates/C-5.4.md` FS-10 (MC-T8′),
§1 (e) ("constraints receive no arguments, so foreign verdict dependence and the exposure bound
keep their statements"), §3.3 RC-13, RC-16. C-4.12 originals: `C43/Targets.lean` (`GK`, `memG`,
`deltaG`, `exposure_bound`), `C413/TargetsE.lean` (`L0E_local`, `foreign_verdict_dependenceE`,
`exposure_boundE`).

* `G.GK`, `G.memG`, `G.deltaG`, **`G.exposure_bound`** — MC-T8′(g)(ii) for **every** C-5 logic, every
  reachable state, every admitted invocation (proof C-4.12's, via `G.fuel_respected` and Inv-GPG);
* `local_L5E` — FS-4.4 locality of L₅ with E₅ (verdict and `E₅^{64}`), from `eval_congr5`,
  `costU5_congr`;
* **`foreign_verdict_dependence_reach_L5E`** — MC-T8′(b) on **reachable** C-5 states (Inv-CONSENT
  `G.inv_consent` discharges phase 5's hypothesis); **`exposure_bound_L5E`**;
* **`G.classify_capped_guard`, `G.classify_capped`** — MC-T8′(g)(iii) verdict capping (the
  `fuel_g + 1` classification), every state, every C-5 logic (C-4.12 `C44.classify_capped`);
* RC-13 on L₅/E₅: `good_reachable_L5E`, `inv_consent_L5E`, `inv_frozen_L5E`,
  `frozen_writer_set_fixed_L5E`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5
namespace G

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq Mode Kind GrantP SELF genesisIds mem_dedup nodup_dedup
  sumL sumL_cons sumL_map sumL_perm)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- FS-10.1 `G_K := {g : GRANT(g, p_K, ·, H, …) ∈ F, H ∩ V_K ≠ ∅}`. -/
def GK (F : List (Fact Fm Qm)) (pK : Nat) (VK : List Nat) : List Nat :=
  dedup (F.filterMap fun f => match f with
    | .grant g a _ H _ _ _ _ => if decide (a = pK) && H.any (fun h => decide (h ∈ VK)) then some g else none
    | _ => none)

theorem mem_GK {F : List (Fact Fm Qm)} {pK : Nat} {VK : List Nat} {g : Nat} :
    g ∈ GK F pK VK ↔ ∃ b H k b0 b1 rev, Fact.grant g pK b H k b0 b1 rev ∈ F ∧ ∃ h ∈ H, h ∈ VK := by
  unfold GK; rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | grant g' a b H k b0 b1 rev =>
      simp only at he; split at he
      · rename_i hc; cases he
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
        obtain ⟨rfl, h, hh, hv⟩ := hc
        exact ⟨b, H, k, b0, b1, rev, hf, h, hh, hv⟩
      · cases he
    | _ => simp at he
  · rintro ⟨b, H, k, b0, b1, rev, hf, h, hh, hv⟩
    have hc : (decide (pK = pK) && H.any (fun h => decide (h ∈ VK))) = true := by
      simp only [decide_true, Bool.true_and, List.any_eq_true, decide_eq_true_eq]; exact ⟨h, hh, hv⟩
    exact ⟨_, hf, by dsimp only; rw [if_pos hc]⟩

/-- The members of `𝒢` (triggered guards) whose `g` is in `G`. -/
def memG (L : Logic5 Fm Qm) (F dm dp : List (Fact Fm Qm)) (G : List Nat) : List (Nat × Nat × Fm) :=
  dedup ((trig L F dm dp).filter (fun e => decide (e.2.1 ∈ G)))

/-- `δ_g`: the `δ` of the (by Inv-GPG, unique) triggered guard under `g`. -/
def deltaG (L : Logic5 Fm Qm) (F dm dp : List (Fact Fm Qm)) (g : Nat) : Nat :=
  match (trig L F dm dp).find? (fun e => decide (e.2.1 = g)) with
  | some e => deltaC (scope L e.2.2) dm dp
  | none => 0

theorem sumL_mono {α : Type} {F G : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, F a ≤ G a) → sumL l F ≤ sumL l G
  | [], _ => by simp [sumL]
  | a :: t, h => by
    rw [sumL_cons, sumL_cons]
    have := sumL_mono (l := t) (fun x hx => h x (by simp [hx]))
    have := h a (by simp)
    omega

theorem sumL_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∈ l2) → ∀ f : α → Nat, sumL l1 f ≤ sumL l2 f
  | [], _, _, _, _, f => by simp [sumL]
  | a :: t, l2, h1, h2, hs, f => by
    have ha : a ∈ l2 := hs a (by simp)
    rw [sumL_perm (List.perm_cons_erase ha) f, sumL_cons, sumL_cons]
    have ht := (List.nodup_cons.1 h1)
    have : sumL t f ≤ sumL (l2.erase a) f := sumL_le_of_subset ht.2 (h2.erase a) (fun x hx => by
      have hxa : x ≠ a := fun e => ht.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs x (by simp [hx]))) f
    omega

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hinj, h => by
    rw [List.map_cons, List.nodup_cons]
    have ht := List.nodup_cons.1 h
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])) ht.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    have := hinj b (by simp [hb]) a (by simp) he
    subst this; exact ht.1 hb

/-- **MC-T8′(g) exposure bound, admitted invocations.** For every reachable σ,
every admitted invocation `σ → σ′`, and every `K = (p_K, V_K)`: the sum of
`E₀^{64}` over the members of `𝒢` with `g ∈ G_K` is at most
`Σ_{g ∈ G_K} fuel_g(δ_g)`. (For vetoed invocations the statement is false:
`exposure_every_invocation_false`.) -/
theorem exposure_bound {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (hr : Reachable L σ) {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG L σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG L σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) := by
  have hG := good_reachable hr
  generalize hdm : σ.F.filter (fun f => decide (f ∉ σ'.F)) = dm
  generalize hdp : σ'.F.filter (fun f => decide (f ∉ σ.F)) = dp
  -- members: triggered guards with g ∈ G_K, g ≠ self
  have memI : ∀ e ∈ memG L σ.F dm dp (GK σ.F pK VK),
      (∃ q, Fact.guard e.1 q e.2.1 e.2.2 ∈ σ.F ∧ touches (scope L e.2.2) (dm ++ dp) = true) ∧
      e.2.1 ∈ GK σ.F pK VK ∧ e.2.1 ≠ SELF := by
    intro e he
    unfold memG at he
    rw [mem_dedup, List.mem_filter, decide_eq_true_eq] at he
    refine ⟨mem_trig.1 he.1, he.2, fun hs => ?_⟩
    obtain ⟨b, H, k, b0, b1, rev, hf, _⟩ := mem_GK.1 he.2
    have := (hG.subjA _ hf e.2.1 rfl).2
    rw [hs] at this; exact this (by simp [genesisIds, SELF])
  -- per-member bound
  have step1 : ∀ e ∈ memG L σ.F dm dp (GK σ.F pK VK),
      L.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o) ≤ fuel σ.F e.2.1 (deltaG L σ.F dm dp e.2.1) := by
    intro e he
    obtain ⟨⟨q, hm, ht⟩, _, hs⟩ := memI e he
    have hfr := (fuel_respected h hm (by rw [hdm, hdp]; exact ht)).1 hs
    rw [hdm, hdp] at hfr
    have hd : deltaG L σ.F dm dp e.2.1 = deltaC (scope L e.2.2) dm dp := by
      unfold deltaG
      cases hfd : (trig L σ.F dm dp).find? (fun x => decide (x.2.1 = e.2.1)) with
      | none =>
        exfalso
        exact List.find?_eq_none.1 hfd e (mem_trig.2 ⟨q, hm, ht⟩) (by simp)
      | some e' =>
        have h1 := List.find?_some hfd
        simp only [decide_eq_true_eq] at h1
        obtain ⟨q', hm', _⟩ := mem_trig.1 (List.mem_of_find?_eq_some hfd)
        rw [h1] at hm'
        have := (hG.gpg _ _ _ _ _ _ _ hm' hm hs).2.2
        simp only; rw [this]
    rw [hd]; exact hfr
  calc sumL (memG L σ.F dm dp (GK σ.F pK VK)) (fun e => L.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o))
      ≤ sumL (memG L σ.F dm dp (GK σ.F pK VK)) (fun e => fuel σ.F e.2.1 (deltaG L σ.F dm dp e.2.1)) := by
        exact sumL_mono step1
    _ = sumL ((memG L σ.F dm dp (GK σ.F pK VK)).map (fun e => e.2.1)) (fun g => fuel σ.F g (deltaG L σ.F dm dp g)) := by
        rw [sumL_map]; rfl
    _ ≤ _ := by
        apply sumL_le_of_subset
        · apply nodup_map_on _ (nodup_dedup _)
          intro x hx y hy hxy
          obtain ⟨⟨q1, hm1, _⟩, _, hs1⟩ := memI x hx
          obtain ⟨⟨q2, hm2, _⟩, _, _⟩ := memI y hy
          rw [hxy] at hm1 hs1
          obtain ⟨e1, _, e3⟩ := hG.gpg _ _ _ _ _ _ _ hm1 hm2 hs1
          obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
          simp only at e1 e3 hxy; subst e1 e3 hxy; rfl
        · exact nodup_dedup _
        · intro g hg
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
          exact (memI e he).2.1


/-! ## MC-T8′(g)(iii) verdict capping (C-4.12 `C44.classify_capped`) -/

/-- **MC-T8′(g)(iii), per guard.** For **every** pre-state `F`, step-7 post-state
`F′`, deltas `dm`, `dp`, principal, program, and granted guard (`g ≠ self`), step
9's classification uses the charge `E₀(κ)` only through `min(E₀, fuel + 1)`:
the guard is a budget hit iff that minimum is `fuel + 1`, and a violation iff the
minimum is at most `fuel` and `eval` is false. -/
theorem classify_capped_guard (L : Logic5 Fm Qm) (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm)
    (hg : g ≠ SELF) :
    (budgetHit L F F' dm dp p o g κ = true ↔
      min (L.cost κ (conS F F' dm dp) (conParams p o)) (fuel F g (deltaC (scope L κ) dm dp) + 1) =
        fuel F g (deltaC (scope L κ) dm dp) + 1) ∧
    (violHit L F F' dm dp p o g κ = true ↔
      min (L.cost κ (conS F F' dm dp) (conParams p o)) (fuel F g (deltaC (scope L κ) dm dp) + 1) ≤
        fuel F g (deltaC (scope L κ) dm dp) ∧
      L.eval κ (conS F F' dm dp) (conParams p o) = false) := by
  have hb : budgetHit L F F' dm dp p o g κ = true ↔
      fuel F g (deltaC (scope L κ) dm dp) < L.cost κ (conS F F' dm dp) (conParams p o) := by
    simp [budgetHit, hg]
  refine ⟨hb.trans ?_, ?_⟩
  · omega
  · simp only [violHit, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true]
    constructor
    · rintro ⟨h1, h2⟩
      have : ¬ fuel F g (deltaC (scope L κ) dm dp) < L.cost κ (conS F F' dm dp) (conParams p o) :=
        fun h => by rw [hb.2 h] at h1; cases h1
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases e : budgetHit L F F' dm dp p o g κ
      · rfl
      · have := hb.1 e; omega

/-- **MC-T8′(g)(iii) (`classify_capped`), membership form, every state.** For every
pre-state `F` and every step-7 post-state `F′` (step 9 of `invoke` computes
`B := vetoB L F F′ dm dp p o` and `V := vetoV L F F′ dm dp p o`): `c ∈ B` iff some
triggered `GUARD(c, q, g, κ) ∈ F` has `g ≠ self` and
`min(E₀^{64}, fuel_c + 1) = fuel_c + 1`; and `c ∈ V` iff some triggered
`GUARD(c, q, g, κ) ∈ F` has `eval = false` and either `g = self`, or `g ≠ self` and
`min(E₀^{64}, fuel_c + 1) ≤ fuel_c`. -/
theorem classify_capped (L : Logic5 Fm Qm) (F F' dm dp : List (Fact Fm Qm)) (p o c : Nat) :
    (c ∈ vetoB L F F' dm dp p o ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧ touches (scope L κ) (dm ++ dp) = true ∧
      g ≠ SELF ∧
      min (L.cost κ (conS F F' dm dp) (conParams p o)) (fuel F g (deltaC (scope L κ) dm dp) + 1) =
        fuel F g (deltaC (scope L κ) dm dp) + 1) ∧
    (c ∈ vetoV L F F' dm dp p o ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧ touches (scope L κ) (dm ++ dp) = true ∧
      L.eval κ (conS F F' dm dp) (conParams p o) = false ∧
      (g = SELF ∨ (g ≠ SELF ∧
        min (L.cost κ (conS F F' dm dp) (conParams p o)) (fuel F g (deltaC (scope L κ) dm dp) + 1) ≤
          fuel F g (deltaC (scope L κ) dm dp)))) := by
  constructor
  · rw [mem_vetoB]
    constructor
    · rintro ⟨q, g, κ, hm, ht, hb⟩
      have hg : g ≠ SELF := by intro e; subst e; simp [budgetHit] at hb
      exact ⟨q, g, κ, hm, ht, hg, ((classify_capped_guard L F F' dm dp p o g κ hg).1).1 hb⟩
    · rintro ⟨q, g, κ, hm, ht, hg, hmin⟩
      exact ⟨q, g, κ, hm, ht, ((classify_capped_guard L F F' dm dp p o g κ hg).1).2 hmin⟩
  · rw [mem_vetoV]
    constructor
    · rintro ⟨q, g, κ, hm, ht, hv⟩
      by_cases hg : g = SELF
      · subst hg
        simp only [violHit, budgetHit, Bool.and_eq_true, Bool.not_eq_true'] at hv
        refine ⟨q, SELF, κ, hm, ht, ?_, Or.inl rfl⟩
        simpa using hv.2
      · have := ((classify_capped_guard L F F' dm dp p o g κ hg).2).1 hv
        exact ⟨q, g, κ, hm, ht, this.2, Or.inr ⟨hg, this.1⟩⟩
    · rintro ⟨q, g, κ, hm, ht, he, hg | ⟨hg, hmin⟩⟩
      · subst hg
        refine ⟨q, SELF, κ, hm, ht, ?_⟩
        simp [violHit, budgetHit, he]
      · exact ⟨q, g, κ, hm, ht, ((classify_capped_guard L F F' dm dp p o g κ hg).2).2 ⟨hmin, he⟩⟩

end G

open Quintessence.C43 (Val Srt Str Ref Struct SetEq GrantP SELF sumL)

/-! ## L₅/E₅ instances -/

/-- **FS-4.4 locality of L₅ with E₅** (verdict and `E₅^{64}`), every `H`. -/
theorem local_L5E (H : Str → Str) : G.Local (L5 H (cost5 H)) := by
  intro κ S S' P h
  have hS : ∀ r ∈ κ.refs, SetEq (S' r) (S r) := fun r hr => (h r hr).symm
  have hP : PRelS (@_root_.id Nat) P P :=
    PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl
  exact ⟨(eval_congr5 H κ hS hP).symm, (costU5_congr 64 H κ hS hP).symm⟩

/-- **RC-13 on L₅/E₅**: every reachable state satisfies FS-8's bundled invariant. -/
theorem good_reachable_L5E (H : Str → Str) {σ : State Formula Query} (h : Reachable (L5 H (cost5 H)) σ) :
    G.Good (L5 H (cost5 H)) σ.F σ.alloc :=
  G.good_reachable h

/-- **Inv-CONSENT (MC-T8′(a)) on L₅/E₅.** -/
theorem inv_consent_L5E (H : Str → Str) {σ : State Formula Query} (h : Reachable (L5 H (cost5 H)) σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      (g = SELF ∧ ∀ x ∈ scope (L5 H (cost5 H)) κ, owns σ.F q x = true) ∨
      (g ≠ SELF ∧ ∃ e : GrantP, grantOf σ.F g = some e ∧ e.b = q ∧ ∀ x ∈ scope (L5 H (cost5 H)) κ, x ∈ e.H) :=
  G.inv_consent h

/-- **MC-T8′(b), reachable form, on L₅/E₅** (RC-16): for a guard under a grant `g` in a reachable
state, two constraint structures agreeing on every reference to a head of `H_g` give the same
verdict and the same `E₅^{64}`. -/
theorem foreign_verdict_dependence_reach_L5E (H : Str → Str) {σ : State Formula Query}
    (hr : Reachable (L5 H (cost5 H)) σ) {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F)
    (hg : g ≠ SELF) {e : GrantP} (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    eval H κ S P = eval H κ S' P ∧ cost5 H κ S P = cost5 H κ S' P :=
  G.foreign_verdict_dependence (local_L5E H) hr hm hg hgr P hag

/-- **MC-T8′(g)(ii) exposure bound on L₅/E₅** (RC-16). -/
theorem exposure_bound_L5E (H : Str → Str) {σ σ' : State Formula Query} (hr : Reachable (L5 H (cost5 H)) σ)
    {p o : Nat} {args : List AVal} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : invoke (L5 H (cost5 H)) σ p o args w zf = .ok σ' Z outs) (pK : Nat) (VK : List Nat) :
    sumL (G.memG (L5 H (cost5 H)) σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (G.GK σ.F pK VK))
      (fun e => cost5 H e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (G.GK σ.F pK VK) (fun g => fuel σ.F g
      (G.deltaG (L5 H (cost5 H)) σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) :=
  G.exposure_bound hr h pK VK

/-- **MC-T3 (Inv-FROZEN) on L₅/E₅** (RC-17). -/
theorem inv_frozen_L5E (H : Str → Str) {σ σ' : State Formula Query} (hr : Reachable (L5 H (cost5 H)) σ)
    (hs : Step (L5 H (cost5 H)) σ σ') {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q code, h ∈ scope (L5 H (cost5 H)) code →
      (Fact.guard c q SELF code ∈ σ'.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
    (∀ g a b H' k b0 b1 rev, h ∈ H' →
      Fact.grant g a b H' k b0 b1 rev ∈ σ'.F → Fact.grant g a b H' k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F → g ≠ SELF →
      ∃ a H' k b0 b1 rev, Fact.grant g a q H' k b0 b1 rev ∈ σ.F ∧ ∀ x ∈ scope (L5 H (cost5 H)) code, x ∈ H') :=
  G.inv_frozen hr hs hrel

/-- **MC-T3 corollary on L₅/E₅** (RC-17): every later change to a frozen head is an invocation of
a program that sealed it at the reference state. -/
theorem frozen_writer_set_fixed_L5E (H : Str → Str) {σ σ1 σ2 : State Formula Query}
    (hr : Reachable (L5 H (cost5 H)) σ) {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : Steps (L5 H (cost5 H)) σ σ1) (h2 : Step (L5 H (cost5 H)) σ1 σ2) {f : Fact Formula Query}
    (hu : f.isUser = true) (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke (L5 H (cost5 H)) σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal h o ∈ σ.F :=
  G.frozen_writer_set_fixed hr hrel h1 h2 hu hh hc

end Quintessence.C5
