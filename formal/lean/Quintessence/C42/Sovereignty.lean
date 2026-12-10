import Quintessence.C42.Sealing

/-!
# MC-T7 (sovereignty), MC-T8′(a, b) (consent, verdict dependence), MC-T9′ (removal,
no brick), MC-T14′(b, c) (fuel), MC-T21(a) on Model-C4.2

Status: **Machine-checked**, for every logic (MC-T8′(b) for every logic with
FS-4.4 locality, which L₀ has: `L0_local`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C42

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## MC-T7 -/

/-- **MC-T7 (sovereignty), in every state.** "For every `GRANT[g]` that is defined,
revocable and granted by `p`, `metaCommit(σ, p, [revoke g])` is `ok`, and the
result contains no `GUARD(·, ·, g, ·)` and no `GRANT(g, …)`." It also removes
nothing else and leaves `Alloc` unchanged. -/
theorem sovereignty (L : Logic Fm Qm) (σ : State Fm Qm) {g : Nat} {e : GrantP}
    (hg : grantOf σ.F g = some e) (hrev : e.rev = true) :
    ∃ σ', metaCommit L σ e.a [.revoke g] = .ok σ' [] ∧
      (∀ c q κ, Fact.guard c q g κ ∉ σ'.F) ∧
      (∀ a' b' H' k' b0' b1' rev', Fact.grant g a' b' H' k' b0' b1' rev' ∉ σ'.F) ∧
      (∀ f ∈ σ.F, f ∉ σ'.F → (∃ a' b' H' k' b0' b1' rev', f = .grant g a' b' H' k' b0' b1' rev') ∨
        ∃ c q κ, f = .guard c q g κ) ∧
      (∀ f ∈ σ'.F, f ∈ σ.F) ∧
      σ'.alloc = σ.alloc := by
  refine ⟨⟨σ.F.filter (fun f => match f with
      | .grant g' .. => !decide (g' = g)
      | .guard _ _ g' _ => !decide (g' = g)
      | _ => true), σ.alloc⟩, ?_, ?_, ?_, ?_, fun f hf => (List.mem_filter.1 hf).1, rfl⟩
  · have hadm : admissibleM σ.alloc [(MetaOp.revoke g : MetaOp Fm Qm)] = true := by
      simp [admissibleM, fresh, MetaOp.mints]
    simp only [metaCommit, hadm, Bool.not_true, Bool.false_eq_true, ite_false, applyOps, applyOp, hg,
      hrev, decide_true, Bool.and_true, ite_true]
    simp [installFails, MetaOp.mints] <;> rfl
  · intro c q κ h; simpa using (List.mem_filter.1 h).2
  · intro a' b' H' k' b0' b1' rev' h; simpa using (List.mem_filter.1 h).2
  · intro f hf hn
    cases f with
    | grant g' a' b' H' k' b0' b1' rev' =>
      by_cases e : g' = g
      · subst e; exact Or.inl ⟨_, _, _, _, _, _, _, rfl⟩
      · exact absurd (List.mem_filter.2 ⟨hf, by simp [e]⟩) hn
    | guard c q g' κ =>
      by_cases e : g' = g
      · subst e; exact Or.inr ⟨_, _, _, rfl⟩
      · exact absurd (List.mem_filter.2 ⟨hf, by simp [e]⟩) hn
    | _ => exact absurd (List.mem_filter.2 ⟨hf, rfl⟩) hn

/-- MC-T7 in membership form for reachable states (where `GRANT[g]` is defined
whenever a `GRANT(g, …)` fact is present). -/
theorem sovereignty_reachable {L : Logic Fm Qm} {σ : State Fm Qm} (hr : Reachable L σ)
    {g a b : Nat} {H : List Nat} {k : Kind} {b0 b1 : Nat}
    (hm : Fact.grant g a b H k b0 b1 true ∈ σ.F) :
    ∃ σ', metaCommit L σ a [.revoke g] = .ok σ' [] ∧
      (∀ c q κ, Fact.guard c q g κ ∉ σ'.F) ∧
      (∀ a' b' H' k' b0' b1' rev', Fact.grant g a' b' H' k' b0' b1' rev' ∉ σ'.F) :=
  let ⟨σ', h1, h2, h3, _⟩ := sovereignty L σ ((grantOf_iff (inv_uniq hr)).2 hm) rfl
  ⟨σ', h1, h2, h3⟩

/-! ## MC-T8′(a) -/

/-- **Inv-CONSENT (FS-8, MC-T8′(a)), with `scope ⊆ H`.** "For every present
`GUARD(c, q, g, κ)`: if `g = self`, then `q` owns every head in `scope(c)`;
otherwise `GRANT[g] = GRANT(g, a, q, H, …)` is defined and `scope(c) ⊆ H`." -/
theorem inv_consent {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      (g = SELF ∧ ∀ x ∈ scope L κ, owns σ.F q x = true) ∨
      (g ≠ SELF ∧ ∃ e : GrantP, grantOf σ.F g = some e ∧ e.b = q ∧ ∀ x ∈ scope L κ, x ∈ e.H) := by
  have hG := good_reachable h
  intro c q g κ hm
  rcases hG.consent c q g κ hm with ⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩
  · exact Or.inl ⟨h1, fun x hx => (owns_iff hG.uniq).2 (h2 x hx)⟩
  · exact Or.inr ⟨h1, ⟨a, q, H, k, b0, b1, rev⟩, (grantOf_iff hG.uniq).2 h2, rfl, h3⟩

/-- **MC-T7, no orphaned veto.** In every reachable state, every guard under a
grant has its grant defined (MO8 cascades). -/
theorem no_orphaned_veto {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → g ≠ SELF → (grantOf σ.F g).isSome := by
  intro c q g κ hm hg
  rcases inv_consent h c q g κ hm with ⟨h1, _⟩ | ⟨_, e, he, _⟩
  · exact absurd h1 hg
  · rw [he]; rfl

/-! ## MC-T8′(b) -/

/-- FS-4.4 locality and set-extensionality of a logic, in the form the core uses. -/
def Local (L : Logic Fm Qm) : Prop :=
  ∀ (κ : Fm) (S S' : Struct) (P : Params), (∀ r ∈ L.refs κ, SetEq (S r) (S' r)) →
    L.eval κ S P = L.eval κ S' P ∧ L.cost κ S P = L.cost κ S' P

/-- **MC-T8′(b) (verdict dependence).** "For a guard under grant `g` in a
reachable state, two constraint structures that agree on every reference to a
head in `H_g` give the same verdict and the same `E₀^{64}`" (any logic with
FS-4.4 locality; L₀: `L0_local`). -/
theorem foreign_verdict_dependence {L : Logic Fm Qm} (hL : Local L) {σ : State Fm Qm}
    (hr : Reachable L σ) {c q g : Nat} {κ : Fm} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF)
    {e : GrantP} (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    L.eval κ S P = L.eval κ S' P ∧ L.cost κ S P = L.cost κ S' P := by
  apply hL
  intro r hr'
  apply hag
  have hx : r.head ∈ scope L κ := List.mem_map_of_mem hr'
  rcases inv_consent hr c q g κ hm with ⟨h1, _⟩ | ⟨_, e', he', _, h2⟩
  · exact absurd h1 hg
  · rw [hgr] at he'; cases he'; exact h2 _ hx

/-! ## MC-T9′ -/

/-- **`removal_admitted` (MC-T9′).** The installer of any guard (`GUARD[c]`
defined) can remove it in one meta-commit, unless it is an own guard naming a
frozen head. No constraint is evaluated on that commit. Holds in every state. -/
theorem removal_admitted (L : Logic Fm Qm) (σ : State Fm Qm) {c q g : Nat} {κ : Fm}
    (hf : guardOf σ.F c = some (q, g, κ))
    (hok : g ≠ SELF ∨ ∀ x ∈ scope L κ, hasMode σ.F x .frozen = false) :
    metaCommit L σ q [.removeGuard c] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] := by
  have hc : removeAuth L q σ.F q g κ = true := by
    unfold removeAuth
    rcases hok with hg | hall
    · simp [hg]
    · have : (scope L κ).all (fun h => !hasMode σ.F h .frozen) = true := by
        simp only [List.all_eq_true, Bool.not_eq_true']; exact hall
      simp [this]
  have hadm : admissibleM σ.alloc [(MetaOp.removeGuard c : MetaOp Fm Qm)] = true := by
    simp [admissibleM, fresh, MetaOp.mints]
  simp only [metaCommit, hadm, Bool.not_true, Bool.false_eq_true, ite_false, applyOps, applyOp, hf, hc,
    ite_true]
  rfl

/-- **`removal_admitted`, the grantor's side.** A guard under a revocable grant
can also be removed by the grantor if the grantor owns some head of its scope in
`H` (MO6 second disjunct). -/
theorem removal_by_grantor (L : Logic Fm Qm) (σ : State Fm Qm) {c q g p : Nat} {κ : Fm}
    (hf : guardOf σ.F c = some (q, g, κ)) (hg : g ≠ SELF) {e : GrantP} (he : grantOf σ.F g = some e)
    (hrev : e.rev = true) {x : Nat} (hx : x ∈ scope L κ) (hxH : x ∈ e.H) (hown : owns σ.F p x = true) :
    metaCommit L σ p [.removeGuard c] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] := by
  have hc : removeAuth L p σ.F q g κ = true := by
    unfold removeAuth
    have : ((scope L κ).any fun h => decide (h ∈ e.H) && owns σ.F p h) = true :=
      List.any_eq_true.2 ⟨x, hx, by simp [hxH, hown]⟩
    simp [he, hrev, hg, this]
  have hadm : admissibleM σ.alloc [(MetaOp.removeGuard c : MetaOp Fm Qm)] = true := by
    simp [admissibleM, fresh, MetaOp.mints]
  simp only [metaCommit, hadm, Bool.not_true, Bool.false_eq_true, ite_false, applyOps, applyOp, hf, hc,
    ite_true]
  rfl

theorem lt_succ_fold (l : List Nat) : ∀ x ∈ l, x < l.foldr max 0 + 1 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih x hx; omega

/-- **`no_store_wide_brick` (MC-T9′).** From every state, some admitted commit
changes the state (a fresh registration of a nullary head; no constraint can
veto it). -/
theorem no_store_wide_brick (L : Logic Fm Qm) (σ : State Fm Qm) : ∃ σ', Step L σ σ' ∧ σ' ≠ σ := by
  let z := σ.alloc.foldr max 0 + 1
  have hz : z ∉ σ.alloc := fun hz => Nat.lt_irrefl z (lt_succ_fold σ.alloc z hz)
  refine ⟨⟨σ.F ++ [.rel z 0 .owner []], σ.alloc ++ [z]⟩,
    Step.mc 0 [.register [z] [[]] .owner] [z] ?_, ?_⟩
  · simp [metaCommit, admissibleM, applyOps, applyOp, fresh, hz, MetaOp.mints, installFails]
  · intro he
    have := congrArg (fun s : State Fm Qm => s.alloc.length) he
    simp at this

/-! ## MC-T14′(b, c) -/

theorem mem_vetoB {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c : Nat} :
    c ∈ vetoB L F F' dm dp p o ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧
      touches (scope L κ) (dm ++ dp) = true ∧ budgetHit L F F' dm dp p o g κ = true := by
  unfold vetoB
  rw [mem_dedup]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c', g, κ⟩, ⟨hx, hb⟩, rfl⟩
    obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
    exact ⟨q, g, κ, hm, ht, hb⟩
  · rintro ⟨q, g, κ, hm, ht, hb⟩
    exact ⟨⟨c, g, κ⟩, ⟨mem_trig.2 ⟨q, hm, ht⟩, hb⟩, rfl⟩

theorem mem_vetoV {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c : Nat} :
    c ∈ vetoV L F F' dm dp p o ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧
      touches (scope L κ) (dm ++ dp) = true ∧ violHit L F F' dm dp p o g κ = true := by
  unfold vetoV
  rw [mem_dedup]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c', g, κ⟩, ⟨hx, hb⟩, rfl⟩
    obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
    exact ⟨q, g, κ, hm, ht, hb⟩
  · rintro ⟨q, g, κ, hm, ht, hb⟩
    exact ⟨⟨c, g, κ⟩, ⟨mem_trig.2 ⟨q, hm, ht⟩, hb⟩, rfl⟩

/-- **MC-T14′(b) (fuel respected; Inv-CON).** In every admitted invocation, every
evaluated granted guard (`g ≠ self`, scope touched by `Δ`) has
`E₀^{64} ≤ fuel_c` and holds; every evaluated own guard holds. Holds in every
state. -/
theorem fuel_respected {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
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
  obtain ⟨code0, del, ins, hI⟩ := invoke_ok h
  have hB : c ∉ vetoB L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
      (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o := by rw [hI.hB]; simp
  have hV : c ∉ vetoV L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
      (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o := by rw [hI.hV]; simp
  have nb : budgetHit L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
      (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o g κ = false := by
    cases e : budgetHit L σ.F σ'.F _ _ p o g κ
    · rfl
    · exact absurd (mem_vetoB.2 ⟨q, g, κ, hm, ht, e⟩) hB
  have nv : violHit L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
      (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o g κ = false := by
    cases e : violHit L σ.F σ'.F _ _ p o g κ
    · rfl
    · exact absurd (mem_vetoV.2 ⟨q, g, κ, hm, ht, e⟩) hV
  simp only [violHit, nb, Bool.not_false, Bool.true_and, Bool.not_eq_false'] at nv
  refine ⟨fun hg => ?_, nv⟩
  simp only [budgetHit, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at nb
  rcases nb with nb | nb
  · exact absurd hg nb
  · exact nb

/-- The step-9 shape of an invocation whose steps 1–8 pass: the result is
`veto(B, V)` if `B ∪ V ≠ ∅`, and `ok` otherwise, with `B`, `V` computed from the
step-7 delta. -/
theorem invoke_step9 {L : Logic Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {r : Res Fm Qm}
    (h : invoke L σ p o args w zf = r)
    (h18 : (∃ σ' Z outs, r = .ok σ' Z outs) ∨ ∃ B V, r = .veto B V) :
    ∃ F' : List (Fact Fm Qm),
      let dm := σ.F.filter (fun f => decide (f ∉ F'))
      let dp := F'.filter (fun f => decide (f ∉ σ.F))
      (vetoB L σ.F F' dm dp p o ≠ [] ∨ vetoV L σ.F F' dm dp p o ≠ [] →
        r = .veto (vetoB L σ.F F' dm dp p o) (vetoV L σ.F F' dm dp p o)) ∧
      (∀ σ' Z outs, r = .ok σ' Z outs → σ'.F = F') := by
  unfold invoke at h
  split at h
  · subst h; rcases h18 with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  rename_i code _
  split at h
  · subst h; rcases h18 with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  split at h
  · subst h; rcases h18 with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  split at h
  · subst h; rcases h18 with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  dsimp only at h
  split at h
  · subst h; rcases h18 with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  split at h
  · subst h; rcases h18 with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  split at h
  · subst h; rcases h18 with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  split at h
  · subst h; rcases h18 with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine ⟨applyΔ σ.F
    (deltaFacts L code code.Dl (progS σ.F code.Rd) ⟨args, w, (mintReqs L code.N (progS σ.F code.Rd)
      ⟨args, w, [], .prin p, none⟩).map (fun e => (e.1, e.2, zf e)), .prin p, none⟩)
    (deltaFacts L code code.In (progS σ.F code.Rd) ⟨args, w, (mintReqs L code.N (progS σ.F code.Rd)
      ⟨args, w, [], .prin p, none⟩).map (fun e => (e.1, e.2, zf e)), .prin p, none⟩),
    fun hne => ?_, fun σ' Z outs ho => ?_⟩
  · split at h
    · exact h.symm
    · rename_i hn; exact absurd hne hn
  · split at h
    · rw [← h] at ho; cases ho
    · rw [← h] at ho; injection ho with h1; rw [← h1]

/-- **MC-T14′(c) (fuel exhaustion ⇒ `veto` with `c ∈ B`).** If steps 1–8 pass
and a granted `c ∈ 𝒢` has `E₀^{64} > fuel_c`, the result is `veto(B, V)` with
`c ∈ B`. Holds in every state. -/
theorem fuel_exhaustion {L : Logic Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {r : Res Fm Qm}
    (h : invoke L σ p o args w zf = r)
    (h18 : (∃ σ' Z outs, r = .ok σ' Z outs) ∨ ∃ B V, r = .veto B V) :
    ∃ F' : List (Fact Fm Qm),
      let dm := σ.F.filter (fun f => decide (f ∉ F'))
      let dp := F'.filter (fun f => decide (f ∉ σ.F))
      ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → touches (scope L κ) (dm ++ dp) = true → g ≠ SELF →
        fuel σ.F g (deltaC (scope L κ) dm dp) < L.cost κ (conS σ.F F' dm dp) (conParams p o) →
        ∃ B V, r = .veto B V ∧ c ∈ B := by
  obtain ⟨F', h1, _⟩ := invoke_step9 h h18
  refine ⟨F', fun c q g κ hm ht hg hb => ?_⟩
  have hc : c ∈ vetoB L σ.F F' (σ.F.filter (fun f => decide (f ∉ F')))
      (F'.filter (fun f => decide (f ∉ σ.F))) p o :=
    mem_vetoB.2 ⟨q, g, κ, hm, ht, by
      unfold budgetHit; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨hg, hb⟩⟩
  exact ⟨_, _, h1 (Or.inl (List.ne_nil_of_mem hc)), hc⟩

/-! ## MC-T21(a) -/

/-- **MC-T21(a).** MO5 under a `kind = state` grant rejects every constraint that
is not a state constraint. -/
theorem state_grant_requires_stateC {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {c g : Nat}
    {code : Fm} (hop : applyOp L p ws (.installGuard c code g) = some ws') (hg : g ≠ SELF)
    {e : GrantP} (he : grantOf ws.F g = some e) (hk : e.kind = .state) :
    L.stateC code = true := by
  simp only [applyOp] at hop
  split at hop
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, _, _, hau⟩ := guardAuth_spec hc.1.1.2
    rcases hau with ⟨h1, _⟩ | ⟨_, e', he', _, _, hst⟩
    · exact absurd h1 hg
    · rw [he] at he'; cases he'; exact hst hk
  · cases hop

end Quintessence.C42
