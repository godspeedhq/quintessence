import Quintessence.C41.Dependence

/-!
# MC-T7 (sovereignty), MC-T8′(a) (consent), MC-T9′ (removal, no brick),
MC-T14′ (fuel) on Model-C4.1

Status: **Machine-checked.**
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Quintessence.C41

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## MC-T7 -/

/-- **MC-T7 (sovereignty).** In *every* state (reachable or not), for every
revocable grant, its owner's one-operation meta-commit `revoke(g)` is admitted
(it mints nothing, so it is admissible; no installation check runs), removes the
grant and every guard under `g`, and removes nothing else. -/
theorem sovereignty (L : Logic Fm Qm) (σ : State Fm Qm) {g a b : Nat} {H Cs : List Nat}
    {k : Kind} {b0 b1 : Nat} (hm : Fact.grant g a b H Cs k b0 b1 true ∈ σ.F) :
    ∃ σ', metaCommit L σ a [.revoke g] = .ok σ' [] ∧
      (∀ c q n code, Fact.guard c q g n code ∉ σ'.F) ∧
      (∀ a' b' H' Cs' k' b0' b1' rev', Fact.grant g a' b' H' Cs' k' b0' b1' rev' ∉ σ'.F) ∧
      (∀ f ∈ σ.F, f ∉ σ'.F → (∃ a' b' H' Cs' k' b0' b1' rev', f = .grant g a' b' H' Cs' k' b0' b1' rev') ∨
        ∃ c q n code, f = .guard c q g n code) ∧
      (∀ f ∈ σ'.F, f ∈ σ.F) ∧
      σ'.alloc = σ.alloc := by
  have hany : (σ.F.any fun f => match f with
      | .grant g' a' _ _ _ _ _ _ rev => decide (g' = g) && decide (a' = a) && rev
      | _ => false) = true := List.any_eq_true.2 ⟨_, hm, by simp⟩
  refine ⟨⟨σ.F.filter (fun f => match f with
      | .grant g' .. => !decide (g' = g)
      | .guard _ _ g' _ _ => !decide (g' = g)
      | _ => true), σ.alloc⟩, ?_, ?_, ?_, ?_, fun f hf => (List.mem_filter.1 hf).1, rfl⟩
  · have hadm : admissibleM σ.alloc [(MetaOp.revoke g : MetaOp Fm Qm)] = true := by
      simp [admissibleM, fresh, MetaOp.mints]
    simp only [metaCommit, hadm, Bool.not_true, Bool.false_eq_true, ite_false, applyOps, applyOp]
    rw [if_pos]
    · rfl
    · exact List.any_eq_true.2 ⟨_, hm, by simp⟩
  · intro c q n code h; simpa using (List.mem_filter.1 h).2
  · intro a' b' H' Cs' k' b0' b1' rev' h; simpa using (List.mem_filter.1 h).2
  · intro f hf hn
    cases f with
    | grant g' a' b' H' Cs' k' b0' b1' rev' =>
      by_cases e : g' = g
      · subst e; exact Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩
      · exact absurd (List.mem_filter.2 ⟨hf, by simp [e]⟩) hn
    | guard c q g' n code =>
      by_cases e : g' = g
      · subst e; exact Or.inr ⟨_, _, _, _, rfl⟩
      · exact absurd (List.mem_filter.2 ⟨hf, by simp [e]⟩) hn
    | _ => exact absurd (List.mem_filter.2 ⟨hf, rfl⟩) hn

/-- **MC-T7, second half (no orphaned veto).** In every reachable state, every
guard installed under a grant has its grant present (MO8 cascades). -/
theorem no_orphaned_veto {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ c q g n code, Fact.guard c q g n code ∈ σ.F → g ≠ SELF →
      ∃ a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ σ.F := by
  intro c q g n code hm hg
  rcases (good_reachable h).noOrphan c q g n code hm with h1 | h1
  · exact absurd h1 hg
  · exact h1

/-! ## MC-T8′(a) -/

/-- **Inv-CONSENT (FS-8, MC-T8′(a)).** "For every `GUARD(c, q, g, n, κ) ∈ F` and
every `h ∈ scope(c)`: `g = self` and `owner(h) = q`; or `GRANT(g, ·, q, H, C, …) ∈ F`
and `h ∈ H ∪ C`." -/
theorem inv_consent {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ c q g n code, Fact.guard c q g n code ∈ σ.F → ∀ x ∈ scope L code,
      (g = SELF ∧ owns σ.F q x = true) ∨
      ∃ a H Cs k b0 b1 rev, Fact.grant g a q H Cs k b0 b1 rev ∈ σ.F ∧ (x ∈ H ∨ x ∈ Cs) :=
  (good_reachable h).consent

/-! ## MC-T9′ -/

/-- **`removal_admitted` (MC-T9′).** The installer of any guard (the guard the
core's lookup finds for its Ident) can remove it in one meta-commit, unless it is
an own guard naming a frozen head (Inv-FROZEN). No constraint is evaluated and no
check runs on that commit, so no constraint can block its own removal. -/
theorem removal_admitted (L : Logic Fm Qm) (σ : State Fm Qm) {c q g n : Nat} {code : Fm}
    (hf : σ.F.find? (fun f => match f with | .guard c' _ _ _ _ => decide (c' = c) | _ => false) =
      some (.guard c q g n code))
    (hok : g ≠ SELF ∨ ∀ x ∈ scope L code, hasMode σ.F x .frozen = false) :
    metaCommit L σ q [.removeGuard c] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g n code)), σ.alloc⟩ [] := by
  have hc : ((decide (q = q) && (!decide (g = SELF) ||
      (scope L code).all (fun h => !hasMode σ.F h .frozen))) ||
      (decide (g ≠ SELF) && σ.F.any (fun f => match f with
        | .grant g' _ _ H _ _ _ _ rev =>
          decide (g' = g) && rev && (scope L code).any (fun h => decide (h ∈ H) && owns σ.F q h)
        | _ => false))) = true := by
    rcases hok with hg | hall
    · simp [hg]
    · have : (scope L code).all (fun h => !hasMode σ.F h .frozen) = true := by
        simp only [List.all_eq_true, Bool.not_eq_true']; exact hall
      simp [this]
  have hop : applyOp L q ⟨σ.F, σ.alloc, [], []⟩ (.removeGuard c) =
      some ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g n code)), σ.alloc, [], []⟩ := by
    simp only [applyOp]
    split
    · rename_i c' q' g' n' code' hfind
      have e : (some (Fact.guard c q g n code) : Option (Fact Fm Qm)) =
          some (.guard c' q' g' n' code') := hf.symm.trans hfind
      simp only [Option.some.injEq, Fact.guard.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      rw [if_pos]
      exact hc
    · rename_i hne
      exact absurd hf (hne _ _ _ _ _)
  have hadm : admissibleM σ.alloc [(MetaOp.removeGuard c : MetaOp Fm Qm)] = true := by
    simp [admissibleM, fresh, MetaOp.mints]
  simp only [metaCommit, hadm, Bool.not_true, Bool.false_eq_true, ite_false, applyOps, hop]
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
  · simp [metaCommit, admissibleM, applyOps, applyOp, fresh, hz, MetaOp.mints]
  · intro he
    have := congrArg (fun s : State Fm Qm => s.alloc.length) he
    simp at this

/-! ## MC-T14′ -/

theorem guardStep_none {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c q g n : Nat}
    {code : Fm} (h : guardStep L F F' dm dp p o (.guard c q g n code) = none)
    (ht : touches (scope L code) (dm ++ dp) = true) (hg : g ≠ SELF) :
    L.cost code (conS F F' dm dp) (conParams p o) ≤
      fuel F g (dedup ((dm ++ dp).filter (fun f => decide (f.head ∈ scope L code)))).length ∧
    L.eval code (conS F F' dm dp) (conParams p o) = true := by
  simp only [guardStep, ht, ite_true] at h
  split at h
  · cases h
  · rename_i hb
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt] at hb
      exact ⟨hb hg, he⟩
    · cases h

/-- **MC-T14′(a) (fuel respected).** In every admitted invocation, every foreign
constraint (`g ≠ self`) whose scope the delta touches was charged at most its
grant's fuel `b₀ + b₁·δ_c` E₀-steps, and held. -/
theorem fuel_respected {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) {c q g n : Nat} {code : Fm}
    (hm : Fact.guard c q g n code ∈ σ.F)
    (ht : touches (scope L code) (σ.F.filter (fun f => decide (f ∉ σ'.F)) ++
      σ'.F.filter (fun f => decide (f ∉ σ.F))) = true) (hg : g ≠ SELF) :
    L.cost code (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) ≤
      fuel σ.F g (dedup ((σ.F.filter (fun f => decide (f ∉ σ'.F)) ++
        σ'.F.filter (fun f => decide (f ∉ σ.F))).filter
        (fun f => decide (f.head ∈ scope L code)))).length ∧
    L.eval code (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) = true := by
  obtain ⟨code0, del, ins, hI⟩ := invoke_ok h
  exact guardStep_none (checkGuards_none hI.hguards _ hm) ht hg

/-- **MC-T14′(b) (fuel exhaustion ⇒ `budget(c)`).** If a foreign constraint `c`
touched by the delta has E₀ charge above its fuel, and every other guard that
fails has a larger sequence number, step 9 returns exactly `budget(c)`. (In
reachable states sequence numbers are distinct, `inv_order`.) -/
theorem fuel_exhaustion {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c q g n : Nat}
    {code : Fm} (hm : Fact.guard c q g n code ∈ F)
    (ht : touches (scope L code) (dm ++ dp) = true) (hg : g ≠ SELF)
    (hb : fuel F g (dedup ((dm ++ dp).filter (fun f => decide (f.head ∈ scope L code)))).length <
      L.cost code (conS F F' dm dp) (conParams p o))
    (hothers : ∀ f ∈ F, f ≠ .guard c q g n code → ∀ x, guardStep L F F' dm dp p o f = some x → n < x.1) :
    checkGuards L F F' dm dp p o = some (.budget c) := by
  have hs : guardStep L F F' dm dp p o (.guard c q g n code) = some (n, .budget c) := by
    simp only [guardStep, ht, ite_true]
    rw [if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hg, hb⟩
  have hy : (n, Res.budget c) ∈ F.filterMap (guardStep L F F' dm dp p o) :=
    List.mem_filterMap.2 ⟨_, hm, hs⟩
  unfold checkGuards
  cases hp : pickMin (F.filterMap (guardStep L F F' dm dp p o)) with
  | none => rw [pickMin_none] at hp; rw [hp] at hy; simp at hy
  | some x =>
    have hle := pickMin_le hp _ hy
    obtain ⟨f, hf, hx⟩ := List.mem_filterMap.1 (pickMin_mem hp)
    by_cases e : f = .guard c q g n code
    · subst e; rw [hs] at hx; cases hx; rfl
    · have := hothers f hf e x hx; simp at hle; omega

/-! ## MC-T8′(b), MC-T21(a) -/

/-- **MC-T8′(b) (verdict dependence).** In a reachable state, for a guard under
grant `g` to `q` with `GRANT(g, a, q, H, C, …)`: two constraint structures that
agree on every reference to a head in `H ∪ C` give the same verdict and the same
E₀ charge (any logic satisfying FS-4.4 locality; `L₀` does, `local_L0`). -/
theorem foreign_verdict_dependence {L : Logic Fm Qm} (hL : Local L) {σ : State Fm Qm}
    (hr : Reachable L σ) {c q g n : Nat} {κ : Fm} (hm : Fact.guard c q g n κ ∈ σ.F) (hg : g ≠ SELF)
    {a : Nat} {H Cs : List Nat} {k : Kind} {b0 b1 : Nat} {rev : Bool}
    (hgr : Fact.grant g a q H Cs k b0 b1 rev ∈ σ.F) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ H ∨ r.head ∈ Cs → S r = S' r) :
    L.eval κ S P = L.eval κ S' P ∧ L.cost κ S P = L.cost κ S' P := by
  apply hL
  intro r hr'
  apply hag
  have hx : r.head ∈ scope L κ := List.mem_map_of_mem hr'
  rcases inv_consent hr c q g n κ hm r.head hx with ⟨h1, _⟩ | ⟨a', H', Cs', k', b0', b1', rev', h1, h2⟩
  · exact absurd h1 hg
  · have e := grant_unique hr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgr h1
    simp only [Fact.grant.injEq] at e
    obtain ⟨_, _, _, rfl, rfl, _⟩ := e
    exact h2

/-- **MC-T21(a).** MO5 under a `kind = state` grant rejects every constraint that
is not a state constraint: if every `GRANT(g, …)` fact of the working state has
`kind = state` and `installGuard(c, code, g)` with `g ≠ self` is admitted, then
`stateC(code)` holds. -/
theorem state_grant_requires_stateC {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {c g : Nat}
    {code : Fm} (hop : applyOp L p ws (.installGuard c code g) = some ws') (hg : g ≠ SELF)
    (hk : ∀ a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ ws.F → k = .state) :
    L.stateC code = true := by
  simp only [applyOp] at hop
  split at hop
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨⟨⟨⟨_, _⟩, hauth⟩, _⟩, _⟩ := hc
    rcases hauth with hown | hgr
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hown; exact absurd hown.1 hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hgr
      obtain ⟨_, f, hf, hm⟩ := hgr
      cases f with
      | grant g'' a b H Cs kind b0 b1 rev =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hm
        obtain ⟨⟨⟨rfl, _⟩, _⟩, hst⟩ := hm
        rcases hst with hst | hst
        · exact absurd (hk _ _ _ _ _ _ _ _ hf) hst
        · exact hst
      | _ => simp at hm
  · cases hop

end Quintessence.C41
