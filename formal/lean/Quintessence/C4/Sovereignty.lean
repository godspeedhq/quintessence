import Quintessence.C4.Frame

/-!
# MC-T7 (sovereignty), MC-T8 (consent), MC-T9 (removal, no brick), MC-T14 (fuel)

Status: **Machine-checked.**
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Quintessence.C4

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## MC-T7 -/

/-- **MC-T7 (sovereignty).** In *every* state (reachable or not), for *every*
revocable grant, its owner's one-operation meta-commit `revoke(g)` is admitted
(no constraint is evaluated on it and no installation check runs), removes the
grant, and leaves no guard installed under `g`. Only `GRANT(g, …)` and guards
under `g` are removed. -/
theorem sovereignty (C : Core Fm Qm) (σ : State Fm Qm) {g a b : Nat} {H Cs : List Nat}
    {k : Kind} {b0 b1 : Nat} (hm : Fact.grant g a b H Cs k b0 b1 true ∈ σ.F) :
    ∃ σ', metaCommit C σ a [.revoke g] = .ok σ' ∧
      (∀ c q code, Fact.guard c q g code ∉ σ'.F) ∧
      (∀ a' b' H' Cs' k' b0' b1' rev', Fact.grant g a' b' H' Cs' k' b0' b1' rev' ∉ σ'.F) ∧
      (∀ f ∈ σ.F, f ∉ σ'.F → (∃ a' b' H' Cs' k' b0' b1' rev', f = .grant g a' b' H' Cs' k' b0' b1' rev') ∨
        ∃ c q code, f = .guard c q g code) ∧
      σ'.alloc = σ.alloc := by
  have hany : (σ.F.any fun f => match f with
      | .grant g' a' _ _ _ _ _ _ rev => decide (g' = g) && decide (a' = a) && rev
      | _ => false) = true := List.any_eq_true.2 ⟨_, hm, by simp⟩
  refine ⟨⟨σ.F.filter (fun f => match f with
      | .grant g' .. => !decide (g' = g)
      | .guard _ _ g' _ => !decide (g' = g)
      | _ => true), σ.alloc⟩, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [metaCommit, applyOps, applyOp]
    rw [if_pos]
    · rfl
    · exact hany
  · intro c q code h; simpa using (List.mem_filter.1 h).2
  · intro a' b' H' Cs' k' b0' b1' rev' h; simpa using (List.mem_filter.1 h).2
  · intro f hf hn
    cases f with
    | grant g' a' b' H' Cs' k' b0' b1' rev' =>
      by_cases e : g' = g
      · subst e; exact Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩
      · exact absurd (List.mem_filter.2 ⟨hf, by simp [e]⟩) hn
    | guard c q g' code =>
      by_cases e : g' = g
      · subst e; exact Or.inr ⟨_, _, _, rfl⟩
      · exact absurd (List.mem_filter.2 ⟨hf, by simp [e]⟩) hn
    | _ => exact absurd (List.mem_filter.2 ⟨hf, rfl⟩) hn

/-- **MC-T7, second half: the C-4 analogue of F-004's `orphaned_veto` is false.**
In every reachable state, every guard installed under a grant has its grant
present: no guard is ever orphaned (MO8 cascades). -/
theorem no_orphaned_veto {C : Core Fm Qm} {σ : State Fm Qm} (h : Reachable C σ) :
    ∀ c q g code, Fact.guard c q g code ∈ σ.F → g ≠ SELF →
      ∃ a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ σ.F := by
  intro c q g code hm hg
  rcases (good_reachable h).noOrphan c q g code hm with h1 | h1
  · exact absurd h1 hg
  · exact h1

/-! ## MC-T8 -/

/-- **Inv-CONSENT (FS-8, MC-T8).** In every reachable state, every head in the
scope of an installed constraint is owned by its installer (own guard), or lies
in `H_g` of its grant, or lies in `C_g` and is owned by the installer; and that
grant was issued to the installer. -/
theorem inv_consent {C : Core Fm Qm} {σ : State Fm Qm} (h : Reachable C σ) :
    ∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope C.L code,
      (g = SELF ∧ owns σ.F q x = true) ∨
      ∃ a H Cs k b0 b1 rev, Fact.grant g a q H Cs k b0 b1 rev ∈ σ.F ∧
        (x ∈ H ∨ (x ∈ Cs ∧ owns σ.F q x = true)) :=
  (good_reachable h).consent

theorem rows_cons (f : Fact Fm Qm) (F : List (Fact Fm Qm)) (x : Nat) :
    rows (f :: F) x = (match f with
      | .user h vs => if h = x then vs :: rows F x else rows F x
      | _ => rows F x) := by
  cases f with
  | user h vs => by_cases e : h = x <;> simp [rows, e]
  | _ => simp [rows]

theorem rows_diff (F F' : List (Fact Fm Qm)) (x : Nat) :
    rows (F.filter (fun f => decide (f ∉ F'))) x = (rows F x).filter (fun vs => decide (vs ∉ rows F' x)) := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    by_cases hm : f ∈ F'
    · have e : decide (f ∉ F') = false := by simp [hm]
      rw [List.filter_cons, e]
      simp only [Bool.false_eq_true, ite_false]
      rw [ih, rows_cons]
      cases f with
      | user h vs =>
        by_cases hx : h = x
        · subst hx
          have : vs ∈ rows F' h := mem_rows.2 hm
          simp [this]
        · simp [hx]
      | _ => rfl
    · have e : decide (f ∉ F') = true := by simp [hm]
      rw [List.filter_cons, e]
      simp only [ite_true]
      rw [rows_cons, rows_cons, ih]
      cases f with
      | user h vs =>
        by_cases hx : h = x
        · subst hx
          have : vs ∉ rows F' h := fun h' => hm (mem_rows.1 h')
          simp [this]
        · simp [hx]
      | _ => rfl

/-- **MC-T8, verdict dependence.** For L₀ (both readings of the domain), the
verdict and the E₀ charge of a constraint whose scope lies in `H ∪ C` depend on a
commit `F → F′` only through `F|(H ∪ C)` and `F′|(H ∪ C)` (and the parameters).
With `C = ∅` only writers of `H` can affect it (§6, Y9). -/
theorem foreign_verdict_dependence (lit : Bool) (code : Formula) (H Cs : List Nat)
    (hsc : ∀ x ∈ scope (L0 lit) code, x ∈ H ∨ x ∈ Cs) (F1 F1' F2 F2' : List (Fact Fm Qm))
    (hag : ∀ x, x ∈ H ∨ x ∈ Cs → rows F1 x = rows F2 x ∧ rows F1' x = rows F2' x) (P : Params) :
    eval lit code (conS F1 F1' (F1.filter (fun f => decide (f ∉ F1')))
        (F1'.filter (fun f => decide (f ∉ F1)))) P =
      eval lit code (conS F2 F2' (F2.filter (fun f => decide (f ∉ F2')))
        (F2'.filter (fun f => decide (f ∉ F2)))) P ∧
    cost lit code (conS F1 F1' (F1.filter (fun f => decide (f ∉ F1')))
        (F1'.filter (fun f => decide (f ∉ F1)))) P =
      cost lit code (conS F2 F2' (F2.filter (fun f => decide (f ∉ F2')))
        (F2'.filter (fun f => decide (f ∉ F2)))) P := by
  have hagr : ∀ r ∈ code.refs,
      conS F1 F1' (F1.filter (fun f => decide (f ∉ F1'))) (F1'.filter (fun f => decide (f ∉ F1))) r =
      conS F2 F2' (F2.filter (fun f => decide (f ∉ F2'))) (F2'.filter (fun f => decide (f ∉ F2))) r := by
    intro r hr
    obtain ⟨e1, e2⟩ := hag r.head (hsc r.head (List.mem_map.2 ⟨r, hr, rfl⟩))
    cases r with
    | pre x => exact e1
    | post x => exact e2
    | ins x => dsimp only [Ref.head] at e1 e2; show rows _ x = rows _ x; rw [rows_diff, rows_diff, e1, e2]
    | del x => dsimp only [Ref.head] at e1 e2; show rows _ x = rows _ x; rw [rows_diff, rows_diff, e1, e2]
  exact ⟨eval_congr hagr, cost_congr hagr⟩

/-! ## MC-T9 -/

/-- **`removal_admitted` (MC-T9).** In every state, the installer of a guard (the
one the core's lookup finds for its Ident) can remove it in one meta-commit,
unless it is an own guard naming a frozen head (Inv-FROZEN). No constraint is
evaluated and no check runs on that commit, so no constraint can block its own
removal. -/
theorem removal_admitted (C : Core Fm Qm) (σ : State Fm Qm) {c q g : Nat} {code : Fm}
    (hf : σ.F.find? (fun f => match f with | .guard c' _ _ _ => decide (c' = c) | _ => false) =
      some (.guard c q g code))
    (hok : g ≠ SELF ∨ ∀ x ∈ scope C.L code, hasMode σ.F x .frozen = false) :
    metaCommit C σ q [.removeGuard c] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g code)), σ.alloc⟩ := by
  have hc : ((decide (q = q) && (!decide (g = SELF) ||
      (scope C.L code).all (fun h => !hasMode σ.F h .frozen))) ||
      (decide (g ≠ SELF) && σ.F.any (fun f => match f with
        | .grant g' _ _ H _ _ _ _ rev =>
          decide (g' = g) && rev && (scope C.L code).any (fun h => decide (h ∈ H) && owns σ.F q h)
        | _ => false))) = true := by
    rcases hok with hg | hall
    · simp [hg]
    · have : (scope C.L code).all (fun h => !hasMode σ.F h .frozen) = true := by
        simp only [List.all_eq_true, Bool.not_eq_true']; exact hall
      simp [this]
  have hop : applyOp C q ⟨σ.F, σ.alloc, [], []⟩ (.removeGuard c) =
      some ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g code)), σ.alloc, [], []⟩ := by
    simp only [applyOp]
    split
    · rename_i c' q' g' code' hfind
      have e : (some (Fact.guard c q g code) : Option (Fact Fm Qm)) = some (.guard c' q' g' code') :=
        hf.symm.trans hfind
      simp only [Option.some.injEq, Fact.guard.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rw [if_pos]
      exact hc
    · rename_i hne
      exact absurd hf (hne _ _ _ _)
  simp only [metaCommit, applyOps, hop]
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

/-- **`no_store_wide_brick` (MC-T9).** From every state, some admitted commit
changes the state (a fresh registration; no constraint can veto it). -/
theorem no_store_wide_brick (C : Core Fm Qm) (σ : State Fm Qm) : ∃ σ', Step C σ σ' ∧ σ' ≠ σ := by
  let z := σ.alloc.foldr max 0 + 1
  have hz : z ∉ σ.alloc := fun hz => Nat.lt_irrefl z (lt_succ_fold σ.alloc z hz)
  have hfr : (fresh σ.alloc [z] && decide ([z].length = [([] : List Srt)].length)) = true := by
    simp [fresh, hz]
  refine ⟨⟨σ.F ++ [.rel z 0 .owner []], σ.alloc ++ [z]⟩,
    Step.mc 0 [.register [z] [[]] .owner] ?_, ?_⟩
  · simp only [metaCommit, applyOps, applyOp, hfr, ite_true]; rfl
  · intro he
    have := congrArg (fun s : State Fm Qm => s.alloc.length) he
    simp at this

/-! ## MC-T14 -/

theorem guardStep_none {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c q g : Nat}
    {code : Fm} (h : guardStep L F F' dm dp p o (.guard c q g code) = none)
    (ht : touches (scope L code) (dm ++ dp) = true) (hg : g ≠ SELF) :
    L.cost code (conS F F' dm dp) (conParams p o) ≤
      fuel F g ((dm ++ dp).filter (fun f => decide (f.head ∈ scope L code))).length ∧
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

/-- **MC-T14 (a).** In every admitted invocation, every foreign constraint
(`g ≠ self`) that step 8 evaluated was charged at most its grant's fuel
`b₀ + b₁·|Δ|scope(c)|` E₀-steps, and held. -/
theorem fuel_respected {C : Core Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zs : List Nat} {outs : List (List (List Val))}
    (h : invoke C σ p o args w zs = .ok σ' outs) {c q g : Nat} {code : Fm}
    (hm : Fact.guard c q g code ∈ σ.F)
    (ht : touches (scope C.L code) (σ.F.filter (fun f => decide (f ∉ σ'.F)) ++
      σ'.F.filter (fun f => decide (f ∉ σ.F))) = true) (hg : g ≠ SELF) :
    C.L.cost code (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) ≤
      fuel σ.F g ((σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F))).filter
        (fun f => decide (f.head ∈ scope C.L code))).length ∧
    C.L.eval code (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) = true := by
  obtain ⟨code0, del, ins, hI⟩ := invoke_ok h
  exact guardStep_none (List.findSome?_eq_none_iff.1 hI.hguards _ hm) ht hg

/-- **MC-T14 (b).** Fuel exhaustion yields `budget(c)`: if every earlier guard
(in installation order) passes and the next one is a foreign constraint touched
by the delta whose E₀ charge exceeds its fuel, step 8 returns exactly
`budget(c)`. -/
theorem fuel_exhaustion {L : Logic Fm Qm} {pre post F' dm dp : List (Fact Fm Qm)} {p o c q g : Nat}
    {code : Fm}
    (hpre : ∀ f ∈ pre, guardStep L (pre ++ Fact.guard c q g code :: post) F' dm dp p o f = none)
    (ht : touches (scope L code) (dm ++ dp) = true) (hg : g ≠ SELF)
    (hb : fuel (pre ++ Fact.guard c q g code :: post) g
        ((dm ++ dp).filter (fun f => decide (f.head ∈ scope L code))).length <
      L.cost code (conS (pre ++ Fact.guard c q g code :: post) F' dm dp) (conParams p o)) :
    checkGuards L (pre ++ Fact.guard c q g code :: post) F' dm dp p o = some (.budget c) := by
  unfold checkGuards
  rw [List.findSome?_append]
  have : pre.findSome? (guardStep L (pre ++ Fact.guard c q g code :: post) F' dm dp p o) = none :=
    List.findSome?_eq_none_iff.2 hpre
  rw [this, Option.none_or, List.findSome?_cons]
  have hs : guardStep L (pre ++ Fact.guard c q g code :: post) F' dm dp p o (.guard c q g code) =
      some (.budget c) := by
    simp only [guardStep, ht, ite_true]
    rw [if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hg, hb⟩
  rw [hs]

end Quintessence.C4
