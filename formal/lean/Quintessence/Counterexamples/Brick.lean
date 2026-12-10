import Quintessence.Counterexamples.D2Model

/-!
# R1-T1 (X8): two individually satisfiable guards brick a C-D2 store

Status: **Machine-checked counterexample** (to C-D2 as written).

Informal claim (R1 §4 X8, Lean target R1-T1): "For the D2 commit semantics as
written, there exist two guards `g1`, `g2` over a fresh relation `r` and a
reachable state `σ` such that `σ ⊭ g1 ∧ g2`, and for every later commit,
`commit σ p R Δ = .err`." In particular guard removal is itself rejected.

The clauses this depends on (C-D2 §2.3 P5, quoted in `D2Model.lean`):
1. "∃g ∈ guards(σ). ¬ g(σ, Δ, σ', p) → Violation": *every* installed guard is
   checked on *every* commit;
2. "Guards are read from `σ` (the pre-state), so a commit that installs a guard is
   checked under the old guards": a new guard is never checked at installation,
   and a commit that deletes a guard is still checked by it.

Results:
* `frozen` (generic in the guard language): if two installed guards are jointly
  unsatisfiable on every commit context, no commit by any principal, with any read
  set and any delta, is accepted.
* `frozen_forever`: the state can then never change again.
* `brick_reachable`: with the concrete denials `← post r(x,y)` and
  `← ¬ post r(5,5)` (each satisfiable on its own), a principal holding exactly
  the authority needed to register one fresh relation and install guards on it
  reaches such a state from genesis in two accepted commits.
-/

namespace Quintessence.Counterexamples.D2

section Generic
variable {G : Type} {holds : G → Ctx G → Prop} {mentions : G → List Nat}

/-- **Theorem (brick, generic).** Two installed guards that no commit context
satisfies together freeze the whole store: no commit (including one that deletes
either guard, or one that touches only unrelated relations) is accepted. -/
theorem frozen {g1 g2 : G} (hj : ∀ c, ¬ (holds g1 c ∧ holds g2 c))
    {σ : State G} (h1 : σ.F (.guard g1)) (h2 : σ.F (.guard g2)) :
    ∀ p R Δ σ', ¬ Commit holds mentions σ p R Δ (.ok σ') := by
  intro p R Δ σ' hc
  have hg := hc.ok_guards
  exact hj _ ⟨hg g1 h1, hg g2 h2⟩

/-- Every commit attempted in a bricked state returns an error. -/
theorem frozen_err {g1 g2 : G} (hj : ∀ c, ¬ (holds g1 c ∧ holds g2 c))
    {σ : State G} (h1 : σ.F (.guard g1)) (h2 : σ.F (.guard g2))
    (p : Nat) (R : List (Assertion G)) (Δ : Delta G) (res : Result G)
    (hc : Commit holds mentions σ p R Δ res) :
    res = .conflict ∨ res = .violation := by
  cases res with
  | conflict => exact Or.inl rfl
  | violation => exact Or.inr rfl
  | ok σ' => exact absurd hc (frozen hj h1 h2 p R Δ σ')

/-- Specialisation: removing both guards is rejected. -/
theorem guard_removal_rejected {g1 g2 : G} (hj : ∀ c, ¬ (holds g1 c ∧ holds g2 c))
    {σ : State G} (h1 : σ.F (.guard g1)) (h2 : σ.F (.guard g2))
    (p : Nat) (R : List (Assertion G)) (σ' : State G) :
    ¬ Commit holds mentions σ p R ⟨0, [.guard g1, .guard g2], fun _ => []⟩ (.ok σ') :=
  frozen hj h1 h2 p R _ σ'

/-- **Theorem.** Once bricked, the state never changes again. -/
theorem frozen_forever {g1 g2 : G} (hj : ∀ c, ¬ (holds g1 c ∧ holds g2 c))
    {σ σ' : State G} (h1 : σ.F (.guard g1)) (h2 : σ.F (.guard g2))
    (hs : Steps holds mentions σ σ') : σ' = σ := by
  induction hs with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    obtain ⟨p, R, Δ, hc⟩ := hstep
    exact absurd hc (frozen hj h1 h2 p R Δ _)

end Generic

/-! ## A concrete fragment of `L` -/

/-- Three denials of C-D2's `L` (all are state invariants: they mention only
`post`):
* `noPost r`      is `← post r(x, y)`;
* `mustPost r a b` is `← ¬ post r(a, b)`;
* `fd r`          is `← post r(k,v), post r(k,v'), v ≠ v'` (C-D2 §4.1 FD guard). -/
inductive G0 where
  | noPost (r : Nat)
  | mustPost (r a b : Nat)
  | fd (r : Nat)

/-- Semantics of the denials: the guard *holds* iff its body is not derivable. -/
def holds0 : G0 → Ctx G0 → Prop
  | .noPost r, c => ∀ a b, ¬ c.post.F (.user r a b)
  | .mustPost r a b, c => c.post.F (.user r a b)
  | .fd r, c => ∀ k v v', c.post.F (.user r k v) → c.post.F (.user r k v') → v = v'

/-- Relations mentioned in a guard body (used by the bootstrap veto rule). -/
def mentions0 : G0 → List Nat
  | .noPost r => [r]
  | .mustPost r _ _ => [r]
  | .fd r => [r]

/-- Each of the two guards is satisfiable on its own. -/
theorem noPost_satisfiable (r : Nat) (σ : State G0) (p : Nat) (Δ : Delta G0) :
    ∃ c : Ctx G0, holds0 (.noPost r) c :=
  ⟨⟨σ, ⟨fun _ => False, 0⟩, Δ.del, [], p⟩, fun _ _ h => h⟩

theorem mustPost_satisfiable (r a b : Nat) (σ : State G0) (p : Nat) :
    ∃ c : Ctx G0, holds0 (.mustPost r a b) c :=
  ⟨⟨σ, ⟨fun f => f = .user r a b, 0⟩, [], [], p⟩, rfl⟩

/-- Jointly they are unsatisfiable on every commit context. -/
theorem noPost_mustPost_joint_unsat (r a b : Nat) :
    ∀ c, ¬ (holds0 (.noPost r) c ∧ holds0 (.mustPost r a b) c) :=
  fun _ ⟨h1, h2⟩ => h1 a b h2

/-! ## Reachability from genesis -/

/-- Principal `7` is the only principal; it may write the `Meta` heads `REL`,
`GRANT` and `GUARD` (needed by *any* extension installer under the bootstrap
guard). No guards are installed. -/
def genesis : State G0 where
  F f := f = .grant 7 REL .write ∨ f = .grant 7 GRANT .write ∨ f = .grant 7 GUARD .write
  next := 100

/-- Commit 1: register a fresh relation `r := ν`, owned by `7`, with a veto grant. -/
def Δreg : Delta G0 :=
  ⟨1, [], fun ids => ids.flatMap fun r => [.rel r 7, .grant 7 r .veto]⟩

/-- Commit 2: install `← post r(x,y)` and `← ¬ post r(5,5)` on the fresh `r = 100`. -/
def Δinstall : Delta G0 :=
  ⟨0, [], fun _ => [.guard (.noPost 100), .guard (.mustPost 100 5 5)]⟩

def σ1 : State G0 := post genesis Δreg
def σ2 : State G0 := post σ1 Δinstall

theorem Δreg_ins : Δreg.insFacts genesis = [.rel 100 7, .grant 7 100 .veto] := rfl
theorem Δinstall_ins (σ : State G0) :
    Δinstall.insFacts σ = [.guard (.noPost 100), .guard (.mustPost 100 5 5)] := rfl

theorem commit_reg : Commit holds0 mentions0 genesis 7 [] Δreg (.ok σ1) := by
  refine .ok (by simp) ?_ ?_
  · intro f hf
    rw [Δreg_ins] at hf
    simp only [Δreg, List.not_mem_nil, false_or, List.mem_cons] at hf
    rcases hf with rfl | rfl | h
    · refine ⟨fun _ => Or.inl (Or.inl rfl), fun g h => nomatch h⟩
    · refine ⟨fun _ => Or.inl (Or.inr (Or.inl rfl)), fun g h => nomatch h⟩
    · simp at h
  · intro g hg
    simp [genesis] at hg

theorem commit_install : Commit holds0 mentions0 σ1 7 [] Δinstall (.ok σ2) := by
  refine .ok (by simp) ?_ ?_
  · intro f hf
    rw [Δinstall_ins] at hf
    simp only [Δinstall, List.not_mem_nil, false_or, List.mem_cons] at hf
    have hw : σ1.F (.grant 7 GUARD .write) :=
      Or.inl ⟨Or.inr (Or.inr rfl), by simp [Δreg]⟩
    have hv : σ1.F (.grant 7 100 .veto) := Or.inr (by rw [Δreg_ins]; simp)
    rcases hf with rfl | rfl | h
    · refine ⟨fun _ => Or.inl hw, ?_⟩
      intro g hg r hr
      cases hg; simp [mentions0] at hr; subst hr; exact hv
    · refine ⟨fun _ => Or.inl hw, ?_⟩
      intro g hg r hr
      cases hg; simp [mentions0] at hr; subst hr; exact hv
    · simp at h
  · intro g hg
    rcases hg with ⟨hg, _⟩ | hg
    · simp [genesis] at hg
    · rw [Δreg_ins] at hg; simp at hg

theorem σ2_reachable : Steps holds0 mentions0 genesis σ2 :=
  .tail (.tail (.refl _) ⟨7, [], Δreg, commit_reg⟩) ⟨7, [], Δinstall, commit_install⟩

theorem σ2_has_g1 : σ2.F (.guard (.noPost 100)) := Or.inr (by simp [Δinstall_ins])
theorem σ2_has_g2 : σ2.F (.guard (.mustPost 100 5 5)) := Or.inr (by simp [Δinstall_ins])

/-- **Theorem R1-T1 (C-D2 brick).** There are two guards over a fresh relation,
each satisfiable on its own, and a state reachable from genesis in two accepted
commits, such that afterwards *every* commit by *every* principal, with any read
set and any delta (including deleting either guard), is rejected, and the state
never changes again. -/
theorem R1_T1_brick :
    ∃ g1 g2 : G0, (∃ c, holds0 g1 c) ∧ (∃ c, holds0 g2 c) ∧
    ∃ σ, Steps holds0 mentions0 genesis σ ∧ σ.F (.guard g1) ∧ σ.F (.guard g2) ∧
      (∀ p R Δ σ', ¬ Commit holds0 mentions0 σ p R Δ (.ok σ')) ∧
      (∀ σ', Steps holds0 mentions0 σ σ' → σ' = σ) :=
  ⟨.noPost 100, .mustPost 100 5 5,
    noPost_satisfiable 100 genesis 7 Δinstall,
    mustPost_satisfiable 100 5 5 genesis 7,
    σ2, σ2_reachable, σ2_has_g1, σ2_has_g2,
    frozen (noPost_mustPost_joint_unsat 100 5 5) σ2_has_g1 σ2_has_g2,
    fun _ hs => frozen_forever (noPost_mustPost_joint_unsat 100 5 5) σ2_has_g1 σ2_has_g2 hs⟩

/-- In the bricked state every commit has an outcome (classically), and it is an
error. -/
theorem R1_T1_every_commit_errs (p : Nat) (R : List (Assertion G0)) (Δ : Delta G0) :
    ∃ res, Commit holds0 mentions0 σ2 p R Δ res ∧ (res = .conflict ∨ res = .violation) := by
  obtain ⟨res, h⟩ := Commit.total (holds := holds0) (mentions := mentions0) σ2 p R Δ
  exact ⟨res, h, frozen_err (noPost_mustPost_joint_unsat 100 5 5) σ2_has_g1 σ2_has_g2 p R Δ res h⟩

end Quintessence.Counterexamples.D2
