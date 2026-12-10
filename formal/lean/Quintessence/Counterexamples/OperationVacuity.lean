import Quintessence.Counterexamples.Brick

/-!
# R1-T3 (X2): C-D2's accommodation clauses accept every function on values

Status: **Machine-checked counterexample** (F-001-style vacuity for C-D2's
operation dimension).

Informal claim (R1 §1 X2, Lean target R1-T3): "For every total `f : ℕ → ℕ`, there
is a D2 construction satisfying A1–A7 for `S_f`." Here `S_f` is the finite map
`K ⇀ ℕ` with the operation `apply(k)`: `v := f(v)`.

The C-D2 construction (R1 X2, following C-D2 §4.1): relation `kv`, the FD guard,
and the client procedure
  "`τ_apply` reads `v`, computes `f(v)` on the client, and commits
   `R = {(q(k), v)}`, `Δ = (Del kv(k, v); Ins kv(k, f(v)))`."

Clauses formalised (C-D2 §3.2, quoted):
* **A1** "For every F-state `σ` satisfying `G_K` with `α(σ) = s ∈ Inv`, and every
  `o`, `arg`, running `τ_o(arg)` in isolation from `σ` does the following: If
  `o(s, arg) = (s', ret)`, then `τ_o` performs at most one commit, ending in `σ'`
  with `α(σ') ≈ s'`, and returns `ret`. If `o(s, arg) = Fail(c)`, then `τ_o`
  returns `c` and `σ` is unchanged."
* **A2** "For every `σ` with `α(σ) ∈ Inv` and **every** commit admitted by F, from
  any principal and not only through `τ`, the resulting `σ'` satisfies `α(σ')`
  defined and in `Inv`."
* **A5** bounded-degree decomposition with `c1 = c2 = 1`.
* **A6** "Every commit issued by `τ_o` has `|Del| + |Ins| ≤ c3 · (‖s, s'‖ + 1)`."
* **A7** "`G_K` mentions only `V_K`".
A3 is vacuous (`Ids = ∅`, entries have value identity, C-D2 §4.1). A4 concerns
observations (`get`), not the operation clause, and is not formalised (there is
no query syntax in this model); `get(k)` is the conjunctive query
`{v | kv(k,v)}`, as in C-D2 §4.1.

Modelling choice for "in isolation": the only installed guard is the FD guard and
the client's principal holds `GRANT(p, kv, write)`.

The function `f` is an **arbitrary** Lean function `Nat → Nat`; nothing about it
is used. So the clauses place no constraint at all on the transition function.
-/

namespace Quintessence.Counterexamples.D2.OpVacuity

open Quintessence.Counterexamples.D2

/-! ## The specification `S_f` -/

/-- An abstract map state as a relation `k ↦ v`; `Inv` is functionality. -/
abbrev MapRel := Nat → Nat → Prop

def Functional (m : MapRel) : Prop := ∀ k v v', m k v → m k v' → v = v'

/-- `≈` on map states: pointwise equivalence. -/
def MEquiv (m m' : MapRel) : Prop := ∀ k v, m k v ↔ m' k v

/-- Pointwise update. -/
def upd (m : MapRel) (k w : Nat) : MapRel :=
  fun k' v' => (k' = k ∧ v' = w) ∨ (k' ≠ k ∧ m k' v')

inductive SOut where
  | ok (m' : MapRel)
  | absent

/-- `apply(k)` of `S_f`: `v := f(v)`, failing with `absent` if `k` is unbound. -/
inductive ApplyF (f : Nat → Nat) (m : MapRel) (k : Nat) : SOut → Prop where
  | ok (v : Nat) : m k v → ApplyF f m k (.ok (upd m k (f v)))
  | absent : (∀ v, ¬ m k v) → ApplyF f m k .absent

/-! ## The C-D2 construction -/

variable (kv : Nat)

/-- The abstraction `α`: the `kv` facts. -/
def α (σ : State G0) : MapRel := fun k v => σ.F (.user kv k v)

/-- The read assertion "`q(k)` returns exactly `{v}`". -/
def readA (k v : Nat) : Assertion G0 := fun _ σ => ∀ v', σ.F (.user kv k v') ↔ v' = v

/-- The client-computed delta. -/
def ΔA (f : Nat → Nat) (k v : Nat) : Delta G0 := ⟨0, [.user kv k v], fun _ => [.user kv k (f v)]⟩

/-- Result of a client procedure that performs at most one commit. -/
inductive ClientRun where
  | noCommit (absent : Bool)
  | oneCommit (R : List (Assertion G0)) (Δ : Delta G0) (res : Result G0)

/-- `τ_apply(k)`: read `q(k)`; if empty return `absent`; otherwise compute `f(v)`
on the client and commit. -/
inductive TauApply (f : Nat → Nat) (p : Nat) (σ : State G0) (k : Nat) : ClientRun → Prop where
  | absent : (∀ v, ¬ σ.F (.user kv k v)) → TauApply f p σ k (.noCommit true)
  | commit (v : Nat) (res : Result G0) : σ.F (.user kv k v) →
      Commit holds0 mentions0 σ p [readA kv k v] (ΔA kv f k v) res →
      TauApply f p σ k (.oneCommit [readA kv k v] (ΔA kv f k v) res)

/-- Agreement of a client run with the specified outcome (A1). -/
def Matches : SOut → ClientRun → Prop
  | .ok m', .oneCommit _ _ (.ok σ') => MEquiv (α kv σ') m'
  | .absent, .noCommit true => True  -- returns `absent`, σ unchanged (no commit)
  | _, _ => False

/-- "In isolation": the FD guard is the only installed guard, and `p` may write `kv`. -/
structure Isolated (p : Nat) (σ : State G0) : Prop where
  fd_installed : σ.F (.guard (.fd kv))
  only_fd : ∀ g, σ.F (.guard g) → g = .fd kv
  grant : σ.F (.grant p kv .write)

/-- The incidence between facts and elements (entries, by key). -/
def incident (x : Fact G0) (k : Nat) : Prop := ∃ v, x = .user kv k v

section
variable {kv}

theorem auth_user {p : Nat} {σ : State G0} (hg : σ.F (.grant p kv .write))
    (Δ : Delta G0) (hΔ : ∀ f, (f ∈ Δ.del ∨ f ∈ Δ.insFacts σ) → ∃ a b, f = .user kv a b) :
    auth mentions0 σ p Δ := by
  intro f hf
  obtain ⟨a, b, rfl⟩ := hΔ f hf
  exact ⟨fun _ => Or.inl hg, fun g h => nomatch h⟩

/-- The FD guard holds after the client's commit. -/
theorem fd_after {σ : State G0} (hfun : Functional (α kv σ)) (f : Nat → Nat) (k v : Nat)
    (hv : σ.F (.user kv k v)) (p : Nat) :
    holds0 (.fd kv) (ctxOf σ p (ΔA kv f k v)) := by
  intro a b b' h1 h2
  simp only [ctxOf, post, Delta.insFacts, ΔA, List.mem_singleton, Fact.user.injEq,
    true_and] at h1 h2
  rcases h1 with ⟨h1, n1⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h2, n2⟩ | ⟨e2, rfl⟩
  · exact hfun a b b' h1 h2
  · subst e2; exact absurd ⟨rfl, hfun _ _ _ h1 hv⟩ n1
  · exact absurd ⟨rfl, hfun _ _ _ h2 hv⟩ n2
  · rfl

/-- The client's commit is accepted. -/
theorem commit_ok {p : Nat} {σ : State G0} (hi : Isolated kv p σ)
    (hfun : Functional (α kv σ)) (f : Nat → Nat) (k v : Nat) (hv : σ.F (.user kv k v)) :
    Commit holds0 mentions0 σ p [readA kv k v] (ΔA kv f k v) (.ok (post σ (ΔA kv f k v))) := by
  refine .ok ?_ ?_ ?_
  · intro a ha
    simp only [List.mem_singleton] at ha; subst ha
    intro v'
    exact ⟨fun h => hfun _ _ _ h hv, fun h => h ▸ hv⟩
  · apply auth_user hi.grant
    intro x hx
    simp only [ΔA, Delta.insFacts, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  · intro g hg
    rw [hi.only_fd g hg]
    exact fd_after hfun f k v hv p

/-- The abstract state after the client's commit is `upd (α σ) k (f v)`. -/
theorem α_post {σ : State G0} (hfun : Functional (α kv σ)) (f : Nat → Nat) (k v : Nat)
    (hv : σ.F (.user kv k v)) :
    MEquiv (α kv (post σ (ΔA kv f k v))) (upd (α kv σ) k (f v)) := by
  intro a b
  simp only [α, post, Delta.insFacts, ΔA, List.mem_singleton, Fact.user.injEq, true_and, upd]
  by_cases hak : a = k
  · subst hak
    constructor
    · rintro (⟨h, n⟩ | ⟨_, rfl⟩)
      · exact absurd ⟨rfl, hfun _ _ _ h hv⟩ n
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl h
  · constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact Or.inr ⟨hak, h⟩
      · exact absurd h hak
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h hak
      · exact Or.inl ⟨h, fun ⟨e, _⟩ => hak e⟩

/-- **A1 (refinement, including failure)**: every run of `τ_apply` matches the
specified outcome, and a run exists. -/
theorem A1 (f : Nat → Nat) {p : Nat} {σ : State G0} (hi : Isolated kv p σ)
    (hfun : Functional (α kv σ)) (k : Nat) :
    (∃ run, TauApply kv f p σ k run) ∧
    ∀ out run, ApplyF f (α kv σ) k out → TauApply kv f p σ k run → Matches kv out run := by
  refine ⟨?_, ?_⟩
  · by_cases h : ∃ v, σ.F (.user kv k v)
    · obtain ⟨v, hv⟩ := h
      exact ⟨_, .commit v _ hv (commit_ok hi hfun f k v hv)⟩
    · exact ⟨_, .absent fun v hv => h ⟨v, hv⟩⟩
  · intro out run hout hrun
    cases hout with
    | ok v hv =>
      cases hrun with
      | absent hn => exact hn v hv
      | commit v' res hv' hc =>
        have hvv : v' = v := hfun _ _ _ hv' hv
        subst hvv
        cases hc with
        | conflict h =>
          obtain ⟨a, ha, hna⟩ := h
          simp only [List.mem_singleton] at ha; subst ha
          exact hna fun v'' => ⟨fun h => hfun _ _ _ h hv', fun h => h ▸ hv'⟩
        | violation _ h =>
          have hok := commit_ok hi hfun f k v' hv'
          cases hok with
          | ok _ ha hg => rcases h with h | h <;> contradiction
        | ok _ _ _ => exact α_post hfun f k v' hv'
    | absent hn =>
      cases hrun with
      | absent _ => trivial
      | commit v res hv _ => exact hn v hv

/-- **A2 (enforcement)**: every admitted commit, by any principal and with any
delta, keeps `α` functional, because the FD guard is installed. -/
theorem A2 {σ σ' : State G0} (hfd : σ.F (.guard (.fd kv))) {p R Δ}
    (hc : Commit holds0 mentions0 σ p R Δ (.ok σ')) : Functional (α kv σ') := by
  have hg := hc.ok_guards _ hfd
  rw [hc.ok_post]
  exact hg

/-- **A5** with `c1 = c2 = 1`: each fact is incident to at most one element, each
element to at most one fact, and an element's content is its incident fact. -/
theorem A5 {σ : State G0} (hfun : Functional (α kv σ)) :
    (∀ x k1 k2, incident kv x k1 → incident kv x k2 → k1 = k2) ∧
    (∀ x y k, σ.F x → σ.F y → incident kv x k → incident kv y k → x = y) ∧
    (∀ k v, α kv σ k v ↔ σ.F (.user kv k v)) := by
  refine ⟨?_, ?_, fun _ _ => Iff.rfl⟩
  · rintro x k1 k2 ⟨v1, rfl⟩ ⟨v2, h⟩
    simp only [Fact.user.injEq] at h; exact h.2.1
  · rintro x y k hx hy ⟨v1, rfl⟩ ⟨v2, rfl⟩
    rw [hfun _ _ _ hx hy]

/-- **A6** with `c3 = 2`, for every change measure. -/
theorem A6 (f : Nat → Nat) (k v : Nat) (σ : State G0) (change : Nat) :
    (ΔA kv f k v).del.length + ((ΔA kv f k v).insFacts σ).length ≤ 2 * (change + 1) := by
  simp [ΔA, Delta.insFacts]; omega

/-- **A7**: `G_K = {fd kv}` mentions only `V_K = {kv}`. -/
theorem A7 : mentions0 (.fd kv) = [kv] := rfl

end

/-- **Theorem R1-T3.** For *every* function `f : ℕ → ℕ` (computable or not; no
property of `f` is used), the client-computed-delta construction satisfies C-D2's
A1, A2, A5, A6 and A7 for `S_f`. -/
theorem R1_T3 (f : Nat → Nat) (kv : Nat) :
    (∀ p σ, Isolated kv p σ → Functional (α kv σ) → ∀ k,
      (∃ run, TauApply kv f p σ k run) ∧
      ∀ out run, ApplyF f (α kv σ) k out → TauApply kv f p σ k run → Matches kv out run) ∧
    (∀ σ σ' p R Δ, σ.F (.guard (.fd kv)) →
      Commit holds0 mentions0 σ p R Δ (.ok σ') → Functional (α kv σ')) ∧
    (∀ σ k v change, (ΔA kv f k v).del.length + ((ΔA kv f k v).insFacts σ).length
      ≤ 2 * (change + 1)) ∧
    mentions0 (.fd kv) = [kv] :=
  ⟨fun _ _ hi hfun k => A1 f hi hfun k,
   fun _ _ _ _ _ hfd hc => A2 hfd hc,
   fun σ k v c => A6 f k v σ c,
   A7⟩

/-- **Rogue transitions (R1 X2, second instance).** A2 only enforces `Inv`: from
any such state, any principal with write access may replace `v` by an
*arbitrary* `w` with a single admitted commit (no read set), although `S_f`
has no operation producing that transition when `w ≠ f v`. -/
theorem rogue_commit_admitted (kv : Nat) {p : Nat} {σ : State G0} (hi : Isolated kv p σ)
    (hfun : Functional (α kv σ)) (k v w : Nat) (hv : σ.F (.user kv k v)) :
    Commit holds0 mentions0 σ p [] (ΔA kv (fun _ => w) k v)
      (.ok (post σ (ΔA kv (fun _ => w) k v))) ∧
    MEquiv (α kv (post σ (ΔA kv (fun _ => w) k v))) (upd (α kv σ) k w) := by
  have h := commit_ok hi hfun (fun _ => w) k v hv
  refine ⟨?_, α_post hfun (fun _ => w) k v hv⟩
  cases h with
  | ok _ ha hg => exact .ok (by simp) ha hg

end Quintessence.Counterexamples.D2.OpVacuity
