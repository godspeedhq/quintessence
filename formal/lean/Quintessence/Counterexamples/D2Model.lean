/-!
# A minimal faithful model of C-D2's commit semantics

Status: **Definition** (a model of a fragment of `foundations/candidates/C-D2-constructive.md`).

This file models the parts of C-D2 that the counterexamples R1-T1 (brick) and
R1-T3 (operation-clause vacuity) depend on. Every definition quotes the clause it
models.

Modelled clauses (quoted from C-D2):

* §2.2 P2: "`σ = (F, Alloc)`, with `F` a finite set of facts. A fact is a tuple
  `(r, u1…un)` whose head `r ∈ I` is a *relation identity*. `Alloc` is monotone.
  A small reserved vocabulary `Meta = {REL, GUARD, GRANT, NAME}` of identities is
  fixed at genesis."
* §2.3 P3: "the delta may contain identity *binders* `ν x1…xk`. At commit time
  each `xi` is replaced by an identity in `I \ Alloc`, and those identities are
  added to `Alloc`."
* §2.3 P5: "`commit(p, R, Δ)` … let `F' = (F \ Del) ∪ Ins[x̄ := fresh]` …
  ```
  if ∃i. eval(q_i, vis_p(σ)) ≠ expected_i          → Conflict(i),      σ unchanged
  else if ∃g ∈ guards(σ). ¬ g(σ, Δ, σ', p)         → Violation(g, w),  σ unchanged
  else                                              → Ok(fresh), state := σ'
  ```
  Guards are read from `σ` (the pre-state), so a commit that installs a guard is
  checked under the old guards; the new guard governs later commits."
* §2.4 P6: "A guard is a denial `← body` … Its vocabulary is `pre(·)`, `post(·)`,
  `del(·)`, `ins(·)`, and `principal(p)` … Guards are stored as facts
  `GUARD(g, rule-atoms…)` and interpreted by the foundation."
* §2.4 bootstrap guard: "a commit whose `Del ∪ Ins` touches a fact with head in
  `Meta`, or with head `r` such that `REL(r, owner)` holds, is admitted only if
  `GRANT(p, r, write)` holds, or `p` is `r`'s owner. Installing a guard whose body
  mentions relation `r` requires `GRANT(p, r, veto)`."

Simplifications (each makes the universally quantified theorems *stronger* or
is irrelevant to them; recorded in F-003):

* `F` is a predicate `Fact → Prop`, not a finite set. Universal theorems therefore
  range over a superset of C-D2's states; existential witnesses built here are
  finite.
* User facts are binary, `user r a b` (arity is irrelevant to the instances).
* The guard language `L` is a parameter: a type `G` of guard codes with an
  arbitrary semantics `holds : G → Ctx G → Prop` and a syntactic `mentions`.
  No property of stratified Datalog is assumed; concrete instances supply small
  fragments of `L`.
* Read assertions are arbitrary predicates on `(p, σ)` (a superset of
  "`q_i` returns `expected_i` on `vis_p(σ)`").
* `Alloc` is a counter `next` (`Alloc = {i | i < next}`), and fresh ids are
  `next, next+1, …`. This is one admissible policy for "an identity in
  `I \ Alloc`".
* Concurrency (linearizability), `Unknown`, error payloads and `NAME` are not
  modelled: all theorems are about serial executions.
-/

namespace Quintessence.Counterexamples.D2

/-- Reserved `Meta` identities (C-D2 §2.2 P2). -/
def REL : Nat := 0
def GUARD : Nat := 1
def GRANT : Nat := 2
def NAME : Nat := 3

def IsMeta (h : Nat) : Prop := h = REL ∨ h = GUARD ∨ h = GRANT ∨ h = NAME

/-- Grant kinds used by the bootstrap guard. -/
inductive Kind where
  | read | write | veto
  deriving DecidableEq

/-- Facts. `rel r o` is `REL(r, o)`, `grant p r k` is `GRANT(p, r, k)`,
`guard g` is `GUARD(g, …)`, and `user r a b` is a fact `r(a, b)`. -/
inductive Fact (G : Type) where
  | user (r a b : Nat)
  | rel (r owner : Nat)
  | grant (p r : Nat) (k : Kind)
  | guard (g : G)

/-- The head (relation identity) of a fact. -/
def Fact.head {G : Type} : Fact G → Nat
  | .user r _ _ => r
  | .rel _ _ => REL
  | .grant _ _ _ => GRANT
  | .guard _ => GUARD

/-- C-D2 state `σ = (F, Alloc)`. -/
structure State (G : Type) where
  F : Fact G → Prop
  next : Nat

/-- A delta `Δ = (ν x̄; Del; Ins)`. `ins` receives the list of fresh identities
chosen for the binders (a semantic superset of binder syntax). -/
structure Delta (G : Type) where
  nu : Nat
  del : List (Fact G)
  ins : List Nat → List (Fact G)

/-- The identities allocated for `nu` binders. -/
def freshIds (next nu : Nat) : List Nat := (List.range nu).map (next + ·)

def Delta.insFacts {G : Type} (σ : State G) (Δ : Delta G) : List (Fact G) :=
  Δ.ins (freshIds σ.next Δ.nu)

/-- `F' = (F \ Del) ∪ Ins[x̄ := fresh]`, `Alloc' = Alloc ∪ fresh`. -/
def post {G : Type} (σ : State G) (Δ : Delta G) : State G where
  F f := (σ.F f ∧ f ∉ Δ.del) ∨ f ∈ Δ.insFacts σ
  next := σ.next + Δ.nu

/-- What a guard can see: `pre`, `post`, `del`, `ins`, `principal`. -/
structure Ctx (G : Type) where
  pre : State G
  post : State G
  del : List (Fact G)
  ins : List (Fact G)
  principal : Nat

def ctxOf {G : Type} (σ : State G) (p : Nat) (Δ : Delta G) : Ctx G :=
  ⟨σ, post σ Δ, Δ.del, Δ.insFacts σ, p⟩

/-- A read assertion: a predicate on (principal, pre-state). -/
abbrev Assertion (G : Type) := Nat → State G → Prop

/-- The hard-wired bootstrap guard, for one touched fact (C-D2 §2.4). -/
def authFact {G : Type} (mentions : G → List Nat) (σ : State G) (p : Nat)
    (f : Fact G) : Prop :=
  ((IsMeta f.head ∨ ∃ o, σ.F (.rel f.head o)) →
      σ.F (.grant p f.head .write) ∨ σ.F (.rel f.head p)) ∧
  (∀ g, f = .guard g → ∀ r ∈ mentions g, σ.F (.grant p r .veto))

/-- Bootstrap guard for a whole delta: every touched fact is authorised. -/
def auth {G : Type} (mentions : G → List Nat) (σ : State G) (p : Nat)
    (Δ : Delta G) : Prop :=
  ∀ f, (f ∈ Δ.del ∨ f ∈ Δ.insFacts σ) → authFact mentions σ p f

/-- Commit outcomes. -/
inductive Result (G : Type) where
  | conflict
  | violation
  | ok (σ' : State G)

/-- The installed guards are read from the pre-state; all must hold. -/
def GuardsHold {G : Type} (holds : G → Ctx G → Prop) (σ : State G) (p : Nat)
    (Δ : Delta G) : Prop :=
  ∀ g, σ.F (.guard g) → holds g (ctxOf σ p Δ)

/-- **C-D2 §2.3 P5, commit semantics**, as a relation (it is functional:
see `Commit.det`). -/
inductive Commit {G : Type} (holds : G → Ctx G → Prop) (mentions : G → List Nat)
    (σ : State G) (p : Nat) (R : List (Assertion G)) (Δ : Delta G) :
    Result G → Prop where
  | conflict : (∃ a ∈ R, ¬ a p σ) → Commit holds mentions σ p R Δ .conflict
  | violation : (∀ a ∈ R, a p σ) →
      (¬ auth mentions σ p Δ ∨ ¬ GuardsHold holds σ p Δ) →
      Commit holds mentions σ p R Δ .violation
  | ok : (∀ a ∈ R, a p σ) → auth mentions σ p Δ → GuardsHold holds σ p Δ →
      Commit holds mentions σ p R Δ (.ok (post σ Δ))

section
variable {G : Type} {holds : G → Ctx G → Prop} {mentions : G → List Nat}

/-- An accepted commit always installs exactly `post σ Δ`. -/
theorem Commit.ok_post {σ σ' : State G} {p R Δ}
    (h : Commit holds mentions σ p R Δ (.ok σ')) : σ' = post σ Δ := by
  cases h; rfl

/-- An accepted commit satisfies every guard installed in the pre-state. -/
theorem Commit.ok_guards {σ σ' : State G} {p R Δ}
    (h : Commit holds mentions σ p R Δ (.ok σ')) : GuardsHold holds σ p Δ := by
  cases h; assumption

/-- The commit relation is functional (C-D2's semantics is a deterministic
if/else-if/else chain). -/
theorem Commit.det {σ : State G} {p R Δ} {r1 r2 : Result G}
    (h1 : Commit holds mentions σ p R Δ r1) (h2 : Commit holds mentions σ p R Δ r2) :
    r1 = r2 := by
  cases h1 with
  | conflict hc =>
    obtain ⟨a, ha, hn⟩ := hc
    cases h2 with
    | conflict _ => rfl
    | violation hr _ => exact absurd (hr a ha) hn
    | ok hr _ _ => exact absurd (hr a ha) hn
  | violation hr hv =>
    cases h2 with
    | conflict hc => obtain ⟨a, ha, hn⟩ := hc; exact absurd (hr a ha) hn
    | violation _ _ => rfl
    | ok _ ha hg => rcases hv with h | h <;> contradiction
  | ok hr ha hg =>
    cases h2 with
    | conflict hc => obtain ⟨a, ha', hn⟩ := hc; exact absurd (hr a ha') hn
    | violation _ hv => rcases hv with h | h <;> contradiction
    | ok _ _ _ => rfl

/-- The commit relation is total (classically: the conditions of the three
branches are decided by excluded middle). Only this theorem uses classical
logic; nothing else in the counterexamples depends on it. -/
theorem Commit.total (σ : State G) (p : Nat) (R : List (Assertion G)) (Δ : Delta G) :
    ∃ r, Commit holds mentions σ p R Δ r := by
  cases Classical.em (∀ a ∈ R, a p σ) with
  | inr h =>
    refine ⟨_, .conflict ?_⟩
    cases Classical.em (∃ a ∈ R, ¬ a p σ) with
    | inl h' => exact h'
    | inr h' => exact absurd (fun a ha => Classical.byContradiction fun hn => h' ⟨a, ha, hn⟩) h
  | inl hR =>
    cases Classical.em (auth mentions σ p Δ) with
    | inr ha => exact ⟨_, .violation hR (Or.inl ha)⟩
    | inl ha =>
      cases Classical.em (GuardsHold holds σ p Δ) with
      | inr hg => exact ⟨_, .violation hR (Or.inr hg)⟩
      | inl hg => exact ⟨_, .ok hR ha hg⟩

/-- One admitted commit, by any principal (non-cooperative: not only via τ). -/
def Step (holds : G → Ctx G → Prop) (mentions : G → List Nat)
    (σ σ' : State G) : Prop :=
  ∃ p R Δ, Commit holds mentions σ p R Δ (.ok σ')

/-- Reflexive-transitive closure of admitted commits. -/
inductive Steps (holds : G → Ctx G → Prop) (mentions : G → List Nat) :
    State G → State G → Prop where
  | refl (σ) : Steps holds mentions σ σ
  | tail {σ σ' σ''} : Steps holds mentions σ σ' → Step holds mentions σ' σ'' →
      Steps holds mentions σ σ''

end

end Quintessence.Counterexamples.D2
