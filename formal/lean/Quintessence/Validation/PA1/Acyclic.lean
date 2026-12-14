/-!
# Stage D round 2, challenge A1: I3 (acyclic parent relation) from freshness, abstractly

Status: **NOT CHECKED.** Written; Lean work was stopped before it could be checked (watchdog
`lowfree` kill on `PA3/Log.lean`; see P-A1.md §6). Lean core only, no `sorry`, `admit`, `axiom` or
`native_decide`. Treat it as unverified until a watchdog check passes.
Result file: `validation/results/round2/P-A1.md` (obligation I3).

A1 requires I3 to be *derived* from the construction order, not assumed. In the template `K_git`
(`Refs.lean`) a `commit` either returns an existing commit (hash-consing: no fact is inserted) or
mints a fresh Ident `c` and inserts edges `c → p` to parents `p` that already exist. Inv-FRESH
(FS-8, machine-checked in the core) says the minted `c` occurs in no fact of the pre-state.

`acyc_extend`: adding edges out of a node that occurs in no existing edge, to nodes other than
itself, preserves the existence of a strictly decreasing rank; `acyc_no_cycle`: such a rank
excludes every cycle. The step "every reachable state's `Par` relation was built by these two kinds
of step" is read off the program text and is **informal** (no theorem over all L0E runs).
-/

namespace Quintessence.Validation.PA1

/-- Directed paths of length ≥ 1 over an edge list. -/
inductive Path (E : List (Nat × Nat)) : Nat → Nat → Prop
  | one {a b : Nat} : (a, b) ∈ E → Path E a b
  | cons {a b c : Nat} : (a, b) ∈ E → Path E b c → Path E a c

/-- A strictly decreasing rank along every edge. -/
def Acyc (E : List (Nat × Nat)) : Prop := ∃ rk : Nat → Nat, ∀ e ∈ E, rk e.2 < rk e.1

theorem path_rank {E : List (Nat × Nat)} {rk : Nat → Nat} (h : ∀ e ∈ E, rk e.2 < rk e.1)
    {a b : Nat} (p : Path E a b) : rk b < rk a := by
  induction p with
  | one he => exact h _ he
  | cons he _ ih => exact Nat.lt_trans ih (h _ he)

theorem acyc_no_cycle {E : List (Nat × Nat)} (hA : Acyc E) (a : Nat) : ¬ Path E a a := by
  obtain ⟨rk, h⟩ := hA
  intro p
  exact Nat.lt_irrefl _ (path_rank h p)

def maxR (rk : Nat → Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => max (rk p) (maxR rk ps)

theorem le_maxR (rk : Nat → Nat) : ∀ (ps : List Nat) (p : Nat), p ∈ ps → rk p ≤ maxR rk ps
  | [], _, h => by cases h
  | q :: ps, p, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxR rk ps p h) (Nat.le_max_right _ _)

/-- **Adding a fresh node with edges to existing nodes preserves acyclicity.** -/
theorem acyc_extend {E : List (Nat × Nat)} (hA : Acyc E) (c : Nat) (ps : List Nat)
    (hfresh : ∀ e ∈ E, e.1 ≠ c ∧ e.2 ≠ c) (hself : c ∉ ps) :
    Acyc (E ++ ps.map (fun p => (c, p))) := by
  obtain ⟨rk, h⟩ := hA
  refine ⟨fun x => if x = c then maxR rk ps + 1 else rk x, ?_⟩
  intro e he
  rcases List.mem_append.1 he with he | he
  · have ⟨h1, h2⟩ := hfresh e he
    simp only [h1, h2, if_false]
    exact h e he
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    have hpc : p ≠ c := fun h' => hself (h' ▸ hp)
    simp only [hpc, if_false, if_true]
    exact Nat.lt_succ_of_le (le_maxR rk ps p hp)

/-- The empty relation is acyclic; with `acyc_extend` (fresh commit) and the identity step
(hash-consed commit, nothing inserted), every relation built by these steps is acyclic. -/
theorem acyc_nil : Acyc [] := ⟨fun _ => 0, fun _ h => by cases h⟩

/-- Gc only removes edges: a sublist of an acyclic relation is acyclic. -/
theorem acyc_sub {E E' : List (Nat × Nat)} (hA : Acyc E) (hs : ∀ e ∈ E', e ∈ E) : Acyc E' := by
  obtain ⟨rk, h⟩ := hA
  exact ⟨rk, fun e he => h e (hs e he)⟩

end Quintessence.Validation.PA1
