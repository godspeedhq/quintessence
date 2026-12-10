import Quintessence.C41.Checks

/-!
# FS-9.2 "any states": the three extra hypotheses of `outcome_dependence` are needed

Status: **Machine-checked** by kernel evaluation (`rfl`).

FS-9.2 claims its conclusion for "any states (not necessarily reachable)" with
(b), (c), (e) read as *sets* of facts. Each pair below has the same set of facts
(σ₂ is σ₁ with two facts swapped), so (a)–(g) hold, yet the labels differ:
* `tie_*`: two guards meeting `W` with the same sequence number `n` (no Inv-ORDER).
  FS-7 step 9 "the first such result in `n` order" does not fix a winner; the
  model's tie-break (list order, C11) is not a function of the set. (F-007 U-a.)
* `fuel_*`: two `GRANT(g, …)` facts for one `g` with different `b₀` (no grant
  uniqueness): "fuel_c := b₀ + b₁·δ_c from GRANT(g, …) ∈ F" is not a function of
  the set. (F-007 U-b.)
Neither state pair is reachable (`inv_order`, `grant_unique`). The repair is to
restrict FS-9.2 to states satisfying Inv-ORDER and Ident-uniqueness of
`OP`/`GUARD`/`GRANT` (both hold in every reachable state), or to break ties by
the least guard Ident.
-/

set_option maxRecDepth 8000

namespace Quintessence.C41.Cex

/-- "`N` is empty after the commit" — false after any insertion into `N = 7`. -/
def emptyN : Formula := .neg (.ex 0 .ident (.rel (.post 7) [.var 0]))

def tieBase : List (Fact Formula Query) := [.rel 7 1 .owner [.ident], .op 8 1 code20, .seal 7 8]

def tie1 : St := ⟨tieBase ++ [.guard 9 1 SELF 1 emptyN, .guard 10 1 SELF 1 emptyN],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
def tie2 : St := ⟨tieBase ++ [.guard 10 1 SELF 1 emptyN, .guard 9 1 SELF 1 emptyN],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

def z11 : Nat × List Val → Nat := fun _ => 11

/-- Same facts, different label: `violation(9)` vs `violation(10)`. -/
theorem tie_same_facts_different_label :
    (∀ f, f ∈ tie1.F ↔ f ∈ tie2.F) ∧ tie1.alloc = tie2.alloc ∧
    invoke L0 tie1 2 8 [] [] z11 = .violation 9 ∧
    invoke L0 tie2 2 8 [] [] z11 = .violation 10 := by
  exact ⟨fun f => (List.Perm.append_left tieBase (List.Perm.swap _ _ [])).mem_iff, rfl, rfl, rfl⟩

def fuelBase : List (Fact Formula Query) :=
  [.rel 7 1 .owner [.ident], .op 8 1 code20, .seal 7 8, .guard 9 2 12 1 emptyN]

def fuel1 : St := ⟨fuelBase ++ [.grant 12 1 2 [7] [] .transition 0 0 true,
  .grant 12 1 2 [7] [] .transition 1000 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12]⟩
def fuel2 : St := ⟨fuelBase ++ [.grant 12 1 2 [7] [] .transition 1000 0 true,
  .grant 12 1 2 [7] [] .transition 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12]⟩

/-- Same facts, different label: `budget(9)` vs `violation(9)`. -/
theorem fuel_same_facts_different_label :
    (∀ f, f ∈ fuel1.F ↔ f ∈ fuel2.F) ∧ fuel1.alloc = fuel2.alloc ∧
    invoke L0 fuel1 2 8 [] [] z11 = .budget 9 ∧
    invoke L0 fuel2 2 8 [] [] z11 = .violation 9 := by
  exact ⟨fun f => (List.Perm.append_left fuelBase (List.Perm.swap _ _ [])).mem_iff, rfl, rfl, rfl⟩

end Quintessence.C41.Cex
