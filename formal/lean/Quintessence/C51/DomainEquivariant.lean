/-
C-5.1 (draft 2 of C-5.0), response to R12 finding Y-2.

Toy model, NOT a model of the C-5.1 machine. It isolates the logical shape of
C-5.1's fix to FS-13 domain predicates (Δ6): if the domain predicate is closed
under the permutation π, the template is equivariant, and FS-14 A4 holds on the
domain, then Th-G's observer conclusion `q(π·arg) = π·q(arg)` holds at every
in-domain argument. The state is omitted, as in R12's toy
(`Quintessence/R12/DomainPredThG.lean`).

It also re-checks that R12's predicate ("strictly increasing in a fixed order")
violates the closure condition, so the R12 counterexample is excluded by Δ6.
-/
namespace Quintessence.C51

/-- Th-G's observer half, in the toy: closure of the domain under π suffices. -/
theorem thG_on_closed_domain {α : Type} (Dom : List α → Prop) (q tmpl : List α → List α)
    (π : α → α)
    (hclosed : ∀ l, Dom l → Dom (l.map π))
    (hA4 : ∀ l, Dom l → tmpl l = q l)
    (heq : ∀ l, tmpl (l.map π) = (tmpl l).map π)
    (l : List α) (hl : Dom l) : q (l.map π) = (q l).map π := by
  rw [← hA4 _ (hclosed l hl), heq, hA4 l hl]

/-- R12's domain predicate (copied from `Quintessence.R12.sortedB`). -/
def sortedB : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && sortedB (b :: t)

/-- The transposition (1 2) (copied from `Quintessence.R12.swap12`). -/
def swap12 (n : Nat) : Nat := if n = 1 then 2 else if n = 2 then 1 else n

/-- R12's predicate is not closed under (1 2), so C-5.1 Δ6 forbids it as a domain predicate. -/
theorem sortedB_not_closed :
    ¬ (∀ l, sortedB l = true → sortedB (l.map swap12) = true) := by
  intro h
  have h12 := h [1, 2] (by decide)
  revert h12
  decide

end Quintessence.C51
