/-
R12 (adversarial review of C-5.0 draft 1), finding Y-2.

Toy model, NOT a model of the C-5.0 machine. It isolates the logical shape of
the defect in C-5.0 Δ6 (FS-13 "domain predicate"): if an S-observer's argument
domain may be restricted by a predicate that is not closed under Ident
permutations, then FS-14 A4 constrains the template only on the domain, and
Th-G's conclusion `q(π·s, π·arg) = π·q(s, arg)` can fail although A4 holds.

Entities are `Nat`; the fixed order ≺ is `<` on `Nat` (FS-13 lets S use a fixed
order on Ident). The state is irrelevant (an observer of one `Seq(E)` argument).
-/
namespace Quintessence.R12

/-- The domain predicate: the argument sequence is strictly increasing in ≺. -/
def sortedB : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && sortedB (b :: t)

/-- The S-observer, total on all sequences (outside the domain S may say anything). -/
def q (l : List Nat) : List Nat := if sortedB l then l else l.reverse

/-- The template's observer query, decoded: return the argument sequence as given.
It reads no order on entities. -/
def tmpl (l : List Nat) : List Nat := l

/-- A permutation of Ident: the transposition (1 2). -/
def swap12 (n : Nat) : Nat := if n = 1 then 2 else if n = 2 then 1 else n

/-- A4 holds on the domain: on every in-domain argument the template agrees with S. -/
theorem a4_on_domain (l : List Nat) (h : sortedB l = true) : tmpl l = q l := by
  simp [tmpl, q, h]

/-- The template is equivariant (it reads no Ident order). -/
theorem tmpl_equivariant (π : Nat → Nat) (l : List Nat) :
    tmpl (l.map π) = (tmpl l).map π := rfl

/-- Th-G's conclusion fails at an in-domain argument, because `π·arg` leaves the domain. -/
theorem thG_conclusion_fails :
    sortedB [1, 2] = true ∧ sortedB ([1, 2].map swap12) = false ∧
    q ([1, 2].map swap12) ≠ (q [1, 2]).map swap12 := by
  decide

end Quintessence.R12
