/-
C-5.2 (draft 3), response to R13 Z-1.

Toy model, NOT a model of the C-5.2 machine or of FS-14. It re-runs the
logical shapes of R13's toys (`Quintessence.R13.*`, `R13/CfVacuity.lean`)
against C-5.2's decision to REMOVE the qualifier `[cf]` from FS-14 and to
state collision-dependent properties as collision-extraction (CX) statements
about S only.

(a) Without `[cf]`, correctness quantifies over every event. The strings a
    template hashes (`hin`) do not occur in the condition at all
    (`acc_indep_hin`), so a template cannot exempt events by hashing a
    colliding pair. A constant-output template, R13's `K_triv` shape, fails
    every spec that rejects its constant at some event
    (`const_template_fails`).

(b) Without a cf restriction, an overhead that grows with the number of
    hashed strings is not bounded by any constant (`overhead_unbounded`), so
    an existential constant `c` no longer absorbs it (R13's `K_slow` shape).

(c) A CX statement is quantified over every `H`. An extractor whose output
    does not depend on `H` (R13's fixed colliding pair) is refuted by an `H`
    that separates its two outputs (`fixed_pair_not_uniform`). This is the
    shape of the non-adaptive case of C-5.2's non-vacuity obligation NO-11;
    the adaptive, budgeted case is argued informally in C-5.2 FS-14.1.
-/
namespace Quintessence.C52

/-- A toy template: per event, the strings it hashes and its output (as in R13). -/
structure Tmpl where
  hin : Nat → List String
  out : Nat → Nat

/-- Toy unrestricted correctness: every event gives a correct output. -/
def Acc (K : Tmpl) (spec : Nat → Nat → Prop) : Prop :=
  ∀ e, spec e (K.out e)

/-- (a) The hashed strings of a template play no role in unrestricted correctness. -/
theorem acc_indep_hin (h1 h2 : Nat → List String) (out : Nat → Nat)
    (spec : Nat → Nat → Prop) : Acc ⟨h1, out⟩ spec ↔ Acc ⟨h2, out⟩ spec :=
  Iff.rfl

/-- (a) A constant-output template fails every spec that rejects the constant at some event,
whatever strings it hashes. -/
theorem const_template_fails (c : Nat) (spec : Nat → Nat → Prop) (e : Nat)
    (h : ¬ spec e c) (hin : Nat → List String) : ¬ Acc ⟨hin, fun _ => c⟩ spec :=
  fun hacc => h (hacc e)

/-- (b) An unbounded overhead of the number of hashed strings is not bounded by a constant
once runs are not restricted to collision-free ones. -/
theorem overhead_unbounded (f : Nat → Nat) (hf : ∀ C, ∃ k, C < f k) :
    ¬ ∃ C, ∀ xs : List String, f xs.length ≤ C := by
  intro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := hf C
  have h := hC (List.replicate k "")
  rw [List.length_replicate] at h
  omega

/-- (c) A fixed pair of distinct strings is not a collision of every `H`:
some two-valued `H` separates it. -/
theorem fixed_pair_not_uniform (c1 c2 : String) (hne : c1 ≠ c2) :
    ∃ H : String → Bool, H c1 ≠ H c2 := by
  refine ⟨fun s => decide (s = c1), ?_⟩
  simp [hne.symm]

end Quintessence.C52
