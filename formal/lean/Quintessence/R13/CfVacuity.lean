/-
R13 (adversarial review of C-5.1), finding Z-1.

Toy model, NOT a model of the C-5.1 machine or of FS-14.1. It isolates the
logical shape of two defects in C-5.1's qualifier `[cf]`:

(a) The exemption is per event, and the set of hashed strings of an event is
    chosen by the template. A template whose every event hashes a fixed
    colliding pair `c1 ≠ c2` (which exists for every compressing `H`) has no
    collision-free event, so the cf-restricted correctness condition holds for
    EVERY specification (`trivial_template_accommodates`).

(b) With a finite hash range, a collision-free set of hashed strings has
    bounded size (pigeonhole). Here the range is `Bool`, so the bound is 2
    (`cf_len_le_two`). Any overhead that is a function of the number of distinct
    hashed strings is then bounded by a constant on collision-free runs
    (`overhead_bounded_on_cf`), so a cf-restricted grade inequality with an
    existential constant `c` cannot see it.
-/
namespace Quintessence.R13

/-- `H` is injective on the list `xs`: the toy "collision-free" condition. -/
def cf {β : Type} (H : String → β) (xs : List String) : Prop :=
  ∀ a, a ∈ xs → ∀ b, b ∈ xs → H a = H b → a = b

/-- A toy template: for each event (indexed by `Nat`), the strings it hashes and its output. -/
structure Tmpl where
  hin : Nat → List String
  out : Nat → Nat

/-- Toy cf-restricted correctness: every event whose own hashed set is
collision-free gives a correct output (C-5.1's per-invocation exemption). -/
def AccCf {β : Type} (H : String → β) (K : Tmpl) (spec : Nat → Nat → Prop) : Prop :=
  ∀ e, cf H (K.hin e) → spec e (K.out e)

/-- (a) A template that hashes a colliding pair at every event "accommodates" every spec. -/
theorem trivial_template_accommodates {β : Type} (H : String → β) (c1 c2 : String)
    (hne : c1 ≠ c2) (hcol : H c1 = H c2) (out : Nat → Nat) (spec : Nat → Nat → Prop) :
    AccCf H ⟨fun _ => [c1, c2], out⟩ spec := by
  intro e hcf
  exact absurd (hcf c1 (by simp) c2 (by simp) hcol) hne

/-- (b) Pigeonhole for a two-valued hash: a cf list of pairwise-distinct strings has length ≤ 2. -/
theorem cf_len_le_two (H : String → Bool) :
    ∀ xs : List String, List.Pairwise (· ≠ ·) xs → cf H xs → xs.length ≤ 2
  | [], _, _ => by decide
  | [_], _, _ => by simp
  | [_, _], _, _ => by simp
  | a :: b :: c :: rest, hp, hcf => by
    exfalso
    cases hp with
    | cons h1 hp2 =>
      cases hp2 with
      | cons h2 _ =>
        have hab : a ≠ b := h1 b (by simp)
        have hac : a ≠ c := h1 c (by simp)
        have hbc : b ≠ c := h2 c (by simp)
        have e1 := hcf a (by simp) b (by simp)
        have e2 := hcf a (by simp) c (by simp)
        have e3 := hcf b (by simp) c (by simp)
        have key : ∀ x y z : Bool, (x = y → a = b) → (x = z → a = c) → (y = z → b = c) → False := by
          intro x y z k1 k2 k3
          cases x <;> cases y <;> cases z <;>
            first
            | exact hab (k1 rfl)
            | exact hac (k2 rfl)
            | exact hbc (k3 rfl)
        exact key (H a) (H b) (H c) e1 e2 e3

/-- (b) Any overhead `f` of the number of distinct hashed strings is bounded by a
constant on collision-free runs. -/
theorem overhead_bounded_on_cf (H : String → Bool) (f : Nat → Nat) :
    ∃ C, ∀ xs : List String, List.Pairwise (· ≠ ·) xs → cf H xs → f xs.length ≤ C := by
  refine ⟨f 0 + f 1 + f 2, ?_⟩
  intro xs hp hcf
  have h := cf_len_le_two H xs hp hcf
  have h3 : xs.length = 0 ∨ xs.length = 1 ∨ xs.length = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · rw [h0]; omega
  · rw [h1]; omega
  · rw [h2]; omega

end Quintessence.R13
