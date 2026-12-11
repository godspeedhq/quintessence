import Quintessence.C44.Accommodation2.TRSem

/-!
# `S_TR`: the three operations preserve `Inv_TR` (F-015, MC-T24)

Status: **Machine-checked.** On the semantic invariant `TInv` (`TRSem.lean`):

* `tinv_ins`: `insertChild(p, i, l)` with a fresh `x`, `p ∈ ents`, `0 ≤ i ≤ deg(p)`;
* `tinv_del`: `deleteLeaf(x)` with `x ∈ ents`, `x` not the root, `deg(x) = 0`;
* `tinv_mv`: `move(x, p, i)` with `x, p ∈ ents`, `x` not the root, `p ≠ x`, `x` not an
  ancestor of `p`, and `0 ≤ i ≤ deg_{detach(x)}(p)`.

Clause (8) after `move` is the only non-local step: a path from `y` to the root
either avoids `x` (`ancR_split`, left) and survives `detach`, or reaches `x`, which
now hangs under `p`, whose own path to the root avoids `x` because `x` is not an
ancestor of `p`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

section Close
variable {N R C : List (List Val)}

theorem pp_attach_old {C : List (List Val)} (hT : TyC C) {x p : Nat} {i : Int} :
    ∀ P j y, [Val.id P, Val.int j, Val.id y] ∈ C → PP (attachL C x p i) P y :=
  fun P j y h => ⟨_, (mem_attach' hT).2 (Or.inl ⟨j, h, rfl⟩)⟩

theorem pp_detach_old {C : List (List Val)} (hC : CInv C) {x p0 : Nat} {i0 : Int} (hp : parOf C x = some (p0, i0)) :
    ∀ P j y, [Val.id P, Val.int j, Val.id y] ∈ C → y ≠ x → PP (detachL C x) P y :=
  fun P j y h hy => ⟨_, (mem_detach' hC hp).2 ⟨j, h, hy, rfl⟩⟩

theorem pp_detach_back {C : List (List Val)} (hC : CInv C) {x p0 : Nat} {i0 : Int} (hp : parOf C x = some (p0, i0)) :
    ∀ P j y, [Val.id P, Val.int j, Val.id y] ∈ detachL C x → PP C P y := by
  intro P j y h
  obtain ⟨j0, hm, _, _⟩ := (mem_detach' hC hp).1 h
  exact ⟨j0, hm⟩

/-- **`insertChild` keeps `Inv_TR`.** -/
theorem tinv_ins (T : TInv N R C) {x p : Nat} {i : Int} (l : Str) (hx : ¬ isN N x) (hp : isN N p)
    (hi : 0 ≤ i) (hdeg : i ≤ (degS C p : Int)) :
    TInv (N ++ [[Val.id x, Val.str l]]) R (attachL C x p i) := by
  have hxC : ∀ P j, [Val.id P, Val.int j, Val.id x] ∉ C := fun P j h => hx (T.s4 _ _ _ h).2
  have hxR : [Val.id x] ∉ R := fun h => hx (T.s3 _ h)
  have hocc := (deg_iff T.ci p hi).1 hdeg
  have CI := cinv_attach T.ci hxC hi hocc
  have hm := fun {P y : Nat} {j : Int} => mem_attach' T.ci.ty (x := x) (p := p) (i := i) (P := P) (y := y) (j := j)
  have hN : ∀ y, isN (N ++ [[Val.id x, Val.str l]]) y ↔ isN N y ∨ y = x := by
    intro y
    simp only [isN, List.mem_append, List.mem_singleton, List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true]
    constructor
    · rintro ⟨l', h | ⟨rfl, _⟩⟩
      · exact Or.inl ⟨l', h⟩
      · exact Or.inr rfl
    · rintro (⟨l', h⟩ | rfl)
      · exact ⟨l', Or.inl h⟩
      · exact ⟨l, Or.inr ⟨rfl, rfl⟩⟩
  have hmono := fun {b a : Nat} (h : AncR C b a) => ancR_mono (pp_attach_old T.ci.ty (x := x) (p := p) (i := i)) h
  refine ⟨?_, T.tyR, CI, ?_, T.s2a, T.s2b, fun y hy => (hN y).2 (Or.inl (T.s3 y hy)), ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact T.tyN t h
    · rw [List.mem_singleton] at h; exact ⟨_, _, h⟩
  · intro y a b h1 h2
    simp only [List.mem_append, List.mem_singleton, List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at h1 h2
    rcases h1 with h1 | ⟨rfl, rfl⟩ <;> rcases h2 with h2 | ⟨e, rfl⟩
    · exact T.s1 _ _ _ h1 h2
    · subst e; exact absurd ⟨_, h1⟩ hx
    · exact absurd ⟨_, h2⟩ hx
    · rfl
  · intro P j y h
    rcases hm.1 h with ⟨j0, h0, _⟩ | ⟨rfl, _, rfl⟩
    · obtain ⟨a, b⟩ := T.s4 _ _ _ h0
      exact ⟨(hN _).2 (Or.inl a), (hN _).2 (Or.inl b)⟩
    · exact ⟨(hN _).2 (Or.inl hp), (hN _).2 (Or.inr rfl)⟩
  · intro y hy hyR
    rcases (hN y).1 hy with hy | rfl
    · obtain ⟨P, j, h⟩ := T.s5a y hy hyR
      exact ⟨P, _, hm.2 (Or.inl ⟨j, h, rfl⟩)⟩
    · exact ⟨p, i, hm.2 (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  · intro y hyR P j h
    rcases hm.1 h with ⟨j0, h0, _⟩ | ⟨_, _, rfl⟩
    · exact T.s5b y hyR _ _ h0
    · exact hxR hyR
  · intro y hy hyR
    rcases (hN y).1 hy with hy | rfl
    · obtain ⟨r, hr, ha⟩ := T.s8 y hy hyR
      exact ⟨r, hr, hmono ha⟩
    · have hpx : AncR (attachL C y p i) y p := .par (hm.2 (Or.inr ⟨rfl, rfl, rfl⟩))
      by_cases hpR : [Val.id p] ∈ R
      · exact ⟨p, hpR, hpx⟩
      · obtain ⟨r, hr, ha⟩ := T.s8 p hp hpR
        exact ⟨r, hr, ancR_trans hpx (hmono ha)⟩

/-- **`deleteLeaf` keeps `Inv_TR`.** -/
theorem tinv_del (T : TInv N R C) {x : Nat} (hx : isN N x) (hxR : [Val.id x] ∉ R) (hleaf : degS C x = 0) :
    TInv (N.filter (fun t => t.head? != some (.id x))) R (detachL C x) := by
  obtain ⟨p0, i0, hrow⟩ := T.s5a x hx hxR
  have hp := parOf_eq T.ci hrow
  obtain ⟨CI, hxno⟩ := cinv_detach T.ci hp
  have hlf : ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ C := fun j y h => deg_zero.1 hleaf _ h rfl
  have hm := fun {P y : Nat} {j : Int} => mem_detach' T.ci hp (P := P) (y := y) (j := j)
  have hN : ∀ y, isN (N.filter (fun t => t.head? != some (.id x))) y ↔ isN N y ∧ y ≠ x := by
    intro y
    simp only [isN, List.mem_filter, List.head?_cons, bne_iff_ne, ne_eq, Option.some.injEq, Val.id.injEq]
    constructor
    · rintro ⟨l, h, hne⟩; exact ⟨⟨l, h⟩, hne⟩
    · rintro ⟨⟨l, h⟩, hne⟩; exact ⟨l, h, hne⟩
  refine ⟨fun t ht => T.tyN t (List.mem_filter.1 ht).1, T.tyR, CI,
    fun y a b h1 h2 => T.s1 y a b (List.mem_filter.1 h1).1 (List.mem_filter.1 h2).1, T.s2a, T.s2b, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    refine (hN y).2 ⟨T.s3 y hy, fun e => hxR (e ▸ hy)⟩
  · intro P j y h
    obtain ⟨j0, h0, hyx, _⟩ := hm.1 h
    obtain ⟨a, b⟩ := T.s4 _ _ _ h0
    refine ⟨(hN _).2 ⟨a, fun e => ?_⟩, (hN _).2 ⟨b, hyx⟩⟩
    subst e; exact hlf _ _ h0
  · intro y hy hyR
    obtain ⟨hy, hyx⟩ := (hN y).1 hy
    obtain ⟨P, j, h⟩ := T.s5a y hy hyR
    exact ⟨P, _, hm.2 ⟨j, h, hyx, rfl⟩⟩
  · intro y hyR P j h
    obtain ⟨j0, h0, _, _⟩ := hm.1 h
    exact T.s5b y hyR _ _ h0
  · intro y hy hyR
    obtain ⟨hy, hyx⟩ := (hN y).1 hy
    obtain ⟨r, hr, ha⟩ := T.s8 y hy hyR
    rcases ancR_split (pp_detach_old T.ci hp) ha hyx with h | h
    · exact ⟨r, hr, h⟩
    · obtain ⟨i', w, hw⟩ := ancR_parent h
      obtain ⟨j0, h0, _, _⟩ := hm.1 hw
      exact absurd h0 (hlf _ _)

/-- **`move` keeps `Inv_TR`.** -/
theorem tinv_mv (T : TInv N R C) {x p : Nat} {i : Int} (hx : isN N x) (hp : isN N p) (hxR : [Val.id x] ∉ R)
    (hcyc : ¬ (p = x ∨ AncR C p x)) (hi : 0 ≤ i) (hdeg : i ≤ (degS (detachL C x) p : Int)) :
    TInv N R (attachL (detachL C x) x p i) := by
  obtain ⟨p0, i0, hrow⟩ := T.s5a x hx hxR
  have hpar := parOf_eq T.ci hrow
  obtain ⟨CI1, hxno⟩ := cinv_detach T.ci hpar
  have hocc := (deg_iff CI1 p hi).1 hdeg
  have CI := cinv_attach CI1 hxno hi hocc
  have hm1 := fun {P y : Nat} {j : Int} => mem_detach' T.ci hpar (P := P) (y := y) (j := j)
  have hm := fun {P y : Nat} {j : Int} => mem_attach' CI1.ty (C := detachL C x) (x := x) (p := p) (i := i)
    (P := P) (y := y) (j := j)
  have mono1 := fun {b a : Nat} (h : AncR (detachL C x) b a) =>
    ancR_mono (pp_attach_old CI1.ty (x := x) (p := p) (i := i)) h
  have back := fun {b a : Nat} (h : AncR (detachL C x) b a) => ancR_mono (pp_detach_back T.ci hpar) h
  have hpx : p ≠ x := fun e => hcyc (Or.inl e)
  have hnc : ¬ AncR C p x := fun h => hcyc (Or.inr h)
  have hxr : ∃ r, [Val.id r] ∈ R ∧ AncR (attachL (detachL C x) x p i) x r := by
    have hxp : AncR (attachL (detachL C x) x p i) x p := .par (hm.2 (Or.inr ⟨rfl, rfl, rfl⟩))
    by_cases hpR : [Val.id p] ∈ R
    · exact ⟨p, hpR, hxp⟩
    · obtain ⟨r, hr, ha⟩ := T.s8 p hp hpR
      rcases ancR_split (pp_detach_old T.ci hpar) ha hpx with h | h
      · exact ⟨r, hr, ancR_trans hxp (mono1 h)⟩
      · exact absurd (back h) hnc
  refine ⟨T.tyN, T.tyR, CI, T.s1, T.s2a, T.s2b, T.s3, ?_, ?_, ?_, ?_⟩
  · intro P j y h
    rcases hm.1 h with ⟨j0, h0, _⟩ | ⟨rfl, _, rfl⟩
    · obtain ⟨j1, h1, _, _⟩ := hm1.1 h0
      exact T.s4 _ _ _ h1
    · exact ⟨hp, hx⟩
  · intro y hy hyR
    by_cases hyx : y = x
    · subst hyx; exact ⟨p, i, hm.2 (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    · obtain ⟨P, j, h⟩ := T.s5a y hy hyR
      exact ⟨P, _, hm.2 (Or.inl ⟨_, hm1.2 ⟨j, h, hyx, rfl⟩, rfl⟩)⟩
  · intro y hyR P j h
    rcases hm.1 h with ⟨j0, h0, _⟩ | ⟨_, _, rfl⟩
    · obtain ⟨j1, h1, _, _⟩ := hm1.1 h0
      exact T.s5b y hyR _ _ h1
    · exact hxR hyR
  · intro y hy hyR
    by_cases hyx : y = x
    · subst hyx; exact hxr
    · obtain ⟨r, hr, ha⟩ := T.s8 y hy hyR
      rcases ancR_split (pp_detach_old T.ci hpar) ha hyx with h | h
      · exact ⟨r, hr, mono1 h⟩
      · obtain ⟨r', hr', ha'⟩ := hxr
        exact ⟨r', hr', ancR_trans (mono1 h) ha'⟩

end Close

end Quintessence.C44.AccTR
