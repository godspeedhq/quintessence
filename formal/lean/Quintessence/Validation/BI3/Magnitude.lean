import Quintessence.C412.Cost

/-!
# Stage D, blind invention B3 (Polyhedral Envelope Store): the magnitude bound on L₀ observers

Status: **Machine-checked** (for every query, on the L0E machine's query evaluator `evalQC`).

FS-11.2 M-obs answers an observer by one L₀ query `Q_q` evaluated on `F|V_K` and the observer
arguments (`obsParams`), with no witness. FS-1.3 Β₀ is closed: on `Int` it has `+` and `−` only,
and `len` maps a string to its length. This file proves that **every `Int` in every tuple an L₀
query returns has absolute value at most `‖ū‖·B`**, where `B` bounds the magnitudes (|z| for an
`Int`, length for a `Str`) of the local domain, the arguments and the output constants, and `‖ū‖`
is the number of leaves of the output terms (`tszL`). Counting and summation (`#`, `Σ`) only
*test* a value already bound in the domain; they never produce an output value.

Consequence used in `validation/results/round1/BI-3.md` (`no_product_output`): if `M > ‖ū‖` and
every magnitude is at most `N ≥ 1`, then `M·N` is not an output. B3's `envOf(N·x)` at the state
`P = {x = M}` must return the envelope `[M·N, M·N]`; for `N` larger than every value stored in
`F|V_K` and every constant of `Q_envOf`, no fixed query can produce it. The decoder library
(FS-11.2) has no arithmetic, so decoding does not help. The assembly of this into "no template
accommodates B3" is informal (BI-3.md §3).
-/

namespace Quintessence.Validation.BI3

open Quintessence.C43
open Quintessence.C48

/-- Magnitude of a value: `|z|` for an `Int`, the length of a `Str`, 0 otherwise. -/
def mag : Val → Nat
  | .int z => z.natAbs
  | .str s => s.length
  | _ => 0

/-- Number of leaves of a term (`len` adds none). -/
def tsz : Term → Nat
  | .add a b => tsz a + tsz b
  | .sub a b => tsz a + tsz b
  | .len a => tsz a
  | _ => 1

def tszL (ts : List Term) : Nat := (ts.map tsz).sum

theorem tsz_pos : ∀ t, 1 ≤ tsz t
  | .var _ | .const _ | .arg _ | .mint _ _ | .principal => Nat.le_refl 1
  | .add a _ => Nat.le_trans (tsz_pos a) (Nat.le_add_right _ _)
  | .sub a _ => Nat.le_trans (tsz_pos a) (Nat.le_add_right _ _)
  | .len a => tsz_pos a

theorem mag_getD (args : List Val) (i : Nat) (B : Nat) (h : ∀ v ∈ args, mag v ≤ B) :
    mag (args.getD i .bot) ≤ B := by
  induction args generalizing i with
  | nil => simp [mag]
  | cons x xs ih =>
    cases i with
    | zero => simpa using h x (List.mem_cons_self ..)
    | succ i => simpa using ih i (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem mag_mint (P : Params) (j : Nat) (t : List Val) : mag (mintLookup P j t) = 0 := by
  unfold mintLookup
  split <;> rfl

/-- **Term values are bounded by leaves × B.** -/
theorem evalT_mag (P : Params) (env : Nat → Val) (B : Nat) (henv : ∀ x, mag (env x) ≤ B)
    (hargs : ∀ v ∈ P.args, mag v ≤ B) (hprin : mag P.principal ≤ B) :
    ∀ t : Term, (∀ v ∈ t.consts, mag v ≤ B) → mag (evalT P env t) ≤ tsz t * B
  | .var x, _ => by simpa [evalT, tsz] using henv x
  | .const c, hc => by simpa [evalT, tsz] using hc c (by simp [Term.consts])
  | .arg i, _ => by simpa [evalT, tsz] using mag_getD P.args i B hargs
  | .mint j xs, _ => by simp [evalT, tsz, mag_mint]
  | .principal, _ => by simpa [evalT, tsz] using hprin
  | .add a b, hc => by
    have ha := evalT_mag P env B henv hargs hprin a (fun v hv => hc v (by simp [Term.consts, hv]))
    have hb := evalT_mag P env B henv hargs hprin b (fun v hv => hc v (by simp [Term.consts, hv]))
    simp only [evalT, tsz, Nat.add_mul]
    generalize evalT P env a = x at ha
    generalize evalT P env b = y at hb
    cases x <;> cases y <;> simp only [addV, mag] at ha hb ⊢ <;> try omega
    all_goals exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ha hb)
  | .sub a b, hc => by
    have ha := evalT_mag P env B henv hargs hprin a (fun v hv => hc v (by simp [Term.consts, hv]))
    have hb := evalT_mag P env B henv hargs hprin b (fun v hv => hc v (by simp [Term.consts, hv]))
    simp only [evalT, tsz, Nat.add_mul]
    generalize evalT P env a = x at ha
    generalize evalT P env b = y at hb
    cases x <;> cases y <;> simp only [subV, mag] at ha hb ⊢ <;> try omega
    all_goals exact Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ha hb)
  | .len a, hc => by
    have ha := evalT_mag P env B henv hargs hprin a (fun v hv => hc v (by simp [Term.consts, hv]))
    simp only [evalT, tsz]
    generalize evalT P env a = x at ha
    cases x <;> simp [lenV, mag] at ha ⊢
    exact ha

theorem mem_tuples {D : List Val} {N : Nat} :
    ∀ {ss : List Srt} {a : List Val}, a ∈ tuples D N ss → ∀ x ∈ a, x ∈ D ∨ ∃ n, x = .num n
  | [], a, h, x, hx => by simp [tuples] at h; subst h; simp at hx
  | s :: ss, a, h, x, hx => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨v, hv, a', ha', rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold domS at hv
      split at hv
      · simp only [List.mem_map] at hv
        obtain ⟨n, _, rfl⟩ := hv
        exact Or.inr ⟨n, rfl⟩
      · exact Or.inl (List.mem_filter.1 hv).1
    · exact mem_tuples ha' x hx

theorem bindL_val (Pr : Val → Prop) :
    ∀ (env : Nat → Val) (xs : List Nat) (a : List Val), (∀ y, Pr (env y)) → (∀ v ∈ a, Pr v) →
      ∀ y, Pr (bindL env xs a y)
  | env, [], a, he, _, y => by cases a <;> exact he y
  | env, _ :: _, [], he, _, y => he y
  | env, x :: xs, v :: vs, he, ha, y => by
    simp only [bindL]
    refine bindL_val Pr (setE env x v) xs vs (fun y' => ?_) (fun w hw => ha w (List.mem_cons_of_mem _ hw)) y
    unfold setE; split
    · exact ha v (List.mem_cons_self ..)
    · exact he y'

theorem mem_le_sum {t : Term} {ts : List Term} (h : t ∈ ts) : tsz t ≤ tszL ts := by
  induction ts with
  | nil => simp at h
  | cons u us ih =>
    simp only [tszL, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- **The magnitude bound (every L₀ query, L0E's evaluator).** If `B` bounds the magnitudes of the
local domain, the arguments, the principal and the output constants, then every `Int` that the
query outputs has absolute value at most `tszL(ū)·B`. -/
theorem evalQC_mag (q : Query) (S : Struct) (P : Params) (B : Nat)
    (hD : ∀ v ∈ dom q.φ q.out S P, mag v ≤ B) (hargs : ∀ v ∈ P.args, mag v ≤ B)
    (hprin : mag P.principal ≤ B) (hc : ∀ v ∈ Terms.consts q.out, mag v ≤ B) :
    ∀ t ∈ evalQC q S P, ∀ z : Int, Val.int z ∈ t → z.natAbs ≤ tszL q.out * B := by
  intro t ht z hz
  simp only [evalQC, List.mem_filter, List.mem_map] at ht
  obtain ⟨⟨a, ⟨ha, _⟩, rfl⟩, _⟩ := ht
  obtain ⟨u, hu, hzu⟩ := List.mem_map.1 hz
  have henv : ∀ y, mag (bindL env0 (q.xs.map Prod.fst) a y) ≤ B := by
    refine bindL_val (fun v => mag v ≤ B) env0 _ a (fun _ => by simp [env0, mag]) (fun v hv => ?_)
    rcases mem_tuples ha v hv with h | ⟨n, rfl⟩
    · exact hD v h
    · simp [mag]
  have hcu : ∀ v ∈ u.consts, mag v ≤ B := fun v hv =>
    hc v (List.mem_flatMap.2 ⟨u, hu, hv⟩)
  have h1 := evalT_mag P _ B henv hargs hprin u hcu
  rw [hzu] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (mem_le_sum hu))

/-- The same for the L0E machine's `evalQ` field. -/
theorem L0E_evalQ_mag (q : Query) (S : Struct) (P : Params) (B : Nat)
    (hD : ∀ v ∈ dom q.φ q.out S P, mag v ≤ B) (hargs : ∀ v ∈ P.args, mag v ≤ B)
    (hprin : mag P.principal ≤ B) (hc : ∀ v ∈ Terms.consts q.out, mag v ≤ B) :
    ∀ t ∈ Quintessence.C412.L0E.evalQ q S P, ∀ z : Int, Val.int z ∈ t → z.natAbs ≤ tszL q.out * B :=
  evalQC_mag q S P B hD hargs hprin hc

/-- **No product output.** If `M > tszL(ū)`, `N ≥ 1` bounds every magnitude, then `M·N` (and
`−M·N`) is never an output `Int` of the query. -/
theorem no_product_output (q : Query) (S : Struct) (P : Params) (M N : Nat)
    (hD : ∀ v ∈ dom q.φ q.out S P, mag v ≤ N) (hargs : ∀ v ∈ P.args, mag v ≤ N)
    (hprin : mag P.principal ≤ N) (hc : ∀ v ∈ Terms.consts q.out, mag v ≤ N)
    (hM : tszL q.out < M) (hN : 0 < N) :
    ∀ t ∈ Quintessence.C412.L0E.evalQ q S P, Val.int ((M * N : Nat) : Int) ∉ t ∧
      Val.int (-((M * N : Nat) : Int)) ∉ t := by
  intro t ht
  have hb := L0E_evalQ_mag q S P N hD hargs hprin hc t ht
  have hlt : tszL q.out * N < M * N := Nat.mul_lt_mul_of_pos_right hM hN
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hb _ h; simp at this; omega
  · have := hb _ h; simp at this; omega

/-- Observer parameters (`obsParams`: principal `prin 0`) have a principal of magnitude 0. -/
theorem prin_mag (p : Nat) : mag (Val.prin p) = 0 := rfl

end Quintessence.Validation.BI3
