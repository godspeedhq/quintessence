/-!
# Stage D round 2, blind invention B2-5 (glued authority regions): the invention's own lemmas

Status: **machine-checked for every key type, every region family and every validity predicate**
(general theorems), plus a concrete counterexample for the invention's flag on multi-way
composition. No imports beyond Lean core. No `sorry`, `admit`, `axiom` or `native_decide`.
Result file: `validation/results/round2/PB2-5.md`.

This file checks the *subject*, not the foundation:
* `txn_G1`, `txn_G2`, `txn_authority`: a successful `txn` preserves gluing (G1) and validity (G2),
  and changes a region's value at `k` only if that region's owner is in the consent set `S`
  (the invention's authority property (A), one step);
* `read_welldef`: under (G1), `read(k)` does not depend on the covering region chosen;
* `split_G1`: `split` preserves (G1);
* `compose_G1`: binary `compose` along an injective partial identification, under the invention's
  coherence precondition, yields a store that is glued modulo the identification;
* `flag_closure`: **the invention's flag is confirmed.** If a three-way composition is specified by
  pairwise identifications and the key set is their equivalence closure, pairwise coherence (checked
  only where both sides cover the key) does not imply (G1) on the closure: a chain through a key
  that the middle store does not cover merges two keys of the third store that carry different values.
-/

namespace Quintessence.Validation.PV5

section Store

variable {K : Type} [DecidableEq K]

/-- A region: its keys `U(i)`, owner, section `s_i` (read on `U(i)` only) and validity `φ_i`. -/
structure Region (K : Type) where
  U : K → Bool
  own : Nat
  s : K → Int
  φ : (K → Int) → Bool

/-- (G1) gluing: overlapping regions agree on their overlap. -/
def G1 (regs : List (Region K)) : Prop :=
  ∀ r ∈ regs, ∀ r' ∈ regs, ∀ k, r.U k = true → r'.U k = true → r.s k = r'.s k

/-- (G2) every section is valid. -/
def G2 (regs : List (Region K)) : Prop := ∀ r ∈ regs, r.φ r.s = true

/-- `s_i[D|U(i)]`. -/
def upd (D : K → Option Int) (r : Region K) : Region K :=
  { r with s := fun k => if r.U k = true then (D k).getD (r.s k) else r.s k }

def touched (D : K → Option Int) (r : Region K) : Prop := ∃ k, r.U k = true ∧ (D k).isSome

/-- `txn(D, S)` succeeds (no `Uncovered`, `Unauthorised` or `Invalid`): every key of `D` is covered,
every touched region's owner is in `S`, and every touched region stays valid. -/
structure TxnOk (regs : List (Region K)) (dom : List K) (D : K → Option Int) (S : Nat → Prop) : Prop where
  dom_ok : ∀ k, (D k).isSome → k ∈ dom
  covered : ∀ k ∈ dom, (D k).isSome → ∃ r ∈ regs, r.U k = true
  auth : ∀ r ∈ regs, touched D r → S r.own
  valid : ∀ r ∈ regs, touched D r → (upd D r).φ (upd D r).s = true

/-- An untouched region is unchanged by `upd`. -/
theorem upd_untouched {D : K → Option Int} {r : Region K} (h : ¬ touched D r) : upd D r = r := by
  cases r with
  | mk U own s φ =>
    simp only [upd, Region.mk.injEq, true_and, and_true]
    funext k
    by_cases hk : U k = true
    · have : (D k).isSome = false := by
        cases hD : (D k).isSome
        · rfl
        · exact absurd ⟨k, hk, hD⟩ h
      cases hD : D k with
      | none => simp [hk, hD]
      | some x => simp [hD] at this
    · simp [hk]

/-- **`txn` preserves (G1).** -/
theorem txn_G1 {regs : List (Region K)} (D : K → Option Int) (h : G1 regs) : G1 (regs.map (upd D)) := by
  intro r hr r' hr' k hk hk'
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
  obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hr'
  simp only [upd] at hk hk' ⊢
  simp only [hk, hk', ↓reduceIte]
  rw [h r0 hr0 r1 hr1 k hk hk']

/-- **`txn` preserves (G2)** when it succeeds (touched regions are checked; the others do not change). -/
theorem txn_G2 {regs : List (Region K)} {dom : List K} {D : K → Option Int} {S : Nat → Prop}
    (hok : TxnOk regs dom D S) (h : G2 regs) : G2 (regs.map (upd D)) := by
  intro r hr
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
  by_cases ht : touched D r0
  · exact hok.valid r0 hr0 ht
  · rw [upd_untouched ht]; exact h r0 hr0

/-- **Authority (A), one step:** if a successful `txn` changes region `r`'s value at a key, then
`r`'s owner is in the consent set. -/
theorem txn_authority {regs : List (Region K)} {dom : List K} {D : K → Option Int} {S : Nat → Prop}
    (hok : TxnOk regs dom D S) {r : Region K} (hr : r ∈ regs) {k : K} (hk : r.U k = true)
    (hch : (upd D r).s k ≠ r.s k) : S r.own := by
  apply hok.auth r hr
  refine ⟨k, hk, ?_⟩
  cases hD : D k with
  | none => simp [upd, hk, hD] at hch
  | some x => rfl

/-- **`read(k)` is well defined** under (G1): any two covering regions give the same value. -/
theorem read_welldef {regs : List (Region K)} (h : G1 regs) {r r' : Region K} (hr : r ∈ regs)
    (hr' : r' ∈ regs) {k : K} (hk : r.U k = true) (hk' : r'.U k = true) : r.s k = r'.s k :=
  h r hr r' hr' k hk hk'

/-- `split(i, U', U'')`: region `r` is replaced by its restrictions to `U'` and `U''` (same owner,
same section, the owner-supplied factors). -/
def splitR (r : Region K) (U' U'' : K → Bool) (φ' φ'' : (K → Int) → Bool) : List (Region K) :=
  [{ r with U := U', φ := φ' }, { r with U := U'', φ := φ'' }]

/-- **`split` preserves (G1)** (given `U' ∪ U'' = U(i)`; only `⊆` is needed). -/
theorem split_G1 {pre post : List (Region K)} {r : Region K} {U' U'' : K → Bool}
    {φ' φ'' : (K → Int) → Bool}
    (h : G1 (pre ++ r :: post)) (h1 : ∀ k, U' k = true → r.U k = true)
    (h2 : ∀ k, U'' k = true → r.U k = true) :
    G1 (pre ++ splitR r U' U'' φ' φ'' ++ post) := by
  -- every region of the new list is an old region, or a restriction of `r` with the same section
  have key : ∀ q ∈ pre ++ splitR r U' U'' φ' φ'' ++ post, ∃ q0 ∈ pre ++ r :: post,
      q.s = q0.s ∧ ∀ k, q.U k = true → q0.U k = true := by
    intro q hq
    simp only [List.mem_append, splitR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (hq | hq | hq) | hq
    · exact ⟨q, by simp [hq], rfl, fun _ h => h⟩
    · subst hq; exact ⟨r, by simp, rfl, h1⟩
    · subst hq; exact ⟨r, by simp, rfl, h2⟩
    · exact ⟨q, by simp [hq], rfl, fun _ h => h⟩
  intro q hq q' hq' k hk hk'
  obtain ⟨q0, hq0, hs, hU⟩ := key q hq
  obtain ⟨q1, hq1, hs', hU'⟩ := key q' hq'
  rw [hs, hs']
  exact h q0 hq0 q1 hq1 k (hU k hk) (hU' k hk')

end Store

/-! ## Binary `compose` along an injective partial identification -/

section Compose

variable {K1 K2 : Type} [DecidableEq K1] [DecidableEq K2]

/-- A region of the composite: on keys `K1 ⊕ K2`. -/
def liftL (r : Region K1) : Region (K1 ⊕ K2) :=
  ⟨fun x => match x with | .inl k => r.U k | .inr _ => false, r.own,
   fun x => match x with | .inl k => r.s k | .inr _ => 0, fun _ => true⟩
def liftR (r : Region K2) : Region (K1 ⊕ K2) :=
  ⟨fun x => match x with | .inr k => r.U k | .inl _ => false, r.own,
   fun x => match x with | .inr k => r.s k | .inl _ => 0, fun _ => true⟩

/-- The pushout identification `k ~ ι k` (reflexive and symmetric; for injective `ι` it is already
transitive, so it is the equivalence of the pushout of sets). -/
def Ident' (ι : K1 → Option K2) : (K1 ⊕ K2) → (K1 ⊕ K2) → Prop
  | x, y => x = y ∨ (∃ k, x = .inl k ∧ ∃ k2, ι k = some k2 ∧ y = .inr k2) ∨
                    (∃ k, y = .inl k ∧ ∃ k2, ι k = some k2 ∧ x = .inr k2)

/-- (G1) modulo an identification of keys: identified keys in two regions carry equal values. -/
def G1mod {α : Type} (E : α → α → Prop) (regs : List (Region α)) : Prop :=
  ∀ r ∈ regs, ∀ r' ∈ regs, ∀ x y, E x y → r.U x = true → r'.U y = true → r.s x = r'.s y

/-- **Binary `compose` is sound:** if both stores are glued and the coherence precondition holds
(`glob₁(k) = glob₂(ι k)` wherever both sides cover), the composite is glued modulo `k ~ ι k`. -/
theorem compose_G1 {regs1 : List (Region K1)} {regs2 : List (Region K2)} {ι : K1 → Option K2}
    (h1 : G1 regs1) (h2 : G1 regs2)
    (coh : ∀ r ∈ regs1, ∀ r' ∈ regs2, ∀ k k2, ι k = some k2 → r.U k = true → r'.U k2 = true →
      r.s k = r'.s k2) :
    G1mod (Ident' ι) (regs1.map liftL ++ regs2.map liftR) := by
  intro q hq q' hq' x y hxy hx hy
  simp only [List.mem_append, List.mem_map] at hq hq'
  rcases hxy with rfl | ⟨k, rfl, k2, hk, rfl⟩ | ⟨k, rfl, k2, hk, rfl⟩
  · rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;> rcases hq' with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ <;>
      cases x <;> simp_all [liftL, liftR]
    · exact h1 r hr r' hr' _ hx hy
    · exact h2 r hr r' hr' _ hx hy
  · rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;> rcases hq' with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ <;>
      simp_all [liftL, liftR]
    exact coh r hr r' hr' k k2 hk hx hy
  · rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;> rcases hq' with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩ <;>
      simp_all [liftL, liftR]
    exact (coh r' hr' r hr k k2 hk hy hx).symm

end Compose

/-! ## The invention's flag: multi-way composition on the equivalence closure -/

section Flag

/-- Keys of three stores in one numbering: `x1 = 1` (store 1), `x2 = 2` (store 2), `x3 = 3` and
`y3 = 4` (store 3). Pairwise identifications `ι12 : x1 ↦ x2`, `ι23 : x2 ↦ x3`, `ι13 : x1 ↦ y3`. -/
def idents3 : List (Nat × Nat) := [(1, 2), (2, 3), (1, 4)]

/-- The equivalence closure of the identifications (as a reflexive-transitive closure of the
symmetric edges). -/
inductive Clo (E : List (Nat × Nat)) : Nat → Nat → Prop
  | refl (x : Nat) : Clo E x x
  | fwd {x y z : Nat} : (x, y) ∈ E → Clo E y z → Clo E x z
  | bwd {x y z : Nat} : (y, x) ∈ E → Clo E y z → Clo E x z

/-- Store 1: one region `{x1}` with `x1 = 0`. Store 2: **no region** (`x2` is uncovered).
Store 3: one region `{x3, y3}` with `x3 = 5`, `y3 = 0`. -/
def r1 : Region Nat := ⟨fun k => k == 1, 1, fun _ => 0, fun _ => true⟩
def r3 : Region Nat := ⟨fun k => k == 3 || k == 4, 3, fun k => if k = 3 then 5 else 0, fun _ => true⟩
def regs3 : List (Region Nat) := [r1, r3]

/-- Each store is glued on its own. -/
theorem flag_each_glued : G1 [r1] ∧ G1 [r3] := by
  constructor <;> intro r hr r' hr' k _ _ <;> simp at hr hr' <;> subst hr hr' <;> rfl

/-- The coherence precondition, checked pairwise where **both** sides cover the key, holds:
`ι12` and `ι23` are vacuous (`x2` uncovered) and `ι13` compares `x1 = 0` with `y3 = 0`. -/
def covered (k : Nat) : Bool := regs3.any (fun r => r.U k)
def valAt (k : Nat) : Int := ((regs3.find? (fun r => r.U k)).map (fun r => r.s k)).getD 0
theorem flag_pairwise_coherent :
    idents3.all (fun e => !(covered e.1 && covered e.2) || valAt e.1 == valAt e.2) = true := by decide

/-- **The flag is confirmed:** on the equivalence closure, `x3 ~ y3` (two distinct keys of store 3),
and store 3's region gives them different values, so (G1) modulo the closure fails. -/
theorem flag_closure :
    Clo idents3 3 4 ∧ ¬ G1mod (Clo idents3) regs3 := by
  have h34 : Clo idents3 3 4 :=
    Clo.bwd (y := 2) (by simp [idents3]) (Clo.bwd (y := 1) (by simp [idents3])
      (Clo.fwd (y := 4) (by simp [idents3]) (Clo.refl 4)))
  refine ⟨h34, fun h => ?_⟩
  have := h r3 (by simp [regs3]) r3 (by simp [regs3]) 3 4 h34 (by decide) (by decide)
  simp [r3] at this

/-- With binary `compose` (an injective `ι` from the composite of stores 1 and 2), the class
`{x1, x2}` can be identified with only one key of store 3, so this case does not arise; it arises
only when a multi-way composition is defined by pairwise identifications and their closure. The
closure check that is sufficient: coherence of **every** closure class that two covered keys share. -/
theorem flag_needs_closure_check :
    (∃ x y, Clo idents3 x y ∧ covered x = true ∧ covered y = true ∧ valAt x ≠ valAt y) := by
  refine ⟨3, 4, ?_, by decide, by decide, by decide⟩
  exact (flag_closure).1

end Flag

#print axioms txn_G1
#print axioms txn_G2
#print axioms txn_authority
#print axioms split_G1
#print axioms compose_G1
#print axioms flag_pairwise_coherent
#print axioms flag_closure
#print axioms flag_needs_closure_check

end Quintessence.Validation.PV5
