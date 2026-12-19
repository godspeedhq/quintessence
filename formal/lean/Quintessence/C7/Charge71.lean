import Quintessence.C43.Phase2.Framework
import Quintessence.C6.RunLen6

/-!
# C-7.1 Δ7-1 (R7-1, as revised by R17-C7 S3): the dense-position charge rule for `seq(pos)`
(FS-11.2), positions `1..n`, and its conservativity

Status: **Definition and theorems** (`foundations/candidates/C-7.1.md` §1 Δ7-1). This file replaces
`C7/Charge7.lean` (C-7 draft 1, positions `0..n−1`) for C-7.1; that file is kept unchanged as history.
Orchestrator decision (2026-12-19, R17-C7 S3): `Dense` is the permutation `1..n`, matching the
language's sequence encoding (C-5.6 Δ5 M-in, `WF_Seq`).

The decoder library and its charges are C-4.12 FS-11.2's, as modelled by `C43.P2.Dec`,
`C43.P2.Dec.run` and `C43.P2.Dec.charge` (FAITH row C-11.2-OUT). C-7 changes **no decoder
output** (`Dec.run` is reused unchanged) and one charge row:

> `seq(pos)` on `R`: if `Dense(pos, R)`, charge `‖R‖_u + |R| + 1`; otherwise the frozen charge
> `‖R‖_u + |R|·⌈log₂(|R| + 1)⌉ + 1`.

`Dense(pos, R)`: the multiset of `pos`-column values of the tuples of `R` (read as a set) is a
permutation of the `Int` values `1, 2, …, n`, where `n = |R|`.

## Results

* `decCharge7_le` — **conservativity of cost**: for every decoder (compositions included) and
  every input, the C-7 charge is at most the frozen charge.
* `decCharge7_eq_of_seqFree` — on every decoder with no `seq` combinator the charges are equal;
  `decCharge7_seq_not_dense` — on `seq` with a non-dense input they are equal.
* `decCharge7_seq_dense`, `decCharge7_seq_linear` — on a dense input the charge is
  `‖R‖_u + |R| + 1 ≤ 2·‖R‖_u + 1`, i.e. O(‖R‖_u).
* `dense_colDistinct`, `seq_run_dense` — a dense input passes `seq`'s distinctness test, so the
  decoder's output is a sequence, never `⊥_dec`: the cheap charge is never paid for a failure.
* `dense_mem`, `dense_range`, `dense_length` — what `Dense` means: every `1..n` occurs as a
  position, every position is in `1..n`, and there are exactly `n` positions.
* `dense_setext`, `decCharge7_seq_setext`, `decCharge7_seq_anti` — OBL-7.5 (R17-C7 N5): the new
  row reads `R` only as a set, and it is antitone in `u`.
* `denseB_iff` — the Boolean check used by the charge decides `Dense` exactly.

**Conservativity on the C-6 grade checks** (section `Cost`): the C6 model's coop and nc grade
checks with the decoder charge replaced by `decCharge7` (`evCharges7`, `rec7`, `gradeCoop7`,
`gradeCoop7L`, `gradeNc7`, `gradeNc7L`).
* `evCharges7_rel` — per event, `work_H`, `wbits_H`, `space_H`, `wit_H` and the allowance are
  equal, and `obs_H` is at most C-6's.
* `gradeCoop7_of_gradeCoop6`, `gradeCoop7L_of_gradeCoop6L`, `gradeNc7_of_gradeNc6`,
  `gradeNc7L_of_gradeNc6L` — **every grade check that passes on C-6 passes on C-7** (same
  reference, same constants `c`, `g`, `cw`, same run).
* `gradeCoop7_eq_of_seqFree`, `gradeNc7_eq_of_seqFree` — for a template none of whose observer
  decoders contains `seq`, the C-7 and C-6 checks are **equal**.

What is **not** modelled: the RAM cost of the check itself (an `n`-slot direct-address pass,
argued O(‖R‖_u) in C-7.1 Δ7-1 [IA]); renaming invariance of the new row (argued [IA]: the test reads
only `Int` values of one column and the size of `R`); FS-12.9's μ = am checks (the C6 model has
none; C-7.1 L-147).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.C71

open Quintessence.C43 (Val dedup cellsT)
open Quintessence.C43.P2 (Dec DV cellsR clog2 colDistinct)

/-- The `pos`-column values of `R`, read as a set of tuples (`dedup`). -/
def posCol (pos : Nat) (R : List (List Val)) : List Val :=
  (dedup R).map (fun t => t.getD pos .bot)

/-- The `Int` values `1, 2, …, n`. -/
def denseRange (n : Nat) : List Val :=
  (List.range n).map (fun (k : Nat) => Val.int (Int.ofNat (k + 1)))

/-- **`Dense(pos, R)`** [Def, C-7.1 Δ7-1]: the position column of `R` is a permutation of
`1..n`, where `n = |R|` (as a set). -/
def Dense (pos : Nat) (R : List (List Val)) : Prop :=
  (posCol pos R).Perm (denseRange (dedup R).length)

/-- The Boolean test used by the charge rule. -/
def denseB (pos : Nat) (R : List (List Val)) : Bool :=
  (posCol pos R).isPerm (denseRange (dedup R).length)

theorem denseB_iff (pos : Nat) (R : List (List Val)) : denseB pos R = true ↔ Dense pos R := by
  unfold denseB Dense
  exact List.isPerm_iff

/-- **The C-7 decoder charge** (FS-11.2 as amended by C-7 Δ7-1). Every row other than `seq` on
a relation is the frozen row (`Dec.charge`); composition is charged as in FS-11.2. -/
def decCharge7 (u : Nat) : Dec → DV → Nat
  | .seq pos, .rel R =>
    if denseB pos R then cellsR u R + (dedup R).length + 1
    else Dec.charge u (.seq pos) (.rel R)
  | .comp d2 d1, x => decCharge7 u d1 x + decCharge7 u d2 (d1.run x)
  | d, x => Dec.charge u d x

/-- A decoder that contains no `seq` combinator. -/
def SeqFree : Dec → Bool
  | .seq _ => false
  | .comp d2 d1 => SeqFree d2 && SeqFree d1
  | _ => true

theorem clog2_succ_pos {n : Nat} (h : 1 ≤ n) : 1 ≤ clog2 (n + 1) := by
  unfold clog2
  split
  · omega
  · omega

theorem le_mul_clog2 (n : Nat) : n ≤ n * clog2 (n + 1) := by
  cases n with
  | zero => simp
  | succ m => exact Nat.le_mul_of_pos_right _ (clog2_succ_pos (by omega))

/-- On `seq` with a dense input: the new charge. -/
theorem decCharge7_seq_dense {u pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    decCharge7 u (.seq pos) (.rel R) = cellsR u R + (dedup R).length + 1 := by
  have hb : denseB pos R = true := (denseB_iff pos R).2 h
  simp [decCharge7, hb]

/-- On `seq` with a non-dense input: the frozen charge. -/
theorem decCharge7_seq_not_dense {u pos : Nat} {R : List (List Val)} (h : ¬ Dense pos R) :
    decCharge7 u (.seq pos) (.rel R) = Dec.charge u (.seq pos) (.rel R) := by
  have hb : denseB pos R = false := by
    cases hd : denseB pos R with
    | false => rfl
    | true => exact absurd ((denseB_iff pos R).1 hd) h
  simp [decCharge7, hb]

/-- **Conservativity of cost (C-7 Δ7-1)**: the C-7 charge never exceeds the frozen charge, for
every decoder (compositions included) and every input. -/
theorem decCharge7_le (u : Nat) : ∀ (d : Dec) (x : DV), decCharge7 u d x ≤ Dec.charge u d x := by
  intro d
  induction d with
  | seq pos =>
    intro x
    cases x with
    | rel R =>
      simp only [decCharge7]
      split
      · simp only [Dec.charge]
        have := le_mul_clog2 (dedup R).length
        omega
      · exact Nat.le_refl _
    | rels Rs => simp [decCharge7]
    | out o => simp [decCharge7]
  | comp d2 d1 ih2 ih1 =>
    intro x
    simp only [decCharge7, Dec.charge]
    exact Nat.add_le_add (ih1 x) (ih2 _)
  | unit => intro x; simp [decCharge7]
  | out k => intro x; simp [decCharge7]
  | set => intro x; cases x <;> simp [decCharge7]
  | proj i => intro x; cases x <;> simp [decCharge7]
  | single => intro x; cases x <;> simp [decCharge7]
  | bool => intro x; simp [decCharge7]
  | sort c => intro x; cases x <;> simp [decCharge7]
  | nestMap ks => intro x; cases x <;> simp [decCharge7]
  | nestSet ks => intro x; cases x <;> simp [decCharge7]

/-- On a decoder with no `seq`, the C-7 charge **equals** the frozen charge. -/
theorem decCharge7_eq_of_seqFree (u : Nat) :
    ∀ (d : Dec), SeqFree d = true → ∀ x, decCharge7 u d x = Dec.charge u d x := by
  intro d
  induction d with
  | seq pos => intro h; simp [SeqFree] at h
  | comp d2 d1 ih2 ih1 =>
    intro h x
    simp only [SeqFree, Bool.and_eq_true] at h
    simp only [decCharge7, Dec.charge, ih1 h.2 x, ih2 h.1 _]
  | unit => intro _ x; simp [decCharge7]
  | out k => intro _ x; simp [decCharge7]
  | set => intro _ x; cases x <;> simp [decCharge7]
  | proj i => intro _ x; cases x <;> simp [decCharge7]
  | single => intro _ x; cases x <;> simp [decCharge7]
  | bool => intro _ x; simp [decCharge7]
  | sort c => intro _ x; cases x <;> simp [decCharge7]
  | nestMap ks => intro _ x; cases x <;> simp [decCharge7]
  | nestSet ks => intro _ x; cases x <;> simp [decCharge7]

theorem length_le_sum_cellsT (u : Nat) : ∀ (l : List (List Val)), l.length ≤ (l.map (cellsT u)).sum
  | [] => by simp
  | t :: l => by
    have ih := length_le_sum_cellsT u l
    simp only [List.length_cons, List.map_cons, List.sum_cons, cellsT]
    omega

/-- `|R| ≤ ‖R‖_u`: every tuple has at least one cell. -/
theorem length_le_cellsR (u : Nat) (R : List (List Val)) : (dedup R).length ≤ cellsR u R :=
  length_le_sum_cellsT u (dedup R)

/-- **O(‖R‖_u)** on a dense input: `decCharge7 ≤ 2·‖R‖_u + 1`. -/
theorem decCharge7_seq_linear {u pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    decCharge7 u (.seq pos) (.rel R) ≤ 2 * cellsR u R + 1 := by
  rw [decCharge7_seq_dense h]
  have := length_le_cellsR u R
  omega

theorem denseRange_nodup (n : Nat) : (denseRange n).Nodup := by
  unfold denseRange
  refine List.Pairwise.map _ ?_ List.nodup_range
  intro a b hab he
  simp only [Val.int.injEq, Int.ofNat.injEq] at he
  exact hab (by omega)

/-- A dense input passes `seq`'s distinctness test. -/
theorem dense_colDistinct {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    colDistinct pos (dedup R) = true := by
  have hn : (posCol pos R).Nodup := h.nodup_iff.2 (denseRange_nodup _)
  unfold colDistinct
  exact decide_eq_true hn

/-- On a dense input, `seq(pos)` outputs a sequence (never `⊥_dec`). -/
theorem seq_run_dense {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    (Dec.seq pos).run (.rel R) =
      .out (.seq (((dedup R).mergeSort (fun a b => decide (Quintessence.C43.P2.intKey pos a ≤
        Quintessence.C43.P2.intKey pos b))).map (Quintessence.C43.P2.dropCol pos))) := by
  simp only [Dec.run, dense_colDistinct h, ite_true]

/-- Meaning of `Dense`: every position `1..n` occurs. -/
theorem dense_mem {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    ∀ k : Nat, k < (dedup R).length → Val.int (Int.ofNat (k + 1)) ∈ posCol pos R := by
  intro k hk
  refine h.mem_iff.2 ?_
  unfold denseRange
  exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩

/-- Meaning of `Dense`: every position is an `Int` in `1..n`. -/
theorem dense_range {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    ∀ v ∈ posCol pos R, ∃ k : Nat, k < (dedup R).length ∧ v = Val.int (Int.ofNat (k + 1)) := by
  intro v hv
  have := h.mem_iff.1 hv
  unfold denseRange at this
  obtain ⟨k, hk, he⟩ := List.mem_map.1 this
  exact ⟨k, List.mem_range.1 hk, he.symm⟩

/-- Meaning of `Dense`: there are exactly `n` positions. -/
theorem dense_length {pos : Nat} {R : List (List Val)} (h : Dense pos R) :
    (posCol pos R).length = (dedup R).length := by
  rw [h.length_eq]
  simp [denseRange]

/-! ## Vectors (concrete instances, by `decide`) -/

/-- Positions `2, 1`: dense, charged `‖R‖_u + 2 + 1`. -/
example : denseB 0 [[.int 2, .int 20], [.int 1, .int 10]] = true := by decide

/-- Positions `1, 3`: not dense (a gap), so the frozen charge applies. -/
example : denseB 0 [[.int 1, .int 10], [.int 3, .int 20]] = false := by decide

/-- Positions `0, 1`: not dense (does not start at 1; the C-7 draft-1 convention). -/
example : denseB 0 [[.int 0, .int 10], [.int 1, .int 20]] = false := by decide

/-- An M-in encoded sequence `[a, b, c]` (positions `1..3`, C-5.6 Δ5) is dense. -/
example : denseB 0 [[.int 1, .int 7], [.int 2, .int 8], [.int 3, .int 9]] = true := by decide

/-- A non-`Int` position: not dense. -/
example : denseB 0 [[.bool false, .int 10]] = false := by decide


/-- A dense input of 3 tuples is charged strictly less than under the frozen row. -/
example : decCharge7 64 (.seq 0) (.rel [[.int 1], [.int 2], [.int 3]]) <
    Dec.charge 64 (.seq 0) (.rel [[.int 1], [.int 2], [.int 3]]) := by decide

/-! ## OBL-7.5 (R17-C7 N5): set-extensionality and antitonicity of the new row -/

open Quintessence.C43 (SetEq dedup_perm cellsV)

theorem posCol_perm {pos : Nat} {R R' : List (List Val)} (h : SetEq R R') :
    (posCol pos R).Perm (posCol pos R') :=
  (dedup_perm h).map _

theorem dedup_length_setext {R R' : List (List Val)} (h : SetEq R R') :
    (dedup R).length = (dedup R').length :=
  (dedup_perm h).length_eq

theorem cellsR_setext (u : Nat) {R R' : List (List Val)} (h : SetEq R R') :
    cellsR u R = cellsR u R' := by
  unfold cellsR
  exact ((dedup_perm h).map _).sum_nat

/-- `Dense` reads `R` only as a set. -/
theorem dense_setext {pos : Nat} {R R' : List (List Val)} (h : SetEq R R') :
    Dense pos R ↔ Dense pos R' := by
  unfold Dense
  rw [dedup_length_setext h]
  constructor
  · intro hd; exact (posCol_perm h).symm.trans hd
  · intro hd; exact (posCol_perm h).trans hd

/-- **Set-extensionality of the `seq` row** (OBL-7.5). -/
theorem decCharge7_seq_setext (u pos : Nat) {R R' : List (List Val)} (h : SetEq R R') :
    decCharge7 u (.seq pos) (.rel R) = decCharge7 u (.seq pos) (.rel R') := by
  by_cases hd : Dense pos R
  · rw [decCharge7_seq_dense hd, decCharge7_seq_dense ((dense_setext h).1 hd), cellsR_setext u h,
      dedup_length_setext h]
  · rw [decCharge7_seq_not_dense hd, decCharge7_seq_not_dense (fun h' => hd ((dense_setext h).2 h'))]
    simp only [Dec.charge, cellsR_setext u h, dedup_length_setext h]

theorem cellsV_anti71 {u u' : Nat} (hu : 1 ≤ u) (h : u ≤ u') (v : Val) : cellsV u' v ≤ cellsV u v := by
  cases v <;> simp only [cellsV] <;> try exact Nat.le_refl _
  all_goals exact Nat.add_le_add_left (Nat.div_le_div_left h (by omega)) 1

theorem sum_cellsV_anti71 {u u' : Nat} (hu : 1 ≤ u) (h : u ≤ u') :
    ∀ vs : List Val, (vs.map (cellsV u')).sum ≤ (vs.map (cellsV u)).sum
  | [] => by simp
  | v :: vs => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (cellsV_anti71 hu h v) (sum_cellsV_anti71 hu h vs)

theorem sum_cellsT_anti71 {u u' : Nat} (hu : 1 ≤ u) (h : u ≤ u') :
    ∀ l : List (List Val), (l.map (cellsT u')).sum ≤ (l.map (cellsT u)).sum
  | [] => by simp
  | t :: l => by
    simp only [List.map_cons, List.sum_cons, cellsT]
    exact Nat.add_le_add (Nat.add_le_add_left (sum_cellsV_anti71 hu h t) 1) (sum_cellsT_anti71 hu h l)

theorem cellsR_anti71 {u u' : Nat} (hu : 1 ≤ u) (h : u ≤ u') (R : List (List Val)) :
    cellsR u' R ≤ cellsR u R :=
  sum_cellsT_anti71 hu h (dedup R)

/-- **Antitonicity in `u` of the `seq` row** (OBL-7.5). -/
theorem decCharge7_seq_anti {u u' : Nat} (hu : 1 ≤ u) (h : u ≤ u') (pos : Nat) (R : List (List Val)) :
    decCharge7 u' (.seq pos) (.rel R) ≤ decCharge7 u (.seq pos) (.rel R) := by
  have hc := cellsR_anti71 hu h R
  by_cases hd : Dense pos R
  · rw [decCharge7_seq_dense hd, decCharge7_seq_dense hd]
    exact Nat.add_le_add_right (Nat.add_le_add_right hc _) _
  · rw [decCharge7_seq_not_dense hd, decCharge7_seq_not_dense hd]
    simp only [Dec.charge]
    exact Nat.add_le_add_right (Nat.add_le_add_right hc _) _

/-! ## Conservativity on the C6 model's grade checks -/

section Cost

open Quintessence.C43 (Val Srt Str Ref Struct dedup cellsT cellsV SELF)
open Quintessence.C5
open Quintessence.C6
open Quintessence.C6.Coop
open Quintessence.C5.Coop
open Quintessence.C45Cost (SStep SArg SRun RefModel StepCharge HCharge wRep wH prefMax argVals zf0 witH)

variable (H : Str → Str)

/-- `evCharges6` (C6 `Coop6.lean`) with the observer's decoder charged by `decCharge7`. -/
def evCharges7 (K : CoopT6) (u : Nat) (σ : State Formula6 Query6) (s : SStep) : HCharge × Nat × Nat :=
  let a := argVals s
  match K.tau s.op with
  | some o =>
    let w := K.WK σ s.op a
    (⟨workH6 u H false σ K.p o (K.inp s.op a) w zf0, wbitsH6 u H σ K.p o (K.inp s.op a) w zf0,
      spaceH6 u K.VK (coopStep6 H K σ s).1.F, witH u w⟩, 0, inAllow u (K.inp s.op a))
  | none =>
    match K.obsQ s.op with
    | some (q, d) =>
      (⟨0, 0, 0, 0⟩,
        obsH6 u H q (progS σ.F K.VK) (K.inp s.op a)
          (decCharge7 u d (.rel ((L6K H).evalQ q (progS σ.F K.VK) ⟨K.inp s.op a, [], [], .prin 0, none⟩))),
        inAllow u (K.inp s.op a))
    | none => (⟨0, 0, 0, 0⟩, 0, 0)

/-- `rec6` with `evCharges7`. -/
def rec7 (K : CoopT6) (u : Nat) (e : (State Formula6 Query6 × SStep) × (Nat × (StepCharge × Nat))) : EvRec5 :=
  let c := evCharges7 H K u e.1.1 e.1.2
  ⟨(K.tau e.1.2.op).isNone, c.1, c.2.1, c.2.2, spaceH6 u K.VK (coopStep6 H K e.1.1 e.1.2).1.F, e.2.2.1,
    min e.2.1 e.2.2.2⟩

def coopRecords7 (R : RefModel) (K : CoopT6) (cw : Nat) (ρ : SRun) : List EvRec5 :=
  (Z6 H R K ρ).map (rec7 H K (wH cw (wRep R (induced6 H K K.σ₀ ρ))))

/-- **FS-12.9 (μ = wc, χ = coop) under C-7.1's decoder charges.** -/
def gradeCoop7 (R : RefModel) (K : CoopT6) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  (induced6 H K K.σ₀ ρ).length == ρ.length && (coopRecords7 H R K cw ρ).all (recOK5 c g)

/-- With Fix 99's length test. -/
def gradeCoop7L (R : RefModel) (K : CoopT6) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  RunLenOK R (induced6 H K K.σ₀ ρ) && gradeCoop7 H R K cw c g ρ

def ncRecords7 (R : RefModel) (K : NcT6) (cw : Nat) (evs : List NcEv) : List EvRec5 :=
  let ρh := ncInduced6 H K K.σ₀ evs
  let w := wRep R ρh
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (ncSizes6 H K K.σ₀ evs)
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  (ncHon6 H K K.σ₀ 0 evs).map (fun x =>
    rec7 H K.toCoopT6 (wH cw w) ((x.1, x.2.1), (nH.getD x.2.2 0, (rs.getD x.2.2 ⟨0, 0, 0, 0⟩, nR.getD x.2.2 0))))

/-- **FS-12.9 (μ = wc, χ = nc) under C-7.1's decoder charges.** -/
def gradeNc7 (R : RefModel) (K : NcT6) (cw c : Nat) (g : Nat → Nat) (evs : List NcEv) : Bool :=
  (ncRecords7 H R K cw evs).all (recOK5 c g)

def gradeNc7L (R : RefModel) (K : NcT6) (cw c : Nat) (g : Nat → Nat) (evs : List NcEv) : Bool :=
  RunLenOK R (ncInduced6 H K K.σ₀ evs) && gradeNc7 H R K cw c g evs

/-- Per event: equal host charges and allowance; `obs_H` at most C-6's. -/
theorem evCharges7_rel (K : CoopT6) (u : Nat) (σ : State Formula6 Query6) (s : SStep) :
    (evCharges7 H K u σ s).1 = (evCharges6 H K u σ s).1 ∧
    (evCharges7 H K u σ s).2.2 = (evCharges6 H K u σ s).2.2 ∧
    (evCharges7 H K u σ s).2.1 ≤ (evCharges6 H K u σ s).2.1 := by
  unfold evCharges7 evCharges6
  cases h : K.tau s.op with
  | some o => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | none =>
    cases h' : K.obsQ s.op with
    | none => exact ⟨rfl, rfl, Nat.le_refl _⟩
    | some qd =>
      obtain ⟨q, d⟩ := qd
      refine ⟨rfl, rfl, ?_⟩
      exact Nat.add_le_add_left (decCharge7_le u d _) _

/-- `recOK5` is antitone in the observer charge. -/
theorem recOK5_mono_obs {c : Nat} {g : Nat → Nat} {e e' : EvRec5} (hi : e'.isObs = e.isObs)
    (hh : e'.h = e.h) (ho : e'.obs ≤ e.obs) (hca : e'.ca = e.ca) (hs : e'.osp = e.osp)
    (hr : e'.r = e.r) (hn : e'.n = e.n) (h : recOK5 c g e = true) : recOK5 c g e' = true := by
  unfold recOK5 at *
  rw [hi, hh, hca, hs, hr, hn]
  by_cases hobs : e.isObs = true
  · rw [if_pos hobs] at h ⊢
    simp only [decide_eq_true_eq] at h ⊢
    exact ⟨Nat.le_trans ho h.1, h.2⟩
  · rw [if_neg hobs] at h ⊢
    exact h

theorem recOK5_rec7 {c : Nat} {g : Nat → Nat} (K : CoopT6) (u : Nat)
    (e : (State Formula6 Query6 × SStep) × (Nat × (StepCharge × Nat)))
    (h : recOK5 c g (rec6 H K u e) = true) : recOK5 c g (rec7 H K u e) = true := by
  obtain ⟨h1, h2, h3⟩ := evCharges7_rel H K u e.1.1 e.1.2
  exact recOK5_mono_obs (e := rec6 H K u e) (e' := rec7 H K u e) rfl h1 h3 h2 rfl rfl rfl h

/-- **Conservativity (coop)**: a grade check that passes on C-6 passes on C-7. -/
theorem gradeCoop7_of_gradeCoop6 {R : RefModel} {K : CoopT6} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeCoop6 H R K cw c g ρ = true) : gradeCoop7 H R K cw c g ρ = true := by
  simp only [gradeCoop6, gradeCoop7, coopRecords6, coopRecords7, Bool.and_eq_true,
    List.all_eq_true, List.mem_map] at h ⊢
  refine ⟨h.1, ?_⟩
  intro x hx
  obtain ⟨e, he, rfl⟩ := hx
  exact recOK5_rec7 H K _ e (h.2 _ ⟨e, he, rfl⟩)

theorem gradeCoop7L_of_gradeCoop6L {R : RefModel} {K : CoopT6} {cw c : Nat} {g : Nat → Nat}
    {ρ : SRun} (h : gradeCoop6L H R K cw c g ρ = true) : gradeCoop7L H R K cw c g ρ = true := by
  simp only [gradeCoop6L, gradeCoop7L, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, gradeCoop7_of_gradeCoop6 H h.2⟩

/-- **Conservativity (nc)**: a grade check that passes on C-6 passes on C-7. -/
theorem gradeNc7_of_gradeNc6 {R : RefModel} {K : NcT6} {cw c : Nat} {g : Nat → Nat}
    {evs : List NcEv} (h : gradeNc6 H R K cw c g evs = true) : gradeNc7 H R K cw c g evs = true := by
  simp only [gradeNc6, gradeNc7, ncRecords6, ncRecords7, List.all_eq_true, List.mem_map] at h ⊢
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact recOK5_rec7 H _ _ _ (h _ ⟨y, hy, rfl⟩)

theorem gradeNc7L_of_gradeNc6L {R : RefModel} {K : NcT6} {cw c : Nat} {g : Nat → Nat}
    {evs : List NcEv} (h : gradeNc6L H R K cw c g evs = true) : gradeNc7L H R K cw c g evs = true := by
  simp only [gradeNc6L, gradeNc7L, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, gradeNc7_of_gradeNc6 H h.2⟩

/-- Every observer decoder of `K` is `seq`-free. -/
def ObsSeqFree (K : CoopT6) : Prop :=
  ∀ op q d, K.obsQ op = some (q, d) → SeqFree d = true

theorem evCharges7_eq_of_seqFree {K : CoopT6} (hK : ObsSeqFree K) (u : Nat)
    (σ : State Formula6 Query6) (s : SStep) : evCharges7 H K u σ s = evCharges6 H K u σ s := by
  unfold evCharges7 evCharges6
  cases h : K.tau s.op with
  | some o => rfl
  | none =>
    cases h' : K.obsQ s.op with
    | none => rfl
    | some qd =>
      obtain ⟨q, d⟩ := qd
      simp only [decCharge7_eq_of_seqFree u d (hK _ _ _ h')]

theorem rec7_eq_of_seqFree {K : CoopT6} (hK : ObsSeqFree K) : rec7 H K = rec6 H K := by
  funext u e
  simp only [rec7, rec6, evCharges7_eq_of_seqFree H hK]

/-- On a template whose observer decoders contain no `seq`, C-7's coop check **is** C-6's. -/
theorem gradeCoop7_eq_of_seqFree {R : RefModel} {K : CoopT6} (hK : ObsSeqFree K) (cw c : Nat)
    (g : Nat → Nat) (ρ : SRun) : gradeCoop7 H R K cw c g ρ = gradeCoop6 H R K cw c g ρ := by
  simp only [gradeCoop7, gradeCoop6, coopRecords7, coopRecords6, rec7_eq_of_seqFree H hK]

/-- On a template whose observer decoders contain no `seq`, C-7's nc check **is** C-6's. -/
theorem gradeNc7_eq_of_seqFree {R : RefModel} {K : NcT6} (hK : ObsSeqFree K.toCoopT6) (cw c : Nat)
    (g : Nat → Nat) (evs : List NcEv) : gradeNc7 H R K cw c g evs = gradeNc6 H R K cw c g evs := by
  simp only [gradeNc7, gradeNc6, ncRecords7, ncRecords6, rec7_eq_of_seqFree H hK]

end Cost

end Quintessence.C71

/-! ## Axiom audit (each within `[propext, Classical.choice, Quot.sound]` or fewer) -/

#print axioms Quintessence.C71.denseB_iff
#print axioms Quintessence.C71.decCharge7_le
#print axioms Quintessence.C71.decCharge7_eq_of_seqFree
#print axioms Quintessence.C71.decCharge7_seq_dense
#print axioms Quintessence.C71.decCharge7_seq_not_dense
#print axioms Quintessence.C71.decCharge7_seq_linear
#print axioms Quintessence.C71.length_le_cellsR
#print axioms Quintessence.C71.dense_colDistinct
#print axioms Quintessence.C71.seq_run_dense
#print axioms Quintessence.C71.dense_mem
#print axioms Quintessence.C71.dense_range
#print axioms Quintessence.C71.dense_length
#print axioms Quintessence.C71.evCharges7_rel
#print axioms Quintessence.C71.recOK5_mono_obs
#print axioms Quintessence.C71.recOK5_rec7
#print axioms Quintessence.C71.gradeCoop7_of_gradeCoop6
#print axioms Quintessence.C71.gradeCoop7L_of_gradeCoop6L
#print axioms Quintessence.C71.gradeNc7_of_gradeNc6
#print axioms Quintessence.C71.gradeNc7L_of_gradeNc6L
#print axioms Quintessence.C71.evCharges7_eq_of_seqFree
#print axioms Quintessence.C71.rec7_eq_of_seqFree
#print axioms Quintessence.C71.gradeCoop7_eq_of_seqFree
#print axioms Quintessence.C71.gradeNc7_eq_of_seqFree
#print axioms Quintessence.C71.dense_setext
#print axioms Quintessence.C71.decCharge7_seq_setext
#print axioms Quintessence.C71.cellsR_setext
#print axioms Quintessence.C71.cellsR_anti71
#print axioms Quintessence.C71.decCharge7_seq_anti
