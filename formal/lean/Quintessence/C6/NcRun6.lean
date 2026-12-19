import Quintessence.C6.Coop6KMap

/-!
# C-6 M6-5 (2/2), Δ-K3 / C6-K3: the non-cooperative run class χ = nc on Core6

Status: **encoding machine-checked; negative half proved; positive half open.** Spec:
`foundations/candidates/C-6.3.md` (draft 3; Δ-K3 unchanged from C-6.2: "every grade claim states
its χ … χ = nc encoded before freeze", freeze obligation C6-K3), FS-12.9 "Run classes (χ)",
FS-12.12 "Host run", "Induced S-run" (C-4.12 text, C-5.6 amendments).

**Encoding.**
* `NcEv` — one event of a host run: an **attempted commit** by any principal (`Commit5`: any
  invocation with any arguments, witnesses and allocator choice `zf`, or any meta-commit batch with
  any mint list `M`), or an **honest event** (an honest invocation `τ(o)[θ]` on `in(ā)` with witness
  `W_K(θ, F, ā)` by `p_K`, or an honest observer call), given as an S-step.
* `NcT6` — a coop template plus `rz` (FS-12.12's map from admitted commits to S-steps; `none` is
  `stutter`).
* `ncStep6` — one event on Core6 (`invoke`/`metaCommitP` of `L6 H E₆^{64}`): the post-state and the
  induced step it contributes, if any. A failed attempted commit leaves the state unchanged and
  contributes nothing; an admitted one contributes `rz(σ, κ)`; an honest event contributes its own
  S-step when it is admitted, fails with a label in `⋃λ ∪ Λ_w`, or is an observer call (for a
  template satisfying A2's τ-clause, `rz(σ, τ(o)(ā)) = (o, ā)`, e.g. `KM.rz_tau5`).
* `ncInduced6` (ρ̂), `ncHon6` (the honest events that induce a step, with their state and induced
  index t̂), `ncSizes6` (`size(α(θ, σ̂_{t′}))` after each event realising an induced step),
  `ncRecords6` (`w = w_{ρ̂}` of the whole host run, R runs ρ̂, `n = min(n^H, n^R)`),
  **`gradeNc6`** — FS-12.9 (μ = wc, χ = nc): every honest event with an induced step satisfies C-5's
  per-record check `recOK5` (Δ7 allowance, A6-w, observer `space_H`). Honest events with no induced
  step are excluded (FS-12.9 "Events with no induced step"); non-honest commits are not charged.
  The relevant host runs of a frozen template are **every** event list from σ₀ (`Runs_frozen`
  admits every commit of every principal).

**Results.**
* `ncInduced6_coop`, `ncHon6_coop`, `ncSizes6_coop`, **`coop_rec_mem_nc`** — a coop run is an nc host
  run (honest events only), and every coop record is an nc record of it.
* **`slowfail_grade_false_nc6`** (MC-T22(c-nc) on Core6), `slowfail_large_N_nc6`,
  `slowfail_instance_nc6` — the negative grade transfers from coop to nc.
* `kmap_grade_nc6` (MC-T22(a-nc)) is **not proved** here; see `RECHECK6.md` (C6-K3, U-17).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup cellsT cellsV SELF)
open Quintessence.C5
open Quintessence.C5.Coop
open Quintessence.C45Cost (SStep SArg SRun RefModel StepCharge HCharge wRep wH prefMax argVals zf0)

/-- One event of an nc host run. -/
inductive NcEv where
  | commit (κ : Commit5 Formula6 Query6) (zf : Nat × List Val → Nat) (M : List Nat)
  | honest (s : SStep)

/-- An nc template on Core6: the coop data plus FS-12.12's `rz`. -/
structure NcT6 extends CoopT6 where
  rz : State Formula6 Query6 → Commit5 Formula6 Query6 → Option SStep

section Nc
variable (H : Str → Str)

/-- One host-run event on Core6: post-state and the induced step it contributes. -/
def ncStep6 (K : NcT6) (σ : State Formula6 Query6) : NcEv → State Formula6 Query6 × Option SStep
  | .commit (.inv p o args w) zf _ =>
    match invoke (L6K H) σ p o args w zf with
    | .ok σ' _ _ => (σ', K.rz σ (.inv p o args w))
    | _ => (σ, none)
  | .commit (.mc p ops) _ M =>
    match metaCommitP (L6K H) σ p ops M with
    | .ok σ' _ => (σ', K.rz σ (.mc p ops))
    | _ => (σ, none)
  | .honest s =>
    let r := coopStep6 H K.toCoopT6 σ s
    (r.1, if r.2 then some s else none)

/-- The induced S-run ρ̂ of a host run. -/
def ncInduced6 (K : NcT6) : State Formula6 Query6 → List NcEv → SRun
  | _, [] => []
  | σ, e :: es => (ncStep6 H K σ e).2.toList ++ ncInduced6 K (ncStep6 H K σ e).1 es

/-- The honest events that induce a step: state before the event, the step, its induced index t̂. -/
def ncHon6 (K : NcT6) : State Formula6 Query6 → Nat → List NcEv → List (State Formula6 Query6 × SStep × Nat)
  | _, _, [] => []
  | σ, i, e :: es =>
    let r := ncStep6 H K σ e
    let rest := ncHon6 K r.1 (i + r.2.toList.length) es
    match e, r.2 with
    | .honest s, some _ => (σ, s, i) :: rest
    | _, _ => rest

/-- `size(α(θ, σ̂_{t′}))` after each event realising an induced step. -/
def ncSizes6 (K : NcT6) : State Formula6 Query6 → List NcEv → List Nat
  | _, [] => []
  | σ, e :: es =>
    (if (ncStep6 H K σ e).2.isSome then [K.aSize (ncStep6 H K σ e).1] else []) ++ ncSizes6 K (ncStep6 H K σ e).1 es

/-- The records of the honest events of an nc host run (FS-12.9 χ = nc, FS-12.3 `w = w_{ρ̂}`,
FS-12.4 `n = min(n^H, n^R)`). -/
def ncRecords6 (R : RefModel) (K : NcT6) (cw : Nat) (evs : List NcEv) : List EvRec5 :=
  let ρh := ncInduced6 H K K.σ₀ evs
  let w := wRep R ρh
  let rs := R.exec w ρh
  let nH := prefMax (K.aSize K.σ₀) (ncSizes6 H K K.σ₀ evs)
  let nR := prefMax 0 (rs.map StepCharge.absSize)
  (ncHon6 H K K.σ₀ 0 evs).map (fun x =>
    rec6 H K.toCoopT6 (wH cw w) ((x.1, x.2.1), (nH.getD x.2.2 0, (rs.getD x.2.2 ⟨0, 0, 0, 0⟩, nR.getD x.2.2 0))))

/-- **FS-12.9 (μ = wc, χ = nc) on Core6** for one host run. -/
def gradeNc6 (R : RefModel) (K : NcT6) (cw c : Nat) (g : Nat → Nat) (evs : List NcEv) : Bool :=
  (ncRecords6 H R K cw evs).all (recOK5 c g)

/-! ## A coop run is an nc host run -/

theorem ncStep6_honest (K : NcT6) (σ : State Formula6 Query6) (s : SStep) :
    ncStep6 H K σ (.honest s) = ((coopStep6 H K.toCoopT6 σ s).1,
      if (coopStep6 H K.toCoopT6 σ s).2 then some s else none) := rfl

theorem ncInduced6_coop (K : NcT6) : ∀ (ρ : SRun) (σ : State Formula6 Query6),
    ncInduced6 H K σ (ρ.map .honest) = induced6 H K.toCoopT6 σ ρ
  | [], _ => rfl
  | s :: ρ, σ => by
    simp only [List.map_cons, ncInduced6, ncStep6_honest, induced6, ncInduced6_coop K ρ]
    cases (coopStep6 H K.toCoopT6 σ s).2 <;> rfl

theorem induced6_length_le (K : CoopT6) : ∀ (ρ : SRun) (σ : State Formula6 Query6),
    (induced6 H K σ ρ).length ≤ ρ.length
  | [], _ => Nat.le_refl _
  | s :: ρ, σ => by
    simp only [induced6, List.length_append, List.length_cons]
    have := induced6_length_le K ρ (coopStep6 H K σ s).1
    split <;> simp <;> omega

/-- If every event of a coop run induces a step, the first one does. -/
theorem induced6_cons_full {K : CoopT6} {σ : State Formula6 Query6} {s : SStep} {ρ : SRun}
    (h : induced6 H K σ (s :: ρ) = s :: ρ) :
    (coopStep6 H K σ s).2 = true ∧ induced6 H K (coopStep6 H K σ s).1 ρ = ρ := by
  simp only [induced6] at h
  cases hb : (coopStep6 H K σ s).2
  · rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
    have := induced6_length_le H K ρ (coopStep6 H K σ s).1
    rw [h] at this; simp at this; omega
  · rw [hb] at h
    simp only [↓reduceIte, List.singleton_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩

theorem ncHon6_coop (K : NcT6) : ∀ (ρ : SRun) (σ : State Formula6 Query6) (i : Nat),
    induced6 H K.toCoopT6 σ ρ = ρ →
    ncHon6 H K σ i (ρ.map .honest) =
      (((coopStates6 H K.toCoopT6 σ ρ).zip ρ).zipIdx).map (fun x => (x.1.1, x.1.2, i + x.2))
  | [], _, _, _ => rfl
  | s :: ρ, σ, i, h => by
    obtain ⟨hb, hr⟩ := induced6_cons_full H h
    simp only [List.map_cons, ncHon6, ncStep6_honest, hb, ↓reduceIte, Option.toList_some, List.length_singleton,
      coopStates6, List.zip_cons_cons, List.zipIdx_cons, Nat.add_zero]
    rw [ncHon6_coop K ρ _ (i + 1) hr]
    congr 1
    rw [List.zipIdx_succ, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    omega

theorem ncSizes6_coop (K : NcT6) : ∀ (ρ : SRun) (σ : State Formula6 Query6),
    induced6 H K.toCoopT6 σ ρ = ρ →
    ncSizes6 H K σ (ρ.map .honest) =
      ((coopStates6 H K.toCoopT6 σ ρ).zip ρ).map (fun e => K.aSize (coopStep6 H K.toCoopT6 e.1 e.2).1)
  | [], _, _ => rfl
  | s :: ρ, σ, h => by
    obtain ⟨hb, hr⟩ := induced6_cons_full H h
    simp only [List.map_cons, ncSizes6, ncStep6_honest, hb, ↓reduceIte, Option.isSome_some,
      coopStates6, List.zip_cons_cons, List.singleton_append]
    rw [ncSizes6_coop K ρ _ hr]

/-- **Every coop record is an nc record** of the same run viewed as an nc host run (honest events
only), when every event induces a step. -/
theorem coop_rec_mem_nc {R : RefModel} {K : NcT6} {cw : Nat} {ρ : SRun}
    (hfull : induced6 H K.toCoopT6 K.σ₀ ρ = ρ) {e : EvRec5}
    (he : e ∈ coopRecords6 H R K.toCoopT6 cw ρ) : e ∈ ncRecords6 H R K cw (ρ.map .honest) := by
  unfold coopRecords6 at he
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  unfold ncRecords6
  rw [ncInduced6_coop, ncHon6_coop H K ρ _ 0 hfull, ncSizes6_coop H K ρ _ hfull]
  have hj' := hj
  simp only [Z6, List.length_zip, List.length_map] at hj'
  have h1 : j < ((coopStates6 H K.toCoopT6 K.σ₀ ρ).zip ρ).length := by
    simp only [List.length_zip]; omega
  refine List.mem_map.2 ⟨((((coopStates6 H K.toCoopT6 K.σ₀ ρ).zip ρ)[j]'h1).1,
    (((coopStates6 H K.toCoopT6 K.σ₀ ρ).zip ρ)[j]'h1).2, 0 + j), ?_, ?_⟩
  · apply List.mem_map.2
    refine ⟨(((coopStates6 H K.toCoopT6 K.σ₀ ρ).zip ρ)[j], j), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩
    rw [List.getElem?_eq_getElem h1, List.getElem_zip]
  · simp only [Z6, List.getElem_zip, Nat.zero_add, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    rfl

/-! ## MC-T22(c-nc): `K_slowfail` under χ = nc -/

/-- `K_slowfail`'s `rz` on Core6 at `[7, 8, 9, 10]`: an admitted invocation of `o₁ = 8` is `put`,
of `o₂ = 9` is `remove` (op indices 0 and 1 of `KSFT`), every other commit is `stutter`. -/
def kRzSF6 : State Formula6 Query6 → Commit5 Formula6 Query6 → Option SStep
  | _, .inv _ o args _ =>
    if o = 8 then some ⟨0, args.map (fun a => SArg.val a.atomOr)⟩
    else if o = 9 then some ⟨1, args.map (fun a => SArg.val a.atomOr)⟩ else none
  | _, .mc _ _ => none

def KSFNc6 (H : Str → Str) : NcT6 := { KSFT6 H with rz := kRzSF6 }

/-- **MC-T22(c-nc) on Core6**: the coop run of `N` `put`s and one absent `remove`, read as an nc host
run (it is one: honest events only), violates `work_H ≤ c·(time_R + 1) + c·‖ā_t‖` once
`c·(3 + 2·cells₁(k*)) < (N+1)⁶`, so the nc grade fails for every `c`, `c_w ≥ 1`. -/
theorem slowfail_grade_false_nc6 (cw c : Nat) (hcw : 1 ≤ cw) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (kstar : Str) (hks : kstar ∉ ps.map Prod.fst)
    (hN : c * (3 + 2 * cellsV 1 (.str kstar)) < (ps.length + 1) ^ 6) :
    gradeNc6 H C47Cost.RHash7 (KSFNc6 H) cw c (fun _ => 1) ((C47Cost.ρSF ps kstar).map .honest) = false := by
  obtain ⟨hind, e, he, hob, hw⟩ := slowfail_work_violation6 H cw c hcw ps hnd kstar hks hN
  have hm := coop_rec_mem_nc H (K := KSFNc6 H) hind he
  apply Bool.eq_false_iff.2
  intro hg
  have := List.all_eq_true.1 hg e hm
  unfold recOK5 at this
  rw [hob] at this
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at this
  exact hw this.1

theorem slowfail_large_N_nc6 (cw c : Nat) (hcw : 1 ≤ cw) (kstar : Str) (ps : List (Str × Str))
    (hnd : (ps.map Prod.fst).Nodup) (hks : kstar ∉ ps.map Prod.fst)
    (hlen : c * (3 + 2 * cellsV 1 (.str kstar)) ≤ ps.length) :
    gradeNc6 H C47Cost.RHash7 (KSFNc6 H) cw c (fun _ => 1) ((C47Cost.ρSF ps kstar).map .honest) = false := by
  apply slowfail_grade_false_nc6 H cw c hcw ps hnd kstar hks
  have : ps.length + 1 ≤ (ps.length + 1) ^ 6 := by
    have := Nat.pow_le_pow_right (n := ps.length + 1) (by omega) (show 1 ≤ 6 by omega)
    simpa using this
  omega

theorem slowfail_instance_nc6 :
    gradeNc6 H C47Cost.RHash7 (KSFNc6 H) 1 1 (fun _ => 1) ((C47Cost.ρSF [([97], [98])] [99]).map .honest) = false :=
  slowfail_grade_false_nc6 H 1 1 (Nat.le_refl 1) [([97], [98])] (by decide) [99] (by decide) (by decide)

end Nc

end Quintessence.C6.Coop
