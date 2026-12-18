import Quintessence.C5.Lemmas5

/-!
# RC-36 (E-Alloc: FS-0's allocator class on C-5's machine) and RC-1 (the argument-context test)

Status: **Machine-checked** (phase 10), partial for both rows (see `RECHECK.md`). Spec:
`foundations/candidates/C-5.4.md` §3.3 RC-36 ("`lits(κ)` now ranges over `Rel` arguments (Δ0), so
the admissible-choice class changes"), RC-1 ("the signature test, the argument-context test"),
Δ0, Δ2. C-4.12 originals: `C412/AccEMachine.lean` (`AdmAllocE`, `admAllocE_iff`).

* **`adm5_iff`** — FS-0's class `Adm5` unfolded through C-0-ADM-INV: every meta-commit choice is
  admissible, and at every invocation that passes steps 1–5 the choice's mints are fresh w.r.t.
  `Alloc ∪ live(F) ∪ lits(κ)`, where `lits(κ) = o :: argIdents args w` includes **every Ident in a
  tuple of a `Rel` argument** (`mem_litsI_rel`, Δ0);
* `admissible_lit_false` — a choice that mints such an Ident is inadmissible;
* **`adm5_cost_indep`** — the class does not depend on the cost function (C-4.12
  `admAllocE_iff`: M10-1/E₀ changes leave the class unchanged): `Adm5 (L5 H c₁) = Adm5 (L5 H c₂)`;
* RC-1: **`sigOK_iff`** (the signature test: `$i` needs an atom sort at `Asig[i]`, `ARG_i(t̄)` a
  `Rel(s̄)` with `|s̄| = |t̄|`), **`argctx_prog5`** (program sentences pass the signature test and
  the let test), **`argctx_constraint5`** (constraints, Δ2: no `$i`, no `ARG_i`, no mints, no
  witnesses), **`argctx_query5`**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## RC-36 -/

theorem mem_litsI_rel {o x : Nat} {args : List AVal} {w : List (Nat × List Val)} {R : List (List Val)}
    (hR : AVal.rel R ∈ args) (hx : x ∈ R.flatten.filterMap Val.ident?) : x ∈ litsI o args w := by
  unfold litsI argIdents
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hR, ?_⟩))
  simpa [AVal.idents] using hx

theorem admissible_lit_false {L : Logic5 Fm Qm} {σ : State Fm Qm} {ls zs : List Nat} {z : Nat}
    (hz : z ∈ zs) (hl : z ∈ ls) : admissible L σ ls zs = false := by
  unfold admissible fresh
  simp only [Bool.and_eq_false_iff]
  right
  simp only [List.all_eq_false]
  exact ⟨z, hz, by simp [hl]⟩

/-- **FS-0's class on C-5's machine, unfolded** (C-0-ADM-INV): `lits(κ)` of an invocation includes
the Idents of `Rel` argument tuples. -/
theorem adm5_iff (L : Logic5 Fm Qm) (A : Alloc5 Fm Qm) :
    Adm5 L A ↔ (∀ σ p ops, admissibleMP L σ ops (A.mc σ p ops) = true) ∧
      ∀ σ p o args w code, findOp σ.F o = some code → wellShaped code args w = true →
        tooBig code σ.F args w = false → (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true →
        firstFail L code.G (progS σ.F code.Rd) (P0of p args w) = none →
        admissible L σ (litsI o args w) (zsOf L code p args w (A.inv σ p o args w) σ.F) = true := by
  unfold Adm5
  refine and_congr Iff.rfl ⟨fun h σ p o args w code hop h2 h3 h4 h5 => ?_, fun h σ p o args w hi => ?_⟩
  · cases ha : admissible L σ (litsI o args w) (zsOf L code p args w (A.inv σ p o args w) σ.F)
    · exact absurd (invoke_inadmissible_iff5.2 ⟨code, hop, h2, h3, h4, h5, ha⟩) (h σ p o args w)
    · rfl
  · obtain ⟨code, hop, h2, h3, h4, h5, h6⟩ := invoke_inadmissible_iff5.1 hi
    rw [h σ p o args w code hop h2 h3 h4 h5] at h6; cases h6

/-- **The class does not depend on the cost function** (steps 1–6 and FS-6's admissibility read
no cost; C-4.12 `admAllocE_iff`). -/
theorem adm5_cost_indep (H : Str → Str) (c₁ c₂ : Formula → Struct → Params → Nat) (A : Alloc5 Formula Query) :
    Adm5 (L5 H c₁) A ↔ Adm5 (L5 H c₂) A := by
  rw [adm5_iff, adm5_iff]
  exact Iff.rfl

/-! ## RC-1: the signature and argument-context tests -/

theorem sigOK_iff (asig : List ASrt) (as : List Nat) (ars : List (Nat × Nat)) :
    sigOK asig as ars = true ↔ (∀ i ∈ as, ∃ s, asig[i]? = some (.atom s)) ∧
      (∀ e ∈ ars, ∃ ss, asig[e.1]? = some (.rel ss) ∧ ss.length = e.2) := by
  unfold sigOK
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine and_congr (forall₂_congr fun i _ => ?_) (forall₂_congr fun e _ => ?_)
  · cases asig[i]? with
    | none => simp
    | some a => cases a <;> simp
  · cases asig[e.1]? with
    | none => simp
    | some a => cases a <;> simp

/-- **Argument context, program sentences** (Δ2): a well-formed program sentence passes the
signature test (every `$i` at an atom sort, every `ARG_i` at a `Rel` sort of the right arity),
names witness indices below `|Wsig|`, does not read `invoked`, and passes the let test (NO-14). -/
theorem argctx_prog5 {asig : List ASrt} {nW : Nat} {ars : List Nat} {b : Bool} {φ : Formula}
    (h : Formula.progOK asig nW ars b φ = true) :
    sigOK asig φ.args φ.argRelAr = true ∧ φ.wits.all (· < nW) = true ∧ φ.usesInvk = false ∧
      φ.letOK [] = true := by
  unfold Formula.progOK at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.2⟩

/-- **Argument context, queries**: the body and the output terms pass the signature test. -/
theorem argctx_query5 {asig : List ASrt} {nW : Nat} {ars : List Nat} {b : Bool} {q : Query}
    (h : Query.progOK asig nW ars b q = true) :
    sigOK asig q.φ.args q.φ.argRelAr = true ∧ sigOK asig (Terms.args q.out) [] = true ∧
      q.φ.letOK (q.xs.map Prod.fst) = true := by
  unfold Query.progOK at h
  simp only [Bool.and_eq_true] at h
  exact ⟨(argctx_prog5 h.1.1.1).1, h.1.2, h.1.1.2⟩

/-- **Argument context, constraints** (Δ2: the constraint vocabulary has no `$i`, `ARG_i`, `WIT_j`,
`z_j`). -/
theorem argctx_constraint5 (H : Str → Str) (c : Formula → Struct → Params → Nat) {φ : Formula}
    (h : (L5 H c).cvocab φ = true) :
    φ.args = [] ∧ φ.argRels = [] ∧ φ.mints = [] ∧ φ.wits = [] := by
  simp only [L5, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- [C-5.6: Δ15, M-17] **MO5's let test**: a constraint that `cvocab` accepts (so every constraint
`guardAuth` installs, the slot form after resolution included) passes Δ9's let-variable test with
empty scope. -/
theorem constraint_letOK5 (H : Str → Str) (c : Formula → Struct → Params → Nat) {φ : Formula}
    (h : (L5 H c).cvocab φ = true) : φ.letOK [] = true := by
  simp only [L5, Bool.and_eq_true] at h
  exact h.2

end Quintessence.C5
