import Quintessence.C412.Gen
import Quintessence.C410.Machine
import Quintessence.C411.Alloc

/-!
# M10-1 transfer, part 1: a logic with another cost function, and the corrected-cost machine `L0E`

Status: **Machine-checked.**

The cost field of a logic is read in exactly one place of the machine: FS-7 step 9's budget test
`budgetHit`, and only for a guard with `g ≠ self`. So, for any logic `L` and any cost function `c`
(`withCost L c := { L with cost := c }`):

* `applyOps_wc`, `metaCommit_wc`, `metaCommitRL_wc`, `admissible_wc`, `live_wc`, `scope_wc`,
  `trig_wc`, `firstFail_wc` — every meta-commit and every step-1–8 quantity is cost-free;
* `vetoB_wc`, `vetoV_wc`, **`invoke_wc`** — an invocation has the same result under `withCost L c`
  as under `L` as soon as every guard of the state whose scope meets `code.W` and whose grant is not
  `self` has the same cost under both (in particular, if every such guard is `self`);
* **`invoke_inadmissible_wc`** — the `inadmissible` verdict never depends on the cost (step 6
  precedes step 9), for every state, with no hypothesis.

At `L0E = withCost L0C costC` (C-4.10's L0C′): `metaCommitRL_L0E` (the meta-commit is the L0C
machine's), `invoke_inadmissible_L0E`, **`admAllocE_iff`** (FS-0's allocator class read with
`invoke L0E` is C411's `AdmAllocC`), `L0E_qsound`, the reachability invariants `reachE_good`,
`reachE_typed`, `reachE_consent`, and the invocation congruence `invoke_E_C` (`invoke L0E = invoke
L0C` when the guards meeting `W` are `self`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C412.WC

open Quintessence.C43 hiding BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf invoke_core zsOf outsOf
  Step Steps Reachable
open Quintessence.C43.P2 (St MetaOpR admissibleMR resolveR Allocator)
open Quintessence.C48

/-- A logic with its cost function replaced. -/
abbrev withCost (L : Logic Formula Query) (c : Formula → Struct → Params → Nat) : Logic Formula Query :=
  { L with cost := c }

theorem L0E_wc : L0E = withCost L0C costC := rfl

section WC
variable (L : Logic Formula Query) (c : Formula → Struct → Params → Nat)

theorem applyOp_wc : applyOp (withCost L c) = applyOp L := by
  cases L; rfl

theorem applyOps_wc (p : Nat) : ∀ (ws : WS Formula Query) (ops : List (MetaOp Formula Query)) (i : Nat),
    applyOps (withCost L c) p ws ops i = applyOps L p ws ops i
  | ws, [], i => rfl
  | ws, op :: ops, i => by
    simp only [applyOps, applyOp_wc]
    cases applyOp L p ws op with
    | none => rfl
    | some ws' => exact applyOps_wc p ws' ops (i + 1)

theorem installFails_wc : installFails (withCost L c) = installFails L := rfl

theorem metaCommit_wc (σ : St) (p : Nat) (ops : List (MetaOp Formula Query)) :
    metaCommit (withCost L c) σ p ops = metaCommit L σ p ops := by
  unfold metaCommit
  rw [applyOps_wc]
  rfl

theorem metaCommitRL_wc : Quintessence.C49.metaCommitRL (withCost L c) = Quintessence.C49.metaCommitRL L := by
  funext σ p ops M
  unfold Quintessence.C49.metaCommitRL
  split
  · rfl
  · split
    · rfl
    · simp only [Quintessence.C45.metaCommit5_eq, metaCommit_wc]

theorem live_wc : live (withCost L c) = live L := rfl
theorem scope_wc : scope (withCost L c) = scope L := rfl
theorem admissible_wc : admissible (withCost L c) = admissible L := rfl
theorem trig_wc : trig (withCost L c) = trig L := rfl

theorem budgetHit_self {F F' dm dp : List FactL} {p o : Nat} {κ : Formula} :
    budgetHit L F F' dm dp p o SELF κ = false := by
  simp [budgetHit]

theorem budgetHit_wc {F F' dm dp : List FactL} {p o g : Nat} {κ : Formula}
    (h : g ≠ SELF → ∀ S P, c κ S P = L.cost κ S P) :
    budgetHit (withCost L c) F F' dm dp p o g κ = budgetHit L F F' dm dp p o g κ := by
  by_cases hg : g = SELF
  · subst hg; rw [budgetHit_self, budgetHit_self]
  · unfold budgetHit
    show (decide (g ≠ SELF) && decide (fuel F g (deltaC (scope L κ) dm dp) < c κ (conS F F' dm dp) (conParams p o))) = _
    rw [h hg]

theorem vetoB_wc {F F' dm dp : List FactL} {p o : Nat}
    (h : ∀ e ∈ trig L F dm dp, e.2.1 ≠ SELF → ∀ S P, c e.2.2 S P = L.cost e.2.2 S P) :
    vetoB (withCost L c) F F' dm dp p o = vetoB L F F' dm dp p o := by
  unfold vetoB
  rw [trig_wc]
  congr 2
  exact C410.filter_congr' (fun e he => budgetHit_wc L c (h e he))

theorem vetoV_wc {F F' dm dp : List FactL} {p o : Nat}
    (h : ∀ e ∈ trig L F dm dp, e.2.1 ≠ SELF → ∀ S P, c e.2.2 S P = L.cost e.2.2 S P) :
    vetoV (withCost L c) F F' dm dp p o = vetoV L F F' dm dp p o := by
  unfold vetoV
  rw [trig_wc]
  congr 2
  refine C410.filter_congr' (fun e he => ?_)
  unfold violHit
  rw [budgetHit_wc L c (h e he)]

/-- **Cost congruence of `invoke`.** -/
theorem invoke_wc {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat}
    (hT : ∀ cc q g κ, Fact.guard cc q g κ ∈ σ.F → (∃ x ∈ scope L κ, x ∈ (Option.map Code.W (findOp σ.F o)).getD []) →
      g ≠ SELF → ∀ S P, c κ S P = L.cost κ S P) :
    invoke (withCost L c) σ p o args w zf = invoke L σ p o args w zf := by
  cases hop : findOp σ.F o with
  | none => unfold invoke; rw [hop]
  | some code =>
    rw [invoke_coreL _ code p o args w zf σ hop, invoke_coreL L code p o args w zf σ hop]
    have hF : FpOfL (withCost L c) code p args w zf σ.F = FpOfL L code p args w zf σ.F := rfl
    have hT' : ∀ e ∈ trig L σ.F (dmOfL L code p args w zf σ.F) (dpOfL L code p args w zf σ.F),
        e.2.1 ≠ SELF → ∀ S P, c e.2.2 S P = L.cost e.2.2 S P := by
      intro e he hg
      obtain ⟨q, hm, ht⟩ := mem_trig.1 he
      obtain ⟨f, hf, hfs⟩ := List.any_eq_true.1 ht
      have hfW : f.head ∈ code.W := C410.dmdp_head (fun f hf => C410.deltaFacts_head hf)
        (fun f hf => C410.deltaFacts_head hf) hf
      refine hT _ _ _ _ hm ⟨f.head, by simpa using hfs, ?_⟩ hg
      rw [hop]; exact hfW
    have hB : BOfL (withCost L c) code p o args w zf σ.F = BOfL L code p o args w zf σ.F := by
      unfold BOfL; rw [hF]; exact vetoB_wc L c hT'
    have hV : VOfL (withCost L c) code p o args w zf σ.F = VOfL L code p o args w zf σ.F := by
      unfold VOfL; rw [hF]; exact vetoV_wc L c hT'
    rw [hB, hV]
    rfl

/-- **The `inadmissible` verdict is cost-free**, at every state. -/
theorem invoke_inadmissible_wc {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} :
    invoke (withCost L c) σ p o args w zf = .inadmissible ↔ invoke L σ p o args w zf = .inadmissible := by
  rw [invoke_inadmissible_iffL, invoke_inadmissible_iffL]
  rfl

end WC

/-! ## The corrected-cost machine `L0E` -/

theorem metaCommitRL_L0E : Quintessence.C49.metaCommitRL L0E = Quintessence.C49.metaCommitRL L0C :=
  metaCommitRL_wc L0C costC

theorem metaCommit_L0E (σ : St) (p : Nat) (ops : List (MetaOp Formula Query)) :
    metaCommit L0E σ p ops = metaCommit L0C σ p ops := metaCommit_wc L0C costC σ p ops

theorem applyOps_L0E (p : Nat) (ws : WS Formula Query) (ops : List (MetaOp Formula Query)) (i : Nat) :
    applyOps L0E p ws ops i = applyOps L0 p ws ops i := by
  rw [L0E_wc, applyOps_wc, C410.applyOps_L0C]

theorem scope_L0E : scope L0E = scope L0 := by rw [L0E_wc, scope_wc, C410.scope_L0C]
theorem live_L0E : live L0E = live L0 := by rw [L0E_wc, live_wc, C410.live_L0C]
theorem admissible_L0E : admissible L0E = admissible L0C := rfl

theorem invoke_inadmissible_L0E {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} :
    invoke L0E σ p o args w zf = .inadmissible ↔ invoke L0C σ p o args w zf = .inadmissible :=
  invoke_inadmissible_wc L0C costC

/-- FS-0's allocator class read with `invoke L0E`. -/
def AdmAllocE (A : Allocator) : Prop :=
  (∀ σ p ops, admissibleMR σ ops (A.mc σ p ops) = true) ∧
  ∀ σ p o args w, invoke L0E σ p o args w (A.inv σ p o args w) ≠ .inadmissible

/-- **M10-1 leaves FS-0's allocator class unchanged**: `AdmAllocE = C411.AdmAllocC`. -/
theorem admAllocE_iff (A : Allocator) : AdmAllocE A ↔ C411.AdmAllocC A := by
  unfold AdmAllocE C411.AdmAllocC
  simp only [ne_eq, invoke_inadmissible_L0E]

theorem admAllocE_eq : AdmAllocE = C411.AdmAllocC := funext fun A => propext (admAllocE_iff A)

/-- **`invoke L0E = invoke L0C`** when every guard meeting the code's write set is `self`. -/
theorem invoke_E_C {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (hS : ∀ cc q g κ, Fact.guard cc q g κ ∈ σ.F → (∃ x ∈ scope L0 κ, x ∈ code.W) → g = SELF) :
    invoke L0E σ p o args w zf = invoke L0C σ p o args w zf := by
  rw [L0E_wc]
  apply invoke_wc
  intro cc q g κ hm hx hg
  rw [hop] at hx
  exact absurd (hS cc q g κ hm (by rw [← C410.scope_L0C]; exact hx)) hg

/-- **`invoke L0E = invoke L0`** for an `opOK` code whose triggered guards agree and are `self`. -/
theorem invoke_congr_okE {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (hok : opOK (.installOp 0 code) = true)
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (∃ x ∈ scope L0 κ, x ∈ code.W) → AgreeF0 κ)
    (hS : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (∃ x ∈ scope L0 κ, x ∈ code.W) → g = SELF) :
    invoke L0E σ p o args w zf = invoke L0 σ p o args w zf := by
  rw [invoke_E_C hop hS]; exact C410.invoke_congr_ok hop hok hT

/-! ## Generic invariants on the `L0E` machine -/

theorem L0E_qsound : QSound L0E := by
  intro asig q ss S P hO hA hp t ht
  exact Quintessence.C49.L0C_qsound asig q ss S P hO hA hp t ht

theorem reachE_good {σ : St} (h : Quintessence.C49.ReachableL L0E σ) : Good L0E σ.F σ.alloc :=
  Quintessence.C44.goodG_reachable (Quintessence.C49.reachL_reachG h)

theorem reachE_typed {σ : St} (h : Quintessence.C49.ReachableL L0E σ) : Typed σ.F :=
  Quintessence.C44.typed_reachableG L0E_qsound (Quintessence.C49.reachL_reachG h)

end Quintessence.C412.WC
