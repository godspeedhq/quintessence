import Quintessence.C412.Swap
import Quintessence.C44.Checks
import Quintessence.C410.Machine

/-!
# R10 O-1, machine-checked: the uncorrected cost vetoes an invocation FS¹⁰ admits

Status: **Machine-checked.**

On the L0C machine (corrected satisfaction, **uncorrected** cost `L0C.cost = C43.cost`), a
reachable state where an honest invocation is **vetoed by the budget check** (FS-7 step 9,
`budgetHit`), while FS¹⁰ (FS-12.7 with FS-4.3's satisfaction, i.e. `L0E`) admits it.

Run (every commit admitted on both machines, `metaCommitRL L0E = metaCommitRL L0C`):
1. principal 1 registers `V = 7` (owner mode), installs `put = 9` (`C43.Cex.codePut`: insert
   `V($0)`) and seals `V` to it;
2. principal 1 grants principal 2 (grant `10`, `H = {V}`, `transition`, fuel `b₀ = 8`, `b₁ = 0`);
3. principal 2 installs the guard `κo := ¬([TC_{x,y} y = y](len("ab"), 5) ∧ ∃x. V^post(x))` under
   grant `10` (guard `11`).

Then `invoke(1, put, [5])`: the guard is triggered; under FS-4.3 the TC atom is false (start
outside `D`), so `κo` holds (`evalC = true`) and FS-12.7's cost is `costC κo = 8 ≤ fuel = 8`:
admitted (`invoke L0E … = ok`). The L0C machine charges `C43.cost κo = 11 > 8` (its gen of the
left conjunct reads `evalD`, under which the TC atom is true, so it also charges `∃x. V^post(x)`),
and vetoes with `B = {11}`. The non-`self` guard is a TC guard, so `invoke_L0E_of_tcFree` does not
apply, as it must not.
-/

namespace Quintessence.C412.Cex

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48

/-- The guard. -/
def κo : Formula := .neg (.conj Quintessence.C49.Cex.tcOut (.ex 0 .int (.rel (.post 7) [.var 0])))

def setupO : List MetaOpR :=
  [.base (.register [[.int]] .owner), .installOpS Quintessence.C44.Cex.codePutS [(Quintessence.C44.Cex.S7, .ph 0 0)],
   .base (.seal (.ph 0 0) (.ph 1 0))]

def o1 : St := ⟨[.rel 7 1 .owner [.int], .op 9 1 Quintessence.C43.Cex.codePut, .seal 7 9], genesisIds ++ [7, 9]⟩
def o2 : St := ⟨o1.F ++ [.grant 10 1 2 [7] .transition 8 0 true], o1.alloc ++ [10]⟩
def o3 : St := ⟨o2.F ++ [.guard 11 2 10 κo], o2.alloc ++ [11]⟩

abbrev mcO1 := Quintessence.C49.metaCommitRL L0C

theorem o1_step : mcO1 genesis 1 setupO [7, 9] = .ok o1 [7, 9] := rfl
theorem o2_step : mcO1 o1 1 [.base (.grant 2 [.lit 7] .transition 8 0 true)] [10] = .ok o2 [10] := rfl
theorem o3_step : mcO1 o2 2 [.base (.installGuard κo (.lit 10))] [11] = .ok o3 [11] := rfl

/-- `o3` is reachable on the L0C machine. -/
theorem o3_reachableC : Quintessence.C410.Reachable o3 :=
  .tail (.tail (.tail (.refl _) (.mc 1 _ _ o1_step)) (.mc 1 _ _ o2_step)) (.mc 2 _ _ o3_step)

/-- `o3` is reachable on the corrected-cost machine (same meta-commits). -/
theorem o3_reachableE : Quintessence.C49.ReachableL L0E o3 := by
  have e : Quintessence.C49.metaCommitRL L0E = mcO1 := metaCommitRL_L0E
  exact .tail (.tail (.tail (.refl _) (.mc 1 _ _ (by rw [e]; exact o1_step))) (.mc 1 _ _ (by rw [e]; exact o2_step)))
    (.mc 2 _ _ (by rw [e]; exact o3_step))

/-- The post-state of the honest `put(5)`. -/
def o4 : St := ⟨o3.F ++ [.user 7 [.int 5]], o3.alloc⟩

theorem costs_o4 :
    cost κo (stS o4.F) (conParams 1 9) = 11 ∧ costC κo (stS o4.F) (conParams 1 9) = 8 ∧
      evalC κo (stS o4.F) (conParams 1 9) = true := by decide

/-- **R10 O-1.** On a state reachable on both machines, the L0C machine (uncorrected cost) vetoes
`put(5)` by the budget check, and the machine with FS-12.7's corrected cost admits it. -/
theorem uncorrected_cost_vetoes :
    Quintessence.C410.Reachable o3 ∧ Quintessence.C49.ReachableL L0E o3 ∧
    invoke L0C o3 1 9 [.int 5] [] Quintessence.C43.Cex.z0 = .veto [11] [] ∧
    invoke L0E o3 1 9 [.int 5] [] Quintessence.C43.Cex.z0 = .ok o4 [] [] :=
  ⟨o3_reachableC, o3_reachableE, by decide, by decide⟩

end Quintessence.C412.Cex
