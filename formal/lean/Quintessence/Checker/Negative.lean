import Quintessence.Checker.Table
import Quintessence.Checker.Log
import Quintessence.Checker.I6Tmpl

/-!
# A0–A6 checker: negative tests (non-vacuity)

Status: **Machine-checked** (`decide +kernel`, transferred to the reference evaluator by
`L6E_eq`). Two deliberately broken variants of the V4-I6 template; for each, the restricted
clauses **fail** at a reachable state, so no table can pass the checker (`table_sound`,
contrapositive):

* `bad1` — `O.retether` tests `TetherMismatch` before `NoOverlay` (guards swapped). At `σ₀`,
  `retether(k, 1)` fails with `TM` where S fails with `NoOverlay`: **A3(b) fails at depth 0**
  (`bad1_not_clauses`, `bad1_no_table`).
* `bad2` — `B.put` does not insert into the orphan index. After `override(k, 7, 0)` and
  `B.put(k, 1)` the index is empty while S's orphan set is `{k}`: **A4 fails at depth 2**
  (`bad2_run`, `bad2_not_clauses`, `bad2_no_table`).
-/

set_option maxHeartbeats 0

namespace Quintessence.Checker.Negative

open Quintessence.C43 (Val)
open Quintessence.C5 (Fact Code State)
open Quintessence.C6
open Quintessence.Checker Quintessence.Checker.I6
open Quintessence.Validation.V4.I6 (St Op R ops)

abbrev LE := L6E id (cost6 id)
abbrev LR := L6 id (cost6 id)

/-- `σ₀` built from a program table. -/
def mkσ₀ (ps : List (Nat × Code Formula6 Query6 × List Nat)) : St6 :=
  ⟨headSorts.map (fun e => Fact.rel e.1 pK .frozen e.2) ++
    ps.map (fun e => Fact.op e.1 pK e.2.1) ++
    ps.flatMap (fun e => e.2.2.map (fun h => Fact.seal h e.1)),
   Quintessence.C43.genesisIds ++ heads ++ ps.map Prod.fst⟩

theorem mkσ₀_progs : mkσ₀ progs = σ₀ := rfl

/-! ## Broken template 1: guards of `retether` swapped -/

def cRetetherBad : Code Formula6 Query6 :=
  mk [aI, aI] [(lTM, bvIsH (.arg 1)), (lNO, ovAnyH)] [(hO, qOvDel), (hI, qOrphDel)] [(hO, qOvRet)]

def bad1 : Template6 (sys 1) :=
  { tmpl 1 with σ₀ := mkσ₀ (progs.map fun e => if e.1 = 25 then (25, cRetetherBad, e.2.2) else e) }

theorem bad1_inv : inv LE bad1 bad1.σ₀ (.retether 0 1) = .fail lTM := by decide +kernel

theorem bad1_not_clauses : ¬ ClausesAt LR bad1 bad1.σ₀ := by
  rw [show LR = LE from (L6E_eq _ _).symm]
  intro h
  have h3 := h.a3fail (St.init 1) (by decide +kernel : alpha 1 bad1.σ₀ = some (St.init 1)) (.retether 0 1)
    (by decide +kernel : Op.retether 0 1 ∈ ops (St.init 1)) .noOverlay
    (by decide +kernel : SRes.fail R.noOverlay ∈ sstep (St.init 1) (Op.retether 0 1))
  rw [bad1_inv] at h3
  revert h3; decide +kernel

theorem bad1_no_table (d : Nat) (T : List Entry) : tableCheck LR bad1 d T = false := by
  cases h : tableCheck LR bad1 d T
  · rfl
  · exact absurd (table_sound LR bad1 h 0 bad1.σ₀ (Nat.zero_le _) (.nil _)) bad1_not_clauses

/-! ## Broken template 2: `B.put` does not maintain the orphan index -/

def cBputBad : Code Formula6 Query6 :=
  mk [aI, aS] [] [(hB, qBvDel), (hV, qBvalDel)] [(hB, qBvInc), (hV, qBvalSet)]

def bad2 : Template6 (sys 1) :=
  { tmpl 1 with σ₀ := mkσ₀ (progs.map fun e => if e.1 = 21 then (21, cBputBad, e.2.2) else e) }

def σ1 : St6 := ⟨bad2.σ₀.F ++ [Fact.user hO [.int 1, .int 0, .str [7], .int 0]], bad2.σ₀.alloc⟩
def σ2 : St6 := ⟨bad2.σ₀.F ++ [Fact.user hO [.int 1, .int 0, .str [7], .int 0],
  Fact.user hB [.int 1, .int 1], Fact.user hV [.int 1, .str [1]]], bad2.σ₀.alloc⟩

theorem bad2_step1 : inv LE bad2 bad2.σ₀ (.override 0 7 0) = .ok σ1 [] [] := by decide +kernel
theorem bad2_step2 : inv LE bad2 σ1 (.bput 0 1) = .ok σ2 [] [] := by decide +kernel

/-- σ2 is reached by two checked invocations. -/
theorem bad2_run : Runs LR bad2 bad2.σ₀ 2 σ2 := by
  rw [show LR = LE from (L6E_eq _ _).symm]
  refine Runs.cons (s := (St.init 1 : St 1)) ?_ ?_ bad2_step1
    (Runs.cons (s := (⟨[0], [none], [some (some 7, 0)], true, true, []⟩ : St 1)) ?_ ?_ bad2_step2 (Runs.nil _))
  · show alpha 1 bad2.σ₀ = some (St.init 1); decide +kernel
  · show Op.override 0 7 0 ∈ ops (St.init 1); decide +kernel
  · show alpha 1 σ1 = some ⟨[0], [none], [some (some 7, 0)], true, true, []⟩; decide +kernel
  · show Op.bput 0 1 ∈ ops (⟨[0], [none], [some (some 7, 0)], true, true, []⟩ : St 1); decide +kernel

/-- At σ2 the orphan index is empty, S's orphan set is `{0}`: A4 fails. -/
theorem bad2_not_clauses : ¬ ClausesAt LR bad2 σ2 := by
  rw [show LR = LE from (L6E_eq _ _).symm]
  intro h
  have h4 := h.a4 ⟨[1], [some 1], [some (some 7, 0)], true, true, []⟩
    (by decide +kernel : alpha 1 σ2 = some ⟨[1], [some 1], [some (some 7, 0)], true, true, []⟩) .orphans
    (by decide +kernel : Ob.orphans ∈ (List.range 1).map Ob.read ++ [Ob.orphans])
  revert h4; decide +kernel

theorem bad2_no_table (T : List Entry) : tableCheck LR bad2 2 T = false := by
  cases h : tableCheck LR bad2 2 T
  · rfl
  · exact absurd (table_sound LR bad2 h 2 σ2 (Nat.le_refl _) bad2_run) bad2_not_clauses

end Quintessence.Checker.Negative

#eval Quintessence.Checker.logAxioms [``Quintessence.Checker.Negative.bad1_not_clauses, ``Quintessence.Checker.Negative.bad1_no_table, ``Quintessence.Checker.Negative.bad2_run, ``Quintessence.Checker.Negative.bad2_not_clauses, ``Quintessence.Checker.Negative.bad2_no_table]
