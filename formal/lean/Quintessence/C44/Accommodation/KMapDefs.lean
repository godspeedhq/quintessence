import Quintessence.C44.Checks
import Quintessence.C43.Phase2.Specs
import Quintessence.C43.EquivMeta
import Quintessence.C43.EquivMint

/-!
# `K_map` for `S_KV` on Model-C4.4: definitions and the installation script (F-013)

Status: **Definition + machine-checked lemmas.**

The §3.6 template `K_map`, written over an arbitrary allocator choice
`M = [m, o₁, o₂, c]` (`Map`, `put`, `remove`, `T_KV`):

* `codePutM m`, `codeRemoveM m`, `TKVM m`, `qDlM m`: the codes of §3.6 with the head
  named `m` (`KMapRun.codePut` etc. are the instances `m = 1000`, the batch slot).
* `σ0 m o₁ o₂ c`: the state after the installation batch.
* `script_run`: for **every** admissible choice `M` (FS-0: any allocator, history-
  or state-based, makes some admissible choice for the first commit), the repaired
  batch `KMapRun.script` commits with result `σ0 M` (Model-C4.4 `metaCommitR`). The
  proof transports the concrete run `Cex.kmap_step` (`M = [7, 8, 9, 10]`) along an
  injective renaming fixing `Gen` (`metaCommit_ren`), so it does not depend on
  `resolveR_slot_alpha` (§1.6 N7): the code's only slot is renamed by resolution
  before `metaCommit` runs.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## The codes, with the head as a parameter -/

/-- `{($1, v) : Map($1, v)}` (point delete query). -/
def qDlM (m : Nat) : Query := ⟨[(0, .str)], [.arg 0, .var 0], .rel (.pre m) [.arg 0, .var 0]⟩

/-- `code_put` (§3.6). -/
def codePutM (m : Nat) : Code Formula Query :=
  { Asig := [.str, .str], W := [m], Rd := [m], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(m, qDlM m)], In := [(m, KMapRun.qIn)], Out := [] }

/-- the guard of `code_remove`: `∃v. Map($1, v)` -/
def gAbsM (m : Nat) : Formula := .ex 0 .str (.rel (.pre m) [.arg 0, .var 0])

/-- `code_remove` (§3.6). -/
def codeRemoveM (m : Nat) : Code Formula Query :=
  { Asig := [.str], W := [m], Rd := [m], Wsig := [], β := (0, 0, 0),
    G := [(KMapRun.absentL, gAbsM m)], N := [], Dl := [(m, qDlM m)], In := [], Out := [] }

/-- `T_KV := ¬∃k ∃v ∃v′. (Map^ins(k, v) ∧ Map^post(k, v′) ∧ ¬(v = v′))`. -/
def TKVM (m : Nat) : Formula :=
  .neg (.ex 0 .str (.ex 1 .str (.ex 2 .str
    (.conj (.rel (.ins m) [.var 0, .var 1])
      (.conj (.rel (.post m) [.var 0, .var 2]) (.neg (.eq (.var 1) (.var 2))))))))

def pK : Nat := 1

/-- The facts written by the installation batch. -/
def FK (m o1 o2 c : Nat) : List FactL :=
  [.rel m pK .frozen [.str, .str], .op o1 pK (codePutM m), .op o2 pK (codeRemoveM m),
   .seal m o1, .seal m o2, .guard c pK SELF (TKVM m)]

/-- `σ₀(A)` for the allocator choice `[m, o₁, o₂, c]`. -/
def σ0 (m o1 o2 c : Nat) : St := ⟨FK m o1 o2 c, genesisIds ++ [m, o1, o2, c]⟩

/-- The resolved batch. -/
def opsK (m o1 o2 c : Nat) : List (MetaOp Formula Query) :=
  [.register [m] [[.str, .str]] .frozen, .installOp o1 (codePutM m), .installOp o2 (codeRemoveM m),
   .seal m o1, .seal m o2, .installGuard c (TKVM m) SELF]

theorem resolve_script (m o1 o2 c : Nat) :
    resolveR KMapRun.script [m, o1, o2, c] = .ok (opsK m o1 o2 c) := rfl

theorem σK_eq : KMapRun.σK = σ0 7 8 9 10 := by decide

/-! ## An injective renaming `7, 8, 9, 10 ↦ m, o₁, o₂, c` fixing `Gen` -/

def zeta (m o1 o2 c : Nat) (x : Nat) : Nat :=
  if x = 7 then m else if x = 8 then o1 else if x = 9 then o2 else if x = 10 then c
  else if x ≤ 6 then x else x + (m + o1 + o2 + c + 11)

theorem zeta_inj {m o1 o2 c : Nat} (h7 : 7 ≤ m ∧ 7 ≤ o1 ∧ 7 ≤ o2 ∧ 7 ≤ c)
    (hd : m ≠ o1 ∧ m ≠ o2 ∧ m ≠ c ∧ o1 ≠ o2 ∧ o1 ≠ c ∧ o2 ≠ c) :
    ∀ a b, zeta m o1 o2 c a = zeta m o1 o2 c b → a = b := by
  intro a b h
  unfold zeta at h
  obtain ⟨h1, h2, h3, h4⟩ := h7
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
  repeat' (split at h)
  all_goals omega

theorem zeta_gen (m o1 o2 c : Nat) : ∀ i ∈ genesisIds, zeta m o1 o2 c i = i := by
  intro i hi
  simp only [genesisIds, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem opsK_ren (m o1 o2 c : Nat) :
    (opsK 7 8 9 10).map (MetaOp.ren (zeta m o1 o2 c)) = opsK m o1 o2 c := rfl

theorem σ0_ren (m o1 o2 c : Nat) : State.ren (zeta m o1 o2 c) (σ0 7 8 9 10) = σ0 m o1 o2 c := rfl

theorem genesis_ren (m o1 o2 c : Nat) : State.ren (zeta m o1 o2 c) (genesis : St) = genesis := rfl

theorem metaCommit_opsK7 : metaCommit L0 genesis pK (opsK 7 8 9 10) = .ok (σ0 7 8 9 10) [7, 8, 9, 10] := by
  obtain ⟨ops', h1, h2, _, _⟩ := metaCommitR_ok Cex.kmap_step
  rw [resolve_script] at h1
  cases h1
  rw [← σK_eq]; exact h2

/-- **The installation batch commits for every admissible choice.** -/
theorem script_run {M : List Nat} (hadm : admissibleMR genesis KMapRun.script M = true) :
    ∃ m o1 o2 c, M = [m, o1, o2, c] ∧ 7 ≤ m ∧ 7 ≤ o1 ∧ 7 ≤ o2 ∧ 7 ≤ c ∧
      (m ≠ o1 ∧ m ≠ o2 ∧ m ≠ c ∧ o1 ≠ o2 ∧ o1 ≠ c ∧ o2 ≠ c) ∧
      metaCommitR genesis pK KMapRun.script M = .ok (σ0 m o1 o2 c) M := by
  obtain ⟨⟨hnd, hfr⟩, hlen⟩ := admissibleMR_iff.1 hadm
  have hl : M.length = 4 := hlen
  match M, hl, hnd, hfr with
  | [m, o1, o2, c], _, hnd, hfr =>
    have g : ∀ z ∈ [m, o1, o2, c], 7 ≤ z := by
      intro z hz
      have := (hfr z hz).1
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      omega
    have h7 : 7 ≤ m ∧ 7 ≤ o1 ∧ 7 ≤ o2 ∧ 7 ≤ c := ⟨g m (by simp), g o1 (by simp), g o2 (by simp), g c (by simp)⟩
    have hd : m ≠ o1 ∧ m ≠ o2 ∧ m ≠ c ∧ o1 ≠ o2 ∧ o1 ≠ c ∧ o2 ≠ c := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      omega
    refine ⟨m, o1, o2, c, rfl, h7.1, h7.2.1, h7.2.2.1, h7.2.2.2, hd, ?_⟩
    have hz := zeta_inj h7 hd
    have hm := metaCommit_ren hz (zeta_gen m o1 o2 c) genesis pK (opsK 7 8 9 10)
    rw [genesis_ren, opsK_ren, metaCommit_opsK7] at hm
    unfold metaCommitR
    rw [hadm, resolve_script]
    simpa [MRes.ren, σ0_ren, zeta] using hm

end Quintessence.C44.Acc
