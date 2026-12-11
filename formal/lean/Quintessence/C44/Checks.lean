import Quintessence.C44.Model
import Quintessence.C43.Checks
import Quintessence.C43.Phase2.KMapRun

/-!
# Model-C4.4: concrete checks, re-run on the repaired meta-commit (F-012)

Status: **Machine-checked** by kernel evaluation (`rfl` / `decide`), plus small
proofs. Every check that is a step of a run uses `metaCommitR` (Model-C4.4's
meta-commit), and every state named "reachable" is reachable in **Model-C4.4**
(`C44.Reachable`).

* B-T3-nv `frozen_sealed_reachable` (MC-T3 non-vacuity): a Model-C4.4-reachable
  state with a frozen head that has a `SEAL` fact (F-011's `K_map` batch).
* B-T8e `q1_blocked_repaired` (replaces C43's `q1_blocked`, whose setup `Q0` was
  not a Model-C4.3 state): R4's Q1 runs from a **reachable** state; `Map` is
  sealed in its own registration batch with `#(0,0)` inside `codePut`.
* B-PH `dep_step1_onebatch`, `placeholder_ill_defined_code`, `resolveR_prev_only`.
* B-T2-chk, B-T3-r2, B-T5c, B-T6-chk, B-T8g-i, B-T8g-neg, B-T14c, B-T21b re-runs.
* B-T8g-iii `classify_capped` (MC-T8′(g)(iii), verdict capping, every state).

Slot names (FS-6 placeholders inside codes, E-Slot) are `1000 + h`.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Quintessence.C44

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## MC-T8′(g)(iii): verdict capping (B-T8g-iii), every state -/

section Capping
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- **MC-T8′(g)(iii), per guard.** For **every** pre-state `F`, step-7 post-state
`F′`, deltas `dm`, `dp`, principal, program, and granted guard (`g ≠ self`), step
9's classification uses the charge `E₀(κ)` only through `min(E₀, fuel + 1)`:
the guard is a budget hit iff that minimum is `fuel + 1`, and a violation iff the
minimum is at most `fuel` and `eval` is false. -/
theorem classify_capped_guard (L : Logic Fm Qm) (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm)
    (hg : g ≠ SELF) :
    (budgetHit L F F' dm dp p o g κ = true ↔
      min (L.cost κ (conS F F' dm dp) (conParams p o)) (fuel F g (deltaC (scope L κ) dm dp) + 1) =
        fuel F g (deltaC (scope L κ) dm dp) + 1) ∧
    (violHit L F F' dm dp p o g κ = true ↔
      min (L.cost κ (conS F F' dm dp) (conParams p o)) (fuel F g (deltaC (scope L κ) dm dp) + 1) ≤
        fuel F g (deltaC (scope L κ) dm dp) ∧
      L.eval κ (conS F F' dm dp) (conParams p o) = false) := by
  have hb : budgetHit L F F' dm dp p o g κ = true ↔
      fuel F g (deltaC (scope L κ) dm dp) < L.cost κ (conS F F' dm dp) (conParams p o) := by
    simp [budgetHit, hg]
  refine ⟨hb.trans ?_, ?_⟩
  · omega
  · simp only [violHit, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true]
    constructor
    · rintro ⟨h1, h2⟩
      have : ¬ fuel F g (deltaC (scope L κ) dm dp) < L.cost κ (conS F F' dm dp) (conParams p o) :=
        fun h => by rw [hb.2 h] at h1; cases h1
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases e : budgetHit L F F' dm dp p o g κ
      · rfl
      · have := hb.1 e; omega

/-- **MC-T8′(g)(iii) (`classify_capped`), membership form, every state.** For every
pre-state `F` and every step-7 post-state `F′` (step 9 of `invoke` computes
`B := vetoB L F F′ dm dp p o` and `V := vetoV L F F′ dm dp p o`): `c ∈ B` iff some
triggered `GUARD(c, q, g, κ) ∈ F` has `g ≠ self` and
`min(E₀^{64}, fuel_c + 1) = fuel_c + 1`; and `c ∈ V` iff some triggered
`GUARD(c, q, g, κ) ∈ F` has `eval = false` and either `g = self`, or `g ≠ self` and
`min(E₀^{64}, fuel_c + 1) ≤ fuel_c`. -/
theorem classify_capped (L : Logic Fm Qm) (F F' dm dp : List (Fact Fm Qm)) (p o c : Nat) :
    (c ∈ vetoB L F F' dm dp p o ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧ touches (scope L κ) (dm ++ dp) = true ∧
      g ≠ SELF ∧
      min (L.cost κ (conS F F' dm dp) (conParams p o)) (fuel F g (deltaC (scope L κ) dm dp) + 1) =
        fuel F g (deltaC (scope L κ) dm dp) + 1) ∧
    (c ∈ vetoV L F F' dm dp p o ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧ touches (scope L κ) (dm ++ dp) = true ∧
      L.eval κ (conS F F' dm dp) (conParams p o) = false ∧
      (g = SELF ∨ (g ≠ SELF ∧
        min (L.cost κ (conS F F' dm dp) (conParams p o)) (fuel F g (deltaC (scope L κ) dm dp) + 1) ≤
          fuel F g (deltaC (scope L κ) dm dp)))) := by
  constructor
  · rw [mem_vetoB]
    constructor
    · rintro ⟨q, g, κ, hm, ht, hb⟩
      have hg : g ≠ SELF := by intro e; subst e; simp [budgetHit] at hb
      exact ⟨q, g, κ, hm, ht, hg, ((classify_capped_guard L F F' dm dp p o g κ hg).1).1 hb⟩
    · rintro ⟨q, g, κ, hm, ht, hg, hmin⟩
      exact ⟨q, g, κ, hm, ht, ((classify_capped_guard L F F' dm dp p o g κ hg).1).2 hmin⟩
  · rw [mem_vetoV]
    constructor
    · rintro ⟨q, g, κ, hm, ht, hv⟩
      by_cases hg : g = SELF
      · subst hg
        simp only [violHit, budgetHit, Bool.and_eq_true, Bool.not_eq_true'] at hv
        refine ⟨q, SELF, κ, hm, ht, ?_, Or.inl rfl⟩
        simpa using hv.2
      · have := ((classify_capped_guard L F F' dm dp p o g κ hg).2).1 hv
        exact ⟨q, g, κ, hm, ht, this.2, Or.inr ⟨hg, this.1⟩⟩
    · rintro ⟨q, g, κ, hm, ht, he, hg | ⟨hg, hmin⟩⟩
      · subst hg
        refine ⟨q, SELF, κ, hm, ht, ?_⟩
        simp [violHit, budgetHit, he]
      · exact ⟨q, g, κ, hm, ht, ((classify_capped_guard L F F' dm dp p o g κ hg).2).2 ⟨hmin, he⟩⟩

end Capping

/-! ## C-4.5-HOLDS: `holds(c, F)` and `holds_idS` (B-T5b) -/

/-- FS-4.5 `holds(c, F)` for a state constraint: evaluated on `F` read as the
post-state, with no principal. -/
def holds (c : Formula) (F : List FactL) : Bool := eval c (postS F) (metaParams 0)

/-- **`holds_idS`** (row C-4.5-HOLDS): a state constraint evaluated on the identity
transition, with any principal, is `holds`. -/
theorem holds_idS {c : Formula} {F : List FactL} {p : Nat} (h : c.stateC = true) :
    eval c (idS F) (metaParams p) = holds c F := by
  simp only [Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hpost, hprin⟩, hinvk⟩ := h
  rw [eval_params hprin hinvk _ (P := metaParams 0) (P' := metaParams p) rfl rfl rfl]
  exact (eval_congr (S := postS F) (S' := idS F) (post_seteq hpost fun x => SetEq.refl _) (PRel.refl _) 64).1

/-- **Inv-STATE in the `holds` form (MC-T5(b))** on Model-C4.4. -/
theorem inv_state_holds' {σ : St} (hr : Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : κ.stateC = true) : holds κ σ.F = true := by
  rw [← holds_idS (p := q) hst]; exact C44.inv_state hr c q g κ hm hst

namespace Cex

open Quintessence.C43.Cex

/-! ## B-T3-nv: a reachable state with a sealed frozen head -/

open Quintessence.C43.P2.KMapRun in
theorem kmap_step : metaCommitR genesis 1 script [7, 8, 9, 10] = .ok σK [7, 8, 9, 10] := by
  have hM : M0 = [7, 8, 9, 10] := (kmap_repaired_runs).1
  have h : isOk (mrunR g0 pK script M0) = true := (kmap_repaired_runs).2.1
  show metaCommitR g0 pK script [7, 8, 9, 10] = .ok (stOf (mrunR g0 pK script M0)) [7, 8, 9, 10]
  rw [hM] at h ⊢
  change isOk (metaCommitR g0 pK script [7, 8, 9, 10]) = true at h
  change metaCommitR g0 pK script [7, 8, 9, 10] =
    .ok (stOf (metaCommitR g0 pK script [7, 8, 9, 10])) [7, 8, 9, 10]
  generalize e : metaCommitR g0 pK script [7, 8, 9, 10] = r at h ⊢
  cases r with
  | ok σ M =>
    obtain ⟨_, _, _, hM', _⟩ := metaCommitR_ok e
    subst hM'; rfl
  | _ => cases h

open Quintessence.C43.P2.KMapRun in
theorem σK_reachable : Reachable σK := Steps.single (.mc 1 script [7, 8, 9, 10] kmap_step)

/-- **MC-T3 non-vacuity (`frozen_sealed_reachable`, B-T3-nv).** Some
Model-C4.4-reachable state has a frozen head with a `SEAL` fact. (In Model-C4.3
no such state exists: `FrozenLit.frozen_unsealed`.) -/
theorem frozen_sealed_reachable :
    ∃ σ, Reachable σ ∧ ∃ h a s o, Fact.rel h a .frozen s ∈ σ.F ∧ Fact.seal h o ∈ σ.F := by
  obtain ⟨_, _, h1, h2, _⟩ := Quintessence.C43.P2.KMapRun.kmap_repaired_runs
  exact ⟨_, σK_reachable, 7, _, _, 8, h1, h2⟩

/-! ## B-T8e: R4 Q1 from a reachable state -/

def S7 : Nat := 1007
def S8 : Nat := 1008

/-- `codePut` with the head written as the slot `S7`. -/
def codePutS : Code Formula Query :=
  { Asig := [.int], W := [S7], Rd := [S7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(S7, ⟨[], [.arg 0], tt⟩)], Out := [] }

/-- K's registration batch, written with a placeholder inside the code: register
`Map` (frozen) and `h_a`, install `put` naming `Map = #(0,0)`, seal it. -/
def q1SetupR : List MetaOpR :=
  [.base (.register [[.int]] .frozen), .base (.register [[.int]] .owner),
   .installOpS codePutS [(S7, .ph 0 0)], .base (.seal (.ph 0 0) (.ph 2 0))]

theorem q1_setup_step : metaCommitR genesis 1 q1SetupR [7, 8, 9] = .ok Q0 [7, 8, 9] := rfl
theorem q1_grant_step :
    metaCommitR Q0 1 [.base (.grant 2 [.lit 8] .transition 100 0 true)] [10] = .ok Q1 [10] := rfl

theorem Q0_reachable : Reachable Q0 := Steps.single (.mc 1 _ _ q1_setup_step)
theorem Q1_reachable : Reachable Q1 := Q0_reachable.step (.mc 1 _ _ q1_grant_step)

/-- **MC-T8′(e) (`q1_blocked_repaired`, B-T8e).** From genesis, K's batch (with
`#(0,0)` inside `codePut`) is admitted and resolves to `Q0`, in which the frozen
head `Map = 7` is sealed (so `Q0` is Model-C4.4-reachable). Then: (1) a `grant`
with `H = ∅` fails MO7; (2) `grant(2, {h_a}, transition)` succeeds (`Q1`, also
reachable); (3) the grantee's `installGuard(¬∃k. Map^ins(k), g)` fails MO5
(`{Map} ⊄ {h_a}`); (4) an honest `put` writing `Map` succeeds. The setup written
literally (Model-C4.3) is inadmissible. -/
theorem q1_blocked_repaired :
    metaCommitR genesis 1 q1SetupR [7, 8, 9] = .ok Q0 [7, 8, 9] ∧
    Reachable Q0 ∧ Fact.rel 7 1 .frozen [.int] ∈ Q0.F ∧ Fact.seal 7 9 ∈ Q0.F ∧
    metaCommitR Q0 1 [.base (.grant 2 [] .transition 100 0 true)] [10] = .unauthorized 0 ∧
    metaCommitR Q0 1 [.base (.grant 2 [.lit 8] .transition 100 0 true)] [10] = .ok Q1 [10] ∧
    Reachable Q1 ∧
    metaCommitR Q1 2 [.base (.installGuard noIns (.lit 10))] [11] = .unauthorized 0 ∧
    invoke L0 Q1 3 9 [.int 5] [] z0 = .ok ⟨Q1.F ++ [.user 7 [.int 5]], Q1.alloc⟩ [] [] ∧
    metaCommitP L0 genesis 1 [.register [[.int]] .frozen, .register [[.int]] .owner,
      .installOp codePut, .seal (.ph 0 0) (.ph 2 0)] [7, 8, 9] = .inadmissible :=
  ⟨rfl, Q0_reachable, by decide, by decide, rfl, rfl, Q1_reachable, rfl, rfl, rfl⟩

/-! ## B-PH: placeholders inside codes -/

def code9S : Code Formula Query :=
  { Asig := [.ident], W := [S7], Rd := [S7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(S7, ⟨[], [.arg 0], tt⟩)], Out := [] }
def code10S : Code Formula Query :=
  { Asig := [], W := [S8], Rd := [S8], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [], In := [(S8, ⟨[], [.mint 0 []], tt⟩)], Out := [] }
def code11S : Code Formula Query :=
  { Asig := [], W := [S8], Rd := [S8], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(S8, ⟨[(0, .ident)], [.var 0], .rel (.pre S8) [.var 0]⟩)], In := [], Out := [] }

/-- F-006's setup as **one** batch: register heads 7, 8, and install and seal
programs that name them through placeholders inside their codes. -/
def setupOne : List MetaOpR :=
  [.base (.register [[.ident], [.ident]] .owner),
   .installOpS code9S [(S7, .ph 0 0)], .installOpS code10S [(S8, .ph 0 1)],
   .installOpS code11S [(S8, .ph 0 1)],
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 2 0)), .base (.seal (.ph 0 1) (.ph 3 0))]

/-- **`Cex.dep_step1_onebatch` (row C-6-PH-CODE vector).** The one-commit form of
`Cex.dep_step1b_literal`, written with placeholders inside the codes, is admitted
and reaches F-006's `ρ1` in one commit. -/
theorem dep_step1_onebatch :
    metaCommitR genesis 1 setupOne [7, 8, 9, 10, 11] = .ok ρ1 [7, 8, 9, 10, 11] ∧
    metaCommitP L0 ρ0 1 [.installOp code9, .seal (.lit 7) (.lit 9)] [9] = .inadmissible := ⟨rfl, rfl⟩

def codeNS : Code Formula Query :=
  { Asig := [], W := [S7], Rd := [S7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [], Out := [] }

/-- **`Cex.placeholder_ill_defined_code`.** A placeholder inside a code that names
the operation's own mint (`#(0,0)` in op 0), or an out-of-range mint of an earlier
operation, gives `unauthorized(i)` for that operation. -/
theorem placeholder_ill_defined_code :
    metaCommitR ρN 1 [.installOpS codeNS [(S7, .ph 0 0)]] [8] = .unauthorized 0 ∧
    metaCommitR genesis 1 [.base (.register [[.ident]] .owner), .installOpS codeNS [(S7, .ph 0 1)]] [7, 8] =
      .unauthorized 1 ∧
    metaCommitR genesis 1 [.base (.register [[.ident]] .owner), .installOpS codeNS [(S7, .ph 0 0)]] [7, 8] =
      .ok ⟨[.rel 7 1 .owner [.ident], .op 8 1 codeN], genesisIds ++ [7, 8]⟩ [7, 8] := ⟨rfl, rfl, rfl⟩

/-- **`resolveR_prev_only` (FS-6: a placeholder refers only to earlier
operations).** A resolved placeholder `#(i′, j)` read from the slices `prev` of
the operations before the current one has `i′ < |prev|`; and `resolveGoR` resolves
operation `k` against exactly the `k` earlier slices. -/
theorem resolveR_prev_only :
    (∀ (prev : List (List Nat)) (i j x : Nat), (PH.ph i j).res prev = some x →
        i < prev.length ∧ ∃ l, prev[i]? = some l ∧ l[j]? = some x) ∧
    (∀ (ops : List MetaOpR) (prev : List (List Nat)) (k : Nat) (M : List Nat),
        prev.length = k → resolveGoR prev k ops M = resolveGoR prev prev.length ops M) := by
  refine ⟨fun prev i j x h => ?_, fun ops prev k M h => by rw [h]⟩
  simp only [PH.res, Option.bind_eq_some_iff] at h
  obtain ⟨l, hl, hx⟩ := h
  exact ⟨(List.getElem?_eq_some_iff.1 hl).1, l, hl, hx⟩

/-! ## B-T3-r2: R2-T1 on a frozen head, with placeholders inside codes -/

def codeRogueS : Code Formula Query :=
  { Asig := [.ident], W := [S7], Rd := [S7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(S7, ⟨[], [.arg 0], tt⟩)], Out := [] }

theorem ρF_step : metaCommitR genesis 1 [.base (.register [[.ident]] .frozen)] [7] = .ok ρF [7] := rfl
theorem ρF_reachable : Reachable ρF := Steps.single (.mc 1 _ _ ρF_step)

/-- **`Cex.r2t1_blocked_repaired` (B-T3-r2).** On the reachable state `ρF` (frozen
head 7 registered in an earlier commit), the owner cannot seal a rogue writer into
head 7, whether the code names head 7 literally or through a slot, alone or in one
batch (`7 ∉ regc_ws`); so the rogue program cannot write it. -/
theorem r2t1_blocked_repaired :
    Reachable ρF ∧
    metaCommitR ρF 1 [.installOpS codeRogueS [(S7, .lit 7)]] [8] =
      .ok ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ [8] ∧
    metaCommitR ρF 1 [.installOpS codeRogueS [(S7, .lit 7)], .base (.seal (.lit 7) (.ph 0 0))] [8] =
      .unauthorized 1 ∧
    metaCommitR ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ 1 [.base (.seal (.lit 7) (.lit 8))] [] =
      .unauthorized 0 ∧
    invoke L0 ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ 1 8 [.id 7] [] z0 = .sealed [7] :=
  ⟨ρF_reachable, rfl, rfl, rfl, rfl⟩

/-! ## B-T2-chk: F-006's attacks, through `metaCommitR` -/

theorem inv_id_attack_blocked_R :
    metaCommitR genesis 1 [.base (.grant 2 [.lit 99] .state 0 0 true)] [7] = .unauthorized 0 := rfl

theorem nores_attack_blocked_R :
    metaCommitR genesis 1 [.base (.register [[.ident]] .owner), .base (.grant 2 [.ph 0 0] .state 0 0 true)]
      [7, 8] = .ok τ1 [7, 8] ∧
    metaCommitR τ1 1 [.base (.revoke (.lit 8))] [] = .ok τ2 [] ∧
    metaCommitR τ2 1 [.base (.grant 2 [.lit 8] .state 0 0 true)] [9] = .unauthorized 0 ∧
    Reachable τ2 :=
  ⟨rfl, rfl, rfl, (Steps.single (.mc 1 _ _ (rfl : metaCommitR genesis 1 [.base (.register [[.ident]] .owner),
      .base (.grant 2 [.ph 0 0] .state 0 0 true)] [7, 8] = .ok τ1 [7, 8]))).tail
      (.mc 1 _ _ (rfl : metaCommitR τ1 1 [.base (.revoke (.lit 8))] [] = .ok τ2 []))⟩

/-- The same attack through a code constant (`8` written literally inside the
code, and also through a slot bound to the literal `8`): H1 rejects the dead `8`. -/
theorem nores_code_constant_blocked_R :
    metaCommitR τ2 1 [.base (.installOp codeConst)] [9] = .unauthorized 0 := rfl

/-! ## B-T5c: F-006 `inv_state_false`, set up in one batch -/

def cStateS : Formula :=
  .disj (.ex 0 .ident (.neg (.rel (.post S7) [.var 0])))
        (.neg (.ex 1 .ident (.rel (.post S7) [.var 1])))

def code20S : Code Formula Query :=
  { Asig := [], W := [S7], Rd := [S7], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [], In := [(S7, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

/-- F-006's `inv_state_false` setup as one repaired batch: register 7, install and
seal the minting writer, install the own state constraint `cState` on 7. -/
def setupSR : List MetaOpR :=
  [.base (.register [[.ident]] .owner), .installOpS code20S [(S7, .ph 0 0)],
   .base (.seal (.ph 0 0) (.ph 1 0)), .installGuardS cStateS [(S7, .ph 0 0)] (.lit SELF)]

/-- **`Cex.inv_state_attack_blocked_R` (B-T5c).** The violating invocation is
vetoed, on a Model-C4.4-reachable state. -/
theorem inv_state_attack_blocked_R :
    metaCommitR genesis 1 setupSR [7, 8, 9] = .ok s1 [7, 8, 9] ∧ Reachable s1 ∧
    L0.stateC cState = true ∧
    invoke L0 s1 2 8 [] [] z10 = .veto [] [9] :=
  ⟨rfl, Steps.single (.mc 1 _ _ (rfl : metaCommitR genesis 1 setupSR [7, 8, 9] = .ok s1 [7, 8, 9])), rfl, rfl⟩

/-! ## B-T6-chk, B-T8g, B-T14c, B-T21b re-runs -/

/-- `Cex.ρ1_reachable` re-run on Model-C4.4 (in one commit and in two). -/
theorem ρ1_reachable_R : Reachable ρ1 :=
  Steps.single (.mc 1 _ _ (dep_step1_onebatch).1)

theorem σA_reachable_R : Reachable σA := ρ1_reachable_R.step (.inv 2 10 [] [] _ _ _ dep_step2)
theorem σB_reachable_R : Reachable σB := σA_reachable_R.step (.inv 3 11 [] [] _ _ _ dep_step3)

/-- **`Cex.p11_second_guard` through `metaCommitR` (B-T8g-i).** -/
theorem p11_second_guard_R :
    metaCommitR ρG 2 [.base (.installGuard noPost7 (.lit 8))] [9] = .ok ρG1 [9] ∧
    metaCommitR ρG1 2 [.base (.installGuard noPost7 (.lit 8))] [10] = .unauthorized 0 ∧
    metaCommitR ρG 2 [.base (.installGuard noPost7 (.lit 8)), .base (.installGuard noPost7 (.lit 8))]
      [9, 10] = .unauthorized 1 := ⟨rfl, rfl, rfl⟩

theorem ρE2_reachable_R : Reachable ρE2 := reachable_of_c43 ρE2_reachable
theorem ρX2_reachable_R : Reachable ρX2 := reachable_of_c43 ρX2_reachable

/-- **MC-T8′(g)(ii) unrestricted form is false (B-T8g-neg)**, on a
Model-C4.4-reachable state. -/
theorem exposure_every_invocation_false_R :
    Reachable ρE2 ∧ invoke L0 ρE2 3 8 [] [] z11 = .veto [10] [] ∧ GK ρE2.F 1 [7] = [9] ∧
    sumL (GK ρE2.F 1 [7]) (fun g => fuel ρE2.F g (deltaG ρE2.F (dmOf code20 3 [] [] z11 ρE2.F)
      (dpOf code20 3 [] [] z11 ρE2.F) g)) = 0 ∧
    0 < sumL (memG ρE2.F (dmOf code20 3 [] [] z11 ρE2.F) (dpOf code20 3 [] [] z11 ρE2.F) (GK ρE2.F 1 [7]))
      (fun e => L0.cost e.2.2 (conS ρE2.F (FpOf code20 3 [] [] z11 ρE2.F) (dmOf code20 3 [] [] z11 ρE2.F)
        (dpOf code20 3 [] [] z11 ρE2.F)) (conParams 3 8)) :=
  ⟨ρE2_reachable_R, (exposure_every_invocation_false).2⟩

/-- **Non-vacuity of `C44.exposure_bound` (B-T8g-ii)**: it applies on the
Model-C4.4-reachable `ρX2` to an admitted invocation whose left side is positive. -/
theorem exposure_bound_instance_R :
    0 < sumL (memG ρX2.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F))) (ρX3.F.filter (fun f => decide (f ∉ ρX2.F)))
        (GK ρX2.F 1 [7]))
      (fun e => L0.cost e.2.2 (conS ρX2.F ρX3.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F)))
        (ρX3.F.filter (fun f => decide (f ∉ ρX2.F)))) (conParams 3 8)) ∧
    sumL (memG ρX2.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F))) (ρX3.F.filter (fun f => decide (f ∉ ρX2.F)))
        (GK ρX2.F 1 [7]))
      (fun e => L0.cost e.2.2 (conS ρX2.F ρX3.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F)))
        (ρX3.F.filter (fun f => decide (f ∉ ρX2.F)))) (conParams 3 8)) ≤
    sumL (GK ρX2.F 1 [7]) (fun g => fuel ρX2.F g
      (deltaG ρX2.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F))) (ρX3.F.filter (fun f => decide (f ∉ ρX2.F))) g)) :=
  ⟨(exposure_bound_instance).1, C44.exposure_bound ρX2_reachable_R x_invoke 1 [7]⟩

/-- **Non-vacuity of `classify_capped` (B-T8g-iii)** on the reachable `ρE2`: the
granted guard 10 (fuel 0) is in `B` because `min(E₀^{64}, 0 + 1) = 1`. -/
theorem classify_capped_instance :
    Reachable ρE2 ∧ invoke L0 ρE2 3 8 [] [] z11 = .veto [10] [] ∧
    10 ∈ vetoB L0 ρE2.F (FpOf code20 3 [] [] z11 ρE2.F) (dmOf code20 3 [] [] z11 ρE2.F)
      (dpOf code20 3 [] [] z11 ρE2.F) 3 8 ∧
    min (L0.cost noPost7 (conS ρE2.F (FpOf code20 3 [] [] z11 ρE2.F) (dmOf code20 3 [] [] z11 ρE2.F)
      (dpOf code20 3 [] [] z11 ρE2.F)) (conParams 3 8))
      (fuel ρE2.F 9 (deltaC (scope L0 noPost7) (dmOf code20 3 [] [] z11 ρE2.F) (dpOf code20 3 [] [] z11 ρE2.F)) + 1)
      = fuel ρE2.F 9 (deltaC (scope L0 noPost7) (dmOf code20 3 [] [] z11 ρE2.F)
          (dpOf code20 3 [] [] z11 ρE2.F)) + 1 := by
  refine ⟨ρE2_reachable_R, rfl, by decide, by decide⟩

/-- MC-T14′(c) instance, on a Model-C4.4-reachable state (B-T14c). -/
theorem fuel_exhaustion_instance_R :
    Reachable ρE2 ∧ ∃ B V, invoke L0 ρE2 3 8 [] [] z11 = .veto B V ∧ 10 ∈ B :=
  ⟨ρE2_reachable_R, fuel_exhaustion_instance⟩

/-- **`Cex.z4_blocked` through `metaCommitR` (B-T21b).** -/
theorem z4_blocked_R :
    L0.stateC z4c = false ∧
    metaCommitR genesis 1 [.base (.register [[.ident]] .owner), .base (.grant 2 [.ph 0 0] .state 0 0 true)]
      [7, 8] = .ok z4s [7, 8] ∧
    metaCommitR z4s 2 [.base (.installGuard z4c (.lit 8))] [9] = .unauthorized 0 := ⟨rfl, rfl, rfl⟩

end Cex

end Quintessence.C44
