import Quintessence.C5.InvType
import Quintessence.C5.Run

/-!
# Concrete vectors re-run on C-5's machine with E₅ (phase 7): RC-13 (B-T2-chk), RC-27 (B-T21b),
# RC-28 (MC-T25), RC-29 (B-T8g-i), RC-32 (B-T14c), RC-35 (B-T5c, B-T6-chk, B-T8g-neg)

Status: **Machine-checked** by kernel evaluation (`rfl`/`decide`), on `L5 Hs (cost5 Hs)`: L₅ with the
**real** E₅ cost (`cost5`), and the stand-in `H` of `Run.lean` (nothing depends on the choice: no
vector uses `H`). Every commit is `metaCommitP`, every invocation C-5's `invoke` (FS-7 with `Rel`
arguments, Δ4), every reachable state is built from those steps. The C-4.12 originals are
`C412.VecC` (L0C) and `C43.Cex`; the vectors are written with atom arguments only, as in C-4.12.

* B-T2-chk (MC-T2): `inv_id_attack_blocked5`, `nores_attack_blocked5`, `nores_code_constant_blocked5`.
* B-T5c (MC-T5(c), Inv-STATE attack): `inv_state_attack_blocked5`.
* B-T6-chk (MC-T6′(i)): `dep_pair_agrees5` (`dead` per read set, two reachable states).
* B-T8g-i, C-6-MO5 (one guard per grant): `p11_second_guard5`.
* B-T8g-neg, B-T14c: `exposure_every_invocation_false5`, `fuel_exhaustion_instance5` (a granted guard
  with fuel 0 is over budget under E₅).
* B-T21b (MC-T21(b), R3 Z4): `z4_blocked5`.
* MC-T25 (RC-28): totality (`eval_total5`), ill-sorted atoms false (`atom_illsorted_false5`), and
  the concrete checks `p9_checks5`, with C-5's new cases (Fix 46: `$i` on a `Rel` value is `⊥`,
  `ARG_i` on a non-`Rel` value is `∅`; `ser` on `Int` is `⊥`; a let variable bound to `⊥`).
* B-T8e (phase 8/9, RC-35): checks (1)–(3) `q1_checks5`; check (4), the honest `put` on a
  **sealed frozen** head, `q1_frozen_sealed5` (phase 9: needs a batch placeholder inside the
  installed code, FS-6 item 37, the repair of spec issue 32; the literal forms stay refused).
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Quintessence.C5.Vec

open Quintessence.C43 (Val Srt Str Ref PH SELF Kind Mode Struct env0 ρ0 atomIn)
open Quintessence.C5.Run (Hs)

abbrev St := State Formula Query
abbrev Lv : Logic5 Formula Query := L5 Hs (cost5 Hs)

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))

/-! ## B-T2-chk -/

def τ1 : St := ⟨[.rel 7 1 .owner [.ident], .grant 8 1 2 [7] .state 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩
def τ2 : St := ⟨[.rel 7 1 .owner [.ident]], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩

theorem τ1_step :
    metaCommitP Lv genesis 1 [.register [[.ident]] .owner, .grant 2 [.ph 0 0] .state 0 0 true] [7, 8] =
      .ok τ1 [7, 8] := rfl
theorem τ2_step : metaCommitP Lv τ1 1 [.revoke (.lit 8)] [] = .ok τ2 [] := rfl
theorem τ2_reachable : Reachable Lv τ2 :=
  .tail (.tail (.refl _) (.mc 1 _ _ τ1_step)) (.mc 1 _ _ τ2_step)

/-- F-006 `inv_id_false`: a grant naming the unallocated Ident `99` fails MO7. -/
theorem inv_id_attack_blocked5 :
    metaCommitP Lv genesis 1 [.grant 2 [.lit 99] .state 0 0 true] [7] = .unauthorized 0 := rfl

/-- F-006 `nores_false`: after grant 8 is revoked, a grant naming the dead Ident `8` fails. -/
theorem nores_attack_blocked5 :
    metaCommitP Lv τ2 1 [.grant 2 [.lit 8] .state 0 0 true] [9] = .unauthorized 0 ∧ Reachable Lv τ2 :=
  ⟨rfl, τ2_reachable⟩

def codeConst : Code Formula Query :=
  { Asig := [], W := [], Rd := [], Wsig := [], β := (0, 0, 0),
    G := [([103], .eq (.const (.id 8)) (.const (.id 8)))], N := [], Dl := [], In := [], Out := [] }

/-- The same attack through a code constant: H1 rejects the dead Ident `8`. -/
theorem nores_code_constant_blocked5 :
    metaCommitP Lv τ2 1 [.installOp codeConst] [9] = .unauthorized 0 := rfl

/-! ## B-T5c: the Inv-STATE attack -/

def cState : Formula :=
  .disj (.ex 0 .ident (.neg (.rel (.post 7) [.var 0])))
        (.neg (.ex 1 .ident (.rel (.post 7) [.var 1])))

/-- The minting writer of head 7. -/
def code20 : Code Formula Query :=
  { Asig := [], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [], In := [(7, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

def ρN : St := ⟨[.rel 7 1 .owner [.ident]], [0, 1, 2, 3, 4, 5, 6, 7]⟩
def s1 : St := ⟨[.rel 7 1 .owner [.ident], .op 8 1 code20, .seal 7 8, .guard 9 1 SELF cState],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
def z10 : Nat × List Val → Nat := fun _ => 10

theorem ρN_step : metaCommitP Lv genesis 1 [.register [[.ident]] .owner] [7] = .ok ρN [7] := rfl
theorem ρN_reachable : Reachable Lv ρN := .tail (.refl _) (.mc 1 _ _ ρN_step)
theorem s1_step :
    metaCommitP Lv ρN 1 [.installOp code20, .seal (.lit 7) (.ph 0 0), .installGuard cState (.lit SELF)]
      [8, 9] = .ok s1 [8, 9] := rfl
theorem s1_reachable : Reachable Lv s1 := .tail ρN_reachable (.mc 1 _ _ s1_step)

/-- **B-T5c on C-5/E₅**: the invocation that would break the installed state constraint is vetoed. -/
theorem inv_state_attack_blocked5 :
    Reachable Lv s1 ∧ cState.stateC = true ∧ invoke Lv s1 2 8 [] [] z10 = .veto [] [9] :=
  ⟨s1_reachable, rfl, rfl⟩

/-! ## B-T6-chk (MC-T6′(i), F-006 `dep_false`) -/

def code9 : Code Formula Query :=
  { Asig := [.atom .ident], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [], In := [(7, ⟨[], [.arg 0], tt⟩)], Out := [] }
def code10 : Code Formula Query :=
  { Asig := [], W := [8], Rd := [8], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [], In := [(8, ⟨[], [.mint 0 []], tt⟩)], Out := [] }
def code11 : Code Formula Query :=
  { Asig := [], W := [8], Rd := [8], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(8, ⟨[(0, .ident)], [.var 0], .rel (.pre 8) [.var 0]⟩)], In := [], Out := [] }

def meta0 : List (Fact Formula Query) :=
  [.rel 7 1 .owner [.ident], .rel 8 1 .owner [.ident], .op 9 1 code9, .op 10 1 code10,
   .op 11 1 code11, .seal 7 9, .seal 8 10, .seal 8 11]
def ρ0 : St := ⟨[.rel 7 1 .owner [.ident], .rel 8 1 .owner [.ident]], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩
def ρ1 : St := ⟨meta0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩
def σA : St := ⟨meta0 ++ [.user 8 [.id 12]], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩
def σB : St := ⟨meta0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩
def z12 : Nat × List Val → Nat := fun _ => 12

theorem dep_step1a :
    metaCommitP Lv genesis 1 [.register [[.ident], [.ident]] .owner] [7, 8] = .ok ρ0 [7, 8] := rfl
theorem dep_step1b :
    metaCommitP Lv ρ0 1 [.installOp code9, .installOp code10, .installOp code11,
      .seal (.lit 7) (.ph 0 0), .seal (.lit 8) (.ph 1 0), .seal (.lit 8) (.ph 2 0)] [9, 10, 11] =
      .ok ρ1 [9, 10, 11] := rfl
theorem dep_step2 : invoke Lv ρ1 2 10 [] [] z12 = .ok σA [(0, [], 12)] [] := rfl
theorem dep_step3 : invoke Lv σA 3 11 [] [] z12 = .ok σB [] [] := rfl

theorem σA_reachable : Reachable Lv σA :=
  .tail (.tail (.tail (.refl _) (.mc 1 _ _ dep_step1a)) (.mc 1 _ _ dep_step1b)) (.inv 2 10 [] [] _ _ _ dep_step2)
theorem σB_reachable : Reachable Lv σB := .tail σA_reachable (.inv 3 11 [] [] _ _ _ dep_step3)

/-- **B-T6-chk on C-5/E₅**: on two reachable states with the same read set, invoking 9 with the
dead Ident 12 gives `dead [12]` in both (`dead` is per read set). -/
theorem dep_pair_agrees5 :
    Reachable Lv σA ∧ Reachable Lv σB ∧
    invoke Lv σA 2 9 [.atom (.id 12)] [] z12 = .dead [12] ∧
    invoke Lv σB 2 9 [.atom (.id 12)] [] z12 = .dead [12] :=
  ⟨σA_reachable, σB_reachable, rfl, rfl⟩

/-! ## B-T8g-i, C-6-MO5: one guard per grant -/

def noPost7 : Formula := .neg (.ex 0 .ident (.rel (.post 7) [.var 0]))
def ρG : St := ⟨[.rel 7 1 .owner [.ident], .grant 8 1 2 [7] .transition 100 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩
def ρG1 : St := ⟨ρG.F ++ [.guard 9 2 8 noPost7], ρG.alloc ++ [9]⟩

theorem ρG_step :
    metaCommitP Lv genesis 1 [.register [[.ident]] .owner, .grant 2 [.ph 0 0] .transition 100 0 true]
      [7, 8] = .ok ρG [7, 8] := rfl

/-- **B-T8g-i on C-5/E₅**: a second guard under the same grant fails MO5 (alone or in one batch). -/
theorem p11_second_guard5 :
    Reachable Lv ρG ∧
    metaCommitP Lv ρG 2 [.installGuard noPost7 (.lit 8)] [9] = .ok ρG1 [9] ∧
    metaCommitP Lv ρG1 2 [.installGuard noPost7 (.lit 8)] [10] = .unauthorized 0 ∧
    metaCommitP Lv ρG 2 [.installGuard noPost7 (.lit 8), .installGuard noPost7 (.lit 8)] [9, 10] =
      .unauthorized 1 :=
  ⟨.tail (.refl _) (.mc 1 _ _ ρG_step), rfl, rfl, rfl⟩

/-! ## B-T8g-neg, B-T14c -/

def ρE1 : St := ⟨ρN.F ++ [.op 8 1 code20, .seal 7 8, .grant 9 1 2 [7] .transition 0 0 true],
  ρN.alloc ++ [8, 9]⟩
def ρE2 : St := ⟨ρE1.F ++ [.guard 10 2 9 noPost7], ρE1.alloc ++ [10]⟩
def z11 : Nat × List Val → Nat := fun _ => 11

theorem e_step1 :
    metaCommitP Lv ρN 1 [.installOp code20, .seal (.lit 7) (.ph 0 0), .grant 2 [.lit 7] .transition 0 0 true]
      [8, 9] = .ok ρE1 [8, 9] := rfl
theorem e_step2 : metaCommitP Lv ρE1 2 [.installGuard noPost7 (.lit 9)] [10] = .ok ρE2 [10] := rfl
theorem ρE2_reachable : Reachable Lv ρE2 :=
  .tail (.tail ρN_reachable (.mc 1 _ _ e_step1)) (.mc 2 _ _ e_step2)

theorem e_veto : invoke Lv ρE2 3 8 [] [] z11 = .veto [10] [] := rfl

/-- **B-T8g-neg on C-5/E₅**: an invocation is vetoed by the budget of a granted guard with fuel 0,
so "every invocation is admitted" fails; `G_K` is the grant 9. -/
theorem exposure_every_invocation_false5 :
    Reachable Lv ρE2 ∧ invoke Lv ρE2 3 8 [] [] z11 = .veto [10] [] ∧ G.GK ρE2.F 1 [7] = [9] :=
  ⟨ρE2_reachable, e_veto, rfl⟩

/-- **B-T14c instance on C-5/E₅** (MC-T14′(c), `fuel_exhaustion_L5E`'s conclusion on a reachable
state). -/
theorem fuel_exhaustion_instance5 :
    Reachable Lv ρE2 ∧ ∃ B V, invoke Lv ρE2 3 8 [] [] z11 = .veto B V ∧ 10 ∈ B :=
  ⟨ρE2_reachable, [10], [], e_veto, by decide⟩

/-! ## B-T21b (MC-T21(b), R3 Z4) -/

/-- `c₁ := invoked = ⊥ ∨ ∃k:Num. (k = #x.Node^post(x) ∧ ¬ k < 5)`. -/
def z4c : Formula :=
  .disj .invkBot (.ex 0 .num (.conj (.count (.var 0) [(1, .ident)] (.rel (.post 7) [.var 1]))
    (.neg (.lt (.var 0) (.const (.num 5))))))

theorem z4_step :
    metaCommitP Lv genesis 1 [.register [[.ident]] .owner, .grant 2 [.ph 0 0] .state 0 0 true] [7, 8] =
      .ok τ1 [7, 8] := rfl

/-- **MC-T21(b) on C-5/E₅.** `c₁` is not a state constraint, and the grantee's `installGuard(c₁)`
under the `kind = state` grant fails MO5. -/
theorem z4_blocked5 :
    z4c.stateC = false ∧ Reachable Lv τ1 ∧
    metaCommitP Lv τ1 2 [.installGuard z4c (.lit 8)] [9] = .unauthorized 0 :=
  ⟨rfl, .tail (.refl _) (.mc 1 _ _ z4_step), rfl⟩

/-! ## MC-T25 (P9 sanity), RC-28 -/

/-- **MC-T25(a)**: satisfaction and every `E₅^u` are total on every input (ill-sorted included). -/
theorem eval_total5 (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) (u : Nat) :
    (∃ b, eval H φ S P = b) ∧ (∃ n, costU5 u H φ S P = n) := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **MC-T25(b)**: a relation atom whose argument tuple does not match the relation's sorts is
false (rows well-sorted, e.g. by Inv-TYPE, `typed_reachable_L5E`). -/
theorem atom_illsorted_false5 (H : Str → Str) {D : List Val} {N : Nat} {S : Struct} {P : Params}
    {r : Ref} {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)} {ss : List Srt}
    (hS : ∀ t ∈ S r, sortsMatch ss t = true) (hbad : sortsMatch ss (ts.map (evalT H P env)) = false) :
    evalD H D N S P (.rel r ts) env ρ = false := by
  simp only [evalD, atomIn, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (fun hm => by rw [hS _ hm] at hbad; cases hbad)

def p9S : Struct := fun r => if r = .post 7 then [[.str [104]]] else []
def Prel : Params := ⟨[.rel [[.int 1]], .atom (.int 3)], [], [], .prin 1, some 0⟩

/-- **MC-T25 concrete checks on L₅** (C-4.12's four, and C-5's new cases): `len(5) = ⊥`;
`1 < true` false; `post7(5)` false on a `Str` relation; `post7("h")` true; `$0` on a `Rel`
argument is `⊥` (so `$0 = $0` is false); `ARG_1` on an atom argument is `∅`; `ser(5) = ⊥`;
`5 · "h" = ⊥`; a LET-CAT over pieces of the wrong sort binds `⊥` and every atom on it is false,
while `ARG_0(1)` holds. -/
theorem p9_checks5 :
    evalT Hs Prel env0 (.len (.const (.int 5))) = .bot ∧
    eval Hs (.lt (.const (.int 1)) (.const (.bool true))) p9S Prel = false ∧
    eval Hs (.rel (.post 7) [.const (.int 5)]) p9S Prel = false ∧
    eval Hs (.rel (.post 7) [.const (.str [104])]) p9S Prel = true ∧
    evalT Hs Prel env0 (.arg 0) = .bot ∧
    eval Hs (.eq (.arg 0) (.arg 0)) p9S Prel = false ∧
    eval Hs (.ex 0 .int (.argRel 1 [.var 0])) p9S Prel = false ∧
    eval Hs (.argRel 0 [.const (.int 1)]) p9S Prel = true ∧
    evalT Hs Prel env0 (.ser (.const (.int 5))) = .bot ∧
    evalT Hs Prel env0 (.mul (.const (.int 5)) (.const (.str [104]))) = .bot ∧
    eval Hs (.letCat 2 [(0, .int)] (.var 0) (.var 0) (.argRel 0 [.var 0]) (.eq (.var 2) (.var 2)))
      p9S Prel = false := by
  decide

/-! ## B-T8e (MC-T8′(e), R4's Q1 checks): checks (1)–(3) (phase 8), check (4) (phase 9, spec issue 32 repaired) -/

/-- C-4.12's `codePut` on C-5: `put(k)` inserts `k` into the frozen `Map = 7`. -/
def codePut : Code Formula Query :=
  { Asig := [.atom .int], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(7, ⟨[], [.arg 0], tt⟩)], Out := [] }

/-- K (principal 1): frozen `Map = 7`, owner-mode `h_a = 8`. -/
def q1SetupA : List (MetaOpP Formula Query) := [.register [[.int]] .frozen, .register [[.int]] .owner]
/-- Installing `put` and sealing it on `Map` in a later commit. -/
def q1SetupB : List (MetaOpP Formula Query) := [.installOp codePut, .seal (.lit 7) (.ph 0 0)]
/-- The one-batch form: `codePut` names `Map` by the literal 7, so 7 is a literal of the batch. -/
def q1SetupOne : List (MetaOpP Formula Query) :=
  [.register [[.int]] .frozen, .register [[.int]] .owner, .installOp codePut, .seal (.ph 0 0) (.ph 2 0)]

def Q00 : St := ⟨[.rel 7 1 .frozen [.int], .rel 8 1 .owner [.int]], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩
def Q01 : St := ⟨Q00.F ++ [.grant 9 1 2 [8] .transition 100 0 true], Q00.alloc ++ [9]⟩

/-- `¬∃k. Map^ins(k)`. -/
def noIns : Formula := .neg (.ex 0 .int (.rel (.ins 7) [.var 0]))

theorem q1_setup_stepA5 : metaCommitP Lv genesis 1 q1SetupA [7, 8] = .ok Q00 [7, 8] := rfl
theorem q1_grant_step5 :
    metaCommitP Lv Q00 1 [.grant 2 [.lit 8] .transition 100 0 true] [9] = .ok Q01 [9] := rfl
theorem Q01_reachable5 : Reachable Lv Q01 :=
  .tail (.tail (.refl _) (.mc 1 _ _ q1_setup_stepA5)) (.mc 1 _ _ q1_grant_step5)

/-- **B-T8e checks (1)–(3) on C-5/E₅** (C-4.12 `C413.Cex.q1_blocked_repairedE`): with a frozen
`Map = 7` of principal 1 and an owner head `h_a = 8`, (1) a `grant` with `H = ∅` fails MO7; (2)
`grant(2, {h_a}, transition, …)` succeeds; (3) the grantee's `installGuard(¬∃k. Map^ins(k), g)`
fails MO5 (`{7} ⊄ {8}`). -/
theorem q1_checks5 :
    metaCommitP Lv genesis 1 q1SetupA [7, 8] = .ok Q00 [7, 8] ∧
    Fact.rel 7 1 .frozen [.int] ∈ Q00.F ∧
    metaCommitP Lv Q00 1 [.grant 2 [] .transition 100 0 true] [9] = .unauthorized 0 ∧
    metaCommitP Lv Q00 1 [.grant 2 [.lit 8] .transition 100 0 true] [9] = .ok Q01 [9] ∧
    Reachable Lv Q01 ∧
    metaCommitP Lv Q01 2 [.installGuard noIns (.lit 9)] [10] = .unauthorized 0 :=
  ⟨rfl, by decide, rfl, rfl, Q01_reachable5, rfl⟩

/-! ### Check (4) after the repair of spec issue 32 (phase 9)

At commit ccc3b22 (phase 8) this file proved `q1_frozen_seal_blocked5`: on the C5 model without
batch placeholders inside codes, the frozen `Map` could never be sealed. FS-6 item 37 is now modelled
(`MetaOpP.installOpS`), and K's registration batch is C-4.12's `q1SetupR` (`C44.Checks`): `codePut`
names `Map` by the slot `S7 := 1007`, bound to `#(0,0)`. -/

def S7 : Nat := 1007

/-- `codePut` with the head written as the slot `S7` (C-4.12 `C44.Checks.codePutS`). -/
def codePutS : Code Formula Query :=
  { Asig := [.atom .int], W := [S7], Rd := [S7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(S7, ⟨[], [.arg 0], tt⟩)], Out := [] }

/-- K's registration batch with a placeholder inside the code (C-4.12 `q1SetupR`): register the frozen
`Map` and `h_a`, install `put` naming `Map = #(0,0)`, seal `put` on `Map`. -/
def q1SetupR5 : List (MetaOpP Formula Query) :=
  [.register [[.int]] .frozen, .register [[.int]] .owner, .installOpS codePutS [(S7, .ph 0 0)],
   .seal (.ph 0 0) (.ph 2 0)]

def Q0s : St := ⟨Q00.F ++ [.op 9 1 codePut, .seal 7 9], Q00.alloc ++ [9]⟩
def Q1s : St := ⟨Q0s.F ++ [.grant 10 1 2 [8] .transition 100 0 true], Q0s.alloc ++ [10]⟩

theorem q1_setup_stepR5 : metaCommitP Lv genesis 1 q1SetupR5 [7, 8, 9] = .ok Q0s [7, 8, 9] := rfl
theorem q1_grant_stepR5 :
    metaCommitP Lv Q0s 1 [.grant 2 [.lit 8] .transition 100 0 true] [10] = .ok Q1s [10] := rfl
theorem Q0s_reachable5 : Reachable Lv Q0s := .tail (.refl _) (.mc 1 _ _ q1_setup_stepR5)
theorem Q1s_reachable5 : Reachable Lv Q1s := .tail Q0s_reachable5 (.mc 1 _ _ q1_grant_stepR5)

/-- **B-T8e, all four checks, on C-5/E₅** (C-4.12 `C413.Cex.q1_blocked_repairedE`; RC-35). K's
one-batch setup with `#(0,0)` inside `codePut` is admitted and reaches `Q0s`, in which `Map = 7` is
frozen and **sealed** by `put = 9`; (1) `grant` with `H = ∅` fails MO7; (2) `grant(2, {h_a}, …)`
succeeds; (3) the grantee's `installGuard(¬∃k. Map^ins(k), g)` fails MO5; (4) the honest `put(5)`
by a third principal succeeds on the sealed frozen head. The batch's literal form (the code names
`Map` by the literal 7) stays inadmissible and a later seal stays `unauthorized`, as FS-6 says
("for a frozen head this is the only way to seal it"). -/
theorem q1_frozen_sealed5 :
    metaCommitP Lv genesis 1 q1SetupR5 [7, 8, 9] = .ok Q0s [7, 8, 9] ∧ Reachable Lv Q0s ∧
    Fact.rel 7 1 .frozen [.int] ∈ Q0s.F ∧ Fact.seal 7 9 ∈ Q0s.F ∧
    metaCommitP Lv Q0s 1 [.grant 2 [] .transition 100 0 true] [10] = .unauthorized 0 ∧
    metaCommitP Lv Q0s 1 [.grant 2 [.lit 8] .transition 100 0 true] [10] = .ok Q1s [10] ∧
    Reachable Lv Q1s ∧
    metaCommitP Lv Q1s 2 [.installGuard noIns (.lit 10)] [11] = .unauthorized 0 ∧
    invoke Lv Q1s 3 9 [.atom (.int 5)] [] Quintessence.C5.Run.zf =
      .ok ⟨Q1s.F ++ [.user 7 [.int 5]], Q1s.alloc⟩ [] [] ∧
    metaCommitP Lv genesis 1 q1SetupOne [7, 8, 9] = .inadmissible ∧
    metaCommitP Lv Q00 1 q1SetupB [9] = .unauthorized 1 :=
  ⟨q1_setup_stepR5, Q0s_reachable5, by decide, by decide, rfl, q1_grant_stepR5, Q1s_reachable5, rfl, rfl,
    rfl, rfl⟩

/-! ## RC-35: a `Rel`-argument run on C-5/E₅ (phase 8) -/

/-- `Run.lean`'s concrete `Rel`-argument run (`in(seq ["ab","cd"])`, `WF_Seq` guard, `CAT`
insertion), re-run with the real E₅ cost: same commits, same post-state. -/
theorem rel_arg_run5 :
    metaCommitP Lv (genesis : St) 1 Quintessence.C5.Run.commitA [7] = .ok Quintessence.C5.Run.σ0 [7] ∧
    metaCommitP Lv Quintessence.C5.Run.σ0 1 Quintessence.C5.Run.commitB [8] = .ok Quintessence.C5.Run.σ1 [8] ∧
    invoke Lv Quintessence.C5.Run.σ1 2 8 [inC Quintessence.C5.Run.argOK] [] Quintessence.C5.Run.zf =
      .ok Quintessence.C5.Run.σ2 [] [] :=
  ⟨rfl, rfl, rfl⟩

end Quintessence.C5.Vec
