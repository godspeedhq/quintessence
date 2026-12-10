import Quintessence.C41.Core

/-!
# F-006's counterexample runs replayed on Model-C4.1 (MC-T2, MC-T5(c), MC-T6′, MC-T8′(e), MC-T21(b))

Status: **Machine-checked** by kernel evaluation (`rfl`).

Each F-006 refutation of C-4 (`Quintessence.C4.Cex.*`) is replayed on `L0`
(Model-C4.1), with the programs adapted only where C-4.1's static checks force it
(`W ⊆ Rd`, `Asig`, `β`). Each attack now fails at the step F-006 marks, or its
two states give the same result.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Quintessence.C41.Cex

abbrev St := State Formula Query
abbrev MOp := MetaOp Formula Query

/-! ## MC-T2: `inv_id_false`, `minted_in_state`, `nores_false` -/

/-- F-006 `inv_id_false` / `minted_in_state`, step 1: a grant whose co-scope is
the unallocated Ident `99`. Under C-4.1 the commit fails `unauthorized(0)`
(H2: `99` is not a registered head; MO7: not frozen, not owned by `b`). -/
theorem inv_id_attack_blocked :
    metaCommit L0 (genesis : St) 1 [.grant 7 2 [] [99] .state 0 0 true] = .unauthorized 0 := rfl

def τ2 : St := ⟨[], [0, 1, 2, 3, 4, 5, 6, 7]⟩

/-- F-006 `nores_false`: after grant 7 is revoked (the reachable state `τ2`), a
new grant names the dead Ident `7` in its co-scope. Under C-4.1 it fails at the
op F-006 marks (H1: `7` is not live; H2: not registered). -/
theorem nores_attack_blocked :
    metaCommit L0 genesis 1 [.grant 7 2 [] [] .state 0 0 true] =
      .ok ⟨[.grant 7 1 2 [] [] .state 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7]⟩ [7] ∧
    metaCommit L0 ⟨[.grant 7 1 2 [] [] .state 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7]⟩ 1 [.revoke 7] =
      .ok τ2 [] ∧
    metaCommit L0 τ2 1 [.grant 8 2 [] [7] .state 0 0 true] = .unauthorized 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The same attack through a code constant (U-1, MO2): a program whose guard
mentions the dead Ident `7` is rejected by H1. -/
def codeConst : Code Formula Query :=
  { Asig := [], W := [], Rd := [], Wsig := [], β := (0, 0, 0),
    G := [("g", .eq (.const (.id 7)) (.const (.id 7)))], N := [], Dl := [], In := [], Out := [] }

theorem nores_code_constant_blocked :
    metaCommit L0 τ2 1 [.installOp 8 codeConst] = .unauthorized 0 := rfl

/-! ## MC-T6′: F-006 `dep_false` -/

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))

/-- Program 9 (writes `N = 7`, reads `N`): insert `N($0)`. -/
def code9 : Code Formula Query :=
  { Asig := [.ident], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(7, ⟨[], [.arg 0], tt⟩)], Out := [] }

/-- Program 10 (writes `Ref = 8`): mint `z`, insert `Ref(z)`. -/
def code10 : Code Formula Query :=
  { Asig := [], W := [8], Rd := [8], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [], In := [(8, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

/-- Program 11 (writes `Ref`): delete every `Ref` fact. -/
def code11 : Code Formula Query :=
  { Asig := [], W := [8], Rd := [8], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(8, ⟨[(0, .ident)], [.var 0], .rel (.pre 8) [.var 0]⟩)], In := [], Out := [] }

def setup : List MOp :=
  [.register [7, 8] [[.ident], [.ident]] .owner, .installOp 9 code9, .installOp 10 code10,
   .installOp 11 code11, .seal 7 9, .seal 8 10, .seal 8 11]

def meta0 : List (Fact Formula Query) :=
  [.rel 7 1 .owner [.ident], .rel 8 1 .owner [.ident], .op 9 1 code9, .op 10 1 code10,
   .op 11 1 code11, .seal 7 9, .seal 8 10, .seal 8 11]

def ρ1 : St := ⟨meta0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩
def σA : St := ⟨meta0 ++ [.user 8 [.id 12]], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩
def σB : St := ⟨meta0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

def z12 : Nat × List Val → Nat := fun _ => 12

theorem dep_step1 : metaCommit L0 genesis 1 setup = .ok ρ1 [7, 8, 9, 10, 11] := rfl
theorem dep_step2 : invoke L0 ρ1 2 10 [] [] z12 = .ok σA [(0, [], 12)] [] := rfl
theorem dep_step3 : invoke L0 σA 3 11 [] [] z12 = .ok σB [] [] := rfl

theorem σA_reachable : Reachable L0 σA :=
  Steps.tail (Steps.tail (Steps.refl _) (Step.mc 1 _ _ dep_step1)) (Step.inv 2 10 [] [] _ _ _ dep_step2)
theorem σB_reachable : Reachable L0 σB :=
  Steps.tail σA_reachable (Step.inv 3 11 [] [] _ _ _ dep_step3)

/-- **F-006 `dep_false` replayed: same result in both states.** The two states
that separated `ok` from `dead(12)` under C-4 now give the same label: `dead`
is per read set (FS-7 step 8), and `12` is not live in `Rd(9) = {N}` in either. -/
theorem dep_pair_agrees :
    invoke L0 σA 2 9 [.id 12] [] z12 = .dead [12] ∧ invoke L0 σB 2 9 [.id 12] [] z12 = .dead [12] :=
  ⟨rfl, rfl⟩

/-! ## MC-T5(c): F-006 `inv_state_false` -/

/-- `c := (∃x:Ident. ¬N^post(x)) ∨ ¬∃y:Ident. N^post(y)`. -/
def cState : Formula :=
  .disj (.ex 0 .ident (.neg (.rel (.post 7) [.var 0])))
        (.neg (.ex 1 .ident (.rel (.post 7) [.var 1])))

def code20 : Code Formula Query :=
  { Asig := [], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [], In := [(7, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

def setupS : List MOp :=
  [.register [7] [[.ident]] .owner, .installOp 8 code20, .seal 7 8, .installGuard 9 cState SELF]

def metaS : List (Fact Formula Query) :=
  [.rel 7 1 .owner [.ident], .op 8 1 code20, .seal 7 8, .guard 9 1 SELF 1 cState]

def s1 : St := ⟨metaS, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩

def z10 : Nat × List Val → Nat := fun _ => 10

/-- **F-006 `inv_state_false` replayed: the violating invocation is rejected.** -/
theorem inv_state_attack_blocked :
    metaCommit L0 genesis 1 setupS = .ok s1 [7, 8, 9] ∧
    L0.stateC cState = true ∧
    invoke L0 s1 2 8 [] [] z10 = .violation 9 := ⟨rfl, rfl, rfl⟩

/-! ## MC-T21(b): R3 Z4's constraint under a `kind = state` grant -/

/-- `c₁ := invoked = ⊥ ∨ #x.Node^post(x) ≥ 5`, written with `Num`:
`invoked = ⊥ ∨ ∃k:Num. (k = #x.Node^post(x) ∧ ¬ k < 5)`. -/
def z4c : Formula :=
  .disj .invkBot (.ex 0 .num (.conj (.count (.var 0) [(1, .ident)] (.rel (.post 7) [.var 1]))
    (.neg (.lt (.var 0) (.const (.num 5))))))

/-- Owner 1 registers `Node = 7` (owner mode) and grants principal 2 a
`kind = state` veto over it; principal 2's `installGuard(c₁)` fails MO5. -/
theorem z4_blocked :
    L0.stateC z4c = false ∧
    metaCommit L0 genesis 1 [.register [7] [[.ident]] .owner, .grant 8 2 [7] [] .state 0 0 true] =
      .ok ⟨[.rel 7 1 .owner [.ident], .grant 8 1 2 [7] [] .state 0 0 true],
        [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩ [7, 8] ∧
    metaCommit L0 ⟨[.rel 7 1 .owner [.ident], .grant 8 1 2 [7] [] .state 0 0 true],
        [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩ 2 [.installGuard 9 z4c 8] = .unauthorized 0 :=
  ⟨rfl, rfl, rfl⟩

/-! ## MC-T8′(e): R3 Z5's grant (owner-mode `Flag` in the co-scope) -/

/-- Principal 2 owns `Flag = 7` in owner mode; principal 1 owns `V = 8`. A grant
from 1 to 2 with `C = {Flag}` fails MO7 (I1: co-scope heads must be frozen). -/
theorem z5_blocked :
    metaCommit L0 ⟨[.rel 7 2 .owner [.bool], .rel 8 1 .owner [.ident]], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩ 1
      [.grant 9 2 [8] [7] .transition 0 0 true] = .unauthorized 0 := rfl

end Quintessence.C41.Cex
