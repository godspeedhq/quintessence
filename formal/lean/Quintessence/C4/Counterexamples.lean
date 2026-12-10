import Quintessence.C4.Core

/-!
# C-4 counterexamples (machine-checked, about F₄ as written)

Status: **Counterexample** (each is a concrete run of `F4`, the literal model of
FS-1–FS-8, checked by kernel evaluation).

1. `inv_id_false`, `minted_in_state`: FS-6 MO7 accepts an arbitrary co-scope
   `C` ("`C` is any set of heads"), so an unallocated Ident enters `live(F)`
   (Inv-ID fails) and is later minted while mentioned by the pre-state
   (Inv-FRESH / `minted_not_in_state` fails). Same for constants in MO2/MO5 code.
2. `nores_meta_false`, `nores_false`: Inv-NORES as written fails (a) for meta
   heads ("heads included"), and (b) for an allocated user Ident brought back by
   a co-scope.
3. `dep_false`: FS-9.2's outcome-dependence claim fails: step 7 (`dead`) consults
   the global `live(F)`, so a third party deleting a fact in a head outside
   `dep(o)` turns `ok` into `dead(i)`.
4. `inv_state_false`: Inv-STATE fails under the literal local domain, because
   `vals(π̄)` contains `invoked`.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

namespace Quintessence.C4.Cex

abbrev St := State Formula Query
abbrev MOp := MetaOp Formula Query

/-! ## 1–2. Identifier hygiene in meta-operations -/

/-- Principal 1 grants principal 2 a veto with empty `H` and co-scope `C = [99]`,
where `99` is not allocated. MO7's conditions hold vacuously. -/
def opG : MOp := .grant 7 2 [] [99] .state 0 0 true

def σ1 : St := ⟨[.grant 7 1 2 [] [99] .state 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7]⟩

theorem step1 : metaCommit F4 genesis 1 [opG] = .ok σ1 := rfl

theorem σ1_reachable : Reachable F4 σ1 := Steps.tail (Steps.refl _) (Step.mc 1 [opG] step1)

/-- **Inv-ID (FS-8, MC-T2) is false for F₄ as written**: a reachable state with
`live(F) ⊄ Alloc`. -/
theorem inv_id_false : ∃ σ, Reachable F4 σ ∧ ∃ i, i ∈ live F4.L σ.F ∧ i ∉ σ.alloc :=
  ⟨σ1, σ1_reachable, 99, by decide, by decide⟩

/-- Then registering a head mints `99`, which the pre-state mentions. -/
def σ2 : St := ⟨[.grant 7 1 2 [] [99] .state 0 0 true, .rel 99 1 .owner [.ident]],
  [0, 1, 2, 3, 4, 5, 6, 7, 99]⟩

theorem step2 : metaCommit F4 σ1 1 [.register [99] [[.ident]] .owner] = .ok σ2 := rfl

/-- **Inv-FRESH / `minted_not_in_state` (§4.2, MC-T2) is false for F₄ as
written**: a commit from a reachable state mints an Ident that occurs in the
pre-state. (The new head `99` now lies in principal 2's co-scope `C_g`.) -/
theorem minted_in_state :
    ∃ σ σ' z, Reachable F4 σ ∧ Step F4 σ σ' ∧ z ∉ σ.alloc ∧ z ∈ σ'.alloc ∧ z ∈ live F4.L σ.F :=
  ⟨σ1, σ2, 99, σ1_reachable, Step.mc 1 _ step2, by decide, by decide, by decide⟩

/-- **Inv-NORES as written (§4.2, FS-8) is false**, already for the meta heads:
`GRANT` is not live at genesis and is live one commit later. `GRANT` is allocated
at genesis, so adding "`i ∈ Alloc_t`" does not help. -/
theorem nores_meta_false :
    ∃ σ σ' i, Reachable F4 σ ∧ Step F4 σ σ' ∧ i ∈ σ.alloc ∧ i ∉ live F4.L σ.F ∧
      i ∈ live F4.L σ'.F :=
  ⟨genesis, σ1, GRANT, Steps.refl _, Step.mc 1 _ step1, by decide, by decide, by decide⟩

/-- An allocated, non-genesis Ident `7` becomes dead (revocation) and is brought
back by a later grant's co-scope. -/
def opG7 : MOp := .grant 7 2 [] [] .state 0 0 true
def τ1 : St := ⟨[.grant 7 1 2 [] [] .state 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7]⟩
def τ2 : St := ⟨[], [0, 1, 2, 3, 4, 5, 6, 7]⟩
def opG8 : MOp := .grant 8 2 [] [7] .state 0 0 true
def τ3 : St := ⟨[.grant 8 1 2 [] [7] .state 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩

theorem τ_step1 : metaCommit F4 genesis 1 [opG7] = .ok τ1 := rfl
theorem τ_step2 : metaCommit F4 τ1 1 [.revoke 7] = .ok τ2 := rfl
theorem τ_step3 : metaCommit F4 τ2 1 [opG8] = .ok τ3 := rfl

theorem τ2_reachable : Reachable F4 τ2 :=
  Steps.tail (Steps.tail (Steps.refl _) (Step.mc 1 _ τ_step1)) (Step.mc 1 _ τ_step2)

/-- **Inv-NORES is false for user Idents too** (F₄ as written): `7 ∈ Alloc`,
`7 ∉ genesisIds`, `7` is dead in τ2 and live again in τ3. -/
theorem nores_false :
    ∃ σ σ' i, Reachable F4 σ ∧ Step F4 σ σ' ∧ i ∈ σ.alloc ∧ i ∉ genesisIds ∧
      i ∉ live F4.L σ.F ∧ i ∈ live F4.L σ'.F :=
  ⟨τ2, τ3, 7, τ2_reachable, Step.mc 1 _ τ_step3, by decide, by decide, by decide, by decide⟩

/-- Under the repair R-ID the resurrecting grant is unauthorized. -/
theorem nores_repaired_blocks : metaCommit F4r τ2 1 [opG8] = .unauthorized := rfl

/-! ## 3. FS-9.2 outcome dependence -/

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))

/-- Program 9 (writes head `N = 7`): insert `N($1)`. -/
def code9 : Code Formula Query :=
  { W := [7], Rd := [], wsig := [], bound := 1, G := [], N := [], Dl := [],
    In := [(7, ⟨[], [.arg 0], tt⟩)], Out := [] }

/-- Program 10 (writes `Ref = 8`): mint `z` and insert `Ref(z)`. -/
def code10 : Code Formula Query :=
  { W := [8], Rd := [], wsig := [], bound := 0, G := [], N := [⟨[], [], tt⟩], Dl := [],
    In := [(8, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

/-- Program 11 (writes `Ref`): delete every `Ref` fact. -/
def code11 : Code Formula Query :=
  { W := [8], Rd := [8], wsig := [], bound := 0, G := [], N := [],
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

theorem dep_step1 : metaCommit F4 genesis 1 setup = .ok ρ1 := rfl
theorem dep_step2 : invoke F4 ρ1 2 10 [] [] [12] = .ok σA [] := rfl
/-- A third party (principal 3) deletes `Ref(12)` through the sealed program 11. -/
theorem dep_step3 : invoke F4 σA 3 11 [] [] [] = .ok σB [] := rfl

theorem σA_reachable : Reachable F4 σA :=
  Steps.tail (Steps.tail (Steps.refl _) (Step.mc 1 _ dep_step1)) (Step.inv 2 10 [] [] [12] [] dep_step2)
theorem σB_reachable : Reachable F4 σB := Steps.tail σA_reachable (Step.inv 3 11 [] [] [] [] dep_step3)

/-- The outcomes of the same invocation of program 9. -/
theorem outcome_A : invoke F4 σA 2 9 [.id 12] [] [] =
    .ok ⟨σA.F ++ [.user 7 [.id 12]], σA.alloc⟩ [] := rfl
theorem outcome_B : invoke F4 σB 2 9 [.id 12] [] [] = .dead 12 := rfl

/-- `dep(o) := Rd(o) ∪ ⋃{scope(c) : c installed, scope(c) ∩ W(o) ≠ ∅}` (FS-9.2). -/
def dep (L : Logic Formula Query) (F : List (Fact Formula Query)) (code : Code Formula Query) :
    List Nat :=
  code.Rd ++ F.flatMap (fun f => match f with
    | .guard _ _ _ c => if (scope L c).any (fun h => decide (h ∈ code.W)) then scope L c else []
    | _ => [])

def guardsMeeting (L : Logic Formula Query) (F : List (Fact Formula Query)) (W : List Nat) :
    List (Fact Formula Query) :=
  F.filter (fun f => match f with
    | .guard _ _ _ c => (scope L c).any (fun h => decide (h ∈ W))
    | _ => false)

/-- **FS-9.2 (MC-T6, outcome dependence) is false for F₄ as written.** Two
reachable states agree on `F|dep(o)` (here `dep(o) = ∅`), on the `GUARD` facts
meeting `W(o)` (none), on every `OP`, `SEAL`, `REL` fact and on `Alloc`; the same
invocation (same parameters) returns `ok` in one and `dead(12)` in the other.
The states differ only in the head `Ref = 8 ∉ dep(o)`, changed by a third party.
Cause: FS-7 step 7 tests `i ∈ live(F)`, a global property of `F`. -/
theorem dep_false :
    Reachable F4 σA ∧ Reachable F4 σB ∧
    findOp σA.F 9 = some code9 ∧ findOp σB.F 9 = some code9 ∧
    dep F4.L σA.F code9 = [] ∧ dep F4.L σB.F code9 = [] ∧
    guardsMeeting F4.L σA.F code9.W = guardsMeeting F4.L σB.F code9.W ∧
    σA.alloc = σB.alloc ∧
    (∀ f ∈ σA.F, f ∉ σB.F → f.head = 8) ∧
    (∃ σ' outs, invoke F4 σA 2 9 [.id 12] [] [] = .ok σ' outs) ∧
    invoke F4 σB 2 9 [.id 12] [] [] = .dead 12 := by
  refine ⟨σA_reachable, σB_reachable, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨_, _, outcome_A⟩, outcome_B⟩
  intro f hf hn
  simp only [σA, List.mem_append, List.mem_singleton] at hf
  rcases hf with hf | hf
  · exact absurd hf hn
  · subst hf; rfl

/-! ## 4. Inv-STATE under the literal local domain -/

/-- `c := (∃x:Ident. ¬N^post(x)) ∨ ¬∃y:Ident. N^post(y)` — a state constraint
(only `h^post` heads; it mentions neither `principal` nor `invoked`). -/
def cState : Formula :=
  .disj (.ex 0 .ident (.neg (.rel (.post 7) [.var 0])))
        (.neg (.ex 1 .ident (.rel (.post 7) [.var 1])))

/-- Program 20 (writes `N = 7`): mint `z`, insert `N(z)`. -/
def code20 : Code Formula Query :=
  { W := [7], Rd := [], wsig := [], bound := 0, G := [], N := [⟨[], [], tt⟩], Dl := [],
    In := [(7, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

def setupS : List MOp :=
  [.register [7] [[.ident]] .owner, .installOp 8 code20, .seal 7 8, .installGuard 9 cState SELF]

def metaS : List (Fact Formula Query) :=
  [.rel 7 1 .owner [.ident], .op 8 1 code20, .seal 7 8, .guard 9 1 SELF cState]

def s1 : St := ⟨metaS, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
def s2 : St := ⟨metaS ++ [.user 7 [.id 10]], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

theorem st_step1 : metaCommit F4 genesis 1 setupS = .ok s1 := rfl
theorem st_step2 : invoke F4 s1 2 8 [] [] [10] = .ok s2 [] := rfl

theorem s2_reachable : Reachable F4 s2 :=
  Steps.tail (Steps.tail (Steps.refl _) (Step.mc 1 _ st_step1)) (Step.inv 2 8 [] [] [10] [] st_step2)

/-- **Inv-STATE (FS-8, MC-T5) is false for F₄ as written.** The state constraint
`cState` is installed (it held at installation), is still installed, and the
reachable state `s2` violates it (evaluated as the installation check evaluates
"holds on a state": the identity transition, `invoked = ⊥`, `principal` = its
installer). The invocation was admitted because, at the commit, the local
domain contained `invoked = 8`, a witness for `∃x. ¬N^post(x)`. -/
theorem inv_state_false :
    Reachable F4 s2 ∧ Fact.guard 9 1 SELF cState ∈ s2.F ∧
    (L0 true).refs cState = [.post 7, .post 7] ∧
    F4.L.eval cState (idS s2.F) (metaParams 1) = false := by
  refine ⟨s2_reachable, by decide, rfl, rfl⟩

/-- Under the repaired domain (`lit = false`) the same invocation is rejected. -/
theorem inv_state_repaired_blocks :
    metaCommit F4r genesis 1 setupS = .ok s1 ∧ invoke F4r s1 2 8 [] [] [10] = .violation 9 :=
  ⟨rfl, rfl⟩

end Quintessence.C4.Cex
