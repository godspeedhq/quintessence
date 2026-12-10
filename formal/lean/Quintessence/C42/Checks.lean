import Quintessence.C42.Equivariance

/-!
# Concrete checks on Model-C4.2 (MC-T2, MC-T2c, MC-T5(c), MC-T6′, MC-T8′(e), MC-T14′(e), MC-T21(b))

Status: **Machine-checked** by kernel evaluation (`rfl` / `decide`).
F-006's and F-007's counterexample runs replayed on `L0` under C-4.2, plus R4's
Q1 runs and the MC-T14′(e) TC cost check.
-/

set_option maxRecDepth 8000

namespace Quintessence.C42.Cex

abbrev St := State Formula Query
abbrev MOp := MetaOp Formula Query

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))

def code9 : Code Formula Query :=
  { Asig := [.ident], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(7, ⟨[], [.arg 0], tt⟩)], Out := [] }
def code10 : Code Formula Query :=
  { Asig := [], W := [8], Rd := [8], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [], In := [(8, ⟨[], [.mint 0 []], tt⟩)], Out := [] }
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
def showR : Res Formula Query → String
  | .ok σ Z _ => s!"ok {σ.F.length} {σ.alloc} {Z.length}"
  | .veto B V => s!"veto {B} {V}"
  | .dead I => s!"dead {I}"
  | .sealed H => s!"sealed {H}"
  | .fail _ => "fail" | .unknown => "unknown" | .malformed => "malformed" | .tooLarge => "tooLarge"
  | .forged => "forged" | .inadmissible => "inadm"
def showM : MRes Formula Query → String
  | .ok σ M => s!"ok {σ.alloc} {M}" | .unauthorized i => s!"unauth {i}" | .install C => s!"install {C}"
  | .inadmissible => "inadm"

/-! ## MC-T2: F-006 `inv_id_false` / `minted_in_state`, `nores_false` -/

/-- F-006 `inv_id_false` / `minted_in_state` (C-4.2 form: no co-scope, so the
unallocated Ident `99` is placed in `H`): MO7 fails (H2, ownership). -/
theorem inv_id_attack_blocked :
    metaCommit L0 (genesis : St) 1 [.grant 7 2 [99] .state 0 0 true] = .unauthorized 0 := rfl

def τ1 : St := ⟨[.rel 7 1 .owner [.ident], .grant 8 1 2 [7] .state 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩
def τ2 : St := ⟨[.rel 7 1 .owner [.ident]], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩

/-- F-006 `nores_false`: after grant 8 is revoked, a new grant naming the dead
Ident `8` fails at the op F-006 marks (H1/H2). -/
theorem nores_attack_blocked :
    metaCommit L0 (genesis : St) 1 [.register [7] [[.ident]] .owner, .grant 8 2 [7] .state 0 0 true] =
      .ok τ1 [7, 8] ∧
    metaCommit L0 τ1 1 [.revoke 8] = .ok τ2 [] ∧
    metaCommit L0 τ2 1 [.grant 9 2 [8] .state 0 0 true] = .unauthorized 0 := ⟨rfl, rfl, rfl⟩

def codeConst : Code Formula Query :=
  { Asig := [], W := [], Rd := [], Wsig := [], β := (0, 0, 0),
    G := [("g".toUTF8.toList, .eq (.const (.id 8)) (.const (.id 8)))], N := [], Dl := [], In := [], Out := [] }

/-- The same attack through a code constant: H1 rejects the dead Ident `8`. -/
theorem nores_code_constant_blocked :
    metaCommit L0 τ2 1 [.installOp 9 codeConst] = .unauthorized 0 := rfl

/-! ## MC-T6′(i): F-006 `dep_false` -/

theorem dep_step1 : metaCommit L0 (genesis : St) 1 setup = .ok ρ1 [7, 8, 9, 10, 11] := rfl
theorem dep_step2 : invoke L0 ρ1 2 10 [] [] z12 = .ok σA [(0, [], 12)] [] := rfl
theorem dep_step3 : invoke L0 σA 3 11 [] [] z12 = .ok σB [] [] := rfl

theorem σA_reachable : Reachable L0 σA :=
  Steps.tail (Steps.tail (Steps.refl _) (Step.mc 1 _ _ dep_step1)) (Step.inv 2 10 [] [] _ _ _ dep_step2)
theorem σB_reachable : Reachable L0 σB :=
  Steps.tail σA_reachable (Step.inv 3 11 [] [] _ _ _ dep_step3)

/-- **F-006 `dep_false` replayed: same result in both states** (`dead` is per read set). -/
theorem dep_pair_agrees :
    invoke L0 σA 2 9 [.id 12] [] z12 = .dead [12] ∧ invoke L0 σB 2 9 [.id 12] [] z12 = .dead [12] :=
  ⟨rfl, rfl⟩

/-! ## MC-T5(c): F-006 `inv_state_false` -/

def cState : Formula :=
  .disj (.ex 0 .ident (.neg (.rel (.post 7) [.var 0])))
        (.neg (.ex 1 .ident (.rel (.post 7) [.var 1])))

def code20 : Code Formula Query :=
  { Asig := [], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩],
    Dl := [], In := [(7, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

def setupS : List MOp :=
  [.register [7] [[.ident]] .owner, .installOp 8 code20, .seal 7 8, .installGuard 9 cState SELF]

def metaS : List (Fact Formula Query) :=
  [.rel 7 1 .owner [.ident], .op 8 1 code20, .seal 7 8, .guard 9 1 SELF cState]

def s1 : St := ⟨metaS, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
def z10 : Nat × List Val → Nat := fun _ => 10

/-- **F-006 `inv_state_false` replayed: the violating invocation is vetoed.** -/
theorem inv_state_attack_blocked :
    metaCommit L0 (genesis : St) 1 setupS = .ok s1 [7, 8, 9] ∧
    L0.stateC cState = true ∧
    invoke L0 s1 2 8 [] [] z10 = .veto [] [9] := ⟨rfl, rfl, rfl⟩

/-! ## MC-T6′(ii, iii) and MC-T2c: F-007's tie and fuel pairs -/

def emptyN : Formula := .neg (.ex 0 .ident (.rel (.post 7) [.var 0]))

def tieBase : List (Fact Formula Query) := [.rel 7 1 .owner [.ident], .op 8 1 code20, .seal 7 8]

def tie1 : St := ⟨tieBase ++ [.guard 9 1 SELF emptyN, .guard 10 1 SELF emptyN],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
def tie2 : St := ⟨tieBase ++ [.guard 10 1 SELF emptyN, .guard 9 1 SELF emptyN],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩

def z11 : Nat × List Val → Nat := fun _ => 11

/-- **MC-T6′(ii).** Same facts; both give `veto(∅, {9, 10})` (as sets). -/
theorem tie_agrees :
    SetEq tie1.F tie2.F ∧ tie1.alloc = tie2.alloc ∧
    invoke L0 tie1 2 8 [] [] z11 = .veto [] [9, 10] ∧
    invoke L0 tie2 2 8 [] [] z11 = .veto [] [10, 9] ∧
    ResEquiv (invoke L0 tie1 2 8 [] [] z11) (invoke L0 tie2 2 8 [] [] z11) := by
  refine ⟨fun f => (List.Perm.append_left tieBase (List.Perm.swap _ _ [])).mem_iff, rfl, rfl, rfl, ?_⟩
  show ResEquiv (.veto [] [9, 10] : Res Formula Query) (.veto [] [10, 9])
  exact ⟨SetEq.refl _, fun x => by simp [or_comm]⟩

/-- The transposition of `9` and `10`. -/
def swap910 (i : Nat) : Nat := if i = 9 then 10 else if i = 10 then 9 else i

/-- **MC-T2c concrete check.** π = (9 10) maps `tie1` to `tie2` (π fixes `Gen`
and the Idents 7, 8, 11), and maps the label `veto(∅, {9, 10})` to itself (as a
set). -/
theorem tie_equivariant :
    tie1.F.map (Fact.ren swap910) = tie2.F ∧ tie1.alloc.map swap910 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9] ∧
    invoke L0 ⟨tie1.F.map (Fact.ren swap910), tie1.alloc.map swap910⟩ 2 8 [] [] z11 = .veto [] [10, 9] ∧
    SetEq ([9, 10].map swap910) [9, 10] := by
  refine ⟨rfl, rfl, rfl, fun x => by simp [swap910, or_comm]⟩

def fuelBase : List (Fact Formula Query) :=
  [.rel 7 1 .owner [.ident], .op 8 1 code20, .seal 7 8, .guard 9 2 12 emptyN]

def fuel1 : St := ⟨fuelBase ++ [.grant 12 1 2 [7] .transition 0 0 true,
  .grant 12 1 2 [7] .transition 1000 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12]⟩
def fuel2 : St := ⟨fuelBase ++ [.grant 12 1 2 [7] .transition 1000 0 true,
  .grant 12 1 2 [7] .transition 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12]⟩

/-- **MC-T6′(iii).** `GRANT[12]` is undefined (two facts), so fuel is 0 in both
and both give `veto({9}, ∅)`. -/
theorem fuel_agrees :
    SetEq fuel1.F fuel2.F ∧ fuel1.alloc = fuel2.alloc ∧
    grantOf fuel1.F 12 = none ∧ grantOf fuel2.F 12 = none ∧
    invoke L0 fuel1 2 8 [] [] z11 = .veto [9] [] ∧
    invoke L0 fuel2 2 8 [] [] z11 = .veto [9] [] :=
  ⟨fun f => (List.Perm.append_left fuelBase (List.Perm.swap _ _ [])).mem_iff, rfl, rfl, rfl, rfl, rfl⟩

/-! ## MC-T21(b): R3 Z4 -/

def z4c : Formula :=
  .disj .invkBot (.ex 0 .num (.conj (.count (.var 0) [(1, .ident)] (.rel (.post 7) [.var 1]))
    (.neg (.lt (.var 0) (.const (.num 5))))))

def z4s : St := ⟨[.rel 7 1 .owner [.ident], .grant 8 1 2 [7] .state 0 0 true], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩

theorem z4_blocked :
    L0.stateC z4c = false ∧
    metaCommit L0 (genesis : St) 1 [.register [7] [[.ident]] .owner, .grant 8 2 [7] .state 0 0 true] =
      .ok z4s [7, 8] ∧
    metaCommit L0 z4s 2 [.installGuard 9 z4c 8] = .unauthorized 0 := ⟨rfl, rfl, rfl⟩

/-! ## MC-T8′(e): R4 Q1 -/

/-- `put(k)`: insert `Map($0)`. -/
def codePut : Code Formula Query :=
  { Asig := [.int], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(7, ⟨[], [.arg 0], tt⟩)], Out := [] }

/-- K (principal 1): frozen `Map = 7`, owner-mode `h_a = 8`, `put = 9` sealed on `Map`. -/
def q1Setup : List MOp :=
  [.register [7] [[.int]] .frozen, .register [8] [[.int]] .owner, .installOp 9 codePut, .seal 7 9]

def Q0 : St := ⟨[.rel 7 1 .frozen [.int], .rel 8 1 .owner [.int], .op 9 1 codePut, .seal 7 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
def Q1 : St := ⟨Q0.F ++ [.grant 10 1 2 [8] .transition 100 0 true], Q0.alloc ++ [10]⟩

/-- `¬∃k. Map^ins(k)`. -/
def noIns : Formula := .neg (.ex 0 .int (.rel (.ins 7) [.var 0]))

def z0 : Nat × List Val → Nat := fun _ => 0

/-- **MC-T8′(e).** R4's step 1 (`grant` with `H = ∅`) fails MO7; the variant with
`H = {h_a}` succeeds, but `installGuard(¬∃k. Map^ins(k), g)` then fails MO5
(`scope ⊄ H`); the honest `put` succeeds. (R3 Z5's grant has no `C` argument:
`MetaOp.grant` takes none, so it is not expressible.) -/
theorem q1_blocked :
    metaCommit L0 (genesis : St) 1 q1Setup = .ok Q0 [7, 8, 9] ∧
    metaCommit L0 Q0 1 [.grant 10 2 [] .transition 100 0 true] = .unauthorized 0 ∧
    metaCommit L0 Q0 1 [.grant 10 2 [8] .transition 100 0 true] = .ok Q1 [10] ∧
    metaCommit L0 Q1 2 [.installGuard 11 noIns 10] = .unauthorized 0 ∧
    invoke L0 Q1 3 9 [.int 5] [] z0 = .ok ⟨Q1.F ++ [.user 7 [.int 5]], Q1.alloc⟩ [] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## MC-T14′(e): `E₀^{64}` on a TC formula with a free label variable -/

/-- `¬∃u ∃l. [TC_{x,y} Edge^post(x, l, y)](u, u)` with `u = 0`, `l = 3`, `x = 1`, `y = 2`. -/
def tcPhi : Formula :=
  .neg (.ex 0 .ident (.ex 3 .int
    (.tc [(1, .ident)] [(2, .ident)] (.rel (.post 7) [.var 1, .var 3, .var 2]) [.var 0] [.var 0])))

/-- A 3-vertex path `10 →₁ 11 →₂ 12` in `Edge = 7`. -/
def gF : List (Fact Formula Query) :=
  [.user 7 [.id 10, .int 1, .id 11], .user 7 [.id 11, .int 2, .id 12]]

theorem tc_cost_check :
    cost tcPhi (stS gF) (conParams 1 0) = 57 ∧ eval tcPhi (stS gF) (conParams 1 0) = true ∧
    cost tcPhi (stS (gF ++ [.user 7 [.id 12, .int 3, .id 10]])) (conParams 1 0) = 84 := by
  decide

/-- A one-label cycle `10 →₁ 11 →₁ 10`: the sentence is false (sanity check of TC). -/
theorem tc_cycle_check :
    eval tcPhi (stS ([.user 7 [.id 10, .int 1, .id 11], .user 7 [.id 11, .int 1, .id 10]] : List FactL)) (conParams 1 0) =
      false := by decide

/-! ## MC-T2b(a) "for every state" is false (Lean counterexample) -/

/-- σC: `REF = 8` already holds the Ident `12`, which is **not** in `Alloc`
(Inv-ID fails; σC is not reachable). -/
def σC : St := ⟨meta0 ++ [.user 8 [.id 12]], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩
def z13 : Nat × List Val → Nat := fun _ => 13

/-- Program 10 mints one Ident and inserts `REF(z)`. With choice `z = 12` the
insert is absorbed (the fact is already present); with `z = 13` it is new. Both
choices are admissible (outside `Alloc`). The post-states have 1 and 2 `REF`
facts, and an Ident renaming preserves that count, so no bijection ζ relates the
results: MC-T2b(a) needs "admissible" to exclude `live(F)` as well, or Inv-ID
(as in every reachable state, `inv_id`). -/
theorem choice_dependence_unreachable :
    invoke L0 σC 2 10 [] [] z12 = .ok ⟨σC.F, σC.alloc ++ [12]⟩ [(0, [], 12)] [] ∧
    invoke L0 σC 2 10 [] [] z13 = .ok ⟨σC.F ++ [.user 8 [.id 13]], σC.alloc ++ [13]⟩ [(0, [], 13)] [] ∧
    (rows σC.F 8).length = 1 ∧ (rows (σC.F ++ [.user 8 [.id 13]]) 8).length = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Quintessence.C42.Cex
