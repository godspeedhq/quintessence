import Quintessence.C43.Equivariance

/-!
# Concrete checks on Model-C4.3 (MC-T2, MC-T2b, MC-T2c, MC-T3, MC-T5(c), MC-T6′, MC-T8′(e, g), MC-T14′(e), MC-T21(b), MC-T25)

Status: **Machine-checked** by kernel evaluation (`rfl` / `decide`).
F-006's and F-007's counterexample runs replayed on `L0` under C-4.3, plus R4's
Q1 runs, the MC-T14′(e) TC cost check, and the C-4.3 vectors (N1, P11, C13,
R2-T1, P9).

Checks written against `metaCommit` exercise the meta-operations on an already
resolved batch (the C42 form; every Ident is chosen). Checks that are steps of a
run, or that concern admissibility or placeholders, use `metaCommitP` (the
commit as written, with the allocator's mint list `M`).

**Model note (C-4.3, FS-6 + FS-0).** Placeholders occur only in Ident argument
positions, and every Ident constant of a code or constraint is in `lits(κ)`. So
a single batch cannot both register a head and install a program or guard that
names it: the mint for the head would have to avoid the literal (FS-0). The
F-006 setup below therefore runs as two commits.
-/

set_option maxRecDepth 8000

namespace Quintessence.C43.Cex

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

abbrev MOpP := MetaOpP Formula Query

/-- The same setup as written under C-4.3: commit A registers the heads, commit B
installs and seals the programs (placeholders `#(i, 0)` for the program Idents). -/
def setupA : List MOpP := [.register [[.ident], [.ident]] .owner]
def setupB : List MOpP :=
  [.installOp code9, .installOp code10, .installOp code11,
   .seal (.lit 7) (.ph 0 0), .seal (.lit 8) (.ph 1 0), .seal (.lit 8) (.ph 2 0)]
def ρ0 : St := ⟨[.rel 7 1 .owner [.ident], .rel 8 1 .owner [.ident]], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩

theorem dep_step1a : metaCommitP L0 (genesis : St) 1 setupA [7, 8] = .ok ρ0 [7, 8] := rfl
theorem dep_step1b : metaCommitP L0 ρ0 1 setupB [9, 10, 11] = .ok ρ1 [9, 10, 11] := rfl
/-- Writing the program Idents literally makes the batch inadmissible (`9 ∈ lits(κ)`). -/
theorem dep_step1b_literal :
    metaCommitP L0 ρ0 1 [.installOp code9, .seal (.lit 7) (.lit 9)] [9] = .inadmissible := rfl
theorem dep_step2 : invoke L0 ρ1 2 10 [] [] z12 = .ok σA [(0, [], 12)] [] := rfl
theorem dep_step3 : invoke L0 σA 3 11 [] [] z12 = .ok σB [] [] := rfl

theorem ρ1_reachable : Reachable L0 ρ1 :=
  Steps.tail (Steps.tail (Steps.refl _) (Step.mc 1 _ _ dep_step1a)) (Step.mc 1 _ _ dep_step1b)
theorem σA_reachable : Reachable L0 σA :=
  Steps.tail ρ1_reachable (Step.inv 2 10 [] [] _ _ _ dep_step2)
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

/-! ## MC-T2b(a): F-008's counterexample state under FS-0 admissibility -/

/-- σC: `REF = 8` already holds the Ident `12`, which is **not** in `Alloc`
(Inv-ID fails; σC is not reachable). -/
def σC : St := ⟨meta0 ++ [.user 8 [.id 12]], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩
def z13 : Nat × List Val → Nat := fun _ => 13

/-- **C-0-ADM-INV vector.** F-008's `choice_dependence_unreachable` pair: under
C-4.3 the choice `12` is **inadmissible** (`12 ∈ live(F)`), and `13` is admitted. -/
theorem choice_dependence_inadmissible :
    invoke L0 σC 2 10 [] [] z12 = .inadmissible ∧
    invoke L0 σC 2 10 [] [] z13 = .ok ⟨σC.F ++ [.user 8 [.id 13]], σC.alloc ++ [13]⟩ [(0, [], 13)] [] :=
  ⟨rfl, rfl⟩

/-- The transposition of `13` and `14`. -/
def swap1314 (i : Nat) : Nat := if i = 13 then 14 else if i = 14 then 13 else i

/-- **MC-T2b(a) concrete check.** On σC, ζ = (13 14) fixes `Alloc ∪ live(F) ∪ lits`
(σC is unchanged by ζ), and the result with choice `14` is ζ applied to the
result with choice `13`. -/
theorem mint_renaming_check :
    State.ren swap1314 σC = σC ∧
    invoke L0 σC 2 10 [] [] (fun _ => 14) = Res.ren swap1314 (invoke L0 σC 2 10 [] [] z13) := ⟨rfl, rfl⟩

/-! ## MC-T2b(a): §1.6 N1 (meta-commit literal colliding with a mint) -/

def codeN : Code Formula Query :=
  { Asig := [], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [], Out := [] }
def ρN : St := ⟨[.rel 7 1 .owner [.ident]], [0, 1, 2, 3, 4, 5, 6, 7]⟩

/-- **C-0-ADM-META vector (N1).** `[installOp(code), seal(r, 8)]` with the literal
`8`: the colliding choice `M = [8]` is inadmissible (`8 ∈ lits(κ)`); the choice
`[9]` gives `unauthorized(1)` (`OP[8]` undefined); the placeholder form succeeds. -/
theorem n1_meta_literal :
    metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.lit 8)] [8] = .inadmissible ∧
    metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.lit 8)] [9] = .unauthorized 1 ∧
    metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.ph 0 0)] [8] =
      .ok ⟨ρN.F ++ [.op 8 1 codeN, .seal 7 8], ρN.alloc ++ [8]⟩ [8] ∧
    metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.ph 0 0)] [9] =
      .ok ⟨ρN.F ++ [.op 9 1 codeN, .seal 7 9], ρN.alloc ++ [9]⟩ [9] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An ill-defined placeholder (`i′ ≥ i`) gives `unauthorized(i)` (FS-6). -/
theorem placeholder_ill_defined :
    metaCommitP L0 ρN 1 [.seal (.lit 7) (.ph 0 0), .installOp codeN] [8] = .unauthorized 0 ∧
    metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.ph 0 1)] [8] = .unauthorized 1 := ⟨rfl, rfl⟩

/-! ## MC-T8′(g): R5 P11 (second guard under one grant) -/

/-- `¬∃x. h^post(x)` for head 7. -/
def noPost7 : Formula := .neg (.ex 0 .ident (.rel (.post 7) [.var 0]))
def ρG : St := ⟨[.rel 7 1 .owner [.ident], .grant 8 1 2 [7] .transition 100 0 true],
  [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩
def ρG1 : St := ⟨ρG.F ++ [.guard 9 2 8 noPost7], ρG.alloc ++ [9]⟩

/-- **`Cex.p11_second_guard`.** The grantee installs one guard under grant 8; a
second `installGuard(c₂, 8)` fails MO5 (in a later commit, or in the same one). -/
theorem p11_second_guard :
    metaCommitP L0 ρG 2 [.installGuard noPost7 (.lit 8)] [9] = .ok ρG1 [9] ∧
    metaCommitP L0 ρG1 2 [.installGuard noPost7 (.lit 8)] [10] = .unauthorized 0 ∧
    metaCommitP L0 ρG 2 [.installGuard noPost7 (.lit 8), .installGuard noPost7 (.lit 8)] [9, 10] =
      .unauthorized 1 := ⟨rfl, rfl, rfl⟩

/-! ## C-6-IC: F-008 C13 (a false guard installed and removed in one commit) -/

/-- `∃x. h^post(x)` for head 7: false while head 7 is empty. -/
def somePost7 : Formula := .ex 0 .ident (.rel (.post 7) [.var 0])

/-- **`Cex.c13`.** Installing a false own guard fails the installation check;
installing it and removing it in the same commit is `ok` (the check reads only
the guards present in the final `F_ws`). -/
theorem c13 :
    metaCommitP L0 ρN 1 [.installGuard somePost7 (.lit SELF)] [8] = .install [8] ∧
    metaCommitP L0 ρN 1 [.installGuard somePost7 (.lit SELF), .removeGuard (.ph 0 0)] [8] =
      .ok ⟨ρN.F, ρN.alloc ++ [8]⟩ [8] := ⟨rfl, rfl⟩

/-! ## MC-T3: R2-T1 on a frozen head -/

def codeRogue : Code Formula Query :=
  { Asig := [.ident], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [],
    In := [(7, ⟨[], [.arg 0], tt⟩)], Out := [] }
def ρF : St := ⟨[.rel 7 1 .frozen [.ident]], [0, 1, 2, 3, 4, 5, 6, 7]⟩

/-- **`Cex.r2t1_blocked`.** The owner of the frozen head 7 (registered in an
earlier commit) installs a rogue writer (step 1 succeeds) but cannot seal it into
the head (step 2 fails MO3: not owner mode and not in `regc`), alone or in one
batch; so step 3 (invoke) cannot write the head. -/
theorem r2t1_blocked :
    metaCommitP L0 ρF 1 [.installOp codeRogue] [8] =
      .ok ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ [8] ∧
    metaCommitP L0 ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ 1 [.seal (.lit 7) (.lit 8)] [] =
      .unauthorized 0 ∧
    metaCommitP L0 ρF 1 [.installOp codeRogue, .seal (.lit 7) (.ph 0 0)] [8] = .unauthorized 1 ∧
    invoke L0 ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ 1 8 [.id 7] [] z0 = .sealed [7] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## MC-T25: P9 value-level sort semantics -/

/-- A typed structure: head 7 has sorts `[Str]`. -/
def p9F : List (Fact Formula Query) := [.user 7 [.str [104]]]

/-- **`Cex.p9_checks`.** `len(5) = ⊥`; `$1 < true` is false; `h(5)` with
`sorts(h) = [Str]` is false on a typed structure. -/
theorem p9_checks :
    evalT (conParams 1 0) env0 (.len (.const (.int 5))) = .bot ∧
    eval (.lt (.const (.int 1)) (.const (.bool true))) (stS p9F) (conParams 1 0) = false ∧
    eval (.rel (.post 7) [.const (.int 5)]) (stS p9F) (conParams 1 0) = false ∧
    eval (.rel (.post 7) [.const (.str [104])]) (stS p9F) (conParams 1 0) = true := by
  decide

end Quintessence.C43.Cex
