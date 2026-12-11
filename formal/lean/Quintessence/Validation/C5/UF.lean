import Quintessence.C412.CostCex

/-!
# Stage D, challenge C5 (disjoint-set forest / union-find): template `K_uf` on L0E

Status: **partly machine-checked** (no `sorry`, no axioms, no `native_decide`): installation, the four
`mk` steps, the failure cases and the `σ4` observer/invariant facts are kernel-checked; the `union`/`find`
steps exceeded the round's 6 GB kernel cap and are **evaluated by `#guard` only** (see the section below).

Frozen foundation: `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹). Result write-up:
`validation/results/round1/C5.md`.

What is checked here, on the faithful machine `L0E` (`invoke L0E`, `metaCommitRL L0E`):

* `install_ok` — `K_uf`'s installation script (one meta-commit, FS-11.1) is admitted from genesis:
  two **frozen** heads `Par(x: Int, p: Int)`, `Rank(x: Int, r: Int)`, four programs `mk`, `find`,
  `union`, `same`, each sealed on both heads in the registration batch (placeholders inside codes).
* kernel-checked (`theorem`): `install_frozen`, the steps `s1`–`s4` (`mk 1..4`), the failure cases on `σ4`
  (`find_absent`, `union_absent`, `mk_exists`, `find_malformed`), `blocks_σ4`, `rankInv_init` (σ1–σ4).
* evaluated only (`#guard`, compiled evaluation, not a kernel proof): `union(1,2)`, `union(3,4)`,
  `union(1,3)` (union by rank), `find(4)` **with full path compression in one invocation**
  (`Par(4,3)` becomes `Par(4,1)`), `same(2,4) = true`, the observer `Q_blocks` (`dec := nest_set(1)`)
  giving the same partition before and after `find(4)`, and the rank invariant on all 8 states of the run.
* `reachable_σ4` — the state after installation and the four `mk` steps is `ReachableL L0E`.
  (The full-run reachability would need the `union` steps as kernel theorems; not available, see below.)

Not checked here (see C5.md): A2/A3/A4 for all K-reachable states (informal), the cost grade (informal,
χ = coop only), the size lower bound `|tree(r)| ≥ 2^rank(r)` (stated as an L₀ sentence, informal).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace Quintessence.Validation.C5

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C412 (L0E)

/-! ## Slots (code-internal names, replaced by batch placeholders at installation) -/

def PAR : Nat := 1001
def RANK : Nat := 1002

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def a0 : Term := .arg 0
def a1 : Term := .arg 1
def vr (x : Nat) : Term := .var x

def parA (s t : Term) : Formula := .rel (.pre PAR) [s, t]
def rankA (s t : Term) : Formula := .rel (.pre RANK) [s, t]
def conjs : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: φs => .conj φ (conjs φs)

/-- The TC edge relation: a non-root parent link. -/
def edge (a b : Nat) : Formula := .conj (parA (vr a) (vr b)) (.neg (.eq (vr a) (vr b)))

/-- `y` is on the path from `s` to its root: `y = s ∨ [TC edge](s, y)`. -/
def reach (s : Term) (y a b : Nat) : Formula :=
  .disj (.eq (vr y) s) (.tc [(a, .int)] [(b, .int)] (edge a b) [s] [vr y])

/-- `r` is the root of `s`. -/
def rootOf (s : Term) (r a b : Nat) : Formula := .conj (reach s r a b) (parA (vr r) (vr r))

/-! ## The four program codes -/

/-- `make_set(x)`: fails `exists` if `x` is already an element. -/
def codeMk : Code Formula Query :=
  { Asig := [.int], W := [PAR, RANK], Rd := [PAR, RANK], Wsig := [], β := (0, 0, 0),
    G := [("exists".toUTF8.toList, .neg (.ex 1 .int (parA a0 (vr 1))))], N := [], Dl := [],
    In := [(PAR, ⟨[], [a0, a0], tt⟩), (RANK, ⟨[], [a0, .const (.int 0)], tt⟩)], Out := [] }

def absentG (t : Term) : Str × Formula := ("absent".toUTF8.toList, .ex 1 .int (parA t (vr 1)))

/-- `find(x)`: returns the root; compresses the whole path in the same invocation. -/
def codeFind : Code Formula Query :=
  { Asig := [.int], W := [PAR], Rd := [PAR], Wsig := [], β := (0, 0, 0),
    G := [absentG a0], N := [],
    Dl := [(PAR, ⟨[(2, .int), (3, .int)], [vr 2, vr 3],
      .ex 4 .int (conjs [rootOf a0 4 50 51, reach a0 2 52 53, parA (vr 2) (vr 3),
        .neg (.eq (vr 2) (vr 4)), .neg (.eq (vr 3) (vr 4))])⟩)],
    In := [(PAR, ⟨[(2, .int), (4, .int)], [vr 2, vr 4],
      conjs [rootOf a0 4 50 51, reach a0 2 52 53, .neg (.eq (vr 2) (vr 4))]⟩)],
    Out := [⟨[(4, .int)], [vr 4], rootOf a0 4 50 51⟩] }

/-- The winning root `R` of `union($0, $1)`: union by rank, ties to the root of `$0`. -/
def winF (R : Nat) : Formula :=
  .ex 20 .int (.ex 21 .int (.ex 22 .int (.ex 23 .int (conjs
    [rootOf a0 20 50 51, rootOf a1 21 52 53, rankA (vr 20) (vr 22), rankA (vr 21) (vr 23),
     .disj (.conj (.lt (vr 22) (vr 23)) (.eq (vr R) (vr 21)))
           (.conj (.neg (.lt (vr 22) (vr 23))) (.eq (vr R) (vr 20)))]))))

def onEither (y : Nat) : Formula := .disj (reach a0 y 54 55) (reach a1 y 56 57)

/-- the rank bump on a tie (`rx ≠ ry`, equal ranks) -/
def tieF (rx k : Nat) : Formula :=
  .ex 21 .int (conjs [rootOf a0 rx 50 51, rootOf a1 21 52 53, .neg (.eq (vr rx) (vr 21)),
    rankA (vr rx) (vr k), rankA (vr 21) (vr k)])

/-- `union(x, y)`: link the roots by rank and compress both paths, in one invocation. -/
def codeUnion : Code Formula Query :=
  { Asig := [.int, .int], W := [PAR, RANK], Rd := [PAR, RANK], Wsig := [], β := (0, 0, 0),
    G := [absentG a0, absentG a1], N := [],
    Dl := [(PAR, ⟨[(25, .int), (26, .int)], [vr 25, vr 26],
              .ex 24 .int (conjs [winF 24, onEither 25, parA (vr 25) (vr 26), .neg (.eq (vr 25) (vr 24))])⟩),
           (RANK, ⟨[(30, .int), (31, .int)], [vr 30, vr 31], tieF 30 31⟩)],
    In := [(PAR, ⟨[(25, .int), (24, .int)], [vr 25, vr 24],
              conjs [winF 24, onEither 25, .neg (.eq (vr 25) (vr 24))]⟩),
           (RANK, ⟨[(30, .int), (31, .int)], [vr 30, .add (vr 31) (.const (.int 1))], tieF 30 31⟩)],
    Out := [] }

/-- `same(x, y)`: read-only; fails `absent` on a non-element (observers cannot fail, FS-13). -/
def codeSame : Code Formula Query :=
  { Asig := [.int, .int], W := [PAR], Rd := [PAR], Wsig := [], β := (0, 0, 0),
    G := [absentG a0, absentG a1], N := [], Dl := [], In := [],
    Out := [⟨[], [], .ex 4 .int (.conj (rootOf a0 4 50 51) (rootOf a1 4 52 53))⟩] }

/-! ## Installation script (one meta-commit by `p_K = 1`) -/

def sub : List (Nat × PH) := [(PAR, .ph 0 0), (RANK, .ph 0 1)]

def script : List MetaOpR :=
  [.base (.register [[.int, .int], [.int, .int]] .frozen),
   .installOpS codeMk sub, .installOpS codeFind sub, .installOpS codeUnion sub, .installOpS codeSame sub,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)),
   .base (.seal (.ph 0 0) (.ph 3 0)), .base (.seal (.ph 0 1) (.ph 3 0)),
   .base (.seal (.ph 0 0) (.ph 4 0))]

/-- The allocator's mint list: `Par = 7`, `Rank = 8`, `mk = 9`, `find = 10`, `union = 11`, `same = 12`. -/
def M0 : List Nat := [7, 8, 9, 10, 11, 12]

def pK : Nat := 1
def mcSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
def resSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

def σ0 : St := mcSt (Quintessence.C49.metaCommitRL L0E genesis pK script M0)

/-- **A0(i)**: the script is admitted (frozen heads, programs, seals in `regc`). -/
theorem install_ok : Quintessence.C49.metaCommitRL L0E genesis pK script M0 = .ok σ0 M0 := rfl

theorem install_frozen : Fact.rel 7 pK .frozen [.int, .int] ∈ σ0.F ∧ Fact.rel 8 pK .frozen [.int, .int] ∈ σ0.F ∧
    Fact.seal 7 10 ∈ σ0.F ∧ Fact.seal 8 11 ∈ σ0.F := by decide +kernel

/-! ## The run (honest invocations by an arbitrary principal `2`; no mints, so any choice) -/

def z0 : Nat × List Val → Nat := fun _ => 0
def MK : Nat := 9
def FIND : Nat := 10
def UNION : Nat := 11
def SAME : Nat := 12
def i (n : Int) : Val := .int n

def inv (σ : St) (o : Nat) (args : List Val) : Res Formula Query := invoke L0E σ 2 o args [] z0

def σ1 : St := resSt (inv σ0 MK [i 1])
def σ2 : St := resSt (inv σ1 MK [i 2])
def σ3 : St := resSt (inv σ2 MK [i 3])
def σ4 : St := resSt (inv σ3 MK [i 4])
def σ5 : St := resSt (inv σ4 UNION [i 1, i 2])
def σ6 : St := resSt (inv σ5 UNION [i 3, i 4])
def σ7 : St := resSt (inv σ6 UNION [i 1, i 3])
def σ8 : St := resSt (inv σ7 FIND [i 4])

theorem s1 : inv σ0 MK [i 1] = .ok σ1 [] [] := by decide +kernel
theorem s2 : inv σ1 MK [i 2] = .ok σ2 [] [] := by decide +kernel
theorem s3 : inv σ2 MK [i 3] = .ok σ3 [] [] := by decide +kernel
theorem s4 : inv σ3 MK [i 4] = .ok σ4 [] [] := by decide +kernel

/-! ## Failure semantics (A3(b)), kernel-checked on `σ4` -/

theorem find_absent : inv σ4 FIND [i 9] = .fail "absent".toUTF8.toList := by decide +kernel
theorem union_absent : inv σ4 UNION [i 1, i 9] = .fail "absent".toUTF8.toList := by decide +kernel
theorem mk_exists : inv σ4 MK [i 2] = .fail "exists".toUTF8.toList := by decide +kernel
theorem find_malformed : inv σ4 FIND [.str [1]] = .malformed := by decide +kernel

def rowsOf (σ : St) (h : Nat) : List (List Val) := rows σ.F h

/-! ## The observer `blocks()` (A4): `Q_blocks := {(r, z) : ∃p. Par(z,p) ∧ rootOf(z, r)}`, `dec := nest_set(1)` -/

def qBlocks : Query :=
  ⟨[(40, .int), (41, .int)], [vr 40, vr 41], .ex 42 .int (.conj (parA (vr 41) (vr 42)) (rootOf (vr 41) 40 50 51))⟩

/-- `Q_blocks[θ]` (slot `Par ↦ 7`) evaluated on `F|V_K`, as the core's observer evaluation reads it. -/
def blocks (σ : St) : List (List Val) :=
  L0E.evalQ (Query.ren (substF [(PAR, 7), (RANK, 8)]) qBlocks) (progS σ.F [7, 8]) (obsParams [])

/-- `nest_set(1)` on a `(root, member)` relation: the set of member sets, as a predicate check. -/
def sameBlock (R : List (List Val)) (x y : Val) : Bool :=
  R.any fun t1 => R.any fun t2 => t1.head? = t2.head? && t1.getLast? = some x && t2.getLast? = some y

/-- equality of row sets (the `nest_set` value does not depend on row order) -/
def setEqL (a b : List (List Val)) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

theorem blocks_σ4 : (blocks σ4).length = 4 ∧ sameBlock (blocks σ4) (i 1) (i 2) = false := by decide +kernel

/-! ## K's forest invariant: `∀x p. Par(x,p) ∧ x ≠ p → ∃kx kp. Rank(x,kx) ∧ Rank(p,kp) ∧ kx < kp` -/

def rankInv : Formula :=
  .neg (.ex 60 .int (.ex 61 .int (conjs [parA (vr 60) (vr 61), .neg (.eq (vr 60) (vr 61)),
    .neg (.ex 62 .int (.ex 63 .int (conjs [rankA (vr 60) (vr 62), rankA (vr 61) (vr 63), .lt (vr 62) (vr 63)])))])))

def holdsK (φ : Formula) (σ : St) : Bool :=
  L0E.eval (Formula.ren (substF [(PAR, 7), (RANK, 8)]) φ) (progS σ.F [7, 8]) (obsParams [])

theorem rankInv_init : [σ1, σ2, σ3, σ4].all (holdsK rankInv) = true := by decide +kernel

/-- the `mk` prefix of the run is reachable on the faithful machine (kernel-checked). -/
theorem reachable_σ4 : Quintessence.C49.ReachableL L0E σ4 :=
  .tail (.tail (.tail (.tail (.tail (.refl _)
    (.mc pK _ _ install_ok)) (.inv 2 MK _ [] z0 _ _ s1)) (.inv 2 MK _ [] z0 _ _ s2))
    (.inv 2 MK _ [] z0 _ _ s3)) (.inv 2 MK _ [] z0 _ _ s4)

/-! ## The union / find part of the run: **evaluated, not kernel-checked**

A kernel `decide` of the single step `union(1,2)` exceeded the 6 GB memory cap of this round
(`lean -M6144`: `decide` failed to reduce after ~85 s at ~6.4 GB). The remaining facts are therefore
checked by `#guard` — compiled evaluation of the `Decidable` instance at elaboration time, which fails the
file if the proposition is false — and are **not** proofs in the kernel. The written results record them
as "evaluated (`#guard`)", not "machine-checked". -/

#guard inv σ4 UNION [i 1, i 2] = .ok σ5 [] []
#guard inv σ5 UNION [i 3, i 4] = .ok σ6 [] []
#guard inv σ6 UNION [i 1, i 3] = .ok σ7 [] []
/- `find(4)` returns the root `1` (one-row output, `dec := single`). -/
#guard inv σ7 FIND [i 4] = .ok σ8 [] [[[i 1]]]

/- Union by rank: the forest after the three unions is `2→1, 3→1, 4→3`, `rank(1) = 2`, `rank(3) = 1`. -/
#guard [i 4, i 3] ∈ rowsOf σ7 7 ∧ [i 3, i 1] ∈ rowsOf σ7 7 ∧ [i 2, i 1] ∈ rowsOf σ7 7 ∧ [i 1, i 1] ∈ rowsOf σ7 7 ∧
    [i 1, i 2] ∈ rowsOf σ7 8 ∧ [i 3, i 1] ∈ rowsOf σ7 8 ∧ (rowsOf σ7 7).length = 4

/- Path compression in one invocation: `find(4)` replaces `Par(4,3)` by `Par(4,1)`. -/
#guard [i 4, i 1] ∈ rowsOf σ8 7 ∧ [i 4, i 3] ∉ rowsOf σ8 7 ∧ (rowsOf σ8 7).length = 4 ∧ rowsOf σ8 8 = rowsOf σ7 8

/- `same(2, 4) = true` and changes nothing; failures on the final state. -/
#guard inv σ8 SAME [i 2, i 4] = .ok σ8 [] [[[]]]
#guard inv σ8 FIND [i 9] = .fail "absent".toUTF8.toList
#guard inv σ8 MK [i 2] = .fail "exists".toUTF8.toList

/- `blocks`: one block after the unions, and path compression is semantically invisible. -/
#guard [i 1, i 2, i 3, i 4].all fun x => [i 1, i 2, i 3, i 4].all fun y => sameBlock (blocks σ7) x y
#guard rowsOf σ8 7 ≠ rowsOf σ7 7 ∧ setEqL (blocks σ8) (blocks σ7)

/- The rank invariant on every state of the run, and its non-vacuity. -/
#guard [σ1, σ2, σ3, σ4, σ5, σ6, σ7, σ8].all (holdsK rankInv)
#guard holdsK rankInv ⟨σ7.F ++ [.user 7 [i 1, i 2]], σ7.alloc⟩ = false

end Quintessence.Validation.C5
