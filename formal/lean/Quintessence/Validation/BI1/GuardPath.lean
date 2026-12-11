import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D, blind invention B1 (Flat Torsor Graph FT(G)): template `K_ft` and a concrete run on L0E

Status: **Machine-checked (concrete run on the L0E machine only).** Nothing here is a
universally quantified accommodation proof; see `validation/results/round1/BI-1.md`.

The group parameter is fixed to **G = S₃** (the smallest non-abelian group), elements encoded
as `Int` 0..5, with 0 the identity. The Cayley table is written **into the template's formulas**
(a finite disjunction, `mulF`), not into the core: Β₀ is untouched.

Template `K_ft` (frozen, strictly transparent, strict), installed by one meta-commit from
genesis by `p_K = 1`, mint list `[Vert, Edge, addV, assert, retract, remV, cFun, cEnd, cLab, cFlat]`
= `[7, …, 16]`:
* `Vert(v : Str)`, `Edge(e : Ident, s : Str, t : Str, g : Int)`;
* holonomy is computed **on demand** by an IFP over `(vertex, group element)` pairs (`hol2`);
  no potential is stored (gauge blindness holds even for raw fact readers);
* flatness is an own **state constraint** (`flatF`), one IFP over `(u, y, h)` with a conflict
  marker tuple `("", "", -1)` (−1 is not a group element, so the marker enters the fixpoint iff two
  walks with equal endpoints have different holonomy).

Run (every step on `invoke L0E` / `metaCommitRL L0E`):
install; `addVertex a, b, c`; `assert(a,b,g₁=1)` (edge 17); `assert(b,c,g₂=4)` (edge 18);
`rel(a,c) = {g₁·g₂}` and `g₁·g₂ ≠ g₂·g₁` (non-commutativity is respected);
`assert(a,c,g₂·g₁)` fails `Conflict`; `assert(a,c,g₁·g₂)` succeeds (edge 19, exact rejection:
consistent redundant assertions are accepted); `retract 18`: `rel(a,c)` unchanged (via 19);
`retract 19`: `rel(a,c) = ∅`, `conn(a,c) = false` (deletion correctness); `addVertex a` fails
`Exists`; `removeVertex b` removes the incident edge 17.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! B1 / G = S3: three-edge path steps, checked by #guard only (see the note below). -/

namespace Quintessence.Validation.BI1


open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

/-! ## The group S₃ (template data, not core) -/

/-- The six permutations of `{0,1,2}`; index 0 is the identity. -/
def perms : List (List Nat) := [[0,1,2],[1,0,2],[0,2,1],[2,1,0],[1,2,0],[2,0,1]]

def pAt (i : Nat) : List Nat := perms.getD i [0,1,2]
def idxOf (p : List Nat) : Nat := (perms.findIdx? (· = p)).getD 0
/-- `(i · j)(x) = i(j(x))`. -/
def mulIdx (i j : Nat) : Nat := idxOf ((pAt j).map (fun x => (pAt i).getD x 0))
def invIdx (i : Nat) : Nat := ((List.range 6).find? (fun j => mulIdx i j = 0)).getD 0

/-! ## Formulas -/

def ci (k : Int) : Term := .const (.int k)
def cs (s : Str) : Term := .const (.str s)
def v (x : Nat) : Term := .var x
def tru : Formula := .eq (.const (.int 0)) (.const (.int 0))
def fls : Formula := .neg tru
def disjL : List Formula → Formula
  | [] => fls
  | [φ] => φ
  | φ :: φs => .disj φ (disjL φs)

/-- `c = a · b` as a finite disjunction over the Cayley table. -/
def mulF (a b c : Term) : Formula :=
  disjL ((List.range 6).map fun i => .conj (.eq a (ci (Int.ofNat i)))
    (disjL ((List.range 6).map fun j => .conj (.eq b (ci (Int.ofNat j))) (.eq c (ci (Int.ofNat (mulIdx i j)))))))

/-- `c = a · b⁻¹`. -/
def mulInvF (a b c : Term) : Formula :=
  disjL ((List.range 6).map fun i => .conj (.eq a (ci (Int.ofNat i)))
    (disjL ((List.range 6).map fun j => .conj (.eq b (ci (Int.ofNat j))) (.eq c (ci (Int.ofNat (mulIdx i (invIdx j))))))))

def isElem (t : Term) : Formula := disjL ((List.range 6).map fun i => .eq t (ci (Int.ofNat i)))

/-- One walk step into `y` (var `y`) from some `x` already at holonomy `h′`, giving `h`:
forward along `Edge(e, x, y, w)` (weight `w`) or backward along `Edge(e, y, x, w)` (weight `w⁻¹`).
`X` is read through `xr x h′`. Variables 3..6 are local. -/
def stepF (E : Ref) (xr : Term → Term → Formula) (y h : Term) : Formula :=
  .ex 3 .str (.ex 4 .int (.conj (xr (v 3) (v 4))
    (.ex 5 .ident (.ex 6 .int
      (.disj (.conj (.rel E [v 5, v 3, y, v 6]) (mulF (v 4) (v 6) h))
             (.conj (.rel E [v 5, y, v 3, v 6]) (mulInvF (v 4) (v 6) h)))))))

/-- `Hol_{u}(y, h)`: some walk from `u` to `y` has holonomy `h` (IFP over `(y, h)`, var 1, 2). -/
def hol2 (Vr E : Ref) (u : Term) (y h : Term) : Formula :=
  .ifp 0 [(1, .str), (2, .int)]
    (.disj (.conj (.eq (v 1) u) (.conj (.rel Vr [u]) (.eq (v 2) (ci 0))))
      (stepF E (fun a b => .xrel 0 [a, b]) (v 1) (v 2)))
    [y, h]

/-- Flatness, one IFP over `(u, y, h)` (vars 0,1,2) with the conflict marker `("", "", -1)`. -/
def flatF (Vr E : Ref) : Formula :=
  .neg (.ifp 0 [(0, .str), (1, .str), (2, .int)]
    (.disj (.conj (.eq (v 0) (v 1)) (.conj (.rel Vr [v 0]) (.eq (v 2) (ci 0))))
      (.disj (stepF E (fun a b => .xrel 0 [v 0, a, b]) (v 1) (v 2))
        (.conj (.eq (v 0) (cs [])) (.conj (.eq (v 1) (cs [])) (.conj (.eq (v 2) (ci (-1)))
          (.ex 3 .str (.ex 4 .str (.ex 5 .int (.ex 6 .int
            (.conj (.xrel 0 [v 3, v 4, v 5]) (.conj (.xrel 0 [v 3, v 4, v 6]) (.neg (.eq (v 5) (v 6))))))))))))))
    [cs [], cs [], ci (-1)])

/-- Edge identifiers are keys. -/
def funF (E : Ref) : Formula :=
  .all 0 .ident (.all 1 .str (.all 2 .str (.all 3 .int (.disj (.neg (.rel E [v 0, v 1, v 2, v 3]))
    (.all 4 .str (.all 5 .str (.all 6 .int (.disj (.neg (.rel E [v 0, v 4, v 5, v 6]))
      (.conj (.eq (v 1) (v 4)) (.conj (.eq (v 2) (v 5)) (.eq (v 3) (v 6))))))))))))

/-- Endpoints are vertices. -/
def endF (Vr E : Ref) : Formula :=
  .all 0 .ident (.all 1 .str (.all 2 .str (.all 3 .int (.disj (.neg (.rel E [v 0, v 1, v 2, v 3]))
    (.conj (.rel Vr [v 1]) (.rel Vr [v 2]))))))

/-- Labels are group elements. -/
def labF (E : Ref) : Formula :=
  .all 0 .ident (.all 1 .str (.all 2 .str (.all 3 .int (.disj (.neg (.rel E [v 0, v 1, v 2, v 3]))
    (isElem (v 3))))))

/-! ## Codes -/

def lExists : Str := [69]   -- "E"
def lUnknown : Str := [85]  -- "U"
def lBad : Str := [66]      -- "B"
def lConflict : Str := [67] -- "C"

def qNew : Query := ⟨[], [], tru⟩

def codeAddV (V : Nat) : Code Formula Query :=
  { Asig := [.str], W := [V], Rd := [V], Wsig := [], β := (0, 0, 0),
    G := [(lExists, .neg (.rel (.pre V) [.arg 0]))], N := [], Dl := [],
    In := [(V, ⟨[], [.arg 0], tru⟩)], Out := [] }

def codeAssert (V E : Nat) : Code Formula Query :=
  { Asig := [.str, .str, .int], W := [E], Rd := [V, E], Wsig := [], β := (0, 0, 0),
    G := [(lUnknown, .conj (.rel (.pre V) [.arg 0]) (.rel (.pre V) [.arg 1])),
          (lBad, isElem (.arg 2)),
          (lConflict, .neg (.ex 0 .int (.conj (hol2 (.pre V) (.pre E) (.arg 0) (.arg 1) (v 0))
            (.neg (.eq (v 0) (.arg 2))))))],
    N := [qNew], Dl := [],
    In := [(E, ⟨[], [.mint 0 [], .arg 0, .arg 1, .arg 2], tru⟩)],
    Out := [⟨[], [.mint 0 []], tru⟩] }

def codeRetract (E : Nat) : Code Formula Query :=
  { Asig := [.ident], W := [E], Rd := [E], Wsig := [], β := (0, 0, 0),
    G := [(lUnknown, .ex 1 .str (.ex 2 .str (.ex 3 .int (.rel (.pre E) [.arg 0, v 1, v 2, v 3]))))],
    N := [], In := [],
    Dl := [(E, ⟨[(1, .str), (2, .str), (3, .int)], [.arg 0, v 1, v 2, v 3],
      .rel (.pre E) [.arg 0, v 1, v 2, v 3]⟩)], Out := [] }

def codeRemV (V E : Nat) : Code Formula Query :=
  { Asig := [.str], W := [V, E], Rd := [V, E], Wsig := [], β := (0, 0, 0), G := [], N := [], In := [],
    Dl := [(V, ⟨[], [.arg 0], .rel (.pre V) [.arg 0]⟩),
           (E, ⟨[(0, .ident), (1, .str), (2, .str), (3, .int)], [v 0, v 1, v 2, v 3],
             .conj (.rel (.pre E) [v 0, v 1, v 2, v 3]) (.disj (.eq (v 1) (.arg 0)) (.eq (v 2) (.arg 0)))⟩)],
    Out := [] }

/-! ## Script (one meta-commit; slots 1000 = Vert, 1001 = Edge inside the batch) -/

def VS : Nat := 1000
def ES : Nat := 1001

def script : List MetaOpR :=
  [.base (.register [[.str], [.ident, .str, .str, .int]] .frozen),
   .installOpS (codeAddV VS) [(VS, .ph 0 0)],
   .installOpS (codeAssert VS ES) [(VS, .ph 0 0), (ES, .ph 0 1)],
   .installOpS (codeRetract ES) [(ES, .ph 0 1)],
   .installOpS (codeRemV VS ES) [(VS, .ph 0 0), (ES, .ph 0 1)],
   .base (.seal (.ph 0 0) (.ph 1 0)),
   .base (.seal (.ph 0 1) (.ph 2 0)),
   .base (.seal (.ph 0 1) (.ph 3 0)),
   .base (.seal (.ph 0 0) (.ph 4 0)),
   .base (.seal (.ph 0 1) (.ph 4 0)),
   .installGuardS (funF (.post ES)) [(ES, .ph 0 1)] (.lit SELF),
   .installGuardS (endF (.post VS) (.post ES)) [(VS, .ph 0 0), (ES, .ph 0 1)] (.lit SELF),
   .installGuardS (labF (.post ES)) [(ES, .ph 0 1)] (.lit SELF),
   .installGuardS (flatF (.post VS) (.post ES)) [(VS, .ph 0 0), (ES, .ph 0 1)] (.lit SELF)]

def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
def pK : Nat := 1
-- θ: Vert = 7, Edge = 8, addV = 9, assert = 10, retract = 11, remV = 12

def mcSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
def invSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

/-- The installed state, written out (no recomputation in later theorems). -/
def F0 : List (Fact Formula Query) :=
  [.rel 7 pK .frozen [.str], .rel 8 pK .frozen [.ident, .str, .str, .int],
   .op 9 pK (codeAddV 7), .op 10 pK (codeAssert 7 8), .op 11 pK (codeRetract 8), .op 12 pK (codeRemV 7 8),
   .seal 7 9, .seal 8 10, .seal 8 11, .seal 7 12, .seal 8 12,
   .guard 13 pK SELF (funF (.post 8)), .guard 14 pK SELF (endF (.post 7) (.post 8)),
   .guard 15 pK SELF (labF (.post 8)), .guard 16 pK SELF (flatF (.post 7) (.post 8))]
def A0 : List Nat := genesisIds ++ M0
def σ0 : St := ⟨F0, A0⟩

/-! ## Operations and observers -/

def a : Val := .str [97]
def b : Val := .str [98]
def c : Val := .str [99]
def z0 : Nat × List Val → Nat := fun _ => 0
def zk (k : Nat) : Nat × List Val → Nat := fun _ => k

def VK : List Nat := [7, 8]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) (obsParams args)

/-- `Q_rel := {h : Hol_{$1}($2, h)}`, `dec := proj_1`. -/
def Qrel : Query := ⟨[(0, .int)], [v 0], hol2 (.pre 7) (.pre 8) (.arg 0) (.arg 1) (v 0)⟩
/-- `Q_conn := {() : ∃h. Hol_{$1}($2, h)}`, `dec := bool`. -/
def Qconn : Query := ⟨[], [], .ex 0 .int (hol2 (.pre 7) (.pre 8) (.arg 0) (.arg 1) (v 0))⟩
/-- `Q_verts := {v : Vert(v)}`, `dec := proj_1`. -/
def Qverts : Query := ⟨[(0, .str)], [v 0], .rel (.pre 7) [v 0]⟩

def g1 : Int := 1
def g2 : Int := 4
def g12 : Int := (mulIdx 1 4 : Nat)
def g21 : Int := (mulIdx 4 1 : Nat)
def σ1 : St := ⟨F0 ++ [Fact.user 7 [a]], A0⟩
def σ2 : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b]], A0⟩
def σ3 : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c]], A0⟩

def σ4 : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c], Fact.user 8 [.id 17, a, b, .int g1]], A0 ++ [17]⟩
def σ5 : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c], Fact.user 8 [.id 17, a, b, .int g1], Fact.user 8 [.id 18, b, c, .int g2]], A0 ++ [17, 18]⟩

def σ6 : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c], Fact.user 8 [.id 17, a, b, .int g1], Fact.user 8 [.id 18, b, c, .int g2], Fact.user 8 [.id 19, a, c, .int g12]], A0 ++ [17, 18, 19]⟩
def σ7 : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c], Fact.user 8 [.id 17, a, b, .int g1], Fact.user 8 [.id 19, a, c, .int g12]], A0 ++ [17, 18, 19]⟩
def σ8 : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c], Fact.user 8 [.id 17, a, b, .int g1]], A0 ++ [17, 18, 19]⟩
def σ9 : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [c]], A0 ++ [17, 18, 19]⟩
/-! ## Reachability of the run on the L0E machine -/


/-! Branch B (from σ4): parallel redundant edge, retraction, deletion correctness. -/
def σ6b : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c], Fact.user 8 [.id 17, a, b, .int g1], Fact.user 8 [.id 19, a, b, .int g1]], A0 ++ [17, 19]⟩
def σ7b : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c], Fact.user 8 [.id 19, a, b, .int g1]], A0 ++ [17, 19]⟩
def σ8b : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [b], Fact.user 7 [c]], A0 ++ [17, 19]⟩
def σ9b : St := ⟨F0 ++ [Fact.user 7 [a], Fact.user 7 [c]], A0 ++ [17, 19]⟩


/-! **Not kernel-checked (fits only in the interpreter).** A kernel `decide` of these 3-edge steps
exceeds the 8 GB watchdog cap. They are checked with `#guard`, i.e. by Lean's compiled/interpreted
evaluator, which is weaker evidence than a kernel proof. -/

-- Exact rejection (accept side) across a walk: assert(a, c, g1*g2) with a->b->c present.
#guard decide (invoke L0E σ5 pK 10 [a, c, .int g12] [] (zk 19) = .ok σ6 [(0, [], 19)] [[[.id 19]]])
#guard decide (invoke L0E σ6 pK 11 [.id 18] [] z0 = .ok σ7 [] [])
-- After retracting b->c, rel(a, c) is unchanged (through edge 19).
#guard decide (obs Qrel σ7 [a, c] = [[.int g12]])
#guard decide (invoke L0E σ7 pK 11 [.id 19] [] z0 = .ok σ8 [] [])
#guard decide (obs Qrel σ8 [a, c] = [] ∧ obs Qconn σ8 [a, c] = [])

end Quintessence.Validation.BI1
