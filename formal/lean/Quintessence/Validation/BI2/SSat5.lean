import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D, blind invention B2 (Bisimulation-Canonical Store BC(L)): template `K_bc`, concrete run on L0E

Status: **Machine-checked (concrete run on the L0E machine only).** This template is built under
the **favourable reading** of FS-11.2 M-in recorded in `validation/results/round1/BI-2.md` §1
(the successor list of `mk`/`mkCyclic` is delivered as the witness relation `WIT_1`/`WIT_2`,
taken as a set; `sat` is a family of observers `sat_φ`, one per HML formula). Under the strict
reading of FS-13 (arguments are fixed tuples of storable values) B2 is not an FS-13 subject; see
BI-2.md for the outcome. Nothing here is a universally quantified accommodation proof.

Label set `L = {"l", "m"}` (finite). Names are `Str`.

`K_bc` (frozen, **opaque**, strict). Heads `Node(x : Ident)`, `Tr(x : Ident, l : Str, y : Ident)`,
`Bind(a : Str, x : Ident)`. K stores a **raw** graph and never quotients it: `α` is the canonical
form of `norm(raw graph)` (BI-2.md §2). Bisimilarity is computed on demand as the complement of
the least fixpoint `NB` (`bis`), one IFP over node pairs. `link`/`unlink` act on **every raw node
bisimilar to** `r(a)`, which keeps the quotient map a functional bisimulation (BI-2.md §2, Lemma R).
`unbind` garbage-collects raw nodes no longer reachable from a binding (TC).

Mint list `[Node, Tr, Bind, mk, mkC, link, unlink, unbind]` = `[7, …, 14]`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! B2 / L = {l, m}, one step of the concrete run on L0E: `sat5`. Definitions are duplicated because Validation modules are checked one file at a time without `lake build`. -/

namespace Quintessence.Validation.BI2


open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

def cs (s : Str) : Term := .const (.str s)
def v (x : Nat) : Term := .var x
def tru : Formula := .eq (.const (.int 0)) (.const (.int 0))

def lL : Str := [108] -- "l"
def lM : Str := [109] -- "m"
def isL (t : Term) : Formula := .disj (.eq t (cs lL)) (.eq t (cs lM))

/-- `NB(x, y)` (vars 20, 21): some move of one side is not matched by the other side up to `NB`. -/
def nbBody (T : Ref) : Formula :=
  .disj (.ex 22 .str (.ex 23 .ident (.conj (.rel T [v 20, v 22, v 23])
          (.all 24 .ident (.disj (.neg (.rel T [v 21, v 22, v 24])) (.xrel 0 [v 23, v 24]))))))
        (.ex 22 .str (.ex 24 .ident (.conj (.rel T [v 21, v 22, v 24])
          (.all 23 .ident (.disj (.neg (.rel T [v 20, v 22, v 23])) (.xrel 0 [v 23, v 24]))))))

/-- Bisimilarity: the complement of the least fixpoint `NB`. -/
def bis (T : Ref) (x y : Term) : Formula := .neg (.ifp 0 [(20, .ident), (21, .ident)] (nbBody T) [x, y])

/-! ## Codes -/

def lBound : Str := [66]   -- "B"
def lUnbound : Str := [85] -- "U"
def lLabel : Str := [76]   -- "L" (presentation label: label outside L)

def qNew : Query := ⟨[], [], tru⟩

/-- `mk` (`cyc = false`) and `mkCyclic` (`cyc = true`): `WIT_1 = {(l, b)}`, `WIT_2 = {l}` (self loops). -/
def codeMk (cyc : Bool) (Nd T Bd : Nat) : Code Formula Query :=
  { Asig := [.str], W := [Nd, T, Bd], Rd := [Nd, T, Bd],
    Wsig := if cyc then [[.str, .str], [.str]] else [[.str, .str]],
    β := (4, 0, 2),
    G := [(lBound, .neg (.ex 1 .ident (.rel (.pre Bd) [.arg 0, v 1]))),
          (lUnbound, .all 1 .str (.all 2 .str (.disj (.neg (.wit 0 [v 1, v 2]))
            (.ex 3 .ident (.rel (.pre Bd) [v 2, v 3]))))),
          (lLabel, .conj (.all 1 .str (.all 2 .str (.disj (.neg (.wit 0 [v 1, v 2])) (isL (v 1)))))
            (if cyc then .all 1 .str (.disj (.neg (.wit 1 [v 1])) (isL (v 1))) else tru))],
    N := [qNew], Dl := [],
    In := [(Nd, ⟨[], [.mint 0 []], tru⟩),
           (Bd, ⟨[], [.arg 0, .mint 0 []], tru⟩),
           (T, ⟨[(1, .str), (2, .ident)], [.mint 0 [], v 1, v 2],
             let succ : Formula := .ex 3 .str (.conj (.wit 0 [v 1, v 3]) (.rel (.pre Bd) [v 3, v 2]))
             if cyc then .disj succ (.conj (.wit 1 [v 1]) (.eq (v 2) (.mint 0 []))) else succ⟩)],
    Out := [] }

def codeLink (T Bd : Nat) : Code Formula Query :=
  { Asig := [.str, .str, .str], W := [T], Rd := [T, Bd], Wsig := [], β := (0, 0, 0),
    G := [(lUnbound, .conj (.ex 1 .ident (.rel (.pre Bd) [.arg 0, v 1])) (.ex 1 .ident (.rel (.pre Bd) [.arg 2, v 1]))),
          (lLabel, isL (.arg 1))],
    N := [], Dl := [],
    In := [(T, ⟨[(1, .ident), (2, .ident)], [v 1, .arg 1, v 2],
      .conj (.rel (.pre Bd) [.arg 2, v 2]) (.ex 3 .ident (.conj (.rel (.pre Bd) [.arg 0, v 3]) (bis (.pre T) (v 1) (v 3))))⟩)],
    Out := [] }

def codeUnlink (T Bd : Nat) : Code Formula Query :=
  { Asig := [.str, .str, .str], W := [T], Rd := [T, Bd], Wsig := [], β := (0, 0, 0), G := [], N := [], In := [],
    Dl := [(T, ⟨[(1, .ident), (2, .ident)], [v 1, .arg 1, v 2],
      .conj (.rel (.pre T) [v 1, .arg 1, v 2])
        (.ex 3 .ident (.ex 4 .ident (.conj (.rel (.pre Bd) [.arg 0, v 3]) (.conj (.rel (.pre Bd) [.arg 2, v 4])
          (.conj (bis (.pre T) (v 1) (v 3)) (bis (.pre T) (v 2) (v 4)))))))⟩)],
    Out := [] }

/-- `x` (var `x`) is reachable from a binding other than `$1`. -/
def liveF (T Bd : Ref) (x : Nat) : Formula :=
  .ex 10 .str (.ex 11 .ident (.conj (.rel Bd [v 10, v 11]) (.conj (.neg (.eq (v 10) (.arg 0)))
    (.disj (.eq (v 11) (v x))
      (.tc [(30, .ident)] [(31, .ident)] (.ex 32 .str (.rel T [v 30, v 32, v 31])) [v 11] [v x])))))

def codeUnbind (Nd T Bd : Nat) : Code Formula Query :=
  { Asig := [.str], W := [Nd, T, Bd], Rd := [Nd, T, Bd], Wsig := [], β := (0, 0, 0), G := [], N := [], In := [],
    Dl := [(Nd, ⟨[(1, .ident)], [v 1], .conj (.rel (.pre Nd) [v 1]) (.neg (liveF (.pre T) (.pre Bd) 1))⟩),
           (T, ⟨[(1, .ident), (2, .str), (3, .ident)], [v 1, v 2, v 3],
             .conj (.rel (.pre T) [v 1, v 2, v 3]) (.neg (liveF (.pre T) (.pre Bd) 1))⟩),
           (Bd, ⟨[(1, .ident)], [.arg 0, v 1], .rel (.pre Bd) [.arg 0, v 1]⟩)],
    Out := [] }

/-! ## Script -/

def NS : Nat := 1000
def TS : Nat := 1001
def BS : Nat := 1002

def script : List MetaOpR :=
  [.base (.register [[.ident], [.ident, .str, .ident], [.str, .ident]] .frozen),
   .installOpS (codeMk false NS TS BS) [(NS, .ph 0 0), (TS, .ph 0 1), (BS, .ph 0 2)],
   .installOpS (codeMk true NS TS BS) [(NS, .ph 0 0), (TS, .ph 0 1), (BS, .ph 0 2)],
   .installOpS (codeLink TS BS) [(TS, .ph 0 1), (BS, .ph 0 2)],
   .installOpS (codeUnlink TS BS) [(TS, .ph 0 1), (BS, .ph 0 2)],
   .installOpS (codeUnbind NS TS BS) [(NS, .ph 0 0), (TS, .ph 0 1), (BS, .ph 0 2)],
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0)), .base (.seal (.ph 0 2) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)), .base (.seal (.ph 0 1) (.ph 2 0)), .base (.seal (.ph 0 2) (.ph 2 0)),
   .base (.seal (.ph 0 1) (.ph 3 0)), .base (.seal (.ph 0 1) (.ph 4 0)),
   .base (.seal (.ph 0 0) (.ph 5 0)), .base (.seal (.ph 0 1) (.ph 5 0)), .base (.seal (.ph 0 2) (.ph 5 0))]

def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14]
def pK : Nat := 1
-- θ: Node = 7, Tr = 8, Bind = 9, mk = 10, mkC = 11, link = 12, unlink = 13, unbind = 14

def mcSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
def invSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

/-- The installed state, written out. -/
def F0 : List (Fact Formula Query) :=
  [.rel 7 pK .frozen [.ident], .rel 8 pK .frozen [.ident, .str, .ident], .rel 9 pK .frozen [.str, .ident],
   .op 10 pK (codeMk false 7 8 9), .op 11 pK (codeMk true 7 8 9), .op 12 pK (codeLink 8 9),
   .op 13 pK (codeUnlink 8 9), .op 14 pK (codeUnbind 7 8 9),
   .seal 7 10, .seal 8 10, .seal 9 10, .seal 7 11, .seal 8 11, .seal 9 11, .seal 8 12, .seal 8 13,
   .seal 7 14, .seal 8 14, .seal 9 14]
def A0 : List Nat := genesisIds ++ M0
def σ0 : St := ⟨F0, A0⟩
/-! ## Observers (M-obs) -/

/-- HML syntax (FS-13 presentation: one observer `sat_φ` per formula). -/
inductive HML where
  | top
  | neg (φ : HML)
  | conj (φ ψ : HML)
  | dia (l : Str) (φ : HML)

/-- Standard translation at `x`, fresh variables `40 + d`. -/
def trH (T : Ref) : Nat → Term → HML → Formula
  | _, _, .top => tru
  | d, x, .neg φ => .neg (trH T d x φ)
  | d, x, .conj φ ψ => .conj (trH T d x φ) (trH T d x ψ)
  | d, x, .dia l φ => .ex (40 + d) .ident (.conj (.rel T [x, cs l, v (40 + d)]) (trH T (d + 1) (v (40 + d)) φ))

def VK : List Nat := [7, 8, 9]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) (obsParams args)

def Qsame : Query := ⟨[], [], .ex 0 .ident (.ex 1 .ident (.conj (.rel (.pre 9) [.arg 0, v 0])
  (.conj (.rel (.pre 9) [.arg 1, v 1]) (bis (.pre 8) (v 0) (v 1)))))⟩
def Qlabels : Query := ⟨[(0, .str)], [v 0], .ex 1 .ident (.ex 2 .ident (.conj (.rel (.pre 9) [.arg 0, v 1])
  (.rel (.pre 8) [v 1, v 0, v 2])))⟩
def Qsat (φ : HML) : Query := ⟨[], [], .ex 0 .ident (.conj (.rel (.pre 9) [.arg 0, v 0]) (trH (.pre 8) 0 (v 0) φ))⟩

/-! ## The run -/

def nd : Val := .str [100]  -- "d"
def ne : Val := .str [101]  -- "e"
def no : Val := .str [111]  -- "o"
def np : Val := .str [112]  -- "p"
def nq : Val := .str [113]  -- "q"
def zk (k : Nat) : Nat × List Val → Nat := fun _ => k
def z0 : Nat × List Val → Nat := fun _ => 0

def σ1 : St := ⟨F0 ++ [Fact.user 7 [.id 15], Fact.user 9 [nd, .id 15]], A0 ++ [15]⟩
def σ2 : St := ⟨F0 ++ [Fact.user 7 [.id 15], Fact.user 9 [nd, .id 15], Fact.user 7 [.id 16], Fact.user 9 [ne, .id 16]], A0 ++ [15, 16]⟩
/-- `mkCyclic(o, [(l, self)])`: the Quine atom Ω. -/
def σ3 : St := ⟨F0 ++ [Fact.user 7 [.id 15], Fact.user 9 [nd, .id 15], Fact.user 7 [.id 16], Fact.user 9 [ne, .id 16], Fact.user 7 [.id 17], Fact.user 9 [no, .id 17], Fact.user 8 [.id 17, .str lL, .id 17]], A0 ++ [15, 16, 17]⟩
/-- `mk(p, [(l, o)])`: `p → Ω` is Ω (re-identification at creation). -/
def σ4 : St := ⟨F0 ++ [Fact.user 7 [.id 15], Fact.user 9 [nd, .id 15], Fact.user 7 [.id 16], Fact.user 9 [ne, .id 16], Fact.user 7 [.id 17], Fact.user 9 [no, .id 17], Fact.user 8 [.id 17, .str lL, .id 17], Fact.user 7 [.id 18], Fact.user 9 [np, .id 18], Fact.user 8 [.id 18, .str lL, .id 17]], A0 ++ [15, 16, 17, 18]⟩
/-- `link(d, l, d)` acts on the entity `d` **and its alias `e`** (raw nodes 15 and 16). -/
def σ5 : St := invSt (invoke L0E σ4 pK 12 [nd, .str lL, nd] [] z0)
/-- `unbind(e)`: raw node 16 is garbage and is collected with its transition. -/
def σ6 : St := ⟨F0 ++ [Fact.user 7 [.id 15], Fact.user 9 [nd, .id 15], Fact.user 7 [.id 17], Fact.user 9 [no, .id 17], Fact.user 8 [.id 17, .str lL, .id 17], Fact.user 7 [.id 18], Fact.user 9 [np, .id 18], Fact.user 8 [.id 18, .str lL, .id 17], Fact.user 8 [.id 15, .str lL, .id 15]], A0 ++ [15, 16, 17, 18]⟩
/-- `unlink(o, l, o)` removes the `l`-loop of the one entity, i.e. from every raw node of its class. -/
def σ7 : St := ⟨F0 ++ [Fact.user 7 [.id 15], Fact.user 9 [nd, .id 15], Fact.user 7 [.id 17], Fact.user 9 [no, .id 17], Fact.user 7 [.id 18], Fact.user 9 [np, .id 18]], A0 ++ [15, 16, 17, 18]⟩

theorem sat5 : obs (Qsat (.dia lL (.dia lL .top))) σ5 [ne] = [[]] ∧
    obs (Qsat (.dia lM .top)) σ5 [ne] = [] ∧ obs (Qsat (.neg (.dia lM .top))) σ5 [ne] = [[]] ∧
    obs Qlabels σ5 [ne] = [[.str lL]] := by decide +kernel


end Quintessence.Validation.BI2
