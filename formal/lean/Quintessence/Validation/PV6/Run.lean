import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D round 2, blind invention B2-6 (nested lineage cells): template `K_LIC¹` on L0E

Status: **concrete runs on L0E**, kernel-checked, for the fragment **n = 1, J = {1, 2}, letters
`(j, t)` with `|t| ≤ 2`, one letter per transaction**, over B2-1's counter model. No `sorry`,
`admit`, `axiom` or `native_decide`. Result file: `validation/results/round2/PB2-6.md`.

Canonical storage (PB2-1's construction, one level up). At level 1, two letters on the same sub-cell
are dependent iff both contain an `x±` letter or both contain `y+`, so for each sub-cell `j` the
letters containing `x±` form one clique `X_j` and those containing `y+` another, `Y_j`. By the
projection lemma (`PV1.Trace.eqv_iff_proj`) the level-1 trace is determined by the projections onto
the cliques. Heads (frozen, real Ident `7 + i`):
* 0 `XS(j, p, t)`: position `p` of the `X_j` projection holds the letter `(j, t)`;
* 1 `YS(j, p, t)`: the same for `Y_j`;
* 2 `LX(j, l)`, 3 `LY(j, l)`: projection lengths; 4 `VX(j, x)`, 5 `VY(j, y)`: the value.
A level-0 trace `t` of length ≤ 2 is passed as its letters and stored under a canonical name
(`y+x+` and `x+y+` are the same trace, name `"x+y+"`); the program text enumerates the cases as
constants. Programs: `init` 13 (script only), `apply1(j, a)` 14, `apply2(j, a, b)` 15.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

namespace Quintessence.Validation.PV6

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

/-! ## Helpers (as in `PV2/Run.lean`) -/

def resSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def isOk : Res Formula Query → Bool
  | .ok .. => true
  | _ => false
def mSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
def isOkM (r : MRes Formula Query) (M : List Nat) : Bool :=
  match r with
  | .ok _ M' => decide (M' = M)
  | _ => false

theorem ok_eta {r : Res Formula Query} (h : isOk r = true) : ∃ Z o, r = .ok (resSt r) Z o := by
  cases r <;> simp_all [isOk, resSt]

theorem reach_inv {σ : St} (hR : ReachableL L0E σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (h : isOk (invoke L0E σ p o args w zf) = true) :
    ReachableL L0E (resSt (invoke L0E σ p o args w zf)) := by
  obtain ⟨Z, outs, he⟩ := ok_eta h
  exact StepsL.tail hR (StepL.inv p o args w zf Z outs he)

theorem reach_mc {σ : St} (hR : ReachableL L0E σ) {p : Nat} {ops : List MetaOpR} {M : List Nat}
    (h : isOkM (metaCommitRL L0E σ p ops M) M = true) :
    ReachableL L0E (mSt (metaCommitRL L0E σ p ops M)) := by
  have he : metaCommitRL L0E σ p ops M = .ok (mSt (metaCommitRL L0E σ p ops M)) M := by
    revert h
    cases metaCommitRL L0E σ p ops M <;> simp [isOkM, mSt]
  exact StepsL.tail hR (StepL.mc p ops M he)

def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)
def cI (z : Int) : Term := .const (.int z)
def tt : Formula := .eq (cI 0) (cI 0)
def ands : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: ψs => .conj φ (ands ψs)
def ors : List Formula → Formula
  | [] => .neg tt
  | [φ] => φ
  | φ :: ψs => .disj φ (ors ψs)
def v (x : Nat) : Term := .var x
def a0 : Term := .arg 0
def a1 : Term := .arg 1
def a2 : Term := .arg 2
def le (a b : Term) : Formula := .neg (.lt b a)

/-! ## Level-0 letters and level-1 letter names -/

def letters : List String := ["x+", "x-", "y+"]
def dx (a : String) : Int := if a = "x+" then 1 else if a = "x-" then -1 else 0
def dy (a : String) : Int := if a = "y+" then 1 else 0
def isX (a : String) : Bool := a == "x+" || a == "x-"

/-- The canonical name of the level-0 trace `w` (`|w| ≤ 2`): `y+` is moved after an `x±` letter. -/
def canon : List String → String
  | [a] => a
  | [a, b] => if a = "y+" ∧ isX b then b ++ a else a ++ b
  | _ => ""

/-- Every input word of length 1 or 2 over `Σ₀`, with its name, net `Δx`, net `Δy`, whether it
contains `x±`, whether it contains `y+`, and its prefix deltas (for definedness). -/
structure Case where
  w : List String
  name : String
  ddx : Int
  ddy : Int
  hx : Bool
  hy : Bool
  pre : List Int

def mkCase (w : List String) : Case :=
  ⟨w, canon w, (w.map dx).foldl (· + ·) 0, (w.map dy).foldl (· + ·) 0, w.any isX, w.any (· == "y+"),
   (List.range w.length).map fun i => ((w.take (i + 1)).map dx).foldl (· + ·) 0⟩

def cases1 : List Case := letters.map fun a => mkCase [a]
def cases2 : List Case := letters.flatMap fun a => letters.map fun b => mkCase [a, b]

/-! ## Heads and codes -/

def sl (i : Nat) : Nat := 3000 + i
def hd (i : Nat) : Nat := 7 + i
def iXS := 0
def iYS := 1
def iLX := 2
def iLY := 3
def iVX := 4
def iVY := 5
def allH : List Nat := (List.range 6).map sl
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre (sl h)) ts

/-- The arguments `$1..` spell the case's word. -/
def isCase (c : Case) : Formula := ands (c.w.zipIdx.map fun e => .eq (.arg (e.2 + 1)) (cS e.1))

def codeApply (cs : List Case) (k : Nat) : Code Formula Query :=
  { Asig := .int :: (List.range k).map (fun _ => .str), W := allH, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "Unknown", .conj (.disj (.eq a0 (cI 1)) (.eq a0 (cI 2))) (ors (cs.map isCase))),
          (lbl "Undefined", .ex 0 .int (.conj (R iVX [a0, v 0])
            (ors (cs.map fun c => .conj (isCase c) (ands (c.pre.map fun d => le (cI 0) (.add (v 0) (cI d))))))))],
    N := [],
    Dl := [(sl iVX, ⟨[(0, .int)], [a0, v 0], R iVX [a0, v 0]⟩),
      (sl iVY, ⟨[(0, .int)], [a0, v 0], R iVY [a0, v 0]⟩),
      (sl iLX, ⟨[(0, .int)], [a0, v 0], .conj (R iLX [a0, v 0]) (ors ((cs.filter (·.hx)).map isCase))⟩),
      (sl iLY, ⟨[(0, .int)], [a0, v 0], .conj (R iLY [a0, v 0]) (ors ((cs.filter (·.hy)).map isCase))⟩)],
    In := [(sl iVX, ⟨[(0, .int), (1, .int)], [a0, .add (v 0) (v 1)],
        .conj (R iVX [a0, v 0]) (ors (cs.map fun c => .conj (isCase c) (.eq (v 1) (cI c.ddx))))⟩),
      (sl iVY, ⟨[(0, .int), (1, .int)], [a0, .add (v 0) (v 1)],
        .conj (R iVY [a0, v 0]) (ors (cs.map fun c => .conj (isCase c) (.eq (v 1) (cI c.ddy))))⟩),
      (sl iLX, ⟨[(0, .int)], [a0, .add (v 0) (cI 1)], .conj (R iLX [a0, v 0]) (ors ((cs.filter (·.hx)).map isCase))⟩),
      (sl iLY, ⟨[(0, .int)], [a0, .add (v 0) (cI 1)], .conj (R iLY [a0, v 0]) (ors ((cs.filter (·.hy)).map isCase))⟩),
      (sl iXS, ⟨[(0, .int), (1, .str)], [a0, .add (v 0) (cI 1), v 1],
        .conj (R iLX [a0, v 0]) (ors ((cs.filter (·.hx)).map fun c => .conj (isCase c) (.eq (v 1) (cS c.name))))⟩),
      (sl iYS, ⟨[(0, .int), (1, .str)], [a0, .add (v 0) (cI 1), v 1],
        .conj (R iLY [a0, v 0]) (ors ((cs.filter (·.hy)).map fun c => .conj (isCase c) (.eq (v 1) (cS c.name))))⟩)],
    Out := [] }

/-- `init`: both sub-cells at `(0, 0)` with empty projections. -/
def codeInit : Code Formula Query :=
  { Asig := [], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "Installed", .neg (.ex 0 .int (.ex 1 .int (R iVX [v 0, v 1]))))], N := [], Dl := [],
    In := [2, 3, 4, 5].map fun i => (sl i, ⟨[(0, .int)], [v 0, cI 0], .disj (.eq (v 0) (cI 1)) (.eq (v 0) (cI 2))⟩),
    Out := [] }

def slots : List (Nat × PH) := (List.range 6).map fun i => (sl i, .ph 0 i)
def sealAll (o : Nat) : List MetaOpR := (List.range 6).map fun i => .base (.seal (.ph 0 i) (.ph o 0))

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.int, .int, .str], [.int, .int, .str], [.int, .int], [.int, .int], [.int, .int],
      [.int, .int]] .frozen),
   .installOpS codeInit slots, .installOpS (codeApply cases1 1) slots, .installOpS (codeApply cases2 2) slots]
  ++ sealAll 1 ++ sealAll 2 ++ sealAll 3

/-- Heads 7..12; `init` 13, `apply1` 14, `apply2` 15. -/
def M0 : List Nat := (List.range 9).map (· + 7)
def mc0 : MRes Formula Query := metaCommitRL L0E genesis pK script M0
def σm : St := mSt mc0
def z0 : Nat × List Val → Nat := fun _ => 0
def σ0 : St := resSt (invoke L0E σm pK 13 [] [] z0)

theorem install_ok : isOkM mc0 M0 = true := by decide
theorem init_ok : isOk (invoke L0E σm pK 13 [] [] z0) = true := by decide +kernel
theorem σ0_reachable : ReachableL L0E σ0 := reach_inv (reach_mc (StepsL.refl _) install_ok) init_ok

/-! ## Runs: a level-1 history is a list of letters `(j, w)` (one letter per transaction) -/

def step (σ : St) (l : Nat × List String) : Res Formula Query :=
  invoke L0E σ 2 (13 + l.2.length) (.int l.1 :: l.2.map sv) [] z0

def next (σ : St) (l : Nat × List String) : St := if isOk (step σ l) then resSt (step σ l) else σ
def final (σ : St) (us : List (Nat × List String)) : St := us.foldl next σ

/-! ## Reference: the invention's level-1 semantics and the clique projections -/

def δ0 (a : String) (s : Int × Int) : Option (Int × Int) :=
  if a = "x+" then some (s.1 + 1, s.2)
  else if a = "x-" then (if s.1 = 0 then none else some (s.1 - 1, s.2))
  else if a = "y+" then some (s.1, s.2 + 1) else none

def sem0 : List String → Int × Int → Option (Int × Int)
  | [], s => some s
  | a :: w, s => (δ0 a s).bind (sem0 w)

/-- `⟦(j, w)⟧₁` on the pair of sub-cells (all-or-nothing). -/
def δ1 (l : Nat × List String) (σ : (Int × Int) × (Int × Int)) : Option ((Int × Int) × (Int × Int)) :=
  if l.1 = 1 then (sem0 l.2 σ.1).map (fun s => (s, σ.2))
  else if l.1 = 2 then (sem0 l.2 σ.2).map (fun s => (σ.1, s)) else none

def sem1 : List (Nat × List String) → (Int × Int) × (Int × Int) → Option ((Int × Int) × (Int × Int))
  | [], s => some s
  | l :: u, s => (δ1 l s).bind (sem1 u)

def proj (u : List (Nat × List String)) (j : Nat) (p : List String → Bool) : List String :=
  (u.filter fun l => l.1 == j && p l.2).map (canon ·.2)

/-- `α` of the template read from the reference word: the clique projections and the value. -/
def alphaSpec (u : List (Nat × List String)) : List (List Val) :=
  let s := (sem1 u ((0, 0), (0, 0))).getD ((0, 0), (0, 0))
  [1, 2].flatMap fun j =>
    let xs := proj u j (·.any isX)
    let ys := proj u j (·.any (· == "y+"))
    let vj := if j = 1 then s.1 else s.2
    (xs.zipIdx.map fun e => [sv "X", .int j, .int (e.2 + 1 : Nat), sv e.1]) ++
    (ys.zipIdx.map fun e => [sv "Y", .int j, .int (e.2 + 1 : Nat), sv e.1]) ++
    [[sv "LX", .int j, .int xs.length], [sv "LY", .int j, .int ys.length],
     [sv "VX", .int j, .int vj.1], [sv "VY", .int j, .int vj.2]]

def tagRows (σ : St) (h : Nat) (t : String) : List (List Val) := (rows σ.F (hd h)).map (sv t :: ·)
def alphaT (σ : St) : List (List Val) :=
  tagRows σ iXS "X" ++ tagRows σ iYS "Y" ++ tagRows σ iLX "LX" ++ tagRows σ iLY "LY" ++
  tagRows σ iVX "VX" ++ tagRows σ iVY "VY"

def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

def tmplLbl (r : Res Formula Query) : Option String :=
  match r with
  | .fail l => some (String.ofList (l.map fun b => Char.ofNat b.toNat))
  | _ => none

/-- Step by step: the same success or failure (`Undefined`) and `α` equal to the reference. -/
def agrees (σ : St) (u : List (Nat × List String)) : List (Nat × List String) → Bool
  | [] => setEq (alphaT σ) (alphaSpec u)
  | l :: ls =>
    setEq (alphaT σ) (alphaSpec u) &&
    match sem1 (u ++ [l]) ((0, 0), (0, 0)), step σ l with
    | none, r => decide (tmplLbl r = some "Undefined") && agrees σ u ls
    | some _, .ok σ' _ _ => agrees σ' (u ++ [l]) ls
    | _, _ => false

/-- `(1, x+ y+)`, `(2, x+)`, `(1, x- x-)` (Undefined: `x₁ = 1`), `(1, x+ x-)`, `(2, x- x-)`
(Undefined), `(2, y+ x-)`, `(1, x-)`, `(1, x-)` (Undefined), `(2, y+ y+)`. -/
def run1 : List (Nat × List String) :=
  [(1, ["x+", "y+"]), (2, ["x+"]), (1, ["x-", "x-"]), (1, ["x+", "x-"]), (2, ["x-", "x-"]),
   (2, ["y+", "x-"]), (1, ["x-"]), (1, ["x-"]), (2, ["y+", "y+"])]

theorem run1_agrees : agrees σ0 [] run1 = true := by decide +kernel

/-! ## Identity: level-1 trace classes are exactly equal fact sets -/

def factsEq (σ τ : St) : Bool := σ.F.all (· ∈ τ.F) && τ.F.all (· ∈ σ.F) && decide (σ.alloc = τ.alloc)

/-- Equivalent level-1 histories give equal states: different sub-cells commute; on one sub-cell,
letters with independent alphabets commute; `(1, y+ x+)` is the same letter as `(1, x+ y+)`. -/
theorem canonical :
    factsEq (final σ0 [(1, ["x+", "y+"]), (2, ["x+"])]) (final σ0 [(2, ["x+"]), (1, ["x+", "y+"])]) = true ∧
    factsEq (final σ0 [(1, ["x+"]), (1, ["y+"])]) (final σ0 [(1, ["y+"]), (1, ["x+"])]) = true ∧
    factsEq (final σ0 [(1, ["x+", "y+"])]) (final σ0 [(1, ["y+", "x+"])]) = true := by
  decide +kernel

/-- **Batching is identity-bearing:** `(1, x+ y+)` and `(1, x+)(1, y+)` have the same value and the
same flattening but different states; and `(1, x+ x-)` differs from the empty history although the
values agree. -/
theorem batching_distinguished :
    factsEq (final σ0 [(1, ["x+", "y+"])]) (final σ0 [(1, ["x+"]), (1, ["y+"])]) = false ∧
    setEq (tagRows (final σ0 [(1, ["x+", "y+"])]) iVX "VX") (tagRows (final σ0 [(1, ["x+"]), (1, ["y+"])]) iVX "VX") = true ∧
    setEq (tagRows (final σ0 [(1, ["x+", "y+"])]) iVY "VY") (tagRows (final σ0 [(1, ["x+"]), (1, ["y+"])]) iVY "VY") = true ∧
    factsEq σ0 (final σ0 [(1, ["x+", "x-"])]) = false := by
  decide +kernel

/-- All-or-nothing: `(1, x-)` at 0 fails; `(1, x+ x-)` succeeds as one letter. -/
theorem atomic :
    tmplLbl (step σ0 (1, ["x-"])) = some "Undefined" ∧ isOk (step σ0 (1, ["x+", "x-"])) = true ∧
    tmplLbl (step σ0 (3, ["x+"])) = some "Unknown" := by
  decide +kernel

#print axioms install_ok
#print axioms σ0_reachable
#print axioms run1_agrees
#print axioms canonical
#print axioms batching_distinguished
#print axioms atomic

end Quintessence.Validation.PV6
