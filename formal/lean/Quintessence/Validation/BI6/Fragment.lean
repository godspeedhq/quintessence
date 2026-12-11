import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D, blind invention B6 (`CC`, Closure-Generated Concept Store): a **fragment** on L0E

Status: **Machine-checked on one concrete run only.** This is **not** an accommodation of B6.

Frozen version: C-4.12 v1. Result file: `validation/results/round1/BI-6.md` (outcome: not
accommodated, inherent). B6's handles and the arguments `Y`, `X` of `addObject`/`addAttribute`
are finite sets of unbounded size. FS-13 admits only tuples of atoms as arguments, and an observer
query receives its arguments only as `$i` atoms (FS-4.1), so no observer of B6 that takes a handle
can be stated or implemented. What this file checks is the part that *does not* depend on that
channel:

* the **operations** with a set argument, under the most generous reading of M-in/M-wit (the set
  travels in the witness `W_K(θ, F, arg)`; the program checks `Y ⊆ A` itself);
* **handle re-anchoring** for handles of size ≤ 2 passed as two atoms (`derefI`, `derefE`): the
  concept a handle denotes is recomputed from the current state by an L₀ closure query, never
  cached. On the invention's example (`run_reanchor`), the intent handle `{m₁}` and the extent
  handle `{g₁, g₂}` denote the same concept before `setIncidence(g₁, m₁, 0)` and two different
  concepts after it, exactly as B6 states.
-/

set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace Quintessence.Validation.BI6

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

def resSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

def isOk : Res Formula Query → Bool
  | .ok .. => true
  | _ => false

theorem ok_eta {r : Res Formula Query} (h : isOk r = true) : ∃ Z o, r = .ok (resSt r) Z o := by
  cases r <;> simp_all [isOk, resSt]

theorem reach_inv {σ : St} (hR : ReachableL L0E σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (h : isOk (invoke L0E σ p o args w zf) = true) :
    ReachableL L0E (resSt (invoke L0E σ p o args w zf)) := by
  obtain ⟨Z, outs, he⟩ := ok_eta h
  exact StepsL.tail hR (StepL.inv p o args w zf Z outs he)

def mSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis

def isOkM (r : MRes Formula Query) (M : List Nat) : Bool :=
  match r with
  | .ok _ M' => decide (M' = M)
  | _ => false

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
def imp (a b : Formula) : Formula := .disj (.neg a) b
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def a0 : Term := .arg 0
def a1 : Term := .arg 1

def OBJ : Nat := 3000
def ATT : Nat := 3001
def INC : Nat := 3002

def codeAddObject : Code Formula Query :=
  { Asig := [.str], W := [OBJ, INC], Rd := [OBJ, ATT, INC], Wsig := [[.str]], β := (2, 0, 1),
    G := [(lbl "Exists", .neg (R OBJ [a0])),
          (lbl "Unknown", .all 0 .str (imp (.wit 0 [v 0]) (R ATT [v 0])))], N := [], Dl := [],
    In := [(OBJ, ⟨[], [a0], .eq a0 a0⟩), (INC, ⟨[(0, .str)], [a0, v 0], .wit 0 [v 0]⟩)], Out := [] }

def codeAddAttribute : Code Formula Query :=
  { Asig := [.str], W := [ATT, INC], Rd := [OBJ, ATT, INC], Wsig := [[.str]], β := (2, 0, 1),
    G := [(lbl "Exists", .neg (R ATT [a0])),
          (lbl "Unknown", .all 0 .str (imp (.wit 0 [v 0]) (R OBJ [v 0])))], N := [], Dl := [],
    In := [(ATT, ⟨[], [a0], .eq a0 a0⟩), (INC, ⟨[(0, .str)], [v 0, a0], .wit 0 [v 0]⟩)], Out := [] }

def codeSetIncidence : Code Formula Query :=
  { Asig := [.str, .str, .bool], W := [INC], Rd := [OBJ, ATT, INC], Wsig := [], β := (0, 0, 0),
    G := [(lbl "Unknown", .conj (R OBJ [a0]) (R ATT [a1]))], N := [],
    Dl := [(INC, ⟨[], [a0, a1], .eq (.arg 2) (.const (.bool false))⟩)],
    In := [(INC, ⟨[], [a0, a1], .eq (.arg 2) (.const (.bool true))⟩)], Out := [] }

def slots : List (Nat × PH) := [(OBJ, .ph 0 0), (ATT, .ph 0 1), (INC, .ph 0 2)]

def script : List MetaOpR :=
  [.base (.register [[.str], [.str], [.str, .str]] .frozen),
   .installOpS codeAddObject slots, .installOpS codeAddAttribute slots, .installOpS codeSetIncidence slots,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 2) (.ph 1 0)),
   .base (.seal (.ph 0 1) (.ph 2 0)), .base (.seal (.ph 0 2) (.ph 2 0)),
   .base (.seal (.ph 0 2) (.ph 3 0))]

/-- `Obj = 7, Att = 8, Inc = 9`; `addObject = 10, addAttribute = 11, setIncidence = 12`. -/
def M0 : List Nat := [7, 8, 9, 10, 11, 12]
def z0 : Nat × List Val → Nat := fun _ => 0

def σ0 : St := mSt (metaCommitRL L0E genesis 1 script M0)
theorem install_ok : isOkM (metaCommitRL L0E genesis 1 script M0) M0 = true := by decide

/-- `W_K` for a set argument: the set itself, as witness relation 0. -/
def wit (Y : List String) : List (Nat × List Val) := Y.map fun y => (0, [sv y])

def σ1 : St := resSt (invoke L0E σ0 2 11 [sv "m1"] [] z0)
def σ2 : St := resSt (invoke L0E σ1 2 11 [sv "m2"] [] z0)
def σ3 : St := resSt (invoke L0E σ2 2 10 [sv "g1"] (wit ["m1"]) z0)
def σ4 : St := resSt (invoke L0E σ3 2 10 [sv "g2"] (wit ["m1", "m2"]) z0)
def σ5 : St := resSt (invoke L0E σ4 2 12 [sv "g1", sv "m1", .bool false] [] z0)

theorem run_ok :
    isOk (invoke L0E σ0 2 11 [sv "m1"] [] z0) = true ∧
    isOk (invoke L0E σ1 2 11 [sv "m2"] [] z0) = true ∧
    isOk (invoke L0E σ2 2 10 [sv "g1"] (wit ["m1"]) z0) = true ∧
    isOk (invoke L0E σ3 2 10 [sv "g2"] (wit ["m1", "m2"]) z0) = true ∧
    isOk (invoke L0E σ4 2 12 [sv "g1", sv "m1", .bool false] [] z0) = true := by decide +kernel

theorem σ5_reachable : ReachableL L0E σ5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := run_ok
  exact reach_inv (reach_inv (reach_inv (reach_inv (reach_inv (reach_mc (StepsL.refl _) install_ok)
    h1) h2) h3) h4) h5

/-- Failure labels: `Exists` before `Unknown`; `Unknown` for `Y ⊄ A`. -/
theorem failures :
    invoke L0E σ4 2 10 [sv "g1"] (wit ["zz"]) z0 = .fail (lbl "Exists") ∧
    invoke L0E σ4 2 10 [sv "g3"] (wit ["zz"]) z0 = .fail (lbl "Unknown") ∧
    invoke L0E σ4 2 12 [sv "g9", sv "m1", .bool true] [] z0 = .fail (lbl "Unknown") := by decide +kernel

/-! ## Bounded handles (size ≤ 2, as two atoms; a singleton repeats its element) -/

def VK : List Nat := [7, 8, 9]
def obsQ (σ : St) (q : Query) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

def Ro (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts

/-- Intent-anchored `⟦{$1,$2}⟧ = ((η∩A)′, (η∩A)″)`, returned as tagged tuples `("E", g)`, `("I", m)`. -/
def qDerefI : Query :=
  let inY0 (m : Nat) : Formula := .conj (Ro 8 [v m]) (.disj (.eq (v m) a0) (.eq (v m) a1))
  let inX (g : Nat) : Formula := .conj (Ro 7 [v g]) (.all 10 .str (imp (inY0 10) (Ro 9 [v g, v 10])))
  let inY (m : Nat) : Formula := .conj (Ro 8 [v m]) (.all 11 .str (imp (inX 11) (Ro 9 [v 11, v m])))
  ⟨[(0, .str), (1, .str)], [v 0, v 1],
    .disj (.conj (.eq (v 0) (cS "E")) (inX 1)) (.conj (.eq (v 0) (cS "I")) (inY 1))⟩

/-- Extent-anchored `⟦{$1,$2}⟧ = ((η∩O)″, (η∩O)′)`. -/
def qDerefE : Query :=
  let inX0 (g : Nat) : Formula := .conj (Ro 7 [v g]) (.disj (.eq (v g) a0) (.eq (v g) a1))
  let inY (m : Nat) : Formula := .conj (Ro 8 [v m]) (.all 10 .str (imp (inX0 10) (Ro 9 [v 10, v m])))
  let inX (g : Nat) : Formula := .conj (Ro 7 [v g]) (.all 11 .str (imp (inY 11) (Ro 9 [v g, v 11])))
  ⟨[(0, .str), (1, .str)], [v 0, v 1],
    .disj (.conj (.eq (v 0) (cS "E")) (inX 1)) (.conj (.eq (v 0) (cS "I")) (inY 1))⟩

def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

def concept (X Y : List String) : List (List Val) :=
  X.map (fun g => [sv "E", sv g]) ++ Y.map (fun m => [sv "I", sv m])

/-- **Re-anchoring, the invention's example.** Before `setIncidence(g₁, m₁, 0)` both handles denote
`({g₁,g₂},{m₁})`; after it the intent handle `{m₁}` denotes `({g₂},{m₁,m₂})` and the extent handle
`{g₁,g₂}` denotes `({g₁,g₂}, ∅)`. -/
theorem run_reanchor :
    setEq (obsQ σ4 qDerefI [sv "m1", sv "m1"]) (concept ["g1", "g2"] ["m1"]) = true ∧
    setEq (obsQ σ4 qDerefE [sv "g1", sv "g2"]) (concept ["g1", "g2"] ["m1"]) = true ∧
    setEq (obsQ σ5 qDerefI [sv "m1", sv "m1"]) (concept ["g2"] ["m1", "m2"]) = true ∧
    setEq (obsQ σ5 qDerefE [sv "g1", sv "g2"]) (concept ["g1", "g2"] []) = true := by
  decide +kernel

end Quintessence.Validation.BI6
