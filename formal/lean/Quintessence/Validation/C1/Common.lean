import Quintessence.C412.Cost
import Quintessence.C49.MachineL
import Quintessence.C43.Phase2.Framework

/-!
# Stage D validation (round 1), C1: formula helpers

Status: **Definitions only** (no theorem). Formula builders and result projections used by the
Stage D challenge constructions in `Quintessence.Validation.C1`, `C2`, `C3`. Nothing here
changes the core: every builder produces an ordinary FS-4.2 formula/query of
`Quintessence.C43`, evaluated on the faithful machine `C412.L0E`.
-/

namespace Quintessence.Validation.C1

open Quintessence.C43 Quintessence.C43.P2

/-- An `Int` constant term. -/
def cI (z : Int) : Term := .const (.int z)
/-- A `Bool` constant term. -/
def cB (b : Bool) : Term := .const (.bool b)
/-- A `Str` constant term. -/
def cS (s : Str) : Term := .const (.str s)
/-- Variable term. -/
def v (x : Nat) : Term := .var x
/-- Argument `$(i+1)` (0-based in the model). -/
def a (i : Nat) : Term := .arg i

/-- `0 = 0` (true). -/
def tt : Formula := .eq (cI 0) (cI 0)
/-- `¬(0 = 0)` (false). -/
def ff : Formula := .neg tt

def disjL : List Formula → Formula
  | [] => ff
  | [φ] => φ
  | φ :: ψs => .disj φ (disjL ψs)

def conjL : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: ψs => .conj φ (conjL ψs)

/-- `φ → ψ` abbreviates `¬φ ∨ ψ` (§3 conventions). -/
def imp (φ ψ : Formula) : Formula := .disj (.neg φ) ψ
def iff (φ ψ : Formula) : Formula := .conj (imp φ ψ) (imp ψ φ)

/-- `t ∈ {c₁, …, c_k}` as a disjunction of equalities with template constants. -/
def memI (t : Term) (vs : List Int) : Formula := disjL (vs.map fun z => .eq t (cI z))

/-- Nested `∃`. -/
def exs : List (Nat × Srt) → Formula → Formula
  | [], φ => φ
  | (x, s) :: xs, φ => .ex x s (exs xs φ)

/-- Nested `∀`. -/
def alls : List (Nat × Srt) → Formula → Formula
  | [], φ => φ
  | (x, s) :: xs, φ => .all x s (alls xs φ)

/-- `t₁ + … + t_k` (`0` for the empty list). -/
def sumT : List Term → Term
  | [] => cI 0
  | [t] => t
  | t :: ts => .add t (sumT ts)

/-- `t ≤ t′` abbreviates `t < t′ ∨ t = t′`. -/
def le (t t' : Term) : Formula := .disj (.lt t t') (.eq t t')

/-- The query `{() : true}`: one result tuple, so one minted Ident per invocation. -/
def qUnit : Query := ⟨[], [], tt⟩

abbrev FactV := Fact Formula Query

/-! ## Result projections (for concrete runs) -/

def stOfM : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis

def stOfR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

def zOfR : Res Formula Query → List (Nat × List Val × Nat)
  | .ok _ Z _ => Z
  | _ => []

def outsOfR : Res Formula Query → List (List (List Val))
  | .ok _ _ o => o
  | _ => []

def isOkR : Res Formula Query → Bool
  | .ok .. => true
  | _ => false

/-- The failure label of a result, if it is `fail(λ)`. -/
def failOf : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none


/-- The meta-commit was admitted with mint list `M`. -/
def isOkMWith (M : List Nat) : MRes Formula Query → Bool
  | .ok _ M' => decide (M' = M)
  | _ => false

theorem okM_eq {m : MRes Formula Query} {M : List Nat} (h : isOkMWith M m = true) :
    m = .ok (stOfM m) M := by
  cases m with
  | ok σ M' => simp only [isOkMWith, decide_eq_true_eq] at h; subst h; rfl
  | _ => simp [isOkMWith] at h

theorem okR_eq {r : Res Formula Query} (h : isOkR r = true) :
    r = .ok (stOfR r) (zOfR r) (outsOfR r) := by
  cases r with
  | ok σ Z o => rfl
  | _ => simp [isOkR] at h

/-- Set equality of two lists of tuples (decidable). -/
def setEqB (xs ys : List (List Val)) : Bool := xs.all (· ∈ ys) && ys.all (· ∈ xs)

end Quintessence.Validation.C1
