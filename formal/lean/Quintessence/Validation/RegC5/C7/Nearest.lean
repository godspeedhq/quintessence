import Quintessence.C5.L5

/-!
# Regression R1-C7 on C-5.6: Euclidean `nearest(p, j)` as an observer (`·`, LET-Σ)

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ` (C5 model; C-5.6 §1.0F)
on a hand-written class table of round 1's template `K_rt` (`validation/results/round1/C7.md`
§2.1: an entry class has a payload, a multiplicity and a rectangle). Nothing is installed or
invoked. It does not check A0–A6 or pruning soundness.

On C-4.12 round 1 argued (§3.4, [IA]) that no L₀ observer computes `nearest`: with `k = 2`,
entries `a = [0,0]²` and `b = [2c,2c]×[2d,2d]`, `nearest(p, 1) = a` iff `c·p₁ + d·p₂ < c² + d²`,
a half-plane that L₀'s bounded-coefficient atoms cannot follow. On C-5.6 the squared distance is
a term (`·`) inside an aggregate let, and the observer is one query:

`nearest(p, j) := {(pay, m) : [y := Σ_{pay′, m′}[m′ : Cls(pay′, m′) ∧ d²(p, pay′) < d²(p, pay)]]
   Cls(pay, m) ∧ y < j}`

(an entry is returned iff fewer than `j` copies are strictly closer; this returns all ties, and
every entry when `j > Σ mult`, which is round 1's `S_RT` outcome for `nearest`). `d²(p, c)` is
`Σ_dims` of `(l − p)²` when `p < l` and `(p − u)²` when `u < p`, each a LET-Σ over the class's
interval in that dimension.

Instance: round 1's half-plane family with `c = 1`, `d = 2`: `a = [0,0]×[0,0]` with
multiplicity 2, `b = [2,2]×[4,4]` with multiplicity 1; `a` is nearer iff `p₁ + 2p₂ < 5`.
Heads (numbers arbitrary): `60 = Cls(pay:Str, m:Int)`, `61 = B1(pay, l, u)`, `62 = B2(pay, l, u)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.C7

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def pa : Str := [97]
def pb : Str := [98]

def S : Struct
  | .pre 60 => [[.str pa, .int 2], [.str pb, .int 1]]
  | .pre 61 => [[.str pa, .int 0, .int 0], [.str pb, .int 2, .int 2]]
  | .pre 62 => [[.str pa, .int 0, .int 0], [.str pb, .int 4, .int 4]]
  | _ => []

/-- `(l − p)²` if `p < l` (lower side), else `(p − u)²` if `u < p` (upper side), summed by two
LET-Σ over the class `cv`'s interval `B(cv, l, u)` (`l = var 5`, `u = var 6`) in head `h`,
coordinate `$i`. The let variables are `y₀`, `y₀ + 1`. -/
def sq (t : Term) : Term := .mul t t

def dimLets (h i cv y₀ : Nat) (ψ : Formula) : Formula :=
  .letSum y₀ [(5, .int), (6, .int)] (sq (.sub (.var 5) (.arg i)))
    (.conj (.rel (.pre h) [.var cv, .var 5, .var 6]) (.lt (.arg i) (.var 5)))
  (.letSum (y₀ + 1) [(5, .int), (6, .int)] (sq (.sub (.arg i) (.var 6)))
    (.conj (.rel (.pre h) [.var cv, .var 5, .var 6]) (.lt (.var 6) (.arg i)))
  ψ)

/-- `d²(p, cv)` bound to `y₀ … y₀+3`, then `ψ`. -/
def distLets (cv y₀ : Nat) (ψ : Formula) : Formula :=
  dimLets 61 0 cv y₀ (dimLets 62 1 cv (y₀ + 2) ψ)

def dTerm (y₀ : Nat) : Term :=
  .add (.add (.var y₀) (.var (y₀ + 1))) (.add (.var (y₀ + 2)) (.var (y₀ + 3)))

/-- Query variables: `pay = 1`, `m = 2`; sum variables `pay′ = 3`, `m′ = 4`. -/
def nearestQ : Query :=
  ⟨[(1, .str), (2, .int)], [.var 1, .var 2],
    distLets 1 30
      (.letSum 50 [(3, .str), (4, .int)] (.var 4)
        (.conj (.rel (.pre 60) [.var 3, .var 4])
          (distLets 3 40 (.lt (dTerm 40) (dTerm 30))))
        (.conj (.rel (.pre 60) [.var 1, .var 2]) (.lt (.var 50) (.arg 2))))⟩

def P (p₁ p₂ j : Int) : Params :=
  ⟨[.atom (.int p₁), .atom (.int p₂), .atom (.int j)], [], [], .prin 0, none⟩

/-- `p = (1, 1)`: `1 + 2 < 5`, `a` is nearer (`d²` 2 against 10). -/
theorem near_a : evalQ id nearestQ S (P 1 1 1) = [[.str pa, .int 2]] := by decide +kernel
/-- `p = (2, 2)`: `2 + 4 > 5`, `b` is nearer (`d²` 8 against 4). -/
theorem near_b : evalQ id nearestQ S (P 2 2 1) = [[.str pb, .int 1]] := by decide +kernel
/-- `p = (1, 2)`: on the boundary `1 + 4 = 5`, a tie (`d²` 5 and 5): both are returned. -/
theorem near_tie : (evalQ id nearestQ S (P 1 2 1)).length = 2 ∧
    [.str pa, .int 2] ∈ evalQ id nearestQ S (P 1 2 1) ∧ [.str pb, .int 1] ∈ evalQ id nearestQ S (P 1 2 1) := by
  decide +kernel
/-- `p = (2, 2)`, `j = 2`: one copy (`b`) is strictly closer than `a`, `1 < 2`, so `a` is also
returned; multiplicities count. -/
theorem near_b_j2 : (evalQ id nearestQ S (P 2 2 2)).length = 2 ∧
    [.str pa, .int 2] ∈ evalQ id nearestQ S (P 2 2 2) ∧ [.str pb, .int 1] ∈ evalQ id nearestQ S (P 2 2 2) := by
  decide +kernel

#print axioms near_a
#print axioms near_b
#print axioms near_tie
#print axioms near_b_j2

end Quintessence.Validation.RegC5.C7
