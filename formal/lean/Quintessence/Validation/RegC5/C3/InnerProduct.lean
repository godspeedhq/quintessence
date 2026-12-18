import Quintessence.C5.L5

/-!
# Regression R1-C3 on C-5.6: the Count-Min inner-product estimate as an observer (`·`, LET-Σ)

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ` (C5 model; C-5.6 §1.0F)
on a hand-written counter table of round 1's template (`C(s, i, b, n)`: sketch `s`, row `i`,
bucket `b`, counter `n`; `validation/results/round1/C3.md` §1). Nothing is installed or invoked.
It does not check A0–A5.

On C-4.12 the optional inner-product estimate was "not built: it needs Σ of products, and Β₀
has no multiplication (L-12)". On C-5.6 it is one query:
`ip(s₁, s₂) := {(y) : [y := Σ_{b,n,m}[n·m : C(s₁,i,b,n) ∧ C(s₂,i,b,m)]] rowᵢ ∧ ∀j. rowⱼ → y ≤ ipⱼ}`
with the row `i` as the query variable, i.e. the minimum over rows of the row inner products.

Instance (kept tiny, `Int` part of the domain `{0, 1, 2}`, because kernel evaluation of nested
quantifiers is memory-hungry): `w = 2` buckets (0, 1), `d = 2` rows (1, 2).
Sketch A (Ident 1): row 1 = [2, 1], row 2 = [1, 1]. Sketch B (Ident 2): row 1 = [1, 2],
row 2 = [0, 2]. Row inner products of A·B: 4 and 2, estimate 2. A·A: 5 and 2, estimate 2.
B·B: 5 and 4, estimate 4.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.C3

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def c (s i b n : Int) : List Val := [.id s.toNat, .int i, .int b, .int n]

def S : Struct
  | .pre 50 => [c 1 1 0 2, c 1 1 1 1, c 1 2 0 1, c 1 2 1 1,
                c 2 1 0 1, c 2 1 1 2, c 2 2 0 0, c 2 2 1 2]
  | _ => []

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)

/-- `row(r)`: sketch `$0` has row `r`. Variables `b = 3`, `n = 4`. -/
def row (r : Nat) : Formula := .ex 3 .int (.ex 4 .int (.rel (.pre 50) [.arg 0, .var r, .var 3, .var 4]))

/-- The row-`r` inner product summand set: `C($0, r, b, n) ∧ C($1, r, b, m)`, `b = 3, n = 4, m = 5`. -/
def ipBody (r : Nat) : Formula :=
  .conj (.rel (.pre 50) [.arg 0, .var r, .var 3, .var 4]) (.rel (.pre 50) [.arg 1, .var r, .var 3, .var 5])

def ipQ : Query :=
  ⟨[(1, .int)], [.var 20],
    .letSum 20 [(3, .int), (4, .int), (5, .int)] (.mul (.var 4) (.var 5)) (ipBody 1)
      (.conj (row 1)
        (.all 2 .int (.disj (.neg (row 2))
          (.letSum 21 [(3, .int), (4, .int), (5, .int)] (.mul (.var 4) (.var 5)) (ipBody 2)
            (le (.var 20) (.var 21))))))⟩

def P (s₁ s₂ : Nat) : Params := ⟨[.atom (.id s₁), .atom (.id s₂)], [], [], .prin 0, none⟩

/-- `ip(A, B) = min(4, 2) = 2`, `ip(B, B) = min(5, 4) = 4`. -/
theorem ip_AB : evalQ id ipQ S (P 1 2) = [[.int 2]] := by decide +kernel
theorem ip_BB : evalQ id ipQ S (P 2 2) = [[.int 4]] := by decide +kernel

#print axioms ip_AB
#print axioms ip_BB

end Quintessence.Validation.RegC5.C3
