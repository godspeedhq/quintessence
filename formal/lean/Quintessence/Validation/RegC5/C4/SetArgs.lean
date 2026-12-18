import Quintessence.C5.L5

/-!
# Regression R1-C4 on C-5.6: set arguments, `euler` as an observer, simplicial-map check

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ` (C5 model; C-5.6 §1.0F)
on a hand-written state of round 1's representation (`validation/results/round1/C4.md` §1:
`Simp(c, v₀, v₁, v₂)`, canonical tuples, `d = 2`). Nothing is installed or invoked. It does not
check A0–A5, `betti`, or unbounded dimension.

What C-5.6 changes and this file checks:
* `mem(c; s)` takes `s : Set(Int)` (Δ1–Δ6; M-in: a set is passed as itself, read via `ARG_1`).
  On C-4.12 a set argument had no carrier (round 1 §4.1).
* `euler(c)` is an **observer**: three LET-Σ counts (Δ9). On C-4.12 it had to be an operation
  with a certificate in the witness (round 1 §4.2).
* `isSimplicial(c; f)` takes the vertex map as `f : Map(Int; Int)` (`ARG_1(v, w)`). On C-4.12
  maps had to be built as stored objects (round 1 §1, choice 2).

Instance: complex 1 (Ident 1) = full triangle {1,2,3} plus the edge {3,4}:
vertices 1,2,3,4; edges 12, 13, 23, 34; triangle 123. χ = 4 − 4 + 1 = 1.
Head `70 = Simp(c:Ident, v₀, v₁, v₂)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.C4

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def sp (a b c : Int) : List Val := [.id 1, .int a, .int b, .int c]

def S : Struct
  | .pre 70 => [sp 1 1 1, sp 2 2 2, sp 3 3 3, sp 4 4 4,
                sp 1 2 2, sp 1 3 3, sp 2 3 3, sp 3 4 4, sp 1 2 3]
  | _ => []

def simp (a b c : Term) : Formula := .rel (.pre 70) [.arg 0, a, b, c]
def iff (φ ψ : Formula) : Formula := .conj (.disj (.neg φ) ψ) (.disj (.neg ψ) φ)
def inT (v a b c : Term) : Formula := .disj (.eq v a) (.disj (.eq v b) (.eq v c))

/-- `mem(c; s)`: some stored simplex has vertex set exactly `s`. Output `{()}` (true) or `∅`. -/
def memQ : Query :=
  ⟨[], [], .ex 1 .int (.ex 2 .int (.ex 3 .int (.conj (simp (.var 1) (.var 2) (.var 3))
    (.all 4 .int (iff (.argRel 1 [.var 4]) (inT (.var 4) (.var 1) (.var 2) (.var 3)))))))⟩

/-- `euler(c) := #vertices − #edges + #triangles` by three LET-Σ over canonical tuples. -/
def eulerQ : Query :=
  ⟨[], [.add (.sub (.var 20) (.var 21)) (.var 22)],
    .letSum 20 [(1, .int)] (.const (.int 1)) (simp (.var 1) (.var 1) (.var 1))
    (.letSum 21 [(1, .int), (2, .int)] (.const (.int 1))
        (.conj (simp (.var 1) (.var 2) (.var 2)) (.lt (.var 1) (.var 2)))
    (.letSum 22 [(1, .int), (2, .int), (3, .int)] (.const (.int 1))
        (.conj (simp (.var 1) (.var 2) (.var 3)) (.conj (.lt (.var 1) (.var 2)) (.lt (.var 2) (.var 3))))
      (.eq (.const (.int 0)) (.const (.int 0)))))⟩

/-- `isSimplicial(c; f)`: every simplex's image `f[σ]` is a simplex:
`∀σ. ∃τ. ∀u. u ∈ τ ↔ ∃v ∈ σ. f(v, u)`. -/
def simplQ : Query :=
  ⟨[], [], .all 1 .int (.all 2 .int (.all 3 .int (.disj (.neg (simp (.var 1) (.var 2) (.var 3)))
    (.ex 4 .int (.ex 5 .int (.ex 6 .int (.conj (simp (.var 4) (.var 5) (.var 6))
      (.all 7 .int (iff (inT (.var 7) (.var 4) (.var 5) (.var 6))
        (.ex 8 .int (.conj (inT (.var 8) (.var 1) (.var 2) (.var 3)) (.argRel 1 [.var 8, .var 7]))))))))))))⟩

def setA (s : List Int) : AVal := .rel (s.map fun v => [.int v])
def mapA (f : List (Int × Int)) : AVal := .rel (f.map fun p => [.int p.1, .int p.2])
def P (a : AVal) : Params := ⟨[.atom (.id 1), a], [], [], .prin 0, none⟩

theorem mem_123 : evalQ id memQ S (P (setA [1, 2, 3])) = [[]] := by decide +kernel
theorem mem_34 : evalQ id memQ S (P (setA [3, 4])) = [[]] := by decide +kernel
theorem mem_234 : evalQ id memQ S (P (setA [2, 3, 4])) = [] := by decide +kernel
theorem euler_1 : evalQ id eulerQ S (P (setA [])) = [[.int 1]] := by decide +kernel
/-- `4 ↦ 3` collapses the edge 34 to the vertex 3: simplicial. -/
theorem simpl_yes : evalQ id simplQ S (P (mapA [(1, 1), (2, 2), (3, 3), (4, 3)])) = [[]] := by
  decide +kernel
/-- `1 ↦ 4` sends the triangle 123 to {4, 2, 3}, which is not a simplex: rejected. -/
theorem simpl_no : evalQ id simplQ S (P (mapA [(1, 4), (2, 2), (3, 3), (4, 4)])) = [] := by
  decide +kernel

#print axioms mem_123
#print axioms mem_34
#print axioms mem_234
#print axioms euler_1
#print axioms simpl_yes
#print axioms simpl_no

end Quintessence.Validation.RegC5.C4
