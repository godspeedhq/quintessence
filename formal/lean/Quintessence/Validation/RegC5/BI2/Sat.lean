import Quintessence.C5.L5

/-!
# Regression R1-BI2 on C-5.6: `sat(a, φ)` with a Hennessy–Milner formula as a term-graph argument

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ` (C5 model; C-5.6 §1.0F)
on a hand-written state of round 1's presentation (`validation/results/round1/BI-2.md` §1:
`Tr(x:Int, l:Str, y:Int)`, `Bind(a:Str, x:Int)`). Nothing is installed or invoked.

On C-4.12, `sat` was not statable: a formula could not be passed (L-70), and atom codes could not
be decoded by an observer (round 1 §1, [IA]). On C-5.6 the formula is passed as a **term graph**
in four flat collection arguments (Δ1–Δ6): `Top : Set(Int)`, `Neg : Map(Int; Int)`,
`And : Map(Int; Int, Int)`, `Dia : Map(Int; Str, Int)` (node ↦ kind and children), plus the root
`Int`. Whether a grader accepts this presentation of HML formulas is C-5.6's U-3. The observer is
one IFP over `(formula node f, store node x, truth value b)`: a triple is added once its children's
values are decided (the term graph is acyclic), so every `(f, x)` gets exactly one value.

Instance: node 1 is the Quine atom `Ω` (`Tr(1, l, 1)`), bound to `"w"`; node 2 is a deadlock,
bound to `"d"`. Heads: `110 = Tr`, `111 = Bind`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.BI2

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def ll : Str := [108]
def nw : Str := [119]
def nd : Str := [100]

def S : Struct
  | .pre 110 => [[.int 1, .str ll, .int 1]]
  | .pre 111 => [[.str nw, .int 1], [.str nd, .int 2]]
  | _ => []

def tB : Term := .const (.bool true)
def fB : Term := .const (.bool false)
def X (f x b : Term) : Formula := .xrel 0 [f, x, b]

/-- IFP body. Variables: `f = 1`, `x = 2`, `b = 3`; `c = 5`, `c₁ = 6`, `c₂ = 7`, `l = 8`, `y = 9`. -/
def body : Formula :=
  .disj (.conj (.argRel 1 [.var 1]) (.eq (.var 3) tB))
  (.disj (.ex 5 .int (.conj (.argRel 2 [.var 1, .var 5])
      (.disj (.conj (.eq (.var 3) tB) (X (.var 5) (.var 2) fB))
             (.conj (.eq (.var 3) fB) (X (.var 5) (.var 2) tB)))))
  (.disj (.ex 6 .int (.ex 7 .int (.conj (.argRel 3 [.var 1, .var 6, .var 7])
      (.disj (.conj (.eq (.var 3) tB) (.conj (X (.var 6) (.var 2) tB) (X (.var 7) (.var 2) tB)))
             (.conj (.eq (.var 3) fB) (.disj (X (.var 6) (.var 2) fB) (X (.var 7) (.var 2) fB)))))))
    (.ex 8 .str (.ex 5 .int (.conj (.argRel 4 [.var 1, .var 8, .var 5])
      (.disj (.conj (.eq (.var 3) tB)
                (.ex 9 .int (.conj (.rel (.pre 110) [.var 2, .var 8, .var 9]) (X (.var 5) (.var 9) tB))))
             (.conj (.eq (.var 3) fB)
                (.all 9 .int (.disj (.neg (.rel (.pre 110) [.var 2, .var 8, .var 9])) (X (.var 5) (.var 9) fB))))))))))

/-- `sat(a, φ) := {() : ∃x. Bind($0, x) ∧ IFP[X; f, x, b](body)($5, x, true)}`. -/
def satQ : Query :=
  ⟨[], [], .ex 4 .int (.conj (.rel (.pre 111) [.arg 0, .var 4])
    (.ifp 0 [(1, .int), (2, .int), (3, .bool)] body [.arg 5, .var 4, tB]))⟩

def ints (l : List Int) : AVal := .rel (l.map fun z => [.int z])
def P (a : Str) (top : List Int) (neg : List (Int × Int)) (and : List (Int × Int × Int))
    (dia : List (Int × Str × Int)) (root : Int) : Params :=
  ⟨[.atom (.str a), ints top, .rel (neg.map fun p => [.int p.1, .int p.2]),
    .rel (and.map fun p => [.int p.1, .int p.2.1, .int p.2.2]),
    .rel (dia.map fun p => [.int p.1, .str p.2.1, .int p.2.2]), .atom (.int root)], [], [], .prin 0, none⟩

/-- `⟨l⟩⟨l⟩⊤`: 1 = ⟨l⟩2, 2 = ⟨l⟩3, 3 = ⊤. -/
def phi1 (a : Str) : Params := P a [3] [] [] [(1, ll, 2), (2, ll, 3)] 1
/-- `¬⟨l⟩⊤`: 1 = ¬2, 2 = ⟨l⟩3, 3 = ⊤. -/
def phi2 (a : Str) : Params := P a [3] [(1, 2)] [] [(2, ll, 3)] 1
/-- `⊤ ∧ ⟨l⟩⊤`: 1 = 2 ∧ 3, 2 = ⊤, 3 = ⟨l⟩2. -/
def phi3 (a : Str) : Params := P a [2] [] [(1, 2, 3)] [(3, ll, 2)] 1

theorem sat1_w : evalQ id satQ S (phi1 nw) = [[]] := by decide +kernel
theorem sat1_d : evalQ id satQ S (phi1 nd) = [] := by decide +kernel
theorem sat2_w : evalQ id satQ S (phi2 nw) = [] := by decide +kernel
theorem sat2_d : evalQ id satQ S (phi2 nd) = [[]] := by decide +kernel
theorem sat3_w : evalQ id satQ S (phi3 nw) = [[]] := by decide +kernel
theorem sat3_d : evalQ id satQ S (phi3 nd) = [] := by decide +kernel

#print axioms sat1_w
#print axioms sat1_d
#print axioms sat2_w
#print axioms sat2_d
#print axioms sat3_w
#print axioms sat3_d

end Quintessence.Validation.RegC5.BI2
