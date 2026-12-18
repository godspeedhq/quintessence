import Quintessence.C5.L5

/-!
# Regression R1-BI5 on C-5.6: `eq(t, t′)` with the client trace `t′ : Seq(Str)` (reading R-b)

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ` (C5 model; C-5.6 §1.0F)
on a hand-written state of round 1's template `K_TR` (`validation/results/round1/BI-5.md` §2:
`Clk(a, k, b, c)`, `Last(a, n)`). Nothing is installed or invoked. It does not check A0–A5.

On C-4.12 the literal reading R-b of `eq` failed: `t′` could not be passed. On C-5.6 `t′` is a
`Seq(Str)` argument, which M-in (Fix 48) passes as `{(i, aᵢ)}` with 1-based `Int` positions
first, read through `ARG_0`. The observer decides `[t′] = t` by the projection lemma, in the
form "letter counts agree, and for every dependent pair `(a, b)`, if the `i`-th `a` precedes the
`j`-th `b` in `t′` then `(a, i) ≤ (b, j)` in `dep(t)`". Occurrence ranks in `t′` are LET-Σ counts
over positions.

Instance: B5's example. `Σ = {a, b, c}`, `D = id ∪ {(a,c), (c,a)}`, stored `t = [abc]`
(`c` above `a`, `b` concurrent with both). Heads: `90 = Clk`, `91 = Last`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.BI5

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def la : Str := [97]
def lb : Str := [98]
def lc : Str := [99]
def ld : Str := [100]

def S : Struct
  | .pre 90 => [[.str lc, .int 1, .str la, .int 1]]
  | .pre 91 => [[.str la, .int 1], [.str lb, .int 1], [.str lc, .int 1]]
  | _ => []

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)
def cs (s : Str) : Term := .const (.str s)
def imp (φ ψ : Formula) : Formula := .disj (.neg φ) ψ

def inSigma (x : Term) : Formula := .disj (.eq x (cs la)) (.disj (.eq x (cs lb)) (.eq x (cs lc)))
def dep (x y : Term) : Formula :=
  .disj (.eq x y) (.disj (.conj (.eq x (cs la)) (.eq y (cs lc))) (.conj (.eq x (cs lc)) (.eq y (cs la))))

/-- `(x, i) ≤ (y, j)` in `dep(t)`, read from the clocks (round 1 §2). Variable `c = 9`. -/
def ordT (x i y j : Term) : Formula :=
  .disj (.conj (.eq x y) (le i j))
    (.conj (.neg (.eq x y)) (.ex 9 .int (.conj (.rel (.pre 90) [y, j, x, .var 9]) (le i (.var 9)))))

/-- (E0) every letter of `t′` is in Σ. Variables `p = 1`, `x = 2`. -/
def e0 : Formula := .all 1 .int (.all 2 .str (imp (.argRel 0 [.var 1, .var 2]) (inSigma (.var 2))))

/-- (E1) counts agree: `∀x ∈ Σ. [n := Σ_p[1 : t′(p, x)]] (Last(x, n) ∨ (n = 0 ∧ ¬∃m. Last(x, m)))`. -/
def e1 : Formula :=
  .all 2 .str (imp (inSigma (.var 2))
    (.letSum 20 [(1, .int)] (.const (.int 1)) (.argRel 0 [.var 1, .var 2])
      (.disj (.rel (.pre 91) [.var 2, .var 20])
        (.conj (.eq (.var 20) (.const (.int 0))) (.neg (.ex 3 .int (.rel (.pre 91) [.var 2, .var 3])))))))

/-- (E2) dependent order agrees. Variables `p = 1, q = 2, a = 3, b = 4, p′ = 5`. -/
def e2 : Formula :=
  .all 1 .int (.all 2 .int (.all 3 .str (.all 4 .str
    (imp (.conj (.argRel 0 [.var 1, .var 3]) (.conj (.argRel 0 [.var 2, .var 4])
            (.conj (.lt (.var 1) (.var 2)) (dep (.var 3) (.var 4)))))
      (.letSum 21 [(5, .int)] (.const (.int 1)) (.conj (.argRel 0 [.var 5, .var 3]) (le (.var 5) (.var 1)))
      (.letSum 22 [(5, .int)] (.const (.int 1)) (.conj (.argRel 0 [.var 5, .var 4]) (le (.var 5) (.var 2)))
        (ordT (.var 3) (.var 21) (.var 4) (.var 22))))))))

def eqQ : Query := ⟨[], [], .conj e0 (.conj e1 e2)⟩

def word (w : List Str) : Params :=
  ⟨[.rel ((List.range w.length).zip w |>.map fun (i, a) => [.int (i + 1), .str a])], [], [], .prin 0, none⟩

/-! Output `[[]]` is `true`, `[]` is `false`. -/

theorem eq_abc : evalQ id eqQ S (word [la, lb, lc]) = [[]] := by decide +kernel
/-- `bac ≡ abc` (`a`, `b` independent). -/
theorem eq_bac : evalQ id eqQ S (word [lb, la, lc]) = [[]] := by decide +kernel
/-- `acb ≡ abc` (`b`, `c` independent). -/
theorem eq_acb : evalQ id eqQ S (word [la, lc, lb]) = [[]] := by decide +kernel
/-- `bca ≢ abc`: `c` precedes `a` and they are dependent. B5's example text says `[abc] = [bca]`;
round 1 recorded that as an error in the challenge text (`acb` presumably meant). -/
theorem eq_bca : evalQ id eqQ S (word [lb, lc, la]) = [] := by decide +kernel
/-- `cab ≢ abc`. -/
theorem eq_cab : evalQ id eqQ S (word [lc, la, lb]) = [] := by decide +kernel
/-- Wrong counts: `ab ≢ abc`, `abcc ≢ abc`. -/
theorem eq_ab : evalQ id eqQ S (word [la, lb]) = [] := by decide +kernel
theorem eq_abcc : evalQ id eqQ S (word [la, lb, lc, lc]) = [] := by decide +kernel
/-- A letter outside Σ: `abcd` is not a trace over Σ, so `eq` is false. -/
theorem eq_abcd : evalQ id eqQ S (word [la, lb, lc, ld]) = [] := by decide +kernel

#print axioms eq_abc
#print axioms eq_bac
#print axioms eq_acb
#print axioms eq_bca
#print axioms eq_cab
#print axioms eq_ab
#print axioms eq_abcc
#print axioms eq_abcd

end Quintessence.Validation.RegC5.BI5
