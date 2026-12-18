import Quintessence.C5.L5

/-!
# Regression R1-BI6 on C-5.6: `deref` with an unbounded handle `η : Set(Str)`

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ` (C5 model; C-5.6 §1.0F)
on hand-written states of round 1's presentation (`validation/results/round1/BI-6.md` §1–§2:
`Obj(g)`, `Att(m)`, `Inc(g, m)`, all `Str`). Nothing is installed or invoked.

On C-4.12 a handle (a finite generator set of unbounded size) had no carrier into an observer.
On C-5.6 it is a `Set(Str)` argument read through `ARG_0`, and round 1's observer formulas
(§2, "Observers, if a handle could be passed") are queries as written. A concept `(X, Y)` is
output as round 1's tagged set `{("E", g) : g ∈ X} ∪ {("I", m) : m ∈ Y}`.

Instance: B6's identity example. Before: `O = {g1, g2}`, `A = {m1, m2}`,
`R = {(g1,m1), (g2,m1), (g2,m2)}`. After `setIncidence(g1, m1, 0)`: `R = {(g2,m1), (g2,m2)}`.
Heads: `100 = Obj`, `101 = Att`, `102 = Inc`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.BI6

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def g1 : Str := [103, 49]
def g2 : Str := [103, 50]
def m1 : Str := [109, 49]
def m2 : Str := [109, 50]
def tE : Str := [69]
def tI : Str := [73]

def base : Struct
  | .pre 100 => [[.str g1], [.str g2]]
  | .pre 101 => [[.str m1], [.str m2]]
  | _ => []

def S0 : Struct
  | .pre 102 => [[.str g1, .str m1], [.str g2, .str m1], [.str g2, .str m2]]
  | r => base r

def S1 : Struct
  | .pre 102 => [[.str g2, .str m1], [.str g2, .str m2]]
  | r => base r

def obj (t : Term) : Formula := .rel (.pre 100) [t]
def att (t : Term) : Formula := .rel (.pre 101) [t]
def inc (g m : Term) : Formula := .rel (.pre 102) [g, m]
def imp (φ ψ : Formula) : Formula := .disj (.neg φ) ψ

/-- Intent-anchored: `Y₀ = η ∩ A`, `X = Y₀′`, `Y = X′`. -/
def inXi (g : Term) : Formula := .conj (obj g) (.all 8 .str (imp (.conj (att (.var 8)) (.argRel 0 [.var 8])) (inc g (.var 8))))
def inYi (m : Term) : Formula := .conj (att m) (.all 7 .str (imp (inXi (.var 7)) (inc (.var 7) m)))
/-- Extent-anchored: `X₀ = η ∩ O`, `Y = X₀′`, `X = Y′`. -/
def inYe (m : Term) : Formula := .conj (att m) (.all 8 .str (imp (.conj (obj (.var 8)) (.argRel 0 [.var 8])) (inc (.var 8) m)))
def inXe (g : Term) : Formula := .conj (obj g) (.all 7 .str (imp (inYe (.var 7)) (inc g (.var 7))))

def concept (inX inY : Term → Formula) : Query :=
  ⟨[(1, .str), (2, .str)], [.var 1, .var 2],
    .disj (.conj (.eq (.var 1) (.const (.str tE))) (inX (.var 2)))
          (.conj (.eq (.var 1) (.const (.str tI))) (inY (.var 2)))⟩

def derefI : Query := concept inXi inYi
def derefE : Query := concept inXe inYe

def handle (η : List Str) : Params := ⟨[.rel (η.map fun s => [.str s])], [], [], .prin 0, none⟩

def E (s : Str) : List Val := [.str tE, .str s]
def I (s : Str) : List Val := [.str tI, .str s]

/-- Before: the intent handle `{m1}` denotes `({g1, g2}, {m1})`. -/
theorem before_intent : (evalQ id derefI S0 (handle [m1])).length = 3 ∧
    E g1 ∈ evalQ id derefI S0 (handle [m1]) ∧ E g2 ∈ evalQ id derefI S0 (handle [m1]) ∧
    I m1 ∈ evalQ id derefI S0 (handle [m1]) := by decide +kernel
/-- Before: the extent handle `{g1, g2}` denotes the same concept. -/
theorem before_extent : (evalQ id derefE S0 (handle [g1, g2])).length = 3 ∧
    E g1 ∈ evalQ id derefE S0 (handle [g1, g2]) ∧ E g2 ∈ evalQ id derefE S0 (handle [g1, g2]) ∧
    I m1 ∈ evalQ id derefE S0 (handle [g1, g2]) := by decide +kernel
/-- After `setIncidence(g1, m1, 0)`: the intent handle `{m1}` denotes `({g2}, {m1, m2})`. -/
theorem after_intent : (evalQ id derefI S1 (handle [m1])).length = 3 ∧
    E g2 ∈ evalQ id derefI S1 (handle [m1]) ∧ I m1 ∈ evalQ id derefI S1 (handle [m1]) ∧
    I m2 ∈ evalQ id derefI S1 (handle [m1]) := by decide +kernel
/-- After: the extent handle `{g1, g2}` denotes `({g1, g2}, ∅)`. -/
theorem after_extent : (evalQ id derefE S1 (handle [g1, g2])).length = 2 ∧
    E g1 ∈ evalQ id derefE S1 (handle [g1, g2]) ∧ E g2 ∈ evalQ id derefE S1 (handle [g1, g2]) := by
  decide +kernel

#print axioms before_intent
#print axioms before_extent
#print axioms after_intent
#print axioms after_extent

end Quintessence.Validation.RegC5.BI6
