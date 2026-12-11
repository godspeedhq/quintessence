import Quintessence.C44.Accommodation2.Common

/-!
# `S_TR` (C-4.5 §3.4) and the template `K_tr` on Model-C4.4 (F-015): definitions

Status: **Definition.**

* `STR : Spec`: §3.4 (`Node` = 0, `Root` = 1, `Child` = 2; failure labels
  `absent` = 0, `badPos` = 1, `isRoot` = 2, `notLeaf` = 3, `cycle` = 4, checked in
  the §3.4 priority order). `Inv_TR` (1)–(8) are L₀ sentences (`invTR`), (8) with TC.
  §3.4's auxiliary notation: `parOf` (= `par_s`), `detachL` (= `detach_s`), `attachL`
  (= `attach_s`), `degS` (= `deg_s`, the number of `(i, y)` with `Child(p, i, y)`),
  `AncR` (= "ancestor", the TC of the parent relation).
* `K_tr` (§3.6 does not give it; written here):
  - **Script** `κ₁` (one meta-commit, FS-6 placeholders inside codes and constraints)
    then `κ₂ := invoke(init)` by `p_K`.
    `κ₁ := [register([[Ident, Str], [Ident], [Ident, Int, Ident]], frozen),
            installOp(code_init), installOp(code_ins), installOp(code_del), installOp(code_mv),
            seal(#(0,0), #(1,0)), seal(#(0,1), #(1,0)), seal(#(0,0), #(2,0)), seal(#(0,2), #(2,0)),
            seal(#(0,0), #(3,0)), seal(#(0,2), #(3,0)), seal(#(0,2), #(4,0)),
            installGuard(c₁, self), installGuard(T_root, self), installGuard(c₃, self), …, installGuard(c₈, self)]`.
    **Mint list** `[Node, Root, Child, init, ins, del, mv, g₁, g_root, g₃, g₄, g₅, g₆, g₇, g₈]`
    (15 Idents); `κ₂` mints the root (clause 0 of `code_init`).
  - `cᵢ := η(Iᵢ)^post` (state constraints) for `i ∈ {1, 3, …, 8}`; clause (2) by the
    transition constraint `T_root := ¬(∃x. Root(x)) ∨ ¬∃x. (Root^ins(x) ∨ Root^del(x))` (§3.4).
  - **Codes.** FS-5.2(5) allows one `Dl` and one `In` query per head, so each
    program that renumbers siblings deletes **every** `Child` row (`qAllC`) and
    re-inserts every surviving row at its new position with one query whose output is
    `(P, j + d, y)` (`(P, j + d₁ + d₂, y)` for `move`), the shifts `d ∈ {−1, 0, 1}` being
    bound by a disjunction (the constants put `−1, 0, 1` into the local domain). The
    shifts are exactly §3.4's `detach`/`attach`: `d₁ = −1` iff `x`'s parent row is
    `(P, k)` with `k < j`; `d₂ = +1` iff `P = p` and `i ≤ j + d₁`.
    Every guard is witness-free; `move`'s cycle check is a TC with both sides ground.
-/

set_option linter.unusedVariables false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-! ## Formula helpers -/

def iV (z : Int) : Term := .const (.int z)
def imp (φ ψ : Formula) : Formula := .disj (.neg φ) ψ
def tt : Formula := .eq (iV 0) (iV 0)

/-- `∃l. Node(t, l)` (bound variable `l`). -/
def exNode (mk : Nat → Ref) (n : Nat) (t : Term) (l : Nat) : Formula := .ex l .str (.rel (mk n) [t, .var l])

/-- `TC_{a,b}[∃i. Child(b, i, a)](s, t)`: `t` is a proper ancestor of `s`. -/
def anc (mk : Nat → Ref) (c : Nat) (s t : Term) : Formula :=
  .tc [(10, .ident)] [(11, .ident)] (.ex 12 .int (.rel (mk c) [.var 11, .var 12, .var 10])) [s] [t]

/-! ## `Inv_TR`, parameterised by the reference kind and the three heads -/

section Inv

def I1 (mk : Nat → Ref) (n r c : Nat) : Formula := .all 0 .ident (.all 1 .str (.all 2 .str
  (imp (.conj (.rel (mk n) [.var 0, .var 1]) (.rel (mk n) [.var 0, .var 2])) (.eq (.var 1) (.var 2)))))

def I2 (mk : Nat → Ref) (n r c : Nat) : Formula := .conj (.ex 0 .ident (.rel (mk r) [.var 0]))
  (.all 0 .ident (.all 1 .ident (imp (.conj (.rel (mk r) [.var 0]) (.rel (mk r) [.var 1])) (.eq (.var 0) (.var 1)))))

def I3 (mk : Nat → Ref) (n r c : Nat) : Formula := .all 0 .ident (imp (.rel (mk r) [.var 0]) (exNode mk n (.var 0) 1))

def I4 (mk : Nat → Ref) (n r c : Nat) : Formula := .all 0 .ident (.all 1 .int (.all 2 .ident
  (imp (.rel (mk c) [.var 0, .var 1, .var 2]) (.conj (exNode mk n (.var 0) 3) (exNode mk n (.var 2) 3)))))

def I5 (mk : Nat → Ref) (n r c : Nat) : Formula :=
  .conj (.all 0 .ident (imp (.conj (exNode mk n (.var 0) 1) (.neg (.rel (mk r) [.var 0])))
          (.ex 2 .ident (.ex 3 .int (.rel (mk c) [.var 2, .var 3, .var 0])))))
        (.all 0 .ident (imp (.rel (mk r) [.var 0]) (.neg (.ex 2 .ident (.ex 3 .int (.rel (mk c) [.var 2, .var 3, .var 0]))))))

def I6 (mk : Nat → Ref) (n r c : Nat) : Formula := .all 0 .ident (.all 1 .int (.all 2 .ident (.all 3 .ident (.all 4 .int
  (imp (.conj (.rel (mk c) [.var 0, .var 1, .var 2]) (.rel (mk c) [.var 3, .var 4, .var 2]))
    (.conj (.eq (.var 0) (.var 3)) (.eq (.var 1) (.var 4))))))))

def I7 (mk : Nat → Ref) (n r c : Nat) : Formula :=
  .conj (.all 0 .ident (.all 1 .int (.all 2 .ident (.all 3 .ident
          (imp (.conj (.rel (mk c) [.var 0, .var 1, .var 2]) (.rel (mk c) [.var 0, .var 1, .var 3]))
            (.eq (.var 2) (.var 3)))))))
        (.all 0 .ident (.all 1 .int (.all 2 .ident (imp (.rel (mk c) [.var 0, .var 1, .var 2])
          (.conj (.neg (.lt (.var 1) (iV 0)))
            (.disj (.eq (.var 1) (iV 0)) (.ex 3 .ident (.rel (mk c) [.var 0, .sub (.var 1) (iV 1), .var 3]))))))))

def I8 (mk : Nat → Ref) (n r c : Nat) : Formula := .all 0 .ident (imp (.conj (exNode mk n (.var 0) 1) (.neg (.rel (mk r) [.var 0])))
  (.ex 2 .ident (.conj (.rel (mk r) [.var 2]) (anc mk c (.var 0) (.var 2)))))

end Inv

def NODE : Nat := 0
def ROOT : Nat := 1
def CHILD : Nat := 2

/-- `Inv_TR` (plain heads `Node = 0`, `Root = 1`, `Child = 2`). -/
def invTR : List Formula :=
  [I1 .pre NODE ROOT CHILD, I2 .pre NODE ROOT CHILD, I3 .pre NODE ROOT CHILD, I4 .pre NODE ROOT CHILD,
   I5 .pre NODE ROOT CHILD, I6 .pre NODE ROOT CHILD, I7 .pre NODE ROOT CHILD, I8 .pre NODE ROOT CHILD]

/-! ## The subject `S_TR` -/

inductive TROp where
  | insertChild | deleteLeaf | move
  deriving DecidableEq

inductive TROb where
  | children | label | parent
  deriving DecidableEq

def absentF : Nat := 0
def badPosF : Nat := 1
def isRootF : Nat := 2
def notLeafF : Nat := 3
def cycleF : Nat := 4

def entOf (t : List Val) : Option Nat :=
  match t with
  | [.id x, _] => some x
  | _ => none

/-- `ents(s) = {x : ∃l. Node(x, l)}`. -/
def entsTR (s : SSt) : List Nat := (s NODE).filterMap entOf

/-- `deg_s(p) := |{(i, y) : Child(p, i, y) ∈ s}|` (a set). -/
def degS (C : List (List Val)) (p : Nat) : Nat :=
  ((dedup C).filter (fun t => t.head? = some (.id p))).length

def parStep (x : Nat) (t : List Val) : Option (Nat × Int) :=
  match t with
  | [.id p, .int i, .id y] => if y = x then some (p, i) else none
  | _ => none

/-- `par_s(x)` (the first match; unique on `Σ_TR` by `Inv_TR(6)`). -/
def parOf (C : List (List Val)) (x : Nat) : Option (Nat × Int) := C.findSome? (parStep x)

/-- One row of `detach`: `Child(p₀, j, y)` with `j > i₀` becomes `Child(p₀, j−1, y)`. -/
def sdR (p0 : Nat) (i0 : Int) (t : List Val) : List Val :=
  match t with
  | [.id P, .int j, y] => if P = p0 ∧ i0 < j then [.id P, .int (j - 1), y] else t
  | _ => t

/-- One row of `attach`: `Child(p, j, y)` with `j ≥ i` becomes `Child(p, j+1, y)`. -/
def suR (p : Nat) (i : Int) (t : List Val) : List Val :=
  match t with
  | [.id P, .int j, y] => if P = p ∧ i ≤ j then [.id P, .int (j + 1), y] else t
  | _ => t

/-- `detach_s(x)` on `Child`: remove `Child(p₀, i₀, x)` and close the gap. -/
def detachL (C : List (List Val)) (x : Nat) : List (List Val) :=
  match parOf C x with
  | none => C
  | some (p0, i0) => (C.filter (fun t => t != [.id p0, .int i0, .id x])).map (sdR p0 i0)

/-- `attach_s(x, p, i)` on `Child`. -/
def attachL (C : List (List Val)) (x p : Nat) (i : Int) : List (List Val) :=
  C.map (suR p i) ++ [[.id p, .int i, .id x]]

/-- One relation replaced, the others kept. -/
def upd (s : SSt) (k : Nat) (R : List (List Val)) : SSt := fun r => if r = k then R else s r

/-- "`a` is a proper ancestor of `b`" (the TC of the parent relation, extended at the
top, as L₀'s TC). -/
inductive AncR (C : List (List Val)) : Nat → Nat → Prop
  | par {b a : Nat} {i : Int} : [.id a, .int i, .id b] ∈ C → AncR C b a
  | up {b m a : Nat} {i : Int} : AncR C b m → [.id a, .int i, .id m] ∈ C → AncR C b a

def trOps : TROp → SSt → List Val → Outcome → Prop
  | .insertChild, s, arg, out => ∃ p i l, arg = [.id p, .int i, .str l] ∧
      ((p ∉ entsTR s ∧ out = .fail absentF) ∨
       (p ∈ entsTR s ∧ (i < 0 ∨ (degS (s CHILD) p : Int) < i) ∧ out = .fail badPosF) ∨
       (p ∈ entsTR s ∧ ¬ (i < 0 ∨ (degS (s CHILD) p : Int) < i) ∧ ∃ x s', x ∉ entsTR s ∧
          out = .ok s' (.val (.id x)) ∧
          SEq s' (upd (upd s NODE (s NODE ++ [[.id x, .str l]])) CHILD (attachL (s CHILD) x p i))))
  | .deleteLeaf, s, arg, out => ∃ x, arg = [.id x] ∧
      ((x ∉ entsTR s ∧ out = .fail absentF) ∨
       (x ∈ entsTR s ∧ [.id x] ∈ s ROOT ∧ out = .fail isRootF) ∨
       (x ∈ entsTR s ∧ [.id x] ∉ s ROOT ∧ 0 < degS (s CHILD) x ∧ out = .fail notLeafF) ∨
       (x ∈ entsTR s ∧ [.id x] ∉ s ROOT ∧ degS (s CHILD) x = 0 ∧ ∃ s', out = .ok s' .unit ∧
          SEq s' (upd (upd s NODE ((s NODE).filter (fun t => t.head? != some (.id x)))) CHILD
            (detachL (s CHILD) x))))
  | .move, s, arg, out => ∃ x p i, arg = [.id x, .id p, .int i] ∧
      ((¬ (x ∈ entsTR s ∧ p ∈ entsTR s) ∧ out = .fail absentF) ∨
       (x ∈ entsTR s ∧ p ∈ entsTR s ∧ [.id x] ∈ s ROOT ∧ out = .fail isRootF) ∨
       (x ∈ entsTR s ∧ p ∈ entsTR s ∧ [.id x] ∉ s ROOT ∧ (p = x ∨ AncR (s CHILD) p x) ∧ out = .fail cycleF) ∨
       (x ∈ entsTR s ∧ p ∈ entsTR s ∧ [.id x] ∉ s ROOT ∧ ¬ (p = x ∨ AncR (s CHILD) p x) ∧
          (i < 0 ∨ (degS (detachL (s CHILD) x) p : Int) < i) ∧ out = .fail badPosF) ∨
       (x ∈ entsTR s ∧ p ∈ entsTR s ∧ [.id x] ∉ s ROOT ∧ ¬ (p = x ∨ AncR (s CHILD) p x) ∧
          ¬ (i < 0 ∨ (degS (detachL (s CHILD) x) p : Int) < i) ∧ ∃ s', out = .ok s' .unit ∧
          SEq s' (upd s CHILD (attachL (detachL (s CHILD) x) x p i))))

/-- The children of `x` as `(position, child)` pairs (a set). -/
def childrenOf (C : List (List Val)) (a : Val) : List (List Val) :=
  dedup (C.filterMap (fun t => match t with
    | [q, j, y] => if q = a then some [j, y] else none
    | _ => none))

def posLe (a b : List Val) : Bool := decide (intKey 0 a ≤ intKey 0 b)

def trObs : TROb → SSt → List Val → SOut
  | .children, s, arg => .seq (((childrenOf (s CHILD) (arg.getD 0 .bot)).mergeSort posLe).map (dropCol 0))
  | .label, s, arg => .set (dedup ((s NODE).filterMap (fun t => match t with
      | [x, l] => if x = arg.getD 0 .bot then some [l] else none
      | _ => none)))
  | .parent, s, arg => .set (dedup ((s CHILD).filterMap (fun t => match t with
      | [p, _, x] => if x = arg.getD 0 .bot then some [p] else none
      | _ => none)))

/-- The fixed presentation of `init`: one node `root := 0` with label `""` [Fix]. -/
def rootP : Nat := 0
def initTR : SSt := fun r => if r = NODE then [[.id rootP, .str []]] else if r = ROOT then [[.id rootP]] else []

def trSorts (r : Nat) : List Srt :=
  if r = NODE then [.ident, .str] else if r = ROOT then [.ident]
  else if r = CHILD then [.ident, .int, .ident] else []

def trArgS : TROp → List Srt
  | .insertChild => [.ident, .int, .str]
  | .deleteLeaf => [.ident]
  | .move => [.ident, .ident, .int]

/-- **§3.4 `S_TR`.** -/
def STR : Spec where
  Op := TROp
  Ob := TROb
  rels := [NODE, ROOT, CHILD]
  sorts := trSorts
  ents := entsTR
  inv := invTR
  init := initTR
  argS := trArgS
  argQ := fun _ => [.ident]
  prin := fun _ => none
  ops := trOps
  obs := trObs

/-! ## The template codes (batch slots `Node = 1000`, `Root = 1001`, `Child = 1002`) -/

def NS : Nat := 1000
def RS : Nat := 1001
def CS : Nat := 1002

def absentL : Str := [97, 98, 115, 101, 110, 116]
def badPosL : Str := [98, 97, 100, 80, 111, 115]
def isRootL : Str := [105, 115, 82, 111, 111, 116]
def notLeafL : Str := [110, 111, 116, 76, 101, 97, 102]
def cycleL : Str := [99, 121, 99, 108, 101]

section Codes
variable (n r c : Nat)

def chP (a b d : Term) : Formula := .rel (.pre c) [a, b, d]

/-- `d = z` for the shift variable `d`. -/
def dEq (d : Nat) (z : Int) : Formula := .eq (.var d) (iV z)

/-- `{(P, j, y) : Child(P, j, y)}`: every `Child` row. -/
def qAllC : Query := ⟨[(0, .ident), (1, .int), (2, .ident)], [.var 0, .var 1, .var 2], chP c (.var 0) (.var 1) (.var 2)⟩

/-- `∃k. Child(P, k, $1) ∧ k < j` (`x = $1`'s parent row is `(P, k)` with `k < j`). -/
def aDet : Formula := .ex 4 .int (.conj (chP c (.var 0) (.var 4) (.arg 0)) (.lt (.var 4) (.var 1)))

/-- `(A ∧ d = z) ∨ (¬A ∧ d = 0)`. -/
def shiftF (A : Formula) (d : Nat) (z : Int) : Formula := .disj (.conj A (dEq d z)) (.conj (.neg A) (dEq d 0))

/-- `code_init`: mint the root; `Node(z₀(), "")`, `Root(z₀())`. -/
def codeInit : Code Formula Query :=
  { Asig := [], W := [n, r], Rd := [n, r], Wsig := [], β := (0, 0, 0), G := [],
    N := [⟨[], [], tt⟩], Dl := [],
    In := [(n, ⟨[], [.mint 0 [], .const (.str [])], tt⟩), (r, ⟨[], [.mint 0 []], tt⟩)], Out := [] }

/-- `insertChild`'s `badPos` guard: `¬($2 < 0) ∧ ($2 = 0 ∨ ∃y. Child($1, $2 − 1, y))`. -/
def gIns : Formula := .conj (.neg (.lt (.arg 1) (iV 0)))
  (.disj (.eq (.arg 1) (iV 0)) (.ex 0 .ident (chP c (.arg 0) (.sub (.arg 1) (iV 1)) (.var 0))))

/-- The `Child` insertion of `code_ins`: `attach(z₀(), $1, $2)`. -/
def qInsC : Query :=
  ⟨[(0, .ident), (1, .int), (2, .ident), (3, .int)], [.var 0, .add (.var 1) (.var 3), .var 2],
    .disj (.conj (chP c (.var 0) (.var 1) (.var 2))
              (shiftF (.conj (.eq (.var 0) (.arg 0)) (.neg (.lt (.var 1) (.arg 1)))) 3 1))
          (.conj (.eq (.var 0) (.arg 0)) (.conj (.eq (.var 1) (.arg 1)) (.conj (dEq 3 0) (.eq (.var 2) (.mint 0 [])))))⟩

/-- `code_ins(p, i, l)`: guards `absent`, `badPos`; one invention clause. -/
def codeIns : Code Formula Query :=
  { Asig := [.ident, .int, .str], W := [n, c], Rd := [n, c], Wsig := [], β := (0, 0, 0),
    G := [(absentL, exNode .pre n (.arg 0) 0), (badPosL, gIns c)],
    N := [⟨[], [], .eq (.arg 0) (.arg 0)⟩],
    Dl := [(c, qAllC c)],
    In := [(n, ⟨[], [.mint 0 [], .arg 2], .eq (.arg 0) (.arg 0)⟩), (c, qInsC c)],
    Out := [⟨[], [.mint 0 []], .eq (.arg 0) (.arg 0)⟩] }

/-- `deleteLeaf`'s `notLeaf` guard. -/
def gLeaf : Formula := .neg (.ex 0 .int (.ex 1 .ident (chP c (.arg 0) (.var 0) (.var 1))))

/-- The `Child` insertion of `code_del`: `detach($1)`. -/
def qDelC : Query :=
  ⟨[(0, .ident), (1, .int), (2, .ident), (3, .int)], [.var 0, .add (.var 1) (.var 3), .var 2],
    .conj (chP c (.var 0) (.var 1) (.var 2)) (.conj (.neg (.eq (.var 2) (.arg 0))) (shiftF (aDet c) 3 (-1)))⟩

def qDelN : Query := ⟨[(0, .str)], [.arg 0, .var 0], .rel (.pre n) [.arg 0, .var 0]⟩

/-- `code_del(x)`: guards `absent`, `isRoot`, `notLeaf`. -/
def codeDel : Code Formula Query :=
  { Asig := [.ident], W := [n, c], Rd := [n, r, c], Wsig := [], β := (0, 0, 0),
    G := [(absentL, exNode .pre n (.arg 0) 0), (isRootL, .neg (.rel (.pre r) [.arg 0])), (notLeafL, gLeaf c)],
    N := [],
    Dl := [(n, qDelN n), (c, qAllC c)],
    In := [(c, qDelC c)],
    Out := [] }

/-- `x` has a parent row `(P, k)` (`x = $1`, `k` bound as variable 4). -/
def parX (P : Term) : Formula := .ex 4 .int (chP c P (.var 4) (.arg 0))

/-- `move`'s `badPos` guard, on `detach_s(x)`: `¬($3 < 0) ∧ ($3 = 0 ∨
(∃y. Child($2, $3 − 1, y) ∧ ¬parX($2)) ∨ (∃y. Child($2, $3, y) ∧ parX($2)))`. -/
def gMvPos : Formula := .conj (.neg (.lt (.arg 2) (iV 0)))
  (.disj (.eq (.arg 2) (iV 0))
    (.disj (.ex 0 .ident (.conj (chP c (.arg 1) (.sub (.arg 2) (iV 1)) (.var 0)) (.neg (parX c (.arg 1)))))
           (.ex 0 .ident (.conj (chP c (.arg 1) (.arg 2) (.var 0)) (parX c (.arg 1))))))

/-- `move`'s `cycle` guard: `¬($2 = $1) ∧ ¬TC(…)($2, $1)` (witness-free, both sides ground). -/
def gCyc : Formula := .conj (.neg (.eq (.arg 1) (.arg 0))) (.neg (anc .pre c (.arg 1) (.arg 0)))

/-- `B := P = $2 ∧ ¬(j + d₁ < $3)`. -/
def bAtt : Formula := .conj (.eq (.var 0) (.arg 1)) (.neg (.lt (.add (.var 1) (.var 3)) (.arg 2)))

/-- The `Child` insertion of `code_mv`: `attach(detach($1), $1, $2, $3)`. -/
def qMvC : Query :=
  ⟨[(0, .ident), (1, .int), (2, .ident), (3, .int), (5, .int)],
    [.var 0, .add (.add (.var 1) (.var 3)) (.var 5), .var 2],
    .disj (.conj (chP c (.var 0) (.var 1) (.var 2)) (.conj (.neg (.eq (.var 2) (.arg 0)))
              (.conj (shiftF (aDet c) 3 (-1)) (shiftF bAtt 5 1))))
          (.conj (.eq (.var 0) (.arg 1)) (.conj (.eq (.var 1) (.arg 2))
              (.conj (.eq (.var 2) (.arg 0)) (.conj (dEq 3 0) (dEq 5 0)))))⟩

/-- `code_mv(x, p, i)`: guards `absent`, `isRoot`, `cycle`, `badPos`. -/
def codeMv : Code Formula Query :=
  { Asig := [.ident, .ident, .int], W := [c], Rd := [n, r, c], Wsig := [], β := (0, 0, 0),
    G := [(absentL, .conj (exNode .pre n (.arg 0) 0) (exNode .pre n (.arg 1) 0)),
          (isRootL, .neg (.rel (.pre r) [.arg 0])),
          (cycleL, gCyc c),
          (badPosL, gMvPos c)],
    N := [],
    Dl := [(c, qAllC c)],
    In := [(c, qMvC c)],
    Out := [] }

/-- `T_root := ¬(∃x. Root(x)) ∨ ¬∃x. (Root^ins(x) ∨ Root^del(x))`. -/
def TRoot : Formula :=
  .disj (.neg (.ex 0 .ident (.rel (.pre r) [.var 0])))
    (.neg (.ex 0 .ident (.disj (.rel (.ins r) [.var 0]) (.rel (.del r) [.var 0]))))

end Codes

def subNRC : List (Nat × PH) := [(NS, .ph 0 0), (RS, .ph 0 1), (CS, .ph 0 2)]

/-- **κ₁**, the installation batch (placeholders inside codes and constraints). -/
def batchTR : List MetaOpR :=
  [.base (.register [[.ident, .str], [.ident], [.ident, .int, .ident]] .frozen),
   .installOpS (codeInit NS RS) subNRC,
   .installOpS (codeIns NS CS) subNRC,
   .installOpS (codeDel NS RS CS) subNRC,
   .installOpS (codeMv NS RS CS) subNRC,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)), .base (.seal (.ph 0 2) (.ph 2 0)),
   .base (.seal (.ph 0 0) (.ph 3 0)), .base (.seal (.ph 0 2) (.ph 3 0)),
   .base (.seal (.ph 0 2) (.ph 4 0)),
   .installGuardS (I1 .post NS RS CS) subNRC (.lit SELF),
   .installGuardS (TRoot RS) subNRC (.lit SELF),
   .installGuardS (I3 .post NS RS CS) subNRC (.lit SELF),
   .installGuardS (I4 .post NS RS CS) subNRC (.lit SELF),
   .installGuardS (I5 .post NS RS CS) subNRC (.lit SELF),
   .installGuardS (I6 .post NS RS CS) subNRC (.lit SELF),
   .installGuardS (I7 .post NS RS CS) subNRC (.lit SELF),
   .installGuardS (I8 .post NS RS CS) subNRC (.lit SELF)]

def pK : Nat := 1

/-- The resolved batch for the mint list `[n, r, c, oI, oS, oD, oM, g1, gR, g3, …, g8]`. -/
def opsTR (n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat) : List (MetaOp Formula Query) :=
  [.register [n, r, c] [[.ident, .str], [.ident], [.ident, .int, .ident]] .frozen,
   .installOp oI (codeInit n r), .installOp oS (codeIns n c), .installOp oD (codeDel n r c),
   .installOp oM (codeMv n r c),
   .seal n oI, .seal r oI, .seal n oS, .seal c oS, .seal n oD, .seal c oD, .seal c oM,
   .installGuard g1 (I1 .post n r c) SELF, .installGuard gR (TRoot r) SELF,
   .installGuard g3 (I3 .post n r c) SELF, .installGuard g4 (I4 .post n r c) SELF,
   .installGuard g5 (I5 .post n r c) SELF, .installGuard g6 (I6 .post n r c) SELF,
   .installGuard g7 (I7 .post n r c) SELF, .installGuard g8 (I8 .post n r c) SELF]

end Quintessence.C44.AccTR
