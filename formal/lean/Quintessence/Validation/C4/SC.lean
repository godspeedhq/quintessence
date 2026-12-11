import Quintessence.C412.CostCex

/-!
# Stage D, challenge C4 (abstract simplicial complex): the bounded-dimension fragment `K_sc²` on L0E

Status: **Machine-checked concrete run** (no `sorry`, no axioms, no `native_decide`).
Frozen foundation: `foundations/frozen/C-4.12-v1/C-4.12.md`. Write-up: `validation/results/round1/C4.md`.

Presentation (`d = 2`): vertices are `Int` labels; a store of complexes (`Cx(c)`, `c` an entity); a
simplex of dimension ≤ 2 of complex `c` is the fact `Simp(c, p, q, r)` with `(p, q, r)` its **canonical
tuple**: sorted, padded by repeating the maximum (`{1} ↦ (1,1,1)`, `{1,2} ↦ (1,2,2)`). The
encoding is a bijection between non-empty vertex sets of size ≤ 3 and canonical tuples, so literal
equality of `F|Simp` per complex is literal equality of the families (the challenge's first identity layer).
The head map is the identity (`κ = transparent`), the heads are frozen, and the subject invariants are
enforced by own **transition** constraints (T2): canonical form and downward closure of every inserted
simplex, and no surviving coface of every deleted simplex.

Checked on `L0E`:
* `install_ok` (heads, 7 programs, seals and the three constraints in one batch);
* `newc`, `add(s)` with closure (`add(20; 1,2,3)` inserts all 7 faces in one invocation), a second
  `add` that inserts only the 2 missing faces, `remove(s)` as star removal (`{2,3}` and `{1,2,3}`),
  `union` of two complexes into a new one;
* observers `faces`, `cofaces`, `link` (`dec := nest_set` over `(simplex, vertex)` rows);
* `euler(c)` by the **certificate pattern** (witness `(#even, #odd)`, checked with `Σ`), a wrong
  certificate fails `badCert`;
* failures: `add` to a non-complex (`absent`), `remove` of a non-simplex (`absent`), a malformed call;
* the closure invariant, as an L₀ sentence, holds on every state of the run (and fails on a non-closed set);
* `final_reachable`.

Not covered (see C4.md): unbounded dimension, `betti`, `join` beyond `d`, simplicial maps.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Quintessence.Validation.C4

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C412 (L0E)

def CX : Nat := 1001
def SIMP : Nat := 1002

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def ar (i : Nat) : Term := .arg i
def vr (x : Nat) : Term := .var x
def cI (n : Int) : Term := .const (.int n)
def conjs : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: φs => .conj φ (conjs φs)
def disjs : List Formula → Formula
  | [] => .neg tt
  | [φ] => φ
  | φ :: φs => .disj φ (disjs φs)
def lbl (s : String) : Str := s.toUTF8.toList

def simpR (r : Ref) (c p q s : Term) : Formula := .rel r [c, p, q, s]
def simp (c p q s : Term) : Formula := simpR (.pre SIMP) c p q s
def cx (c : Term) : Formula := .rel (.pre CX) [c]

/-- `(p, q, r)` is canonical: `p ≤ q ≤ r` and padding only at the end. -/
def canon (p q r : Term) : Formula :=
  conjs [.neg (.lt q p), .neg (.lt r q), .disj (.neg (.eq p q)) (.eq q r)]

/-- `x ∈ {a, b, e}` -/
def mem3 (x a b e : Term) : Formula := disjs [.eq x a, .eq x b, .eq x e]

/-- the canonical faces `(p,q,r)` of the vertex set `{a, b, e}` -/
def faceOf (p q r : Nat) (a b e : Term) : Formula :=
  conjs [mem3 (vr p) a b e, mem3 (vr q) a b e, mem3 (vr r) a b e, canon (vr p) (vr q) (vr r)]

/-- `(p,q,r)` (bound) has every vertex of `{a, b, e}` -/
def covers (p q r : Term) (a b e : Term) : Formula := conjs [mem3 a p q r, mem3 b p q r, mem3 e p q r]

/-- the star of `{a,b,e}` in `c`, indexed through the position of `a` (cost O(star)) -/
def star (c : Term) (p q r : Nat) (a b e : Term) : Formula :=
  .conj (disjs [.conj (.eq (vr p) a) (simp c (vr p) (vr q) (vr r)),
                .conj (.eq (vr q) a) (simp c (vr p) (vr q) (vr r)),
                .conj (.eq (vr r) a) (simp c (vr p) (vr q) (vr r))])
        (covers (vr p) (vr q) (vr r) a b e)

/-- `{a,b,e}` is a simplex of `c` -/
def isSimp (c a b e : Term) : Formula :=
  .ex 90 .int (.ex 91 .int (.ex 92 .int (.conj (faceOf 90 91 92 a b e)
    (.conj (simp c (vr 90) (vr 91) (vr 92)) (covers (vr 90) (vr 91) (vr 92) a b e)))))

def absentC (t : Term) : Str × Formula := (lbl "absent", cx t)

/-! ## Programs -/

def codeNew : Code Formula Query :=
  { Asig := [], W := [CX], Rd := [CX], Wsig := [], β := (0, 0, 0), G := [], N := [⟨[], [], tt⟩], Dl := [],
    In := [(CX, ⟨[], [.mint 0 []], tt⟩)], Out := [⟨[], [.mint 0 []], tt⟩] }

/-- `add(c; a, b, e)`: insert `s = {a,b,e}` and all its faces (closure), in one invocation. -/
def codeAdd : Code Formula Query :=
  { Asig := [.ident, .int, .int, .int], W := [SIMP], Rd := [CX, SIMP], Wsig := [], β := (0, 0, 0),
    G := [absentC (ar 0)], N := [], Dl := [],
    In := [(SIMP, ⟨[(1, .int), (2, .int), (3, .int)], [ar 0, vr 1, vr 2, vr 3], faceOf 1 2 3 (ar 1) (ar 2) (ar 3)⟩)],
    Out := [] }

/-- `remove(c; a, b, e)`: star removal; `absent` if `s ∉ K` (the "reported error" option). -/
def codeRemove : Code Formula Query :=
  { Asig := [.ident, .int, .int, .int], W := [SIMP], Rd := [CX, SIMP], Wsig := [], β := (0, 0, 0),
    G := [absentC (ar 0), (lbl "absent", isSimp (ar 0) (ar 1) (ar 2) (ar 3))], N := [],
    Dl := [(SIMP, ⟨[(1, .int), (2, .int), (3, .int)], [ar 0, vr 1, vr 2, vr 3], star (ar 0) 1 2 3 (ar 1) (ar 2) (ar 3)⟩)],
    In := [], Out := [] }

/-- `union(c₁, c₂)`: a new complex with the simplices of both. -/
def codeUnion : Code Formula Query :=
  { Asig := [.ident, .ident], W := [CX, SIMP], Rd := [CX, SIMP], Wsig := [], β := (0, 0, 0),
    G := [absentC (ar 0), absentC (ar 1)], N := [⟨[], [], tt⟩], Dl := [],
    In := [(CX, ⟨[], [.mint 0 []], tt⟩),
           (SIMP, ⟨[(1, .int), (2, .int), (3, .int)], [.mint 0 [], vr 1, vr 2, vr 3],
              .disj (simp (ar 0) (vr 1) (vr 2) (vr 3)) (simp (ar 1) (vr 1) (vr 2) (vr 3))⟩)],
    Out := [⟨[], [.mint 0 []], tt⟩] }

def evenD (p q r : Term) : Formula := .disj (.conj (.eq p q) (.eq q r)) (.conj (.lt p q) (.lt q r))
def oddD (p q r : Term) : Formula := .conj (.lt p q) (.eq q r)

/-- `euler(c)` with a certificate `WIT_0(e, o)`: `e = #even-dimensional`, `o = #odd-dimensional`
simplices, checked with `Σ`; returns `e − o`. -/
def codeEuler : Code Formula Query :=
  { Asig := [.ident], W := [SIMP], Rd := [CX, SIMP], Wsig := [[.int, .int]], β := (8, 0, 0),
    G := [absentC (ar 0),
          (lbl "badCert", .conj
            (.neg (.ex 60 .int (.ex 61 .int (.ex 62 .int (.ex 63 .int (conjs
              [.wit 0 [vr 60, vr 61], .wit 0 [vr 62, vr 63], .neg (.conj (.eq (vr 60) (vr 62)) (.eq (vr 61) (vr 63)))]))))))
            (.ex 64 .int (.ex 65 .int (conjs [.wit 0 [vr 64, vr 65],
              .sum (vr 64) [(66, .int), (67, .int), (68, .int)] (cI 1)
                (.conj (simp (ar 0) (vr 66) (vr 67) (vr 68)) (evenD (vr 66) (vr 67) (vr 68))),
              .sum (vr 65) [(66, .int), (67, .int), (68, .int)] (cI 1)
                (.conj (simp (ar 0) (vr 66) (vr 67) (vr 68)) (oddD (vr 66) (vr 67) (vr 68)))]))))],
    N := [], Dl := [], In := [],
    Out := [⟨[(70, .int), (71, .int)], [.sub (vr 70) (vr 71)], .wit 0 [vr 70, vr 71]⟩] }

/-! ## Own transition constraints (T2), scope `{Simp}` -/

def simpI (c p q r : Term) : Formula := simpR (.ins SIMP) c p q r
def simpD (c p q r : Term) : Formula := simpR (.del SIMP) c p q r
def simpP (c p q r : Term) : Formula := simpR (.post SIMP) c p q r

/-- every inserted tuple is canonical -/
def tCanon : Formula :=
  .neg (.ex 100 .ident (.ex 101 .int (.ex 102 .int (.ex 103 .int
    (.conj (simpI (vr 100) (vr 101) (vr 102) (vr 103)) (.neg (canon (vr 101) (vr 102) (vr 103))))))))

/-- every face of an inserted simplex is present afterwards -/
def tClosIns : Formula :=
  .neg (.ex 104 .ident (.ex 105 .int (.ex 106 .int (.ex 107 .int (.conj
    (simpI (vr 104) (vr 105) (vr 106) (vr 107))
    (.ex 108 .int (.ex 109 .int (.ex 110 .int (conjs
      [faceOf 108 109 110 (vr 105) (vr 106) (vr 107), .neg (simpP (vr 104) (vr 108) (vr 109) (vr 110))])))))))))

/-- no coface of a deleted simplex survives -/
def tClosDel : Formula :=
  .neg (.ex 111 .ident (.ex 112 .int (.ex 113 .int (.ex 114 .int (.conj
    (simpD (vr 111) (vr 112) (vr 113) (vr 114))
    (.ex 115 .int (.ex 116 .int (.ex 117 .int (.conj
      (simpP (vr 111) (vr 115) (vr 116) (vr 117))
      (covers (vr 115) (vr 116) (vr 117) (vr 112) (vr 113) (vr 114)))))))))))

/-! ## Installation -/

def sub : List (Nat × PH) := [(CX, .ph 0 0), (SIMP, .ph 0 1)]

def script : List MetaOpR :=
  [.base (.register [[.ident], [.ident, .int, .int, .int]] .frozen),
   .installOpS codeNew sub, .installOpS codeAdd sub, .installOpS codeRemove sub, .installOpS codeUnion sub,
   .installOpS codeEuler sub,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 2 0)), .base (.seal (.ph 0 1) (.ph 3 0)),
   .base (.seal (.ph 0 0) (.ph 4 0)), .base (.seal (.ph 0 1) (.ph 4 0)), .base (.seal (.ph 0 1) (.ph 5 0)),
   .installGuardS tCanon [(SIMP, .ph 0 1)] (.lit SELF), .installGuardS tClosIns [(SIMP, .ph 0 1)] (.lit SELF),
   .installGuardS tClosDel [(SIMP, .ph 0 1)] (.lit SELF)]

/-- `Cx = 7, Simp = 8, new = 9, add = 10, remove = 11, union = 12, euler = 13`, guards `14, 15, 16`. -/
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def pK : Nat := 1
def mcSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
def resSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

def σ0 : St := mcSt (Quintessence.C49.metaCommitRL L0E genesis pK script M0)
theorem install_ok : Quintessence.C49.metaCommitRL L0E genesis pK script M0 = .ok σ0 M0 := rfl

/-! ## The run (principal 2) -/

def zK (k : Nat) : Nat × List Val → Nat := fun _ => k
def i (n : Int) : Val := .int n
def c (n : Nat) : Val := .id n
def inv (σ : St) (o : Nat) (args : List Val) (z : Nat × List Val → Nat) : Res Formula Query :=
  invoke L0E σ 2 o args [] z

def σ1 : St := resSt (inv σ0 9 [] (zK 20))
def σ2 : St := resSt (inv σ1 10 [c 20, i 1, i 2, i 3] (zK 99))
def σ3 : St := resSt (inv σ2 10 [c 20, i 3, i 4, i 4] (zK 99))
def σ4 : St := resSt (inv σ3 11 [c 20, i 2, i 3, i 3] (zK 99))
def σ5 : St := resSt (inv σ4 9 [] (zK 21))
def σ6 : St := resSt (inv σ5 10 [c 21, i 5, i 5, i 5] (zK 99))
def σ7 : St := resSt (inv σ6 12 [c 20, c 21] (zK 22))

def cnt (σ : St) (k : Nat) : Nat := ((rows σ.F 8).filter (fun t => t.head? = some (c k))).length

theorem new1 : inv σ0 9 [] (zK 20) = .ok σ1 [(0, [], 20)] [[[c 20]]] := by decide +kernel

/-- `add({1,2,3})` inserts the triangle and its 6 proper faces in one invocation. -/
theorem add123 : inv σ1 10 [c 20, i 1, i 2, i 3] (zK 99) = .ok σ2 [] [] ∧ cnt σ2 20 = 7 := by decide +kernel

/-- `add({3,4})` inserts only `{4}` and `{3,4}` (`{3}` is already there). -/
theorem add34 : inv σ2 10 [c 20, i 3, i 4, i 4] (zK 99) = .ok σ3 [] [] ∧ cnt σ3 20 = 9 := by decide +kernel

/-- `remove({2,3})` removes its star `{2,3}`, `{1,2,3}` and nothing else. -/
theorem rem23 : inv σ3 11 [c 20, i 2, i 3, i 3] (zK 99) = .ok σ4 [] [] ∧ cnt σ4 20 = 7 ∧
    [c 20, i 1, i 2, i 3] ∉ rows σ4.F 8 ∧ [c 20, i 2, i 2, i 2] ∈ rows σ4.F 8 := by decide +kernel

theorem new2 : inv σ4 9 [] (zK 21) = .ok σ5 [(0, [], 21)] [[[c 21]]] := by decide +kernel
theorem add5 : inv σ5 10 [c 21, i 5, i 5, i 5] (zK 99) = .ok σ6 [] [] := by decide +kernel

/-- `union(20, 21)` is a new complex `22` with 7 + 1 simplices; the operands are unchanged. -/
theorem union_ok : inv σ6 12 [c 20, c 21] (zK 22) = .ok σ7 [(0, [], 22)] [[[c 22]]] ∧ cnt σ7 22 = 8 ∧
    cnt σ7 20 = 7 := by decide +kernel

/-! ## Failures -/

theorem add_absent : inv σ7 10 [c 5, i 1, i 1, i 1] (zK 99) = .fail (lbl "absent") := by decide +kernel
theorem remove_absent : inv σ7 11 [c 20, i 1, i 2, i 3] (zK 99) = .fail (lbl "absent") := by decide +kernel
theorem add_malformed : inv σ7 10 [c 20, i 1, i 2] (zK 99) = .malformed := by decide +kernel

/-! ## Observers (`dec := nest_set(1,2,3)` over `(simplex, vertex)` rows; here the simplex tuples) -/

def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ (Query.ren (substF [(CX, 7), (SIMP, 8)]) q) (progS σ.F [7, 8]) (obsParams args)

/-- `faces(c; s)`: the simplices of `c` contained in `s` -/
def qFaces : Query := ⟨[(1, .int), (2, .int), (3, .int)], [vr 1, vr 2, vr 3],
  .conj (faceOf 1 2 3 (ar 1) (ar 2) (ar 3)) (simp (ar 0) (vr 1) (vr 2) (vr 3))⟩
/-- `cofaces(c; s)`: the star -/
def qCofaces : Query := ⟨[(1, .int), (2, .int), (3, .int)], [vr 1, vr 2, vr 3], star (ar 0) 1 2 3 (ar 1) (ar 2) (ar 3)⟩
/-- `link(c; s)`: `t ∈ K`, `t ∩ s = ∅`, `t ∪ s ∈ K` (via a coface `U` with `vs(t) = vs(U) \ s`) -/
def qLink : Query := ⟨[(1, .int), (2, .int), (3, .int)], [vr 1, vr 2, vr 3],
  .ex 4 .int (.ex 5 .int (.ex 6 .int (conjs [star (ar 0) 4 5 6 (ar 1) (ar 2) (ar 3), simp (ar 0) (vr 1) (vr 2) (vr 3),
    .neg (mem3 (vr 1) (ar 1) (ar 2) (ar 3)), .neg (mem3 (vr 2) (ar 1) (ar 2) (ar 3)), .neg (mem3 (vr 3) (ar 1) (ar 2) (ar 3)),
    mem3 (vr 1) (vr 4) (vr 5) (vr 6), mem3 (vr 2) (vr 4) (vr 5) (vr 6), mem3 (vr 3) (vr 4) (vr 5) (vr 6),
    disjs [mem3 (vr 4) (ar 1) (ar 2) (ar 3), mem3 (vr 4) (vr 1) (vr 2) (vr 3)],
    disjs [mem3 (vr 5) (ar 1) (ar 2) (ar 3), mem3 (vr 5) (vr 1) (vr 2) (vr 3)],
    disjs [mem3 (vr 6) (ar 1) (ar 2) (ar 3), mem3 (vr 6) (vr 1) (vr 2) (vr 3)]])))⟩

def setEqL (a b : List (List Val)) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

theorem faces_obs : setEqL (obs qFaces σ2 [c 20, i 1, i 2, i 2])
    [[i 1, i 1, i 1], [i 2, i 2, i 2], [i 1, i 2, i 2]] = true := by decide +kernel

theorem cofaces_obs : setEqL (obs qCofaces σ3 [c 20, i 3, i 3, i 3])
    [[i 3, i 3, i 3], [i 1, i 3, i 3], [i 2, i 3, i 3], [i 3, i 4, i 4], [i 1, i 2, i 3]] = true := by decide +kernel

/-- `link({1})` in the complex `{123} ∪ {34}` (all faces): `{2}, {3}, {2,3}`. -/
theorem link_obs : setEqL (obs qLink σ3 [c 20, i 1, i 1, i 1])
    [[i 2, i 2, i 2], [i 3, i 3, i 3], [i 2, i 3, i 3]] = true := by decide +kernel

/-! ## Euler characteristic by certificate -/

def wE (e o : Int) : List (Nat × List Val) := [(0, [.int e, .int o])]

/-- on `σ3` (`{123}` and `{34}`): 4 vertices + 1 triangle even, 4 edges odd: `χ = 1` -/
theorem euler_ok : invoke L0E σ3 2 13 [c 20] (wE 5 4) (zK 99) = .ok σ3 [] [[[i 1]]] := by decide +kernel

theorem euler_bad : invoke L0E σ3 2 13 [c 20] (wE 6 5) (zK 99) = .fail (lbl "badCert") := by decide +kernel

/-! ## Downward closure (Inv_S), as an L₀ sentence, on every state of the run -/

def closed : Formula :=
  .neg (.ex 120 .ident (.ex 121 .int (.ex 122 .int (.ex 123 .int (.conj
    (simp (vr 120) (vr 121) (vr 122) (vr 123))
    (.ex 124 .int (.ex 125 .int (.ex 126 .int (.conj
      (faceOf 124 125 126 (vr 121) (vr 122) (vr 123)) (.neg (simp (vr 120) (vr 124) (vr 125) (vr 126))))))))))))

def holdsK (φ : Formula) (σ : St) : Bool :=
  L0E.eval (Formula.ren (substF [(CX, 7), (SIMP, 8)]) φ) (progS σ.F [7, 8]) (obsParams [])

theorem closed_run : [σ1, σ2, σ3, σ4, σ5, σ6, σ7].all (holdsK closed) = true := by decide +kernel
theorem closed_nonvacuous : holdsK closed ⟨σ7.F ++ [.user 8 [c 20, i 7, i 8, i 8]], σ7.alloc⟩ = false := by
  decide +kernel

theorem final_reachable : Quintessence.C49.ReachableL L0E σ7 :=
  .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) (.mc pK _ _ install_ok))
    (.inv 2 9 _ [] (zK 20) _ _ new1)) (.inv 2 10 _ [] (zK 99) _ _ add123.1)) (.inv 2 10 _ [] (zK 99) _ _ add34.1))
    (.inv 2 11 _ [] (zK 99) _ _ rem23.1)) (.inv 2 9 _ [] (zK 21) _ _ new2)) (.inv 2 10 _ [] (zK 99) _ _ add5))
    (.inv 2 12 _ [] (zK 22) _ _ union_ok.1)

end Quintessence.Validation.C4
