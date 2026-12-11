import Quintessence.C412.CostCex

/-!
# Stage D, challenge C6 (ROBDD): the constructible fragment of `K_bdd` on L0E

Status: **partly machine-checked** (no `sorry`, no axioms, no `native_decide`). Installation, `init`,
`var` (incl. hash-consing), `const`, `equal`, `size` (certificate) and the failures are kernel-checked on `σ3`;
the `not` step exceeded the round's 6 GB kernel cap and was **evaluated by `#eval` only** (recorded in the
section at the end, not re-checked by this file).
Frozen foundation: `foundations/frozen/C-4.12-v1/C-4.12.md`. Write-up: `validation/results/round1/C6.md`.

What is checked here, on `L0E`:

* `install_ok`, `init_ok` — installation: frozen heads `Nv(n: Int)`, `Leaf(u: Ident, b: Bool)`,
  `Node(u: Ident, i: Int, l: Ident, h: Ident)`; programs `init`, `var`, `const`, `not`, `size`;
  own constraints **R1** (`low ≠ high`) and **R2** (unique `(var, low, high)`, i.e. the unique table)
  installed in the registration batch; then the script's invocation `init(3)` mints the two terminals.
* **hash-consing**: `var(1)` mints node `22`; a second `var(1)` mints nothing, changes nothing and
  returns `22` (`var1_again`).
* **`not` in one invocation** (`#eval` only, recorded): `not(22)` mints exactly one node `24 = (1, 1-leaf, 0-leaf)`; `not(24)` mints
  nothing and returns `22` (`notnot`): `¬¬x₁` *is* the node `x₁`. The construction keys each new node by
  the source node it negates, so no canonical choice among Idents is needed (negation is injective).
* **equality is Ident equality** (observer `equal`, `dec := bool`).
* **failure semantics**: `var(5)` with `n = 3` fails `badVar`; `not` of a non-node fails `absent`.
* **certificate pattern for numeric results** (`size`): the witness carries the claimed count, the guard
  checks it with `Σ`, the output is the witness value; a wrong certificate fails `badCert` (a label in `Λ_w`).
* `reachable_σ3` — the run up to `σ3` is `ReachableL L0E` (kernel-checked).

Not constructed here (see C6.md): `apply`, `ite`, `restrict`, `exists`, `forall` (need a canonical
choice among equivalent product pairs; argued [IA] via a data-definable order, not built), and `sat_count`
(argued not accommodated uniformly in `n`).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace Quintessence.Validation.C6

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C412 (L0E)

def NV : Nat := 1001
def LEAF : Nat := 1002
def NODE : Nat := 1003

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def a0 : Term := .arg 0
def a1 : Term := .arg 1
def vr (x : Nat) : Term := .var x
def cB (b : Bool) : Term := .const (.bool b)
def cI (n : Int) : Term := .const (.int n)
def conjs : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: φs => .conj φ (conjs φs)
def lbl (s : String) : Str := s.toUTF8.toList

def leafA (r : Ref) (u b : Term) : Formula := .rel r [u, b]
def nodeA (r : Ref) (u i l h : Term) : Formula := .rel r [u, i, l, h]
def leaf (u b : Term) : Formula := leafA (.pre LEAF) u b
def node (u i l h : Term) : Formula := nodeA (.pre NODE) u i l h

/-! ## Programs -/

/-- `init(n)` (script only): declares `n` variables and mints the two terminals, keyed by their value. -/
def codeInit : Code Formula Query :=
  { Asig := [.int], W := [NV, LEAF], Rd := [NV, LEAF], Wsig := [], β := (0, 0, 0),
    G := [(lbl "done", .neg (.ex 1 .int (.rel (.pre NV) [vr 1])))],
    N := [⟨[(2, .bool)], [vr 2], .disj (.eq (vr 2) (cB true)) (.eq (vr 2) (cB false))⟩],
    Dl := [],
    In := [(NV, ⟨[], [a0], tt⟩),
           (LEAF, ⟨[(2, .bool)], [.mint 0 [2], vr 2], .disj (.eq (vr 2) (cB true)) (.eq (vr 2) (cB false))⟩)],
    Out := [] }

/-- the node `(i, 0, 1)` for the variable term `t` -/
def varNode (u : Nat) (t : Term) : Formula :=
  .ex 3 .ident (.ex 4 .ident (conjs [leaf (vr 3) (cB false), leaf (vr 4) (cB true), node (vr u) t (vr 3) (vr 4)]))

/-- `var(i)`: hash-consed; mints only if the node `(i, 0, 1)` is absent. -/
def codeVar : Code Formula Query :=
  { Asig := [.int], W := [NODE], Rd := [NV, LEAF, NODE], Wsig := [], β := (0, 0, 0),
    G := [(lbl "badVar", .ex 1 .int (conjs [.rel (.pre NV) [vr 1], .neg (.lt a0 (cI 1)), .neg (.lt (vr 1) a0)]))],
    N := [⟨[], [], .neg (.ex 5 .ident (varNode 5 a0))⟩],
    Dl := [],
    In := [(NODE, ⟨[(3, .ident), (4, .ident)], [.mint 0 [], a0, vr 3, vr 4],
              .conj (leaf (vr 3) (cB false)) (leaf (vr 4) (cB true))⟩)],
    Out := [⟨[(5, .ident)], [vr 5], varNode 5 a0⟩] }

/-- `const(b)`: read-only (sealed on `Leaf` with no write). -/
def codeConst : Code Formula Query :=
  { Asig := [.bool], W := [LEAF], Rd := [LEAF], Wsig := [], β := (0, 0, 0), G := [], N := [], Dl := [], In := [],
    Out := [⟨[(5, .ident)], [vr 5], leaf (vr 5) a0⟩] }

/-- `isNode(t)`: `t` is a terminal or a decision node. -/
def isNode (t : Term) : Formula :=
  .disj (.ex 10 .bool (leaf t (vr 10)))
    (.ex 11 .int (.ex 12 .ident (.ex 13 .ident (node t (vr 11) (vr 12) (vr 13)))))

/-- `NegX(s, t)`: `t` is an existing node denoting `¬[[s]]` — the least fixpoint, built bottom-up. -/
def negX (s t : Term) : Formula :=
  .ifp 0 [(30, .ident), (31, .ident)]
    (.disj
      (.disj (.conj (leaf (vr 30) (cB true)) (leaf (vr 31) (cB false)))
             (.conj (leaf (vr 30) (cB false)) (leaf (vr 31) (cB true))))
      (.ex 32 .int (.ex 33 .ident (.ex 34 .ident (.ex 35 .ident (.ex 36 .ident (conjs
        [node (vr 30) (vr 32) (vr 33) (vr 34), .xrel 0 [vr 33, vr 35], .xrel 0 [vr 34, vr 36],
         node (vr 31) (vr 32) (vr 35) (vr 36)])))))))
    [s, t]

/-- the child edge `x → y` -/
def childE (x y : Nat) : Formula :=
  .disj (.ex 40 .int (.ex 41 .ident (node (vr x) (vr 40) (vr y) (vr 41))))
        (.ex 42 .int (.ex 43 .ident (node (vr x) (vr 42) (vr 43) (vr y))))

/-- `a` is reachable from `s` (including `s`). -/
def reachN (s : Term) (a : Nat) : Formula :=
  .disj (.eq (vr a) s) (.tc [(44, .ident)] [(45, .ident)] (childE 44 45) [s] [vr a])

def hasNeg (t : Term) : Formula := .ex 46 .ident (negX t (vr 46))

/-- a reachable decision node whose negation does not exist yet -/
def isNew (a : Nat) : Formula :=
  conjs [reachN a0 a, .ex 47 .int (.ex 48 .ident (.ex 49 .ident (node (vr a) (vr 47) (vr 48) (vr 49)))),
    .neg (hasNeg (vr a))]

/-- the image of child `c` under negation: the existing partner, or the node minted for `c` -/
def img (c C : Nat) : Formula :=
  .disj (negX (vr c) (vr C)) (.conj (.neg (hasNeg (vr c))) (.eq (vr C) (.mint 0 [c])))

/-- `not(u)`: one invocation; one mint per new node, keyed by the node it negates. -/
def codeNot : Code Formula Query :=
  { Asig := [.ident], W := [NODE], Rd := [LEAF, NODE], Wsig := [], β := (0, 0, 0),
    G := [(lbl "absent", isNode a0)],
    N := [⟨[(20, .ident)], [vr 20], isNew 20⟩],
    Dl := [],
    In := [(NODE, ⟨[(20, .ident), (21, .int), (24, .ident), (25, .ident)], [.mint 0 [20], vr 21, vr 24, vr 25],
      conjs [isNew 20, .ex 22 .ident (.ex 23 .ident (conjs
        [node (vr 20) (vr 21) (vr 22) (vr 23), img 22 24, img 23 25]))]⟩)],
    Out := [⟨[(26, .ident)], [vr 26], negX a0 (vr 26)⟩] }

/-- `size(u)` with a **certificate**: the witness `WIT_0(k)` claims the node count; the guard checks it
with `Σ`; the output is the witness value (which the core could not produce from the active domain). -/
def codeSize : Code Formula Query :=
  { Asig := [.ident], W := [NODE], Rd := [LEAF, NODE], Wsig := [[.int]], β := (4, 0, 1),
    G := [(lbl "absent", isNode a0),
          (lbl "badCert", .conj
            (.neg (.ex 60 .int (.ex 61 .int (conjs [.wit 0 [vr 60], .wit 0 [vr 61], .neg (.eq (vr 60) (vr 61))]))))
            (.ex 62 .int (.conj (.wit 0 [vr 62]) (.sum (vr 62) [(63, .ident)] (cI 1) (reachN a0 63)))))],
    N := [], Dl := [], In := [],
    Out := [⟨[(64, .int)], [vr 64], .wit 0 [vr 64]⟩] }

/-! ## Own constraints (T2 for R1 and R2); scope `{Node}` -/

/-- **R1**: no inserted node has `low = high`. -/
def r1 : Formula :=
  .neg (.ex 80 .ident (.ex 81 .int (.ex 82 .ident (nodeA (.ins NODE) (vr 80) (vr 81) (vr 82) (vr 82)))))

/-- **R2 (unique table)**: an inserted node's `(i, l, h)` is held by no other node after the commit. -/
def r2 : Formula :=
  .neg (.ex 83 .ident (.ex 84 .int (.ex 85 .ident (.ex 86 .ident (.ex 87 .ident (conjs
    [nodeA (.ins NODE) (vr 83) (vr 84) (vr 85) (vr 86), nodeA (.post NODE) (vr 87) (vr 84) (vr 85) (vr 86),
     .neg (.eq (vr 83) (vr 87))]))))))

/-! ## Installation -/

def sub : List (Nat × PH) := [(NV, .ph 0 0), (LEAF, .ph 0 1), (NODE, .ph 0 2)]

def script : List MetaOpR :=
  [.base (.register [[.int], [.ident, .bool], [.ident, .int, .ident, .ident]] .frozen),
   .installOpS codeInit sub, .installOpS codeVar sub, .installOpS codeConst sub, .installOpS codeNot sub,
   .installOpS codeSize sub,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0)),
   .base (.seal (.ph 0 2) (.ph 2 0)), .base (.seal (.ph 0 1) (.ph 3 0)), .base (.seal (.ph 0 2) (.ph 4 0)),
   .base (.seal (.ph 0 2) (.ph 5 0)),
   .installGuardS r1 [(NODE, .ph 0 2)] (.lit SELF), .installGuardS r2 [(NODE, .ph 0 2)] (.lit SELF)]

/-- mints: `Nv = 7, Leaf = 8, Node = 9, init = 10, var = 11, const = 12, not = 13, size = 14,
c_R1 = 15, c_R2 = 16`. -/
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

theorem guards_installed : Fact.guard 15 pK SELF (Formula.ren (substF [(NODE, 9)]) r1) ∈ σ0.F ∧
    Fact.guard 16 pK SELF (Formula.ren (substF [(NODE, 9)]) r2) ∈ σ0.F := by decide +kernel

/-- allocator choices: terminals `20` (false) and `21` (true); later mints as given per step -/
def zInit : Nat × List Val → Nat := fun e => if e.2 = [.bool true] then 21 else 20
def zK (k : Nat) : Nat × List Val → Nat := fun _ => k

def σ1 : St := resSt (invoke L0E σ0 pK 10 [.int 3] [] zInit)
/-- the script's second commit: `init(3)` by `p_K`. -/
theorem init_ok : invoke L0E σ0 pK 10 [.int 3] [] zInit = .ok σ1 [(0, [.bool true], 21), (0, [.bool false], 20)] [] := by
  decide +kernel

theorem init_once : invoke L0E σ1 pK 10 [.int 3] [] zInit = .fail (lbl "done") := by decide +kernel

/-! ## The run (principal 2) -/

def id' (n : Nat) : Val := .id n
def inv (σ : St) (o : Nat) (args : List Val) (z : Nat × List Val → Nat) : Res Formula Query :=
  invoke L0E σ 2 o args [] z

def σ2 : St := resSt (inv σ1 11 [.int 1] (zK 22))
def σ3 : St := resSt (inv σ2 11 [.int 2] (zK 23))
def σ4 : St := resSt (inv σ3 13 [id' 22] (zK 24))

theorem var1 : inv σ1 11 [.int 1] (zK 22) = .ok σ2 [(0, [], 22)] [[[id' 22]]] := by decide +kernel

/-- **Hash-consing**: `var(1)` again mints nothing, leaves the state as it is, and returns the same node. -/
theorem var1_again : inv σ2 11 [.int 1] (zK 99) = .ok σ2 [] [[[id' 22]]] := by decide +kernel

theorem var2 : inv σ2 11 [.int 2] (zK 23) = .ok σ3 [(0, [], 23)] [[[id' 23]]] := by decide +kernel

theorem var_bad : inv σ3 11 [.int 5] (zK 99) = .fail (lbl "badVar") := by decide +kernel

/-! ## Kernel-checked facts on `σ3` (before `not`) -/

theorem not_absent : inv σ3 13 [.int 7] (zK 99) = .malformed ∧ inv σ3 13 [id' 7] (zK 99) = .fail (lbl "absent") := by
  decide +kernel

/-- `const(true)` returns the unique true terminal. -/
theorem const_true : inv σ3 12 [.bool true] (zK 99) = .ok σ3 [] [[[id' 21]]] := by decide +kernel

/-! ## Equality by identity (observer `equal`, `Q := {() : $0 = $1}`, `dec := bool`) -/

def qEqual : Query := ⟨[], [], .eq a0 a1⟩
def equalObs (σ : St) (u v : Nat) : Bool :=
  !(L0E.evalQ qEqual (progS σ.F [7, 8, 9]) (obsParams [id' u, id' v])).isEmpty

theorem equal_obs : equalObs σ3 22 22 = true ∧ equalObs σ3 22 23 = false := by decide +kernel

/-! ## Certificate pattern: `size(u)` -/

def wSize (k : Int) : List (Nat × List Val) := [(0, [.int k])]

/-- `size(x₁) = 3` (node, two terminals): the honest certificate is accepted and returned. -/
theorem size_ok : invoke L0E σ3 2 14 [id' 22] (wSize 3) (zK 99) = .ok σ3 [] [[[.int 3]]] := by decide +kernel

/-- a wrong certificate is rejected (`badCert ∈ Λ_w`), so the output cannot be forged. -/
theorem size_bad : invoke L0E σ3 2 14 [id' 22] (wSize 4) (zK 99) = .fail (lbl "badCert") ∧
    invoke L0E σ3 2 14 [id' 22] (wSize 3 ++ wSize 4) (zK 99) = .fail (lbl "badCert") := by decide +kernel

/-! ## Reachability -/

/-- the run up to `σ3` (installation, `init`, `var 1`, `var 2`) is reachable on the faithful machine. -/
theorem reachable_σ3 : Quintessence.C49.ReachableL L0E σ3 :=
  .tail (.tail (.tail (.tail (.refl _) (.mc pK _ _ install_ok)) (.inv pK 10 _ [] zInit _ _ init_ok))
    (.inv 2 11 _ [] (zK 22) _ _ var1)) (.inv 2 11 _ [] (zK 23) _ _ var2)

/-! ## `not` in one invocation: **evaluated by `#eval` only, not checked in this file**

A kernel `decide` of the step `not(22)` (an IFP over the node graph) exceeded the round's 6 GB cap
(`lean -M6144`: `decide` failed to reduce at ~6.4 GB). Compiled evaluation succeeds but is slow: E₀'s
naive IFP made one `#eval` run of the `not` facts take ~40 minutes (peak < 1.2 GB), too long for
a per-file check. The facts below were evaluated once with `#eval` in a scratch copy of this file
(round 1, Stage D). Each line was observed to give the stated value. They are **not** kernel proofs,
and they are not re-checked when this file is compiled.

```
#eval inv σ3 13 [id' 22] (zK 24)
  -- ok, Z = [(0, [id 22], 24)], outs = [[[id 24]]], new fact Node(24, 1, id 21, id 20)
  --   (one mint, keyed by the negated node 22; children: true-leaf 21 low, false-leaf 20 high)
#eval inv σ4 13 [id' 24] (zK 99)
  -- ok, Z = [], outs = [[[id 22]]], state unchanged   (¬¬x₁ is the node x₁ itself)
#eval (inv σ4 13 [.int 7] (zK 99), inv σ4 13 [id' 7] (zK 99))   -- (malformed, fail "absent")
#eval inv σ4 12 [.bool true] (zK 99)                         -- ok, outs = [[[id 21]]]
#eval (equalObs σ4 22 22, equalObs σ4 22 24)                 -- (true, false)
#eval invoke L0E σ4 2 14 [id' 22] (wSize 3) (zK 99)          -- ok, outs = [[[int 3]]]
#eval invoke L0E σ4 2 14 [id' 22] (wSize 4) (zK 99)          -- fail "badCert"
```
-/

end Quintessence.Validation.C6
