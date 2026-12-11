import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D, challenge C8 (rational trees with bisimulation equality): `K_rat` on the L0E machine

Status: **Machine-checked concrete run** (closed terms, `decide`/`rfl`; no `sorry`, `admit`,
`axiom` or `native_decide`). This file is validation evidence for C-4.12 v1
(`foundations/frozen/C-4.12-v1/C-4.12.md`); it adds nothing to the frozen core and imports only
the frozen machine `C412.L0E` and the logic-parameterised meta-commit `C49.metaCommitRL`.

The template is the one of `validation/results/round1/C8.md`, restricted to the ranked signature
`Σ = {f/1}` (unary `f`) plus variables, which is enough for obligation 6 of C8.

Heads (one MO1, frozen): `Lab(t: Ident, f: Str)` = 7, `Var(t: Ident, x: Str)` = 8,
`Succ(t: Ident, i: Int, u: Ident)` = 9. Programs: `var` = 10, `node_f` = 11, `fix` = 12.

The store is kept **minimal** (no two distinct nodes bisimilar), so a node Ident *is* a tree value:
* `node_f(t)` hash-conses (`¬∃u. Lab(u,"f") ∧ Succ(u,0,t)` decides whether to mint);
* `fix(x, t)` builds the "virtual copy" of the graph below `t` with every edge into the `x`-leaf
  redirected to the copy of `t`, computes non-bisimilarity between copies and store nodes with
  an **IFP** (`NBS`; store–store pairs are non-bisimilar iff distinct, by minimality), and between
  copies (`NBC`); copies bisimilar to a store node are mapped to it, the others get one fresh node
  per class, the class representatives being chosen by the client's witness and **verified** by
  the guards `reps`, `cover`, `distinct`.

What is checked here (`c8_run`):
1. the installation meta-commit is admitted from `σ_g` on L0E;
2. `var("x")` = 13; `node_f(13)` = 14 (`f(x)`); `fix("x", 14)` mints 15 with `Succ(15,0,15)`
   (the 1-cycle `f^ω`); `node_f(15)` returns **15** (hash-consing through a cycle, no mint);
   `node_f(14)` = 16 (`f(f(x))`); `fix("x", 16)` returns **15** and changes nothing —
   **the 2-fold unrolling and the 1-cycle are the same value** (C8 obligation 6);
3. observers on the final state: `equal(15, ·)` is Ident equality; `label(15) = {"f"}`,
   `child(15, 0) = {15}`;
4. failure semantics: `fix("x", 13)` (the bare variable) fails `unguarded`; a forged witness is
   rejected by the guards (`reps` for a non-representative, `cover` for a missing class).
5. every state of the run is L0E-reachable (`c8_reachable`).

Not checked here: A0–A5 for all K-reachable states (informal, see the result file), costs.
-/

namespace Quintessence.Validation.C8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Quintessence.C43
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C412 (L0E)

/-! ## Slots and syntax helpers -/

/-- slot names inside codes (replaced by the batch placeholders `#(0,0)`, `#(0,1)`, `#(0,2)`) -/
def LS : Nat := 2001
def VS : Nat := 2002
def SS : Nat := 2003

def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def imp (a b : Formula) : Formula := .disj (.neg a) b

def strF : Str := [102]   -- "f"
def strX : Str := [120]   -- "x"
def lAbsent : Str := [97, 98, 115, 101, 110, 116]                        -- "absent"
def lUnguarded : Str := [117, 110, 103, 117, 97, 114, 100, 101, 100]       -- "unguarded"
def lReps : Str := [114, 101, 112, 115]                                     -- "reps"
def lCover : Str := [99, 111, 118, 101, 114]                                -- "cover"
def lDistinct : Str := [100, 105, 115, 116, 105, 110, 99, 116]              -- "distinct"

/-- `t` is a node of the store: it has a label or is a variable leaf (uses variable `x`). -/
def ent (t : Term) (x : Nat) : Formula :=
  .disj (.ex x .str (R LS [t, v x])) (.ex x .str (R VS [t, v x]))

/-- `a` and `c` carry different labels (function symbol or variable name); variable `x`. -/
def labdiff (a c : Term) (x : Nat) : Formula :=
  .neg (.disj (.ex x .str (.conj (R LS [a, v x]) (R LS [c, v x])))
              (.ex x .str (.conj (R VS [a, v x]) (R VS [c, v x]))))

/-- Copy successor `cs(a, i, a′)`: the i-th successor of the virtual copy of `a` is the copy of
`a′`, where an edge into the `x`-leaf (`x = $1`) is redirected to the copy of `t = $2`. -/
def cs (a i a' : Term) (w : Nat) : Formula :=
  .ex w .ident (.conj (R SS [a, i, v w])
    (.disj (.conj (R VS [v w, .arg 0]) (.eq a' (.arg 1)))
           (.conj (.neg (R VS [v w, .arg 0])) (.eq a' (v w)))))

/-- `NBS(a, c)`: the copy of `a` is **not** bisimilar to the store node `c` (least fixpoint of the
complement; store–store pairs are distinct iff non-bisimilar, by the minimality invariant). -/
def NBS (a c : Term) : Formula :=
  .ifp 0 [(10, .ident), (11, .ident)]
    (.disj (labdiff (v 10) (v 11) 12)
      (.ex 13 .int (.ex 14 .ident (.ex 15 .ident
        (.conj (cs (v 10) (v 13) (v 14) 16)
          (.conj (R SS [v 11, v 13, v 15]) (.xrel 0 [v 14, v 15])))))))
    [a, c]

/-- `NBC(a, c)`: the copies of `a` and `c` are not bisimilar. -/
def NBC (a c : Term) : Formula :=
  .ifp 1 [(10, .ident), (11, .ident)]
    (.disj (labdiff (v 10) (v 11) 12)
      (.ex 13 .int (.ex 14 .ident (.ex 15 .ident
        (.conj (cs (v 10) (v 13) (v 14) 16)
          (.conj (cs (v 11) (v 13) (v 15) 17) (.xrel 1 [v 14, v 15])))))))
    [a, c]

/-- the copy of `a` is bisimilar to some store node -/
def matched (a : Term) : Formula := .ex 20 .ident (.conj (ent (v 20) 21) (.neg (NBS a (v 20))))

/-- `u` is reachable from `t = $2` (reflexively) -/
def R2 (u : Term) : Formula :=
  .disj (.eq u (.arg 1))
    (.tc [(30, .ident)] [(31, .ident)] (.ex 32 .int (R SS [v 30, v 32, v 31])) [.arg 1] [u])

/-- image of the copy of `a` in the post-store: its bisimilar store node, or the fresh node
`z_0(r)` of its class representative `r` -/
def img (a e : Term) : Formula :=
  .disj (.conj (matched a) (.neg (NBS a e)))
    (.conj (.neg (matched a)) (.ex 58 .ident (.conj (.wit 0 [v 58])
      (.conj (.neg (NBC a (v 58))) (.eq e (.mint 0 [58]))))))

/-! ## Codes -/

/-- `var(x)`: the unique variable leaf named `x` (minted if absent). -/
def codeVar : Code Formula Query :=
  { Asig := [.str], W := [VS], Rd := [VS], Wsig := [], β := (0, 0, 0), G := [],
    N := [⟨[], [], .neg (.ex 0 .ident (R VS [v 0, .arg 0]))⟩], Dl := [],
    In := [(VS, ⟨[], [.mint 0 [], .arg 0], tt⟩)],
    Out := [⟨[(0, .ident)], [v 0], R VS [v 0, .arg 0]⟩] }

/-- `node_f(t)`: hash-consed node `f(t)`. -/
def codeNodeF : Code Formula Query :=
  { Asig := [.ident], W := [LS, SS], Rd := [LS, VS, SS], Wsig := [], β := (0, 0, 0),
    G := [(lAbsent, ent (.arg 0) 0)],
    N := [⟨[], [], .neg (.ex 0 .ident (.conj (R LS [v 0, .const (.str strF)])
                                          (R SS [v 0, .const (.int 0), .arg 0])))⟩],
    Dl := [],
    In := [(LS, ⟨[], [.mint 0 [], .const (.str strF)], tt⟩),
           (SS, ⟨[], [.mint 0 [], .const (.int 0), .arg 0], tt⟩)],
    Out := [⟨[(0, .ident)], [v 0], .conj (R LS [v 0, .const (.str strF)])
                                     (R SS [v 0, .const (.int 0), .arg 0])⟩] }

def gAbsent : Formula := ent (.arg 1) 40
def gUnguarded : Formula := .neg (R VS [.arg 1, .arg 0])
def gReps : Formula := .all 41 .ident (imp (.wit 0 [v 41]) (.conj (R2 (v 41)) (.neg (matched (v 41)))))
def gCover : Formula :=
  .all 42 .ident (imp (.conj (R2 (v 42)) (.neg (matched (v 42))))
    (.ex 43 .ident (.conj (.wit 0 [v 43]) (.neg (NBC (v 42) (v 43))))))
def gDistinct : Formula :=
  .all 44 .ident (.all 45 .ident
    (imp (.conj (.wit 0 [v 44]) (.conj (.wit 0 [v 45]) (.neg (.eq (v 44) (v 45))))) (NBC (v 44) (v 45))))

/-- `fix(x, t)`: the rational tree `μx.t`, minimised against the store. -/
def codeFix : Code Formula Query :=
  { Asig := [.str, .ident], W := [LS, SS], Rd := [LS, VS, SS], Wsig := [[.ident]], β := (0, 0, 1),
    G := [(lAbsent, gAbsent), (lUnguarded, gUnguarded), (lReps, gReps), (lCover, gCover),
          (lDistinct, gDistinct)],
    N := [⟨[(50, .ident)], [v 50], .wit 0 [v 50]⟩],
    Dl := [],
    In := [(LS, ⟨[(51, .ident), (52, .str)], [.mint 0 [51], v 52],
                 .conj (.wit 0 [v 51]) (R LS [v 51, v 52])⟩),
           (SS, ⟨[(53, .ident), (54, .int), (55, .ident)], [.mint 0 [53], v 54, v 55],
                 .conj (.wit 0 [v 53]) (.ex 56 .ident (.conj (cs (v 53) (v 54) (v 56) 57) (img (v 56) (v 55))))⟩)],
    Out := [⟨[(60, .ident)], [v 60], .conj (ent (v 60) 61) (.neg (NBS (.arg 1) (v 60)))⟩] }

/-! ## Installation script (one meta-commit by `pK = 1`) -/

def pK : Nat := 1

def script : List MetaOpR :=
  [.base (.register [[.ident, .str], [.ident, .str], [.ident, .int, .ident]] .frozen),
   .installOpS codeVar [(VS, .ph 0 1)],
   .installOpS codeNodeF [(LS, .ph 0 0), (VS, .ph 0 1), (SS, .ph 0 2)],
   .installOpS codeFix [(LS, .ph 0 0), (VS, .ph 0 1), (SS, .ph 0 2)],
   .base (.seal (.ph 0 1) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)), .base (.seal (.ph 0 2) (.ph 2 0)),
   .base (.seal (.ph 0 0) (.ph 3 0)), .base (.seal (.ph 0 2) (.ph 3 0))]

def M0 : List Nat := [7, 8, 9, 10, 11, 12]

/-! ## Result projections -/

def stR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def zR : Res Formula Query → List (Nat × List Val × Nat)
  | .ok _ Z _ => Z
  | _ => []
def outR : Res Formula Query → Option (List (List (List Val)))
  | .ok _ _ o => some o
  | _ => none
def failR : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none
def mstR : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis

theorem ok_eta {r : Res Formula Query} (h : (outR r).isSome = true) : r = .ok (stR r) (zR r) ((outR r).getD []) := by
  cases r <;> simp_all [outR, stR, zR]

/-- the allocator's choice for a run step: every mint request gets `z` -/
def zc (z : Nat) : Nat × List Val → Nat := fun _ => z

/-! ## The run -/

def mc0 : MRes Formula Query := Quintessence.C49.metaCommitRL L0E genesis pK script M0
def σ0 : St := mstR mc0

theorem install_ok : mc0 = .ok σ0 M0 := rfl

/-- principal 2 (a client, not the owner) performs the run -/
def pC : Nat := 2

def r1 := invoke L0E σ0 pC 10 [.str strX] [] (zc 13)          -- var("x")
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 11 [.id 13] [] (zc 14)               -- node_f(x)
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 12 [.str strX, .id 14] [(0, [.id 14])] (zc 15)   -- fix(x, f(x))
def σ3 := stR r3
def r4 := invoke L0E σ3 pC 11 [.id 15] [] (zc 99)               -- node_f(f^ω)
def σ4 := stR r4
def r5 := invoke L0E σ4 pC 11 [.id 14] [] (zc 16)               -- node_f(f(x))
def σ5 := stR r5
def r6 := invoke L0E σ5 pC 12 [.str strX, .id 16] [] (zc 98)    -- fix(x, f(f(x)))
def σ6 := stR r6

theorem r1_out : outR r1 = some [[[.id 13]]] := by decide +kernel
theorem r2_out : outR r2 = some [[[.id 14]]] := by decide +kernel
theorem r3_out : outR r3 = some [[[.id 15]]] := by decide +kernel
/-- the 1-cycle: `Lab(15, f)` and `Succ(15, 0, 15)` were inserted -/
theorem r3_cycle : Fact.user 9 [.id 15, .int 0, .id 15] ∈ σ3.F ∧ Fact.user 7 [.id 15, .str strF] ∈ σ3.F := by
  decide +kernel
/-- hash-consing through a cycle: `f(f^ω) = f^ω`, nothing minted, nothing changed -/
theorem r4_out : outR r4 = some [[[.id 15]]] ∧ zR r4 = [] ∧ σ4 = σ3 := by decide +kernel
theorem r5_out : outR r5 = some [[[.id 16]]] := by decide +kernel
/-- **C8 obligation 6.** `fix(x, f(f(x)))` (the 2-fold unrolling) returns the 1-cycle `15`
built by `fix(x, f(x))`; nothing is minted and the store is unchanged. -/
theorem r6_same_value : outR r6 = some [[[.id 15]]] ∧ zR r6 = [] ∧ σ6.F = σ5.F := by decide +kernel

/-! ## Observers on the final state (`F|V_K`, `V_K = {7, 8, 9}`) -/

def VK : List Nat := [7, 8, 9]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

/-- `label(t) := {f : Lab(t, f)}` -/
def Qlabel : Query := ⟨[(0, .str)], [v 0], R 7 [.arg 0, v 0]⟩
/-- `child(t, i) := {u : Succ(t, i, u)}` (`∅` out of range) -/
def Qchild : Query := ⟨[(0, .ident)], [v 0], R 9 [.arg 0, .arg 1, v 0]⟩
/-- `equal(t, u)`: `bool` decoder of `{() : t = u ∧ t is a node}` -/
def Qequal : Query := ⟨[], [], .conj (.eq (.arg 0) (.arg 1)) (.ex 0 .str (R 7 [.arg 0, v 0]))⟩

theorem obs_final :
    obs Qlabel σ6 [.id 15] = [[.str strF]] ∧
    obs Qchild σ6 [.id 15, .int 0] = [[.id 15]] ∧
    obs Qchild σ6 [.id 15, .int 1] = [] ∧
    obs Qequal σ6 [.id 15, .id 15] = [[]] ∧
    obs Qequal σ6 [.id 15, .id 16] = [] := by decide +kernel

/-! ## Failure semantics -/

/-- `fix(x, x)` is unguarded and rejected -/
theorem fix_unguarded : failR (invoke L0E σ1 pC 12 [.str strX, .id 13] [] (zc 98)) = some lUnguarded := by
  decide +kernel
/-- a witness that omits the new class is rejected (`cover`) -/
theorem fix_forged_cover : failR (invoke L0E σ2 pC 12 [.str strX, .id 14] [] (zc 98)) = some lCover := by
  decide +kernel
/-- a witness naming a non-representative (the variable leaf) is rejected (`reps`) -/
theorem fix_forged_reps :
    failR (invoke L0E σ2 pC 12 [.str strX, .id 14] [(0, [.id 14]), (0, [.id 13])] (zc 98)) = some lReps := by
  decide +kernel

/-! ## Reachability on L0E -/

open Quintessence.C49 (StepL StepsL ReachableL)

theorem c8_reachable : ReachableL L0E σ6 := by
  have h0 : StepL L0E genesis σ0 := .mc pK script M0 install_ok
  have h1 : StepL L0E σ0 σ1 := .inv pC 10 _ _ _ _ _ (ok_eta (r := r1) (by rw [r1_out]; rfl))
  have h2 : StepL L0E σ1 σ2 := .inv pC 11 _ _ _ _ _ (ok_eta (r := r2) (by rw [r2_out]; rfl))
  have h3 : StepL L0E σ2 σ3 := .inv pC 12 _ _ _ _ _ (ok_eta (r := r3) (by rw [r3_out]; rfl))
  have h4 : StepL L0E σ3 σ4 := .inv pC 11 _ _ _ _ _ (ok_eta (r := r4) (by rw [r4_out.1]; rfl))
  have h5 : StepL L0E σ4 σ5 := .inv pC 11 _ _ _ _ _ (ok_eta (r := r5) (by rw [r5_out]; rfl))
  have h6 : StepL L0E σ5 σ6 := .inv pC 12 _ _ _ _ _ (ok_eta (r := r6) (by rw [r6_same_value.1]; rfl))
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) h0) h1) h2) h3) h4) h5) h6

/-- **The C8 run, collected.** -/
theorem c8_run :
    ReachableL L0E σ6 ∧ outR r3 = some [[[.id 15]]] ∧ outR r6 = some [[[.id 15]]] ∧
    obs Qchild σ6 [.id 15, .int 0] = [[.id 15]] :=
  ⟨c8_reachable, r3_out, r6_same_value.1, obs_final.2.1⟩

end Quintessence.Validation.C8
