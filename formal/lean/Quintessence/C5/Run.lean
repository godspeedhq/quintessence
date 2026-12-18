import Quintessence.C5.Core

/-!
# A concrete C-5 run: `Seq(Str)` argument, LET-CAT with `++`, a separate shape guard (E-7)

Status: **Machine-checked** by kernel evaluation (`rfl`), for the stand-in hash
`Hs v := (v ++ 0³²).take 32` and zero formula cost (E₅ not ported). Spec: C-5.4 Δ4, Δ5 (M-in,
domain guards), Δ9 (let prefix, LET-CAT), §3.5 E-7.

The run:
1. principal 1 registers `log(Str)` (head 7) — commit A;
2. principal 1 installs program 8 with `Asig = [Rel(Int, Str)]` (= `Asig(in(Seq(Str)))`), the
   separate domain guard `WF_Seq` (label `"shape"`), and the insertion query
   `{y : [y := CAT_{p:int, x:str; p}[x ++ "," : ARG_0(p, x)]] ⊤}` into `log`, and seals
   `log` to 8 — commit B (placeholder for the program Ident);
3. principal 2 invokes 8 with `in(seq ["ab", "cd"]) = {(1,"ab"), (2,"cd")}`: **ok**, and the new
   fact is `log("ab,cd,")` (CAT orders by the `Int` key);
4. the observer reads `log` and sees `"ab,cd,"`;
5. a malformed argument `{(1,"ab"), (1,"cd")}` (not `in` of any sequence) and a gapped one
   `{(1,"ab"), (3,"cd")}` both stop at step 5 with `fail "shape"`; the core itself does not
   check shape (step 2 accepts both).

E-7 (`e7_*`): a domain sentence conjoined with another formula is **not** the same guard:
`δ := ¬∃x:int. ¬ARG_0(x)` holds alone on `{(1)}`, but `δ ∧ 7 = 7` is false (the constant `7`
enters the active domain). Domain guards are therefore separate guards (Δ5).
-/

set_option maxRecDepth 100000

namespace Quintessence.C5.Run

open Quintessence.C43 (Val Srt Str Ref PH)

abbrev St := State Formula Query

/-- Stand-in for `H` (Fix 54 is a parameter; nothing here depends on the choice). -/
def Hs (v : Str) : Str := (v ++ List.replicate 32 0).take 32

def Lr : Logic5 Formula Query := L5 Hs (fun _ _ _ => 0)

def sAB : Str := [97, 98]
def sCD : Str := [99, 100]
def sComma : Str := [44]
def sABCD : Str := [97, 98, 44, 99, 100, 44]
def lShape : Str := [115, 104, 97, 112, 101]

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)

/-- `WF_Seq` for `ARG_0 : Rel(Int, Str)`:
`[n := Σ_{p,x}[1 : ARG_0(p,x)]] (¬∃p x. ARG_0(p,x) ∧ ¬(1 ≤ p ≤ n)) ∧
 (¬∃p x x′. ARG_0(p,x) ∧ ARG_0(p,x′) ∧ x ≠ x′)` (variables: p = 0, x = 1, n = 2, x′ = 3). -/
def wfSeq : Formula :=
  .letSum 2 [(0, .int), (1, .str)] (.const (.int 1)) (.argRel 0 [.var 0, .var 1])
    (.conj
      (.neg (.ex 0 .int (.ex 1 .str (.conj (.argRel 0 [.var 0, .var 1])
        (.neg (.conj (le (.const (.int 1)) (.var 0)) (le (.var 0) (.var 2))))))))
      (.neg (.ex 0 .int (.ex 1 .str (.ex 3 .str (.conj (.argRel 0 [.var 0, .var 1])
        (.conj (.argRel 0 [.var 0, .var 3]) (.neg (.eq (.var 1) (.var 3))))))))))

/-- `{y : [y := CAT_{p:int, x:str; p}[x ++ "," : ARG_0(p, x)]] ⊤}` (y = 10). -/
def qLog : Query :=
  ⟨[], [.var 10],
    .letCat 10 [(0, .int), (1, .str)] (.var 0) (.cat (.var 1) (.const (.str sComma)))
      (.argRel 0 [.var 0, .var 1]) tt⟩

def code8 : Code Formula Query :=
  { Asig := [asigOf (.seq [.str])], W := [7], Rd := [7], Wsig := [], β := (0, 0, 0),
    G := [(lShape, wfSeq)], N := [], Dl := [], In := [(7, qLog)], Out := [] }

def commitA : List (MetaOpP Formula Query) := [.register [[.str]] .owner]
def commitB : List (MetaOpP Formula Query) := [.installOp code8, .seal (.lit 7) (.ph 0 0)]

def σ0 : St := ⟨[.rel 7 1 .owner [.str]], [0, 1, 2, 3, 4, 5, 6, 7]⟩
def F1 : List (Fact Formula Query) := [.rel 7 1 .owner [.str], .op 8 1 code8, .seal 7 8]
def σ1 : St := ⟨F1, [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩
def σ2 : St := ⟨F1 ++ [.user 7 [.str sABCD]], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩

def zf : Nat × List Val → Nat := fun _ => 100

/-- The honest argument: `in(seq ["ab", "cd"])`. -/
def argOK : CVal := .seq [[.str sAB], [.str sCD]]

theorem argOK_in : inC argOK = .rel [[.int 1, .str sAB], [.int 2, .str sCD]] := rfl

theorem run_commitA : metaCommitP Lr (genesis : St) 1 commitA [7] = .ok σ0 [7] := rfl
theorem run_commitB : metaCommitP Lr σ0 1 commitB [8] = .ok σ1 [8] := rfl

/-- **The concrete run**: invoking 8 with `in(seq ["ab","cd"])` inserts `log("ab,cd,")`. -/
theorem run_invoke : invoke Lr σ1 2 8 [inC argOK] [] zf = .ok σ2 [] [] := rfl

/-- The observer sees the concatenation. -/
theorem run_observe :
    observe Lr σ2 [7] ⟨[(0, .str)], [.var 0], .rel (.pre 7) [.var 0]⟩ [] = [[.str sABCD]] := rfl

theorem run_reachable : Reachable Lr σ2 :=
  .tail (.tail (.tail (.refl _) (.mc 1 commitA [7] run_commitA)) (.mc 1 commitB [8] run_commitB))
    (.inv 2 8 [inC argOK] [] zf [] [] run_invoke)

/-- A malformed `Rel(Int, Str)` value (two entries at position 1) passes FS-7 step 2 — the
core does not check shape [Fix 47] — and is stopped by the shape guard. -/
theorem run_dup_shape :
    wellShaped code8 [.rel [[.int 1, .str sAB], [.int 1, .str sCD]]] [] = true ∧
    invoke Lr σ1 2 8 [.rel [[.int 1, .str sAB], [.int 1, .str sCD]]] [] zf = .fail lShape :=
  ⟨rfl, rfl⟩

/-- A gapped position set `{1, 3}` is stopped by the shape guard. -/
theorem run_gap_shape :
    invoke Lr σ1 2 8 [.rel [[.int 1, .str sAB], [.int 3, .str sCD]]] [] zf = .fail lShape := rfl

/-- An argument of the wrong sorts is `malformed` at step 2. -/
theorem run_sort_malformed :
    invoke Lr σ1 2 8 [.rel [[.str sAB, .str sCD]]] [] zf = .malformed := rfl

/-! ## E-7: a domain sentence must be its own guard -/

/-- `δ := ¬∃x:int. ¬ARG_0(x)` ("every Int is in the argument", active-domain reading). -/
def δ7 : Formula := .neg (.ex 0 .int (.neg (.argRel 0 [.var 0])))
def φ7 : Formula := .eq (.const (.int 7)) (.const (.int 7))
def P7 : Params := ⟨[.rel [[.int 1]]], [], [], .prin 0, none⟩

theorem e7_alone : eval Hs δ7 (fun _ => []) P7 = true ∧ eval Hs φ7 (fun _ => []) P7 = true := ⟨rfl, rfl⟩

/-- Conjoined, the constant `7` enlarges the domain and `δ` fails. -/
theorem e7_conj : eval Hs (.conj δ7 φ7) (fun _ => []) P7 = false := rfl

end Quintessence.C5.Run
