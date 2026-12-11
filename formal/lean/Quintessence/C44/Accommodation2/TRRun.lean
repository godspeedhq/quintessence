import Quintessence.C44.Accommodation2.TRDefs

/-!
# `K_tr` on concrete runs of Model-C4.4 (F-015, feasibility of MC-T24)

Status: **Check** (closed terms, `rfl`/`decide`), on the real core (`metaCommitR`,
`invoke L0`), with the mint list `M7 = [7, …, 21]` and the root minted as `30`:

* `tr_install`: the installation batch `batchTR` commits (FS-5.2 static checks,
  including distinct `Dl`/`In` keys, and the installation check of the seven state
  constraints and `T_root` on empty heads), with the resolved batch `opsTR 7 … 21`
  and post-state `σ0tr 7 … 21`;
* `tr_init7`: `κ₂ = invoke(init)` is admitted (it passes `T_root` and the seven state
  constraints), writing `Node(30, "")`, `Root(30)`;
* `tr_init_again`: a second `init` is vetoed by `T_root` (guard `g_root = 15`);
* `tr_runs` (in `TRCheck`): `insertChild` (with sibling shift), `move` (to another parent; within
  one parent; a whole subtree), `deleteLeaf` (with sibling shift), each agreeing with
  §3.4's `attach`/`detach` (`attachL`/`detachL`) as a set, and every §3.4 failure label
  in priority order (`absent` on a head Ident, `badPos` on `detach_s(x)`, `cycle`,
  `isRoot`, `notLeaf`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-- The facts written by the installation batch (in commit order). -/
def FKtr (n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat) : List FactL :=
  [.rel n pK .frozen [.ident, .str], .rel r pK .frozen [.ident], .rel c pK .frozen [.ident, .int, .ident],
   .op oI pK (codeInit n r), .op oS pK (codeIns n c), .op oD pK (codeDel n r c), .op oM pK (codeMv n r c),
   .seal n oI, .seal r oI, .seal n oS, .seal c oS, .seal n oD, .seal c oD, .seal c oM,
   .guard g1 pK SELF (I1 .post n r c), .guard gR pK SELF (TRoot r),
   .guard g3 pK SELF (I3 .post n r c), .guard g4 pK SELF (I4 .post n r c),
   .guard g5 pK SELF (I5 .post n r c), .guard g6 pK SELF (I6 .post n r c),
   .guard g7 pK SELF (I7 .post n r c), .guard g8 pK SELF (I8 .post n r c)]

def σ0tr (n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat) : St :=
  ⟨FKtr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8, genesisIds ++ [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8]⟩

/-- After `κ₂ = invoke(init)` with the root `z`. -/
def σ1tr (n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 z : Nat) : St :=
  ⟨FKtr n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 ++ [.user n [.id z, .str []], .user r [.id z]],
   genesisIds ++ [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8] ++ [z]⟩

def M7 : List Nat := List.range' 7 15

theorem rg_cons {prev : List (List Nat)} {i : Nat} {op : MetaOpR} {ops : List MetaOpR} {M : List Nat}
    {op' : MetaOp Formula Query} {l : List (MetaOp Formula Query)}
    (h1 : resolveOneR prev (M.take op.nMints) op = some op')
    (h2 : resolveGoR (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) = .ok l) :
    resolveGoR prev i (op :: ops) M = .ok (op' :: l) := by
  simp only [resolveGoR, h1, h2]
theorem rg_cons' {prev prev' : List (List Nat)} {i : Nat} {op : MetaOpR} {ops : List MetaOpR} {M mine rest : List Nat}
    {op' : MetaOp Formula Query} {l : List (MetaOp Formula Query)}
    (hm : M.take op.nMints = mine) (hd : M.drop op.nMints = rest) (hp : prev ++ [mine] = prev')
    (h1 : resolveOneR prev mine op = some op')
    (h2 : resolveGoR prev' (i + 1) ops rest = .ok l) :
    resolveGoR prev i (op :: ops) M = .ok (op' :: l) := by
  subst hm hd hp; exact rg_cons h1 h2

theorem resolve_batchTR (n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat) :
    resolveR batchTR [n, r, c, oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8] =
      .ok (opsTR n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := by
  unfold resolveR batchTR opsTR
  refine rg_cons' (mine := [n, r, c]) (rest := [oI, oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [oI]) (rest := [oS, oD, oM, g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [oS]) (rest := [oD, oM, g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [oD]) (rest := [oM, g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [oM]) (rest := [g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := []) (rest := [g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], []]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := []) (rest := [g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], []]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := []) (rest := [g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], []]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := []) (rest := [g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], []]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := []) (rest := [g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], []]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := []) (rest := [g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], []]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := []) (rest := [g1, gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], []]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [g1]) (rest := [gR, g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], [], [g1]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [gR]) (rest := [g3, g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], [], [g1], [gR]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [g3]) (rest := [g4, g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], [], [g1], [gR], [g3]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [g4]) (rest := [g5, g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], [], [g1], [gR], [g3], [g4]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [g5]) (rest := [g6, g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], [], [g1], [gR], [g3], [g4], [g5]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [g6]) (rest := [g7, g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], [], [g1], [gR], [g3], [g4], [g5], [g6]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [g7]) (rest := [g8]) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], [], [g1], [gR], [g3], [g4], [g5], [g6], [g7]]) rfl rfl rfl rfl ?_
  refine rg_cons' (mine := [g8]) (rest := []) (prev' := [[n, r, c], [oI], [oS], [oD], [oM], [], [], [], [], [], [], [], [g1], [gR], [g3], [g4], [g5], [g6], [g7], [g8]]) rfl rfl rfl rfl ?_
  rfl

def isOkM : MRes Formula Query → Bool
  | .ok _ _ => true
  | _ => false

def stOfM : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis

theorem tr_install7 :
    metaCommit L0 genesis pK (opsTR 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) =
      .ok (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) M7 := by
  have h1 : isOkM (metaCommit L0 genesis pK (opsTR 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21)) = true := by decide
  have h2 : stOfM (metaCommit L0 genesis pK (opsTR 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21)) =
      σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 := by decide
  generalize hr : metaCommit L0 genesis pK (opsTR 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) = r at h1 h2
  cases r with
  | ok σ M =>
    obtain ⟨_, _, _, hM, _⟩ := metaCommit_ok hr
    simp only [stOfM] at h2
    subst h2; rw [hM]; rfl
  | _ => cases h1

/-- **The installation batch commits** (Model-C4.4, `metaCommitR`). -/
theorem tr_install : metaCommitR genesis pK batchTR M7 = .ok (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) M7 := by
  unfold metaCommitR
  rw [show admissibleMR genesis batchTR M7 = true by decide]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show M7 = [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] from rfl, resolve_batchTR]
  exact tr_install7

def zf0 (z : Nat) : Nat × List Val → Nat := fun _ => z

theorem tr_init7 :
    invoke L0 (σ0tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) pK 10 [] [] (zf0 22) =
      .ok (σ1tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22) [(0, [], 22)] [] := by decide

def isVeto : Res Formula Query → Bool
  | .veto _ _ => true
  | _ => false

/-- A second `init` is vetoed (by `T_root`). -/
theorem tr_init_again :
    invoke L0 (σ1tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22) 2 10 [] [] (zf0 23) = .veto [] [15] := by decide

end Quintessence.C44.AccTR
