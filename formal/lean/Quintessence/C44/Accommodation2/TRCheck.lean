import Quintessence.C44.Accommodation2.TRRun

/-!
# `K_tr`: concrete runs of `insertChild`/`deleteLeaf`/`move` (F-015)

Status: **Check** (closed terms, `decide`) on the real Model-C4.4 core, from the
post-`init` state `t0 = σ1tr 7 … 21 22`; post-states are compared with §3.4's
`attach`/`detach` (`attachL`/`detachL`) as sets.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-! ## Concrete runs (principal 2) -/

def stOfR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

def runI (σ : St) (o : Nat) (args : List Val) (z : Nat) : Res Formula Query := invoke L0 σ 2 o args [] (zf0 z)

def t0 : St := σ1tr 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22
def t1 : St := stOfR (runI t0 11 [.id 22, .int 0, .str [97]] 23)
def t2 : St := stOfR (runI t1 11 [.id 22, .int 0, .str [98]] 24)
def t3 : St := stOfR (runI t2 11 [.id 24, .int 0, .str [99]] 25)

def isOkB : Res Formula Query → Bool
  | .ok _ _ _ => true
  | _ => false

def seteqB (a b : List (List Val)) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- Core post-state of `Child` equals §3.4's outcome (as a set). -/
def agreesMove (σ : St) (x p : Nat) (i : Int) : Bool :=
  isOkB (runI σ 13 [.id x, .id p, .int i] 0) &&
  seteqB (rows (stOfR (runI σ 13 [.id x, .id p, .int i] 0)).F 9) (attachL (detachL (rows σ.F 9) x) x p i)

def agreesIns (σ : St) (p : Nat) (i : Int) (l : Str) (z : Nat) : Bool :=
  isOkB (runI σ 11 [.id p, .int i, .str l] z) &&
  seteqB (rows (stOfR (runI σ 11 [.id p, .int i, .str l] z)).F 9) (attachL (rows σ.F 9) z p i)

def agreesDel (σ : St) (x : Nat) : Bool :=
  isOkB (runI σ 12 [.id x] 0) &&
  seteqB (rows (stOfR (runI σ 12 [.id x] 0)).F 9) (detachL (rows σ.F 9) x)

theorem tr_runs :
    -- insertChild, with the sibling shift
    agreesIns t0 22 0 [97] 23 = true ∧ agreesIns t1 22 0 [98] 24 = true ∧ agreesIns t2 24 0 [99] 25 = true ∧
    runI t3 11 [.id 22, .int 3, .str [99]] 26 = .fail badPosL ∧
    runI t3 11 [.id 7, .int 0, .str [99]] 26 = .fail absentL ∧
    -- move: to another parent, within one parent, a subtree
    agreesMove t3 25 22 1 = true ∧ agreesMove t3 23 22 0 = true ∧ agreesMove t3 24 23 0 = true ∧
    runI t3 13 [.id 23, .id 22, .int 2] 0 = .fail badPosL ∧
    runI t3 13 [.id 24, .id 25, .int 0] 0 = .fail cycleL ∧
    runI t3 13 [.id 24, .id 24, .int 0] 0 = .fail cycleL ∧
    runI t3 13 [.id 22, .id 24, .int 0] 0 = .fail isRootL ∧
    runI t3 13 [.id 7, .id 22, .int 0] 0 = .fail absentL ∧
    -- deleteLeaf
    runI t3 12 [.id 24] 0 = .fail notLeafL ∧ runI t3 12 [.id 22] 0 = .fail isRootL ∧
    agreesDel t3 25 = true ∧ agreesDel (stOfR (runI t3 12 [.id 25] 0)) 24 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Quintessence.C44.AccTR
