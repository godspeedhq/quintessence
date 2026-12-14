import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D round 2, blind invention B2-5 (glued authority regions): joint custody probe on L0E

Status: **concrete runs on L0E** (kernel-checked unless stated). This file is a **probe**, not a
faithful template: it tests what the frozen spec's authority mechanisms (owner heads, seals,
grants, guards under grants, the `principal` term) can and cannot express of joint custody.
Result file: `validation/results/round2/PB2-5.md`. No `sorry`, `admit`, `axiom` or `native_decide`.

Set-up (the invention's small model): keys `x, y, z`; region 1 = `{x, y}` owned by Alice (principal
2) with `φ₁ : x + y ≤ 10`; region 2 = `{y, z}` owned by Bob (principal 3) with `φ₂ = true`.
`p_K` = principal 1; Carol = principal 4 owns nothing.

Template heads (frozen, registered by `p_K`; real Ident `7 + i`):
* 0 `SEC(i, k, x)`; 1 `REG(i, k)`; 2 `OWN(i, q)`; 3 `BND(i, c)` (`φ_i : Σ s_i ≤ c`);
* 4 `SUM(i, t)` (maintained sum of section `i`); 5 `APP(q, k, x)` (approvals).
Programs: `init` 13 (script only), `txn(k, x, s₁, s₂)` 14 (the consent set `S = {s₁, s₂}` is **data**),
`approve(k, x)` 15 (inserts `APP(principal, k, x)`; the only writer of `APP` besides `txn`).
Grants (in `regc`, irrevocable, transition kind): `p_K` grants Alice (`g = 16`) and Bob (`g = 17`) a
veto over `{SEC, OWN, APP}`. After installation, Alice and Bob each install one guard under their
grant: "every inserted section value of a region I own is either written by me or consumes my
approval of exactly that value".

What the runs show:
* one commit carries exactly one authenticated principal, so a joint write to the overlap `y` by
  Alice alone, or by Bob alone, is **vetoed** by the other owner's guard (`joint_one_commit_vetoed`);
* the consent set `S` passed as data is not authority: without the guards, anyone can claim it
  (`unarmed_claim_succeeds`); with them, a false claim is vetoed (`false_claim_vetoed`);
* 2-of-2 consent **is** reachable as a protocol: prior `approve` commits by the other owner, then one
  atomic `txn` that consumes the approval; a replay for a different value is vetoed;
* the invention's own failures: `Invalid` (`2 + 9 > 10`), `Unauthorised`, `Uncovered`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

namespace Quintessence.Validation.PV5

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

/-! ## Helpers (as in `PV2/Run.lean`) -/

def resSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def isOk : Res Formula Query → Bool
  | .ok .. => true
  | _ => false
def mSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
def isOkM (r : MRes Formula Query) (M : List Nat) : Bool :=
  match r with
  | .ok _ M' => decide (M' = M)
  | _ => false

theorem ok_eta {r : Res Formula Query} (h : isOk r = true) : ∃ Z o, r = .ok (resSt r) Z o := by
  cases r <;> simp_all [isOk, resSt]

theorem reach_inv {σ : St} (hR : ReachableL L0E σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (h : isOk (invoke L0E σ p o args w zf) = true) :
    ReachableL L0E (resSt (invoke L0E σ p o args w zf)) := by
  obtain ⟨Z, outs, he⟩ := ok_eta h
  exact StepsL.tail hR (StepL.inv p o args w zf Z outs he)

theorem reach_mc {σ : St} (hR : ReachableL L0E σ) {p : Nat} {ops : List MetaOpR} {M : List Nat}
    (h : isOkM (metaCommitRL L0E σ p ops M) M = true) :
    ReachableL L0E (mSt (metaCommitRL L0E σ p ops M)) := by
  have he : metaCommitRL L0E σ p ops M = .ok (mSt (metaCommitRL L0E σ p ops M)) M := by
    revert h
    cases metaCommitRL L0E σ p ops M <;> simp [isOkM, mSt]
  exact StepsL.tail hR (StepL.mc p ops M he)

def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)
def cI (z : Int) : Term := .const (.int z)
def cP (p : Nat) : Term := .const (.prin p)
def tt : Formula := .eq (cI 0) (cI 0)
def ands : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: ψs => .conj φ (ands ψs)
def ors : List Formula → Formula
  | [] => .neg tt
  | [φ] => φ
  | φ :: ψs => .disj φ (ors ψs)
def v (x : Nat) : Term := .var x
def a0 : Term := .arg 0
def a1 : Term := .arg 1
def a2 : Term := .arg 2
def a3 : Term := .arg 3

/-! ## Principals and heads -/

def pK : Nat := 1
def alice : Nat := 2
def bob : Nat := 3
def carol : Nat := 4

def sl (i : Nat) : Nat := 3000 + i
def hd (i : Nat) : Nat := 7 + i
def iSEC := 0
def iREG := 1
def iOWN := 2
def iBND := 3
def iSUM := 4
def iAPP := 5
def allH : List Nat := (List.range 6).map sl
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre (sl h)) ts

/-! ## Codes -/

/-- `txn(k, x, s₁, s₂)`: guards `Uncovered`, `Unauthorised` (some touched region's owner is not in
`{s₁, s₂}`), `Invalid` (`t − old + x > c` for a touched bounded region); effect: every region covering
`k` gets `x`, its sum is maintained, and the matching approvals of the touched owners are consumed. -/
def codeTxn : Code Formula Query :=
  { Asig := [.str, .int, .prin, .prin], W := [sl iSEC, sl iSUM, sl iAPP], Rd := allH, Wsig := [],
    β := (0, 0, 0),
    G := [(lbl "Uncovered", .ex 0 .int (R iREG [v 0, a0])),
          (lbl "Unauthorised", .neg (.ex 0 .int (.conj (R iREG [v 0, a0])
            (.neg (.ex 1 .prin (ands [R iOWN [v 0, v 1], .disj (.eq (v 1) a2) (.eq (v 1) a3)])))))),
          (lbl "Invalid", .neg (.ex 0 .int (.ex 1 .int (ands [R iREG [v 0, a0], R iBND [v 0, v 1],
            .neg (.ex 2 .int (.ex 3 .int (ands [R iSUM [v 0, v 2], R iSEC [v 0, a0, v 3],
              .neg (.lt (v 1) (.add (.sub (v 2) (v 3)) a1))])))]))))],
    N := [],
    Dl := [(sl iSEC, ⟨[(0, .int), (1, .int)], [v 0, a0, v 1], .conj (R iREG [v 0, a0]) (R iSEC [v 0, a0, v 1])⟩),
      (sl iSUM, ⟨[(0, .int), (1, .int)], [v 0, v 1], .conj (R iREG [v 0, a0]) (R iSUM [v 0, v 1])⟩),
      (sl iAPP, ⟨[(0, .prin)], [v 0, a0, a1], .conj (R iAPP [v 0, a0, a1])
        (.ex 1 .int (.conj (R iREG [v 1, a0]) (R iOWN [v 1, v 0])))⟩)],
    In := [(sl iSEC, ⟨[(0, .int)], [v 0, a0, a1], R iREG [v 0, a0]⟩),
      (sl iSUM, ⟨[(0, .int), (1, .int), (2, .int)], [v 0, .add (.sub (v 1) (v 2)) a1],
        ands [R iREG [v 0, a0], R iSUM [v 0, v 1], R iSEC [v 0, a0, v 2]]⟩)],
    Out := [] }

/-- `approve(k, x)`: record the invoker's consent to the value `x` at `k`. -/
def codeApprove : Code Formula Query :=
  { Asig := [.str, .int], W := [sl iAPP], Rd := allH, Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [], In := [(sl iAPP, ⟨[], [.principal, a0, a1], tt⟩)], Out := [] }

/-- A constant relation: `{x̄ : ⋁_rows x̄ = row}` (R-DOM: the row values are constants of the formula). -/
def rowQ (h : Nat) (ss : List Srt) (rs : List (List Val)) : Nat × Query :=
  (sl h, ⟨ss.zipIdx.map (fun e => (e.2, e.1)), (List.range ss.length).map v,
    ors (rs.map fun r => ands (r.zipIdx.map fun e => .eq (v e.2) (.const e.1)))⟩)

/-- `init` (script only): the small model, `x = 2`, `y = 0`, `z = 0`; `φ₁ : Σ ≤ 10`. -/
def codeInit : Code Formula Query :=
  { Asig := [], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "Installed", .neg (.ex 0 .int (.ex 1 .str (R iREG [v 0, v 1]))))], N := [], Dl := [],
    In := [rowQ iSEC [.int, .str, .int]
        [[.int 1, sv "x", .int 2], [.int 1, sv "y", .int 0], [.int 2, sv "y", .int 0], [.int 2, sv "z", .int 0]],
      rowQ iREG [.int, .str] [[.int 1, sv "x"], [.int 1, sv "y"], [.int 2, sv "y"], [.int 2, sv "z"]],
      rowQ iOWN [.int, .prin] [[.int 1, .prin alice], [.int 2, .prin bob]],
      rowQ iBND [.int, .int] [[.int 1, .int 10]],
      rowQ iSUM [.int, .int] [[.int 1, .int 2], [.int 2, .int 0]]],
    Out := [] }

/-! ## Installation script (one meta-commit by `p_K`), then `init` -/

def slots : List (Nat × PH) := (List.range 6).map fun i => (sl i, .ph 0 i)
def sealOn (o : Nat) (hs : List Nat) : List MetaOpR := hs.map fun i => .base (.seal (.ph 0 i) (.ph o 0))
def Hcust : List PH := [.ph 0 iSEC, .ph 0 iOWN, .ph 0 iAPP]

/-- Fuel `b₀ + b₁·δ` with `b₀ = 10⁶`: no guard below is stopped by fuel. Grants are irrevocable. -/
def script : List MetaOpR :=
  [.base (.register [[.int, .str, .int], [.int, .str], [.int, .prin], [.int, .int], [.int, .int],
      [.prin, .str, .int]] .frozen),
   .installOpS codeInit slots, .installOpS codeTxn slots, .installOpS codeApprove slots,
   .base (.grant alice Hcust .transition 1000000 1000 false),
   .base (.grant bob Hcust .transition 1000000 1000 false)]
  ++ sealOn 1 [0, 1, 2, 3, 4, 5] ++ sealOn 2 [iSEC, iSUM, iAPP] ++ sealOn 3 [iAPP]

/-- Heads 7..12; programs `init` 13, `txn` 14, `approve` 15; grants Alice 16, Bob 17. -/
def M0 : List Nat := (List.range 11).map (· + 7)
def mc0 : MRes Formula Query := metaCommitRL L0E genesis pK script M0
def σm : St := mSt mc0

def inv (σ : St) (p o : Nat) (args : List Val) : Res Formula Query := invoke L0E σ p o args [] (fun _ => 0)
def σ0 : St := resSt (inv σm pK 13 [])

theorem install_ok : isOkM mc0 M0 = true := by decide
theorem init_ok : isOk (inv σm pK 13 []) = true := by decide +kernel
theorem σ0_reachable : ReachableL L0E σ0 := reach_inv (reach_mc (StepsL.refl _) install_ok) init_ok

/-! ## The owners arm their vetoes (MO5 under their grants) -/

/-- Owner `me`'s guard: every inserted section value of a region `me` owns is written by `me`, or
consumes `me`'s approval of exactly that key and value. Scope `{SEC, OWN, APP} ⊆ H` (FS-6 MO5). -/
def gOwner (me : Nat) : Formula :=
  .neg (.ex 0 .int (.ex 1 .str (.ex 2 .int (ands [.rel (.ins (hd iSEC)) [v 0, v 1, v 2],
    .rel (.pre (hd iOWN)) [v 0, cP me], .neg (.eq .principal (cP me)),
    .neg (.rel (.del (hd iAPP)) [cP me, v 1, v 2])]))))

def mcA : MRes Formula Query := metaCommitRL L0E σ0 alice [.base (.installGuard (gOwner alice) (.lit 16))] [18]
def σA : St := mSt mcA
def mcB : MRes Formula Query := metaCommitRL L0E σA bob [.base (.installGuard (gOwner bob) (.lit 17))] [19]
def σG : St := mSt mcB

theorem armA_ok : isOkM mcA [18] = true := by decide +kernel
theorem armB_ok : isOkM mcB [19] = true := by decide +kernel
theorem σG_reachable : ReachableL L0E σG := reach_mc (reach_mc σ0_reachable armA_ok) armB_ok

/-! ## Outcomes -/

def txnA (k : String) (x : Int) (s1 s2 : Nat) : List Val := [sv k, .int x, .prin s1, .prin s2]
def isFail (r : Res Formula Query) (l : String) : Bool :=
  match r with
  | .fail l' => decide (l' = lbl l)
  | _ => false
def isVeto (r : Res Formula Query) (V : List Nat) : Bool :=
  match r with
  | .veto B V' => B.isEmpty && V'.all (· ∈ V) && V.all (· ∈ V')
  | _ => false
def secOf (σ : St) : List (List Val) := rows σ.F (hd iSEC)
def appOf (σ : St) : List (List Val) := rows σ.F (hd iAPP)
def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

/-- **Before the owners arm their vetoes, `S` is only data:** Carol, who owns nothing, claims the
consent of Alice and Bob and writes the overlap `y`. -/
theorem unarmed_claim_succeeds : isOk (inv σ0 carol 14 (txnA "y" 5 alice bob)) = true := by decide +kernel

/-- The invention's own failures: `Invalid` (`x + y = 2 + 9 > 10`, although Bob's region would
accept it), `Unauthorised` (Bob not in `S`), `Uncovered` (`w` in no region). -/
theorem spec_failures :
    isFail (inv σG alice 14 (txnA "y" 9 alice bob)) "Invalid" = true ∧
    isFail (inv σG alice 14 (txnA "y" 5 alice alice)) "Unauthorised" = true ∧
    isFail (inv σG alice 14 (txnA "w" 1 alice bob)) "Uncovered" = true := by decide +kernel

/-- **Joint custody cannot be exercised in one commit.** A commit has one principal. Writing the
overlap `y` with `S = {Alice, Bob}` is vetoed by Bob's guard when Alice invokes, by Alice's when Bob
invokes, and by both when Carol invokes. (FS-14 A3(c) excuses these vetoes only at ν = up-to-veto.) -/
theorem joint_one_commit_vetoed :
    isVeto (inv σG alice 14 (txnA "y" 5 alice bob)) [19] = true ∧
    isVeto (inv σG bob 14 (txnA "y" 5 alice bob)) [18] = true ∧
    isVeto (inv σG carol 14 (txnA "y" 5 alice bob)) [18, 19] = true := by decide +kernel

/-- A false consent claim on a sole-owner key is vetoed (Bob claims Alice's consent for `x`); a sole
owner writes its own keys (`x` by Alice, `z` by Bob). -/
theorem false_claim_vetoed :
    isVeto (inv σG bob 14 (txnA "x" 1 alice bob)) [18] = true ∧
    isOk (inv σG alice 14 (txnA "x" 3 alice alice)) = true ∧
    isOk (inv σG bob 14 (txnA "z" 3 bob bob)) = true := by decide +kernel

/-! ## 2-of-2 consent as a protocol: approvals first, then one atomic `txn` -/

def σB1 : St := resSt (inv σG bob 15 [sv "y", .int 5])
def σ2 : St := resSt (inv σB1 alice 14 (txnA "y" 5 alice bob))

/-- Bob approves `y ↦ 5`; Alice's `txn` then writes `y = 5` in **both** sections atomically (G1),
maintains `Σ₁ = 7`, and consumes the approval. -/
theorem protocol_ok :
    isOk (inv σG bob 15 [sv "y", .int 5]) = true ∧
    isOk (inv σB1 alice 14 (txnA "y" 5 alice bob)) = true ∧
    setEq (secOf σ2) [[.int 1, sv "x", .int 2], [.int 1, sv "y", .int 5], [.int 2, sv "y", .int 5],
      [.int 2, sv "z", .int 0]] = true ∧
    setEq (rows σ2.F (hd iSUM)) [[.int 1, .int 7], [.int 2, .int 5]] = true ∧
    appOf σ2 = [] := by decide +kernel

/-- **No replay:** the consumed approval does not authorise another value. -/
theorem replay_vetoed : isVeto (inv σ2 alice 14 (txnA "y" 6 alice bob)) [19] = true := by decide +kernel

/-- Both owners approve `y ↦ 4`; then Carol, who owns nothing, carries out the write. -/
def σC1 : St := resSt (inv σG alice 15 [sv "y", .int 4])
def σC2 : St := resSt (inv σC1 bob 15 [sv "y", .int 4])
theorem both_approve_third_party :
    isOk (inv σC1 bob 15 [sv "y", .int 4]) = true ∧
    isOk (inv σC2 carol 14 (txnA "y" 4 alice bob)) = true ∧
    appOf (resSt (inv σC2 carol 14 (txnA "y" 4 alice bob))) = [] := by decide +kernel

#print axioms install_ok
#print axioms σG_reachable
#print axioms unarmed_claim_succeeds
#print axioms spec_failures
#print axioms joint_one_commit_vetoed
#print axioms false_claim_vetoed
#print axioms protocol_ok
#print axioms replay_vetoed
#print axioms both_approve_third_party

end Quintessence.Validation.PV5
