import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D round 2, blind invention B2-2 (escrowed multi-value branching): template `K_esc` on L0E

Status: **concrete runs on L0E** for the invention's small model (`B = 2`, `K = {k1 < k2}`).
Which facts are kernel-checked and which are `#guard`-only is stated at each declaration and in
`validation/results/round2/PB2-2.md` §6. No `sorry`, `admit`, `axiom` or `native_decide`.

The reference is a verbatim copy of the abstract model of `PV2/Model.lean` (definitions only;
files are checked one at a time and not built, so they cannot import each other). `agrees` compares,
after every operation, the template's facts with the model's state (versions, parents, entries with
dots, free budget, consumption, heads) and the failure labels with the model's failures.

Template (τ = frozen, κ = opaque, ν = strict), heads (slot `3000 + i`, real Ident `7 + i`):
* 0 `SEQ(v, s)`: version `v` exists; `s` its creation index (the "fixed total order" on versions);
* 1 `FREE(v, r)`; 2 `USE(v, n)` (only `n > 0`); 3 `PAR(v, p)`; 4 `ENT(v, k, x, d)`; 5 `HEAD(v)`;
* 6 `CTR(i)`, `i = 0..4`: binds counts (R-DOM: a `Σ` is compared with a bound variable, and a
  variable ranges over the local domain only).
Every version is a minted Ident (one invention query per new version). Programs: `init` (script
only), `write`, `delete`, `consume`, `fork`, `merge`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

namespace Quintessence.Validation.PV2

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

/-! ## The abstract model (copy of `PV2/Model.lean`, definitions only) -/

structure Ver where
  par : List Nat
  M : Nat → List (Nat × Nat)
  r : Nat
  n : Nat

structure MSt where
  vs : List Ver
  heads : List Nat

def dflt : Ver := ⟨[], fun _ => [], 0, 0⟩
def ver (vs : List Ver) (i : Nat) : Ver := vs.getD i dflt
def confl (M : Nat → List (Nat × Nat)) (k : Nat) : Bool := decide (2 ≤ (M k).length)

section Defs
variable (ks : List Nat)
def rho (M : Nat → List (Nat × Nat)) : Nat := ks.countP (confl M)
def H (vs : List Ver) (h : Nat) : Nat := (ver vs h).r + rho ks (ver vs h).M
def ancB (vs : List Ver) : Nat → Nat → Nat → Bool
  | 0, u, w => u == w
  | f + 1, u, w => u == w || (ver vs w).par.any (fun p => ancB vs f u p)
def isAnc (vs : List Ver) (u w : Nat) : Bool := ancB vs (w + 1) u w
def mstar (vs : List Ver) (h g k : Nat) : List (Nat × Nat) :=
  let Mh := (ver vs h).M k
  let Mg := (ver vs g).M k
  Mh.filter (fun e => !isAnc vs e.2 g || decide (e ∈ Mg)) ++
  Mg.filter (fun e => decide (e ∉ Mh) && !isAnc vs e.2 h)
def maxE (l : List (Nat × Nat)) : Nat × Nat :=
  l.foldl (fun a e => if a.2 < e.2 then e else a) (l.headD (0, 0))
def trunc (vs : List Ver) (h g pref k : Nat) : List (Nat × Nat) :=
  let R := ((ver vs pref).M k).filter (fun e => decide (e ∈ mstar vs h g k))
  if R.length = 1 then R else [maxE (mstar vs h g k)]
def avail (vs : List Ver) (h g : Nat) : Nat := H ks vs h + H ks vs g
def cfl (vs : List Ver) (h g : Nat) : List Nat := ks.filter (confl (mstar vs h g))
def tset (vs : List Ver) (h g : Nat) : List Nat :=
  (cfl ks vs h g).take ((cfl ks vs h g).length - avail ks vs h g)
def mergeM (vs : List Ver) (h g pref : Nat) (k : Nat) : List (Nat × Nat) :=
  if k ∈ tset ks vs h g then trunc vs h g pref k else mstar vs h g k

inductive Op where
  | write (h k x : Nat)
  | del (h k : Nat)
  | consume (h q : Nat)
  | fork (h q : Nat)
  | merge (h g pref : Nat)

def exec (st : MSt) : Op → Option MSt
  | .write h k x =>
    if h ∈ st.heads ∧ k ∈ ks then
      let V := ver st.vs h
      some ⟨st.vs ++ [⟨[h], fun k' => if k' = k then [(x, st.vs.length)] else V.M k',
        V.r + (if confl V.M k then 1 else 0), 0⟩], st.vs.length :: st.heads.erase h⟩
    else none
  | .del h k =>
    if h ∈ st.heads ∧ k ∈ ks then
      let V := ver st.vs h
      some ⟨st.vs ++ [⟨[h], fun k' => if k' = k then [] else V.M k',
        V.r + (if confl V.M k then 1 else 0), 0⟩], st.vs.length :: st.heads.erase h⟩
    else none
  | .consume h q =>
    if h ∈ st.heads ∧ q ≤ (ver st.vs h).r then
      let V := ver st.vs h
      some ⟨st.vs ++ [⟨[h], V.M, V.r - q, q⟩], st.vs.length :: st.heads.erase h⟩
    else none
  | .fork h q =>
    if h ∈ st.heads ∧ rho ks (ver st.vs h).M = 0 ∧ q ≤ (ver st.vs h).r then
      let V := ver st.vs h
      some ⟨st.vs ++ [⟨[h], V.M, V.r - q, 0⟩, ⟨[h], V.M, q, 0⟩],
        st.vs.length :: (st.vs.length + 1) :: st.heads.erase h⟩
    else none
  | .merge h g pref =>
    if h ∈ st.heads ∧ g ∈ st.heads ∧ h ≠ g ∧ (pref = h ∨ pref = g) then
      let Mv := mergeM ks st.vs h g pref
      some ⟨st.vs ++ [⟨[h, g], Mv, avail ks st.vs h g - rho ks Mv, 0⟩],
        st.vs.length :: (st.heads.erase h).erase g⟩
    else none

def minit (B : Nat) : MSt := ⟨[⟨[], fun _ => [], B, 0⟩], [0]⟩
end Defs

/-- Keys greatest first: `k2 = 2`, `k1 = 1`. -/
def ks2 : List Nat := [2, 1]

/-- The presentation label of a failed operation (the priority the template's guards use). -/
def specLabel (st : MSt) : Op → String
  | .write h k _ | .del h k => if h ∉ st.heads then "NotHead" else "UnknownKey"
  | .consume h _ => if h ∉ st.heads then "NotHead" else "Insufficient"
  | .fork h _ => if h ∉ st.heads then "NotHead"
      else if rho ks2 (ver st.vs h).M ≠ 0 then "Conflicted" else "Insufficient"
  | .merge h g _ => if h ∉ st.heads ∨ g ∉ st.heads then "NotHead"
      else if h = g then "SameHead" else "BadPref"

/-! ## Run helpers -/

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

/-! ## Syntax helpers -/

def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)
def cI (z : Int) : Term := .const (.int z)
def cB (b : Bool) : Term := .const (.bool b)
def tt : Formula := .eq (cI 0) (cI 0)
def ff : Formula := .neg tt
def ands : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: ψs => .conj φ (ands ψs)
def ors : List Formula → Formula
  | [] => ff
  | [φ] => φ
  | φ :: ψs => .disj φ (ors ψs)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def a0 : Term := .arg 0
def a1 : Term := .arg 1
def a2 : Term := .arg 2
def le (a b : Term) : Formula := .neg (.lt b a)

/-- Template constants: budget `B = 2`, keys `k1 < k2` (Str order), counting table `0..4`. -/
def Bud : Int := 2
def keys : List String := ["k1", "k2"]
def Nctr : Nat := 4

def Hh (rl : Bool) (i : Nat) : Nat := if rl then 7 + i else 3000 + i
def iSEQ := 0
def iFREE := 1
def iUSE := 2
def iPAR := 3
def iENT := 4
def iHEAD := 5
def iCTR := 6

section Lib
variable (rl : Bool)

def ENT (w k x d : Term) : Formula := R (Hh rl iENT) [w, k, x, d]
def isKey (k : Term) : Formula := ors (keys.map fun s => .eq k (cS s))

/-- Key `k` of version `w` holds ≥ 2 entries (dots are pairwise distinct). Uses `y..y+3`. -/
def conflF (w k : Term) (y : Nat) : Formula :=
  .ex y .ident (.conj (.ex (y+1) .str (ENT rl w k (v (y+1)) (v y)))
    (.ex (y+2) .ident (.conj (.neg (.eq (v (y+2)) (v y))) (.ex (y+3) .str (ENT rl w k (v (y+3)) (v (y+2)))))))

/-- `d ∈ anc*(w)`. Uses `y, y+1`. -/
def ancF (d w : Term) (y : Nat) : Formula :=
  .disj (.eq d w) (.tc [(y, .ident)] [(y+1, .ident)] (R (Hh rl iPAR) [v y, v (y+1)]) [w] [d])

/-- `(x, d) ∈ M*(k)` for the merge of `h` and `g`. Uses `y, y+1`. -/
def msF (h g k x d : Term) (y : Nat) : Formula :=
  .disj (.conj (ENT rl h k x d) (.disj (.neg (ancF rl d g y)) (ENT rl g k x d)))
    (ands [ENT rl g k x d, .neg (ENT rl h k x d), .neg (ancF rl d h y)])

/-- `k ∈ Cf`: `M*(k)` has ≥ 2 entries. Uses `y..y+7`. -/
def cfF (h g k : Term) (y : Nat) : Formula :=
  .ex y .ident (.conj (.ex (y+1) .str (msF rl h g k (v (y+1)) (v y) (y+4)))
    (.ex (y+2) .ident (.conj (.neg (.eq (v (y+2)) (v y)))
      (.ex (y+3) .str (msF rl h g k (v (y+3)) (v (y+2)) (y+6))))))

/-- `t = |{k ∈ K : φ k}|`. Uses `y` and what `φ` uses. -/
def sumK (t : Term) (φ : Term → Formula) (y : Nat) : Formula :=
  .sum t [(y, .str)] (cI 1) (.conj (isKey (v y)) (φ (v y)))

/-- `∃ x ∈ CTR. φ x`. -/
def bindC (x : Nat) (φ : Term → Formula) : Formula :=
  .ex x .int (.conj (R (Hh rl iCTR) [v x]) (φ (v x)))

/-- `ρ_w = t`. Uses `y..y+4`. -/
def rhoF (w t : Term) (y : Nat) : Formula := sumK t (fun k => conflF rl w k (y+1)) y

/-- The budget figures of a merge, bound once: `c = |Cf|`, `A = H_h + H_g` (as the term `aT`).
`body c aT` is evaluated with them. Uses `y..y+30`. -/
def withAvail (h g : Term) (y : Nat) (body : Term → Term → Formula) : Formula :=
  bindC rl y fun c => .conj (sumK c (fun k => cfF rl h g k (y+11)) (y+10))
  (bindC rl (y+1) fun ph => .conj (rhoF rl h ph (y+20))
  (bindC rl (y+2) fun pg => .conj (rhoF rl g pg (y+25))
  (.ex (y+3) .int (.conj (R (Hh rl iFREE) [h, v (y+3)])
  (.ex (y+4) .int (.conj (R (Hh rl iFREE) [g, v (y+4)])
    (body c (.add (.add (.add (v (y+3)) (v (y+4))) ph) pg))))))))

/-- `k` is truncated: `k ∈ Cf` and fewer than `|Cf| − Avail` keys of `Cf` are greater than `k`.
Uses `y..y+60`. -/
def trF (h g k : Term) (y : Nat) : Formula :=
  .conj (cfF rl h g k y)
    (withAvail rl h g (y+10) fun c aT =>
      bindC rl (y+50) fun rk => .conj (sumK rk (fun k' => .conj (.lt k k') (cfF rl h g k' (y+52))) (y+51))
        (.lt (.add rk aT) c))

/-- Version `$h` holds a single key conflict-free map (`ρ_h = 0`). -/
def noConfl (h : Term) (y : Nat) : Formula := .neg (.ex y .str (conflF rl h (v y) (y+1)))

/-- `s` is the largest creation index. Uses `y, y+1`. -/
def maxSeq (s : Term) (y : Nat) : Formula :=
  .conj (.ex y .ident (R (Hh rl iSEQ) [v y, s]))
    (.neg (.ex y .ident (.ex (y+1) .int (.conj (R (Hh rl iSEQ) [v y, v (y+1)]) (.lt s (v (y+1)))))))

end Lib

/-! ## Codes (slot heads) -/

def sl (i : Nat) : Nat := Hh false i
def allH : List Nat := (List.range 7).map sl
def z0t : Term := .mint 0 []
def z1t : Term := .mint 1 []

def delHead : Nat × Query := (sl iHEAD, ⟨[(0, .ident)], [v 0], .conj (R (sl iHEAD) [v 0]) (.disj (.eq (v 0) a0) (.eq (v 0) a1))⟩)
def delHead1 : Nat × Query := (sl iHEAD, ⟨[], [a0], R (sl iHEAD) [a0]⟩)

/-- Copy `$0`'s entries to `z0` (and `z1` when `two`), except key `$1` when `skipKey`. -/
def copyEnt (two skipKey : Bool) : Formula :=
  .conj (R (sl iENT) [a0, v 1, v 2, v 3])
    (.conj (if skipKey then .neg (.eq (v 1) a1) else tt)
      (if two then .disj (.eq (v 0) z0t) (.eq (v 0) z1t) else .eq (v 0) z0t))

def gNotHead : Str × Formula := (lbl "NotHead", R (sl iHEAD) [a0])
def gKey : Str × Formula := (lbl "UnknownKey", isKey a1)

def codeWrite (isDel : Bool) : Code Formula Query :=
  { Asig := if isDel then [.ident, .str] else [.ident, .str, .str], W := allH.take 6, Rd := allH, Wsig := [],
    β := (0, 0, 0), G := [gNotHead, gKey], N := [⟨[], [], tt⟩],
    Dl := [delHead1],
    In := [(sl iHEAD, ⟨[], [z0t], tt⟩), (sl iPAR, ⟨[], [z0t, a0], tt⟩),
      (sl iSEQ, ⟨[(0, .int)], [z0t, .add (v 0) (cI 1)], maxSeq false (v 0) 1⟩),
      (sl iFREE, ⟨[(0, .int), (1, .int)], [z0t, .add (v 0) (v 1)],
        .conj (R (sl iFREE) [a0, v 0])
          (.disj (.conj (conflF false a0 a1 2) (.eq (v 1) (cI 1))) (.conj (.neg (conflF false a0 a1 2)) (.eq (v 1) (cI 0))))⟩),
      (sl iENT, ⟨[(0, .ident), (1, .str), (2, .str), (3, .ident)], [v 0, v 1, v 2, v 3],
        if isDel then copyEnt false true
        else .disj (copyEnt false true) (ands [.eq (v 0) z0t, .eq (v 1) a1, .eq (v 2) a2, .eq (v 3) z0t])⟩)],
    Out := [⟨[], [z0t], tt⟩] }

def codeConsume : Code Formula Query :=
  { Asig := [.ident, .int], W := allH.take 6, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [gNotHead, (lbl "BadAmount", le (cI 0) a1),
          (lbl "Insufficient", .ex 0 .int (.conj (R (sl iFREE) [a0, v 0]) (le a1 (v 0))))],
    N := [⟨[], [], tt⟩], Dl := [delHead1],
    In := [(sl iHEAD, ⟨[], [z0t], tt⟩), (sl iPAR, ⟨[], [z0t, a0], tt⟩),
      (sl iSEQ, ⟨[(0, .int)], [z0t, .add (v 0) (cI 1)], maxSeq false (v 0) 1⟩),
      (sl iFREE, ⟨[(0, .int)], [z0t, .sub (v 0) a1], R (sl iFREE) [a0, v 0]⟩),
      (sl iUSE, ⟨[], [z0t, a1], .lt (cI 0) a1⟩),
      (sl iENT, ⟨[(0, .ident), (1, .str), (2, .str), (3, .ident)], [v 0, v 1, v 2, v 3], copyEnt false false⟩)],
    Out := [⟨[], [z0t], tt⟩] }

def codeFork : Code Formula Query :=
  { Asig := [.ident, .int], W := allH.take 6, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [gNotHead, (lbl "BadAmount", le (cI 0) a1), (lbl "Conflicted", noConfl false a0 0),
          (lbl "Insufficient", .ex 0 .int (.conj (R (sl iFREE) [a0, v 0]) (le a1 (v 0))))],
    N := [⟨[], [], tt⟩, ⟨[], [], tt⟩], Dl := [delHead1],
    In := [(sl iHEAD, ⟨[(0, .ident)], [v 0], .disj (.eq (v 0) z0t) (.eq (v 0) z1t)⟩),
      (sl iPAR, ⟨[(0, .ident)], [v 0, a0], .disj (.eq (v 0) z0t) (.eq (v 0) z1t)⟩),
      (sl iSEQ, ⟨[(0, .ident), (1, .int), (2, .int)], [v 0, .add (v 1) (v 2)],
        .conj (maxSeq false (v 1) 3)
          (.disj (.conj (.eq (v 0) z0t) (.eq (v 2) (cI 1))) (.conj (.eq (v 0) z1t) (.eq (v 2) (cI 2))))⟩),
      (sl iFREE, ⟨[(0, .ident), (1, .int)], [v 0, v 1],
        .disj (.conj (.eq (v 0) z0t) (.ex 2 .int (.conj (R (sl iFREE) [a0, v 2]) (.eq (v 1) (.sub (v 2) a1)))))
          (.conj (.eq (v 0) z1t) (.eq (v 1) a1))⟩),
      (sl iENT, ⟨[(0, .ident), (1, .str), (2, .str), (3, .ident)], [v 0, v 1, v 2, v 3], copyEnt true false⟩)],
    Out := [⟨[], [z0t], tt⟩, ⟨[], [z1t], tt⟩] }

/-- The single entry of `R = M_pref(k) ∩ M*(k)`, if `|R| = 1`. Uses `y..y+5`. -/
def singleR (k : Term) (y : Nat) : Formula :=
  .ex y .ident (.conj (.ex (y+1) .str (.conj (R (sl iENT) [a2, k, v (y+1), v y]) (msF false a0 a1 k (v (y+1)) (v y) (y+4))))
    (.neg (.ex (y+2) .ident (.conj (.neg (.eq (v (y+2)) (v y)))
      (.ex (y+3) .str (.conj (R (sl iENT) [a2, k, v (y+3), v (y+2)]) (msF false a0 a1 k (v (y+3)) (v (y+2)) (y+4))))))))

/-- The entry `(x, d)` a truncated key keeps. Uses `y..y+12`. -/
def keepF (k x d : Term) (y : Nat) : Formula :=
  .disj (.conj (singleR k y) (.conj (R (sl iENT) [a2, k, x, d]) (msF false a0 a1 k x d (y+6))))
    (ands [.neg (singleR k y), msF false a0 a1 k x d (y+6),
      .neg (.ex (y+8) .ident (.conj (.ex (y+9) .str (msF false a0 a1 k (v (y+9)) (v (y+8)) (y+6)))
        (.ex (y+10) .int (.ex (y+11) .int
          (ands [R (sl iSEQ) [d, v (y+10)], R (sl iSEQ) [v (y+8), v (y+11)], .lt (v (y+10)) (v (y+11))])))))])

def codeMerge : Code Formula Query :=
  { Asig := [.ident, .ident, .ident], W := allH.take 6, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "NotHead", .conj (R (sl iHEAD) [a0]) (R (sl iHEAD) [a1])),
          (lbl "SameHead", .neg (.eq a0 a1)),
          (lbl "BadPref", .disj (.eq a2 a0) (.eq a2 a1))],
    N := [⟨[], [], tt⟩], Dl := [delHead],
    In := [(sl iHEAD, ⟨[], [z0t], tt⟩),
      (sl iPAR, ⟨[(0, .ident)], [z0t, v 0], .disj (.eq (v 0) a0) (.eq (v 0) a1)⟩),
      (sl iSEQ, ⟨[(0, .int)], [z0t, .add (v 0) (cI 1)], maxSeq false (v 0) 1⟩),
      -- r_v = A − ρ_v, with ρ_v = min(|Cf|, A)
      (sl iFREE, ⟨[(0, .int)], [z0t, v 0],
        .conj (R (sl iCTR) [v 0]) (withAvail false a0 a1 10 fun c aT =>
          .disj (.conj (le c aT) (.eq (v 0) (.sub aT c))) (.conj (.lt aT c) (.eq (v 0) (cI 0))))⟩),
      (sl iENT, ⟨[(1, .str), (2, .str), (3, .ident)], [z0t, v 1, v 2, v 3],
        .conj (.disj (R (sl iENT) [a0, v 1, v 2, v 3]) (R (sl iENT) [a1, v 1, v 2, v 3]))
          (.disj (.conj (.neg (trF false a0 a1 (v 1) 100)) (msF false a0 a1 (v 1) (v 2) (v 3) 4))
            (.conj (trF false a0 a1 (v 1) 100) (keepF (v 1) (v 2) (v 3) 40)))⟩)],
    Out := [⟨[], [z0t], tt⟩] }

def codeInit : Code Formula Query :=
  { Asig := [], W := allH, Rd := allH, Wsig := [], β := (0, 0, 0),
    G := [(lbl "Installed", .neg (.ex 0 .ident (.ex 1 .int (R (sl iSEQ) [v 0, v 1]))))],
    N := [⟨[], [], tt⟩], Dl := [],
    In := [(sl iSEQ, ⟨[], [z0t, cI 0], tt⟩), (sl iFREE, ⟨[], [z0t, cI Bud], tt⟩), (sl iHEAD, ⟨[], [z0t], tt⟩),
      (sl iCTR, ⟨[(0, .int)], [v 0], ors ((List.range (Nctr + 1)).map fun i => .eq (v 0) (cI (Int.ofNat i)))⟩)],
    Out := [] }

/-! ## Installation script: one meta-commit, then `init` -/

def slots : List (Nat × PH) := (List.range 7).map fun i => (sl i, .ph 0 i)
def sealOn (o : Nat) (hs : List Nat) : List MetaOpR := hs.map fun i => .base (.seal (.ph 0 i) (.ph o 0))

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.ident, .int], [.ident, .int], [.ident, .int], [.ident, .ident],
      [.ident, .str, .str, .ident], [.ident], [.int]] .frozen),
   .installOpS (codeWrite false) slots, .installOpS (codeWrite true) slots, .installOpS codeConsume slots,
   .installOpS codeFork slots, .installOpS codeMerge slots, .installOpS codeInit slots]
  ++ sealOn 1 [0, 1, 2, 3, 4, 5] ++ sealOn 2 [0, 1, 2, 3, 4, 5] ++ sealOn 3 [0, 1, 2, 3, 4, 5]
  ++ sealOn 4 [0, 1, 2, 3, 4, 5] ++ sealOn 5 [0, 1, 2, 3, 4, 5] ++ sealOn 6 [0, 1, 2, 3, 4, 5, 6]

/-- Heads 7..13; programs `write` 14, `delete` 15, `consume` 16, `fork` 17, `merge` 18, `init` 19. -/
def M0 : List Nat := (List.range 13).map (· + 7)

def mc0 : MRes Formula Query := metaCommitRL L0E genesis pK script M0
def σm : St := mSt mc0

/-- Version `i` of the model is the Ident `100 + i`. -/
def vid (i : Nat) : Nat := 100 + i
def zAt (base : Nat) : Nat × List Val → Nat := fun e => base + e.1

def σ0 : St := resSt (invoke L0E σm pK 19 [] [] (zAt (vid 0)))

theorem install_ok : isOkM mc0 M0 = true := by decide
theorem init_ok : isOk (invoke L0E σm pK 19 [] [] (zAt (vid 0))) = true := by decide +kernel
theorem σ0_reachable : ReachableL L0E σ0 := reach_inv (reach_mc (StepsL.refl _) install_ok) init_ok

/-! ## Operations on the template -/

def keyS (k : Nat) : Val := sv ("k" ++ toString k)
def valS (x : Nat) : Val := sv (toString x)

def opInv (st : MSt) : Op → Nat × List Val
  | .write h k x => (14, [.id (vid h), keyS k, valS x])
  | .del h k => (15, [.id (vid h), keyS k])
  | .consume h q => (16, [.id (vid h), .int q])
  | .fork h q => (17, [.id (vid h), .int q])
  | .merge h g p => (18, [.id (vid h), .id (vid g), .id (vid p)])

/-- New versions get `100 + |vs|` (and `+1` for the second of a fork), as in the model. -/
def step (st : MSt) (σ : St) (op : Op) : Res Formula Query :=
  invoke L0E σ 2 (opInv st op).1 (opInv st op).2 [] (zAt (vid st.vs.length))

/-! ## α against the model -/

def rowsOf (σ : St) (i : Nat) : List (List Val) := rows σ.F (7 + i)

def modelRows (st : MSt) (i : Nat) : List (List Val) :=
  let idx := List.range st.vs.length
  match i with
  | 0 => idx.map fun j => [.id (vid j), .int j]
  | 1 => idx.map fun j => [.id (vid j), .int (ver st.vs j).r]
  | 2 => idx.filterMap fun j => if (ver st.vs j).n = 0 then none else some [.id (vid j), .int (ver st.vs j).n]
  | 3 => idx.flatMap fun j => (ver st.vs j).par.map fun p => [.id (vid j), .id (vid p)]
  | 4 => idx.flatMap fun j => ks2.flatMap fun k => ((ver st.vs j).M k).map fun e =>
           [.id (vid j), keyS k, valS e.1, .id (vid e.2)]
  | 5 => st.heads.map fun h => [.id (vid h)]
  | _ => []

def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

def stEq (σ : St) (st : MSt) : Bool := (List.range 6).all fun i => setEq (rowsOf σ i) (modelRows st i)

def tmplLbl (r : Res Formula Query) : Option String :=
  match r with
  | .fail l => some (String.ofList (l.map fun b => Char.ofNat b.toNat))
  | _ => none

/-- After every step: the template's facts equal the model's state; a failure has the model's
label and leaves both unchanged. -/
def agrees (σ : St) (st : MSt) : List Op → Bool
  | [] => stEq σ st
  | op :: ops =>
    stEq σ st &&
    match exec ks2 st op, step st σ op with
    | none, r => decide (tmplLbl r = some (specLabel st op)) && agrees σ st ops
    | some st', .ok σ' _ _ => agrees σ' st' ops
    | _, _ => false

def mrun (st : MSt) : List Op → MSt
  | [] => st
  | op :: ops => match exec ks2 st op with
    | some st' => mrun st' ops
    | none => mrun st ops

def trun (σ : St) (st : MSt) : List Op → St
  | [] => σ
  | op :: ops => match exec ks2 st op, step st σ op with
    | some st', .ok σ' _ _ => trun σ' st' ops
    | _, _ => trun σ st ops

/-! ## The invention's small model -/

/-- `fork(g0, 0)`: `a = 101` (r = 2), `b = 102` (r = 0). Then the two writes on each side. -/
def pre1 : List Op := [.fork 0 0, .write 1 1 1, .write 3 2 1, .write 2 1 2, .write 5 2 2]

/-- Up to the merge: kernel-checked. -/
theorem pre1_agrees : agrees σ0 (minit 2) pre1 = true := by decide +kernel

def σpre1 : St := trun σ0 (minit 2) pre1
def stpre1 : MSt := mrun (minit 2) pre1

/-- `merge(a', b', pref = a')`: both conflicts surface (`Avail = 2`), `r = 0`, `ρ = 2`. Also the
three merge failures (stale head, same head, bad `pref`). **`#guard` only** (see PB2-2.md §6). -/
def post1 : List Op := [.merge 4 6 4, .merge 4 6 4, .merge 7 7 7, .merge 7 7 3, .fork 7 0]
#guard agrees σpre1 stpre1 post1

/-- Variant: `a` first does `consume(1)`; then only `k1` surfaces and `k2` resolves to `a`'s value;
a later `write(v, k1, 7)` releases the reservation. -/
def pre2 : List Op := [.fork 0 0, .consume 1 1, .write 3 1 1, .write 4 2 1, .write 2 1 2, .write 6 2 2]
theorem pre2_agrees : agrees σ0 (minit 2) pre2 = true := by decide +kernel

def σpre2 : St := trun σ0 (minit 2) pre2
def stpre2 : MSt := mrun (minit 2) pre2
#guard agrees σpre2 stpre2 [.merge 5 7 5, .write 8 1 7, .consume 9 1, .fork 10 0]

/- The same pre-state merged with `pref = b`: `k2` resolves to `b`'s value 2 (`#guard`). -/
#guard agrees σpre2 stpre2 [.merge 5 7 7]

/-- Failures before any merge: unknown key, insufficient budget, stale head, negative amount is
not reachable from `Nat` arguments (checked directly below). Kernel-checked. -/
theorem fail_agrees : agrees σ0 (minit 2) [.write 0 3 1, .consume 0 3, .fork 0 3, .fork 0 1, .write 0 1 5,
  .write 0 1 6, .del 1 1, .consume 0 0] = true := by decide +kernel

theorem badAmount :
    tmplLbl (invoke L0E σ0 2 16 [.id (vid 0), .int (-1)] [] (zAt (vid 1))) = some "BadAmount" ∧
    tmplLbl (invoke L0E σ0 2 17 [.id (vid 0), .int (-1)] [] (zAt (vid 1))) = some "BadAmount" := by
  decide +kernel

/-! ## Observers: `read`, `free`, `reserved`, `U`, `heads` -/

def VK : List Nat := (List.range 7).map (· + 7)
def obsQ (σ : St) (q : Query) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

/-- `read(v, k)`: the values of the entries with the conflict flag. -/
def qRead : Query :=
  ⟨[(0, .str), (1, .bool)], [v 0, v 1],
    .conj (.ex 2 .ident (ENT true a0 a1 (v 0) (v 2)))
      (.disj (.conj (.eq (v 1) (cB true)) (conflF true a0 a1 3)) (.conj (.eq (v 1) (cB false)) (.neg (conflF true a0 a1 3))))⟩
def qFree : Query := ⟨[(0, .int)], [v 0], R (Hh true iFREE) [a0, v 0]⟩
def qRes : Query := ⟨[(0, .int)], [v 0], .conj (R (Hh true iCTR) [v 0]) (rhoF true a0 (v 0) 1)⟩
def qU : Query :=
  ⟨[(0, .int)], [v 0], .conj (R (Hh true iCTR) [v 0])
    (.sum (v 0) [(1, .ident), (2, .int)] (v 2) (R (Hh true iUSE) [v 1, v 2]))⟩
def qHeads : Query := ⟨[(0, .ident)], [v 0], R (Hh true iHEAD) [v 0]⟩

def readSpec (st : MSt) (j k : Nat) : List (List Val) :=
  ((ver st.vs j).M k).map fun e => [valS e.1, .bool (confl (ver st.vs j).M k)]

def obsOk (σ : St) (st : MSt) : Bool :=
  (List.range st.vs.length).all (fun j =>
    ks2.all (fun k => setEq (obsQ σ qRead [.id (vid j), keyS k]) (readSpec st j k)) &&
    setEq (obsQ σ qFree [.id (vid j)]) [[.int (ver st.vs j).r]] &&
    setEq (obsQ σ qRes [.id (vid j)]) [[.int (rho ks2 (ver st.vs j).M)]]) &&
  setEq (obsQ σ qU []) [[.int ((st.vs.map (·.n)).sum)]] &&
  setEq (obsQ σ qHeads []) (st.heads.map fun h => [.id (vid h)])

/-- Observers on the pre-merge states: kernel-checked. -/
theorem obs_pre2 : obsOk σpre2 stpre2 = true := by decide +kernel

/- Observers after the truncating merge and the release (`#guard` only). -/
#guard obsOk (trun σpre2 stpre2 [.merge 5 7 5]) (mrun stpre2 [.merge 5 7 5])
#guard obsOk (trun σpre2 stpre2 [.merge 5 7 5, .write 8 1 7]) (mrun stpre2 [.merge 5 7 5, .write 8 1 7])
#guard obsOk (trun σpre1 stpre1 [.merge 4 6 4]) (mrun stpre1 [.merge 4 6 4])

/-- Conservation read through the observers after the truncating merge (`#guard` only):
`free + reserved` over heads plus `U` is `B = 2`. -/
def σm2 : St := trun σpre2 stpre2 [.merge 5 7 5]
#guard (obsQ σm2 qFree [.id (vid 8)], obsQ σm2 qRes [.id (vid 8)], obsQ σm2 qU []) ==
  ([[.int 0]], [[.int 1]], [[.int 1]])

#print axioms install_ok
#print axioms σ0_reachable
#print axioms pre1_agrees
#print axioms pre2_agrees
#print axioms fail_agrees
#print axioms badAmount
#print axioms obs_pre2

end Quintessence.Validation.PV2
