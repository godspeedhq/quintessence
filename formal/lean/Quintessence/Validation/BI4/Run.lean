import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D, blind invention B4 (`MI(M, w)`, Matroid-Independent Store): template `K_MI` on L0E

Status: **Machine-checked on concrete instances only** (closed computations of `invoke L0E` and
`metaCommitRL L0E`, checked by the kernel). Nothing here is a theorem over all reachable states.

Frozen version: C-4.12 v1 (`foundations/frozen/C-4.12-v1/C-4.12.md`). Result file:
`validation/results/round1/BI-4.md`.

The template is **uniform in the parameter**: the codes of `insert`, `delete`, `exchange` and of the
observers `spans`, `isBasis`, `circuit` do not depend on `(M, w)`. The parameter enters only as
**data** (the loader's constant queries fill the frozen heads `Elem`, `Circ`, `Prio`), as the two
own state constraints `cInd`, `cE` (whose T2 obligations must be valid over all fact sets, so they
name the circuits as constants), and as the arity of `rank`'s argument (the characteristic vector
of `A ⊆ E`).

* `MParam` — a finite matroid given by its ground set and its circuit list, with priorities `w`.
* `script P` — the installation meta-commit `κ₁`; `codeLoad P` is invoked once as `κ₂`.
* `specOk` — an independent, brute-force reference of B4's operations (subset enumeration for
  independence, circuits and rank), used to check the template's outcomes and observations.
* Concrete runs on two instances: `U24` (the invention's own example, the uniform matroid
  `U_{2,4}`) and `GL` (graphic: a triangle plus a loop). For each step the template's decoded
  outcome equals the reference's (`run_U24_agrees`, `run_GL_agrees`), and every state is
  `ReachableL L0E` (`U24_final_reachable`, `GL_final_reachable`).
-/

set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace Quintessence.Validation.BI4

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

/-! ## Generic run helpers (any logic) -/

def resSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

def resOuts : Res Formula Query → List (List (List Val))
  | .ok _ _ o => o
  | _ => []

def isOk : Res Formula Query → Bool
  | .ok .. => true
  | _ => false

def failLbl : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none

theorem ok_eta {r : Res Formula Query} (h : isOk r = true) :
    ∃ Z o, r = .ok (resSt r) Z o := by
  cases r <;> simp_all [isOk, resSt]

theorem reach_inv {σ : St} (hR : ReachableL L0E σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (h : isOk (invoke L0E σ p o args w zf) = true) :
    ReachableL L0E (resSt (invoke L0E σ p o args w zf)) := by
  obtain ⟨Z, outs, he⟩ := ok_eta h
  exact StepsL.tail hR (StepL.inv p o args w zf Z outs he)

def mSt : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis

def isOkM (r : MRes Formula Query) (M : List Nat) : Bool :=
  match r with
  | .ok _ M' => decide (M' = M)
  | _ => false

theorem reach_mc {σ : St} (hR : ReachableL L0E σ) {p : Nat} {ops : List MetaOpR} {M : List Nat}
    (h : isOkM (metaCommitRL L0E σ p ops M) M = true) :
    ReachableL L0E (mSt (metaCommitRL L0E σ p ops M)) := by
  have he : metaCommitRL L0E σ p ops M = .ok (mSt (metaCommitRL L0E σ p ops M)) M := by
    revert h
    cases metaCommitRL L0E σ p ops M <;> simp [isOkM, mSt]
  exact StepsL.tail hR (StepL.mc p ops M he)

/-! ## Syntax helpers -/

def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)

def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def ff : Formula := .neg tt
def imp (a b : Formula) : Formula := .disj (.neg a) b
def bigOr : List Formula → Formula
  | [] => ff
  | [φ] => φ
  | φ :: φs => .disj φ (bigOr φs)
def bigAnd : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: φs => .conj φ (bigAnd φs)
def cI (z : Int) : Term := .const (.int z)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def RP (h : Nat) (ts : List Term) : Formula := .rel (.post h) ts

/-! ## The parameter -/

/-- A finite matroid on `elems ⊆ Int`, given by its circuit list, with injective priority `prio`. -/
structure MParam where
  elems : List Int
  circs : List (List Int)
  prio : List (Int × Int)

/-- Circuit table `(cid, x)`, cids `1, 2, …`. -/
def circPairs (P : MParam) : List (Int × Int) :=
  (P.circs.zipIdx).flatMap fun e => e.1.map fun x => ((e.2 : Int) + 1, x)

/-! ## Head slots (substituted by the batch placeholders of `κ₁`'s MO1) -/

def IN : Nat := 1000
def ELEM : Nat := 1001
def CIRC : Nat := 1002
def PRIO : Nat := 1003
/-- Return register of `exchange`: FS-7 step 10 evaluates `Out` on the **post**-state, where the
evicted element is no longer in `In`, so the eviction is also written here. -/
def EVICT : Nat := 1004

/-! ## Codes -/

/-- Loader: constant queries; idempotent (`Δ = ∅` on every later invocation). -/
def codeLoad (P : MParam) : Code Formula Query :=
  { Asig := [], W := [ELEM, CIRC, PRIO], Rd := [ELEM, CIRC, PRIO], Wsig := [], β := (0, 0, 0),
    G := [], N := [], Dl := [],
    In := [(ELEM, ⟨[(0, .int)], [.var 0], bigOr (P.elems.map fun e => .eq (.var 0) (cI e))⟩),
           (CIRC, ⟨[(0, .int), (1, .int)], [.var 0, .var 1],
              bigOr ((circPairs P).map fun e => .conj (.eq (.var 0) (cI e.1)) (.eq (.var 1) (cI e.2)))⟩),
           (PRIO, ⟨[(0, .int), (1, .int)], [.var 0, .var 1],
              bigOr (P.prio.map fun e => .conj (.eq (.var 0) (cI e.1)) (.eq (.var 1) (cI e.2)))⟩)],
    Out := [] }

/-- `depC c x`: circuit `c` contains `$1` and lies inside `S + $1`. -/
def depC (c x : Nat) : Formula :=
  .conj (R CIRC [.var c, .arg 0])
    (.all x .int (imp (R CIRC [.var c, .var x]) (.disj (R IN [.var x]) (.eq (.var x) (.arg 0)))))

/-- `$1` is a loop of `M` (a one-element circuit). -/
def isLoop : Formula :=
  .ex 1 .int (.conj (R CIRC [.var 1, .arg 0])
    (.all 2 .int (imp (R CIRC [.var 1, .var 2]) (.eq (.var 2) (.arg 0)))))

def qSelf : Query := ⟨[], [.arg 0], tt⟩

def codeInsert : Code Formula Query :=
  { Asig := [.int], W := [IN], Rd := [IN, ELEM, CIRC], Wsig := [], β := (0, 0, 0),
    G := [(lbl "Present", .neg (R IN [.arg 0])),
          (lbl "Dependent", .conj (R ELEM [.arg 0]) (.neg (.ex 1 .int (depC 1 2))))],
    N := [], Dl := [], In := [(IN, qSelf)], Out := [] }

def codeDelete : Code Formula Query :=
  { Asig := [.int], W := [IN], Rd := [IN], Wsig := [], β := (0, 0, 0),
    G := [(lbl "Absent", R IN [.arg 0])], N := [],
    Dl := [(IN, ⟨[], [.arg 0], R IN [.arg 0]⟩)], In := [], Out := [] }

/-- `evict f`: `f` is the `w`-least element of `C(S, $1) ∖ {$1}`.
Vars: `f = 0`, `c = 1`, `x = 2`, `g = 3`, `p = 4`, `q = 5`. -/
def evict : Formula :=
  .ex 1 .int (bigAnd [depC 1 2, R CIRC [.var 1, .var 0], .neg (.eq (.var 0) (.arg 0)),
    .all 3 .int (imp (bigAnd [R CIRC [.var 1, .var 3], .neg (.eq (.var 3) (.arg 0)), .neg (.eq (.var 3) (.var 0))])
      (.ex 4 .int (.conj (R PRIO [.var 0, .var 4])
        (.all 5 .int (imp (R PRIO [.var 3, .var 5]) (.lt (.var 4) (.var 5)))))))])

def qEvict : Query := ⟨[(0, .int)], [.var 0], evict⟩

def qEvictReg : Query := ⟨[(0, .int)], [.var 0], R EVICT [.var 0]⟩

def codeExchange : Code Formula Query :=
  { Asig := [.int], W := [IN, EVICT], Rd := [IN, ELEM, CIRC, PRIO, EVICT], Wsig := [], β := (0, 0, 0),
    G := [(lbl "Present", .neg (R IN [.arg 0])),
          (lbl "Loop", .conj (R ELEM [.arg 0]) (.neg isLoop))],
    N := [], Dl := [(IN, qEvict), (EVICT, qEvictReg)], In := [(IN, qSelf), (EVICT, qEvict)],
    Out := [qEvictReg] }

/-! ## Own state constraints (T2) -/

/-- `η(I_Ind)^post`: no circuit inside `In` (circuits as constants). The first conjunct only makes
`scope ≠ ∅` when `M` has no circuit. -/
def cInd (P : MParam) : Formula :=
  .conj (.all 0 .int (imp (RP IN [.var 0]) (RP IN [.var 0])))
    (bigAnd (P.circs.map fun C => .neg (bigAnd (C.map fun x => RP IN [cI x]))))

/-- `η(I_E)^post`: `In ⊆ E`. -/
def cE (P : MParam) : Formula :=
  .all 0 .int (imp (RP IN [.var 0]) (bigOr (P.elems.map fun e => .eq (.var 0) (cI e))))

/-! ## Installation script -/

def script (P : MParam) : List MetaOpR :=
  [.base (.register [[.int], [.int], [.int, .int], [.int, .int], [.int]] .frozen),
   .installOpS (codeLoad P) [(ELEM, .ph 0 1), (CIRC, .ph 0 2), (PRIO, .ph 0 3)],
   .installOpS codeInsert [(IN, .ph 0 0), (ELEM, .ph 0 1), (CIRC, .ph 0 2)],
   .installOpS codeDelete [(IN, .ph 0 0)],
   .installOpS codeExchange [(IN, .ph 0 0), (ELEM, .ph 0 1), (CIRC, .ph 0 2), (PRIO, .ph 0 3),
     (EVICT, .ph 0 4)],
   .base (.seal (.ph 0 1) (.ph 1 0)), .base (.seal (.ph 0 2) (.ph 1 0)),
   .base (.seal (.ph 0 3) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)), .base (.seal (.ph 0 0) (.ph 3 0)),
   .base (.seal (.ph 0 0) (.ph 4 0)), .base (.seal (.ph 0 4) (.ph 4 0)),
   .installGuardS (cInd P) [(IN, .ph 0 0)] (.lit SELF),
   .installGuardS (cE P) [(IN, .ph 0 0)] (.lit SELF)]

/-- The allocator choice used in the concrete runs: `In = 7, Elem = 8, Circ = 9, Prio = 10,
Evict = 11`, `load = 12, insert = 13, delete = 14, exchange = 15`, guards `16, 17`. -/
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def pK : Nat := 1
def z0 : Nat × List Val → Nat := fun _ => 0

def σK (P : MParam) : St := mSt (metaCommitRL L0E genesis pK (script P) M0)
def σ0 (P : MParam) : St := resSt (invoke L0E (σK P) pK 12 [] [] z0)

/-! ## Observers (heads `⊆ V_K`, observer context: plain refs, `$i`) -/

def VK : List Nat := [7, 8, 9, 10, 11]
def inH : Nat := 7
def elemH : Nat := 8
def circH : Nat := 9

/-- Observer queries are written over the instantiated heads (`θ`: `In ↦ 7`, …). -/
def Ro (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts

def qSpans : Query :=
  ⟨[], [], bigOr [Ro inH [.arg 0], .neg (Ro elemH [.arg 0]),
    .ex 1 .int (.conj (Ro circH [.var 1, .arg 0])
      (.all 2 .int (imp (Ro circH [.var 1, .var 2]) (.disj (.eq (.var 2) (.arg 0)) (Ro inH [.var 2])))))]⟩

def qIsBasis : Query :=
  ⟨[], [], .neg (.ex 0 .int (bigAnd [Ro elemH [.var 0], .neg (Ro inH [.var 0]),
    .neg (.ex 1 .int (.conj (Ro circH [.var 1, .var 0])
      (.all 2 .int (imp (Ro circH [.var 1, .var 2]) (.disj (.eq (.var 2) (.var 0)) (Ro inH [.var 2]))))))]))⟩

def qCircuit : Query :=
  ⟨[(0, .int)], [.var 0], .conj (.neg (Ro inH [.arg 0]))
    (.disj (.conj (.neg (Ro elemH [.arg 0])) (.eq (.var 0) (.arg 0)))
      (.ex 1 .int (bigAnd [Ro circH [.var 1, .arg 0],
        .all 2 .int (imp (Ro circH [.var 1, .var 2]) (.disj (.eq (.var 2) (.arg 0)) (Ro inH [.var 2]))),
        Ro circH [.var 1, .var 0]])))⟩

/-- `x ∈ A`, with `A` given as the characteristic vector over `P.elems` (argument `i` ↔ `elems[i]`). -/
def inA (P : MParam) (x : Nat) : Formula :=
  bigOr ((P.elems.zipIdx).map fun e => .conj (.eq (.var x) (cI e.1)) (.eq (.arg e.2) (.const (.bool true))))

/-- Greedy basis of `A` as an inflationary fixpoint over `(x, b)`: `x` is decided once every smaller
element of `E` is decided; `b = true` iff `x ∈ A` and no circuit lies in `{z < x chosen} + x`.
IFP relation `X = 0`; vars `x = 10`, `b = 11`, `y = 12`, `c = 14`, `z = 15`. -/
def greedyStep (P : MParam) : Formula :=
  let okx : Formula := .conj (inA P 10)
    (.neg (.ex 14 .int (.conj (Ro circH [.var 14, .var 10])
      (.all 15 .int (imp (Ro circH [.var 14, .var 15])
        (.disj (.eq (.var 15) (.var 10)) (.conj (.lt (.var 15) (.var 10)) (.xrel 0 [.var 15, .const (.bool true)]))))))))
  bigAnd [Ro elemH [.var 10],
    .all 12 .int (imp (.conj (Ro elemH [.var 12]) (.lt (.var 12) (.var 10)))
      (.disj (.xrel 0 [.var 12, .const (.bool true)]) (.xrel 0 [.var 12, .const (.bool false)]))),
    .disj (.conj (.eq (.var 11) (.const (.bool true))) okx)
      (.conj (.eq (.var 11) (.const (.bool false))) (.neg okx))]

/-- `rank(A)`: the size of the greedy basis, as an `Int` (`Σ` of 1s); the output value must be in
the local domain, so the constants `0..|E|` are named. -/
def qRank (P : MParam) : Query :=
  ⟨[(20, .int)], [.var 20],
    .conj (bigOr ((List.range (P.elems.length + 1)).map fun k => .eq (.var 20) (cI (Int.ofNat k))))
      (.sum (.var 20) [(21, .int)] (cI 1)
        (.ifp 0 [(10, .int), (11, .bool)] (greedyStep P) [.var 21, .const (.bool true)]))⟩

def obsQ (σ : St) (q : Query) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

/-! ## α and decoders -/

def insSort : Int → List Int → List Int
  | x, [] => [x]
  | x, y :: ys => if x ≤ y then x :: y :: ys else y :: insSort x ys
def isort : List Int → List Int
  | [] => []
  | x :: xs => insSort x (isort xs)
def dedupI : List Int → List Int
  | [] => []
  | x :: xs => if x ∈ xs then dedupI xs else x :: dedupI xs

def intsOf (rs : List (List Val)) : List Int :=
  isort (dedupI (rs.filterMap fun t => match t with | [.int z] => some z | _ => none))

/-- `α(θ, σ) := {e : In(e) ∈ F}` (sorted, as a canonical list). -/
def alpha (σ : St) : List Int := intsOf (rows σ.F inH)

/-! ## Reference semantics of B4 (independent of the template: brute force) -/

def powerset : List Int → List (List Int)
  | [] => [[]]
  | x :: xs => let r := powerset xs; r ++ r.map (x :: ·)

/-- `I ∈ ℐ`: `I ⊆ E` and `I` contains no circuit. -/
def indep (P : MParam) (I : List Int) : Bool :=
  I.all (· ∈ P.elems) && P.circs.all (fun C => !(C.all (· ∈ I)))

def rankSpec (P : MParam) (A : List Int) : Int :=
  ((powerset (dedupI (A.filter (· ∈ P.elems)))).filter (indep P)).foldl (fun m I => max m I.length) 0

/-- `C(S, e)`: the circuits of `M` inside `S + e` (by brute force over the circuit list). -/
def circsIn (P : MParam) (S : List Int) (e : Int) : List (List Int) :=
  P.circs.filter fun C => C.all (fun x => x ∈ S ∨ x = e)

def prioOf (P : MParam) (x : Int) : Int := ((P.prio.find? (·.1 = x)).map Prod.snd).getD 0

def argminW (P : MParam) : List Int → Option Int
  | [] => none
  | x :: xs => match argminW P xs with
    | none => some x
    | some y => if prioOf P x < prioOf P y then some x else some y

/-- Outcomes: `.inl label` (failure) or `.inr (S′, ret)` with `ret` the returned set. -/
inductive Op where
  | insert (e : Int) | delete (e : Int) | exchange (e : Int)

def specOp (P : MParam) (S : List Int) : Op → Sum String (List Int × List Int)
  | .insert e =>
    if e ∈ S then .inl "Present" else if !indep P (e :: S) then .inl "Dependent"
    else .inr (isort (e :: S), [])
  | .delete e => if e ∉ S then .inl "Absent" else .inr (isort (S.filter (· ≠ e)), [])
  | .exchange e =>
    if e ∈ S then .inl "Present" else if indep P (e :: S) then .inr (isort (e :: S), [])
    else match circsIn P S e with
      | [C] => if C = [e] then .inl "Loop" else
          match argminW P (C.filter (· ≠ e)) with
          | some f => .inr (isort (e :: S.filter (· ≠ f)), [f])
          | none => .inl "Loop"
      -- `e ∉ E` (convention X of BI-4.md: values outside `E` are loops)
      | _ => .inl "Loop"

def opInv : Op → Nat × List Val
  | .insert e => (13, [.int e])
  | .delete e => (14, [.int e])
  | .exchange e => (15, [.int e])

/-- The template's decoded outcome: `dec_exchange := set` on `outs[0]`, `unit` otherwise. -/
def tmplOp (σ : St) (op : Op) : Sum String (List Int × List Int) :=
  let r := invoke L0E σ 2 (opInv op).1 (opInv op).2 [] z0
  match r with
  | .ok σ' _ outs =>
    .inr (alpha σ', match op with | .exchange _ => intsOf (outs.headD []) | _ => [])
  | .fail l => .inl (String.mk (l.map fun b => Char.ofNat b.toNat))
  | _ => .inl "<non-label>"

/-- Run a list of operations through the template (principal 2, any principal would do). -/
def runT (σ : St) : List Op → List St
  | [] => [σ]
  | op :: ops =>
    let r := invoke L0E σ 2 (opInv op).1 (opInv op).2 [] z0
    σ :: runT (if isOk r then resSt r else σ) ops

/-- The template agrees with the reference on every step of `ops` from `σ`, and the reference
state is `α` of the host state at each step. -/
def agrees (P : MParam) (σ : St) : List Op → Bool
  | [] => true
  | op :: ops =>
    let t := tmplOp σ op
    let s := specOp P (alpha σ) op
    decide (t = s) &&
      agrees P (match invoke L0E σ 2 (opInv op).1 (opInv op).2 [] z0 with
        | .ok σ' _ _ => σ' | _ => σ) ops

/-! ## Instance 1: the invention's own example, `U_{2,4}` -/

/-- `U_{2,4}` on `{1,2,3,4}`: circuits are the 3-subsets; `w(1)=3, w(2)=1, w(3)=2, w(4)=4`. -/
def U24 : MParam :=
  { elems := [1, 2, 3, 4], circs := [[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]],
    prio := [(1, 3), (2, 1), (3, 2), (4, 4)] }

theorem U24_install : isOkM (metaCommitRL L0E genesis pK (script U24) M0) M0 = true := by decide
theorem U24_load : isOk (invoke L0E (σK U24) pK 12 [] [] z0) = true := by decide

theorem U24_σ0_reachable : ReachableL L0E (σ0 U24) :=
  reach_inv (reach_mc (StepsL.refl _) U24_install) U24_load

/-- `α(σ₀) = ∅ = init`, and the data heads hold `E`, the 4 circuits and `w`. -/
theorem U24_σ0_alpha : alpha (σ0 U24) = [] ∧ (rows (σ0 U24).F elemH).length = 4 ∧
    (rows (σ0 U24).F circH).length = 12 := by decide

/-- A run: `insert 1`, `insert 2`, `insert 3` (Dependent), `exchange 3` (evicts `2`, `w(2) < w(1)`),
`exchange 3` (Present), `delete 2` (Absent), `exchange 4` (evicts `3`: `C = {1,3,4}`,
`w(3) = 2 < w(1) = 3`), `insert 2` (Dependent), `delete 1`, `insert 2`. -/
def runU24 : List Op :=
  [.insert 1, .insert 2, .insert 3, .exchange 3, .exchange 3, .delete 2, .exchange 4, .insert 2,
   .delete 1, .insert 2]

theorem run_U24_agrees : agrees U24 (σ0 U24) runU24 = true := by decide

/-- The concrete outcome of `exchange 3` after `{1, 2}`: evicts `2` (invention's example). -/
theorem U24_exchange_example :
    tmplOp ((runT (σ0 U24) runU24).getD 3 genesis) (.exchange 3) = .inr ([1, 3], [2]) := by decide

/-! ## Instance 2: graphic matroid with a loop -/

/-- Triangle `{1,2,3}` plus a loop `4`; `w(1)=3, w(2)=1, w(3)=2, w(4)=4`. -/
def GL : MParam :=
  { elems := [1, 2, 3, 4], circs := [[1, 2, 3], [4]], prio := [(1, 3), (2, 1), (3, 2), (4, 4)] }

theorem GL_install : isOkM (metaCommitRL L0E genesis pK (script GL) M0) M0 = true := by decide
theorem GL_load : isOk (invoke L0E (σK GL) pK 12 [] [] z0) = true := by decide

theorem GL_σ0_reachable : ReachableL L0E (σ0 GL) :=
  reach_inv (reach_mc (StepsL.refl _) GL_install) GL_load

/-- `insert 4` (Dependent: a loop), `exchange 4` (Loop), `exchange 9` (`9 ∉ E`: Loop by convention X),
`insert 9` (Dependent: `S + 9 ∉ ℐ`), `insert 1`, `insert 2`, `exchange 3` (evicts 2), `delete 3`,
`delete 3` (Absent). -/
def runGL : List Op :=
  [.insert 4, .exchange 4, .exchange 9, .insert 9, .insert 1, .insert 2, .exchange 3, .delete 3,
   .delete 3]

theorem run_GL_agrees : agrees GL (σ0 GL) runGL = true := by decide

/-! ## Observers against the reference (A4 instances) -/

def boolVec (P : MParam) (A : List Int) : List Val := P.elems.map fun e => .bool (decide (e ∈ A))

def spansSpec (P : MParam) (S : List Int) (x : Int) : Bool := decide (rankSpec P (x :: S) = rankSpec P S)
def isBasisSpec (P : MParam) (S : List Int) : Bool := decide ((S.length : Int) = rankSpec P P.elems)
def circuitSpec (P : MParam) (S : List Int) (e : Int) : List Int :=
  if e ∈ S ∨ indep P (e :: S) then [] else
  match circsIn P S e with
  | [C] => isort C
  | _ => if e ∉ P.elems then [e] else []

def obsAgree (P : MParam) (σ : St) (xs : List Int) (As : List (List Int)) : Bool :=
  let S := alpha σ
  xs.all (fun x => decide ((obsQ σ qSpans [.int x] ≠ []) = spansSpec P S x)) &&
  xs.all (fun x => decide (intsOf (obsQ σ qCircuit [.int x]) = circuitSpec P S x)) &&
  decide ((obsQ σ qIsBasis [] ≠ []) = isBasisSpec P S) &&
  As.all (fun A => decide (intsOf (obsQ σ (qRank P) (boolVec P A)) = [rankSpec P A]))

/-! ## Observers against the reference (A4 instances), split per state and observer -/

/-- Observers other than `rank` at one state, for `x ∈ xs`. -/
def obsAgree0 (P : MParam) (σ : St) (xs : List Int) : Bool :=
  let S := alpha σ
  xs.all (fun x => decide ((obsQ σ qSpans [.int x] ≠ []) = spansSpec P S x)) &&
  xs.all (fun x => decide (intsOf (obsQ σ qCircuit [.int x]) = circuitSpec P S x)) &&
  decide ((obsQ σ qIsBasis [] ≠ []) = isBasisSpec P S)

def rankAgree (P : MParam) (σ : St) (A : List Int) : Bool :=
  decide (intsOf (obsQ σ (qRank P) (boolVec P A)) = [rankSpec P A])

theorem GL_rank_0 : rankAgree GL (σ0 GL) [1, 2, 3] = true := by decide +kernel

def gl (k : Nat) : St := (runT (σ0 GL) runGL).getD k genesis
def u24 (k : Nat) : St := (runT (σ0 U24) runU24).getD k genesis

/-- `GL` states: `gl 0 = ∅`, `gl 6 = {1,2}`, `gl 7 = {1,3}` (after `exchange 3`), `gl 9 = {1}`. -/
theorem GL_states : alpha (gl 0) = [] ∧ alpha (gl 6) = [1, 2] ∧ alpha (gl 7) = [1, 3] ∧
    alpha (gl 9) = [1] := by decide +kernel

theorem GL_obs_0 : obsAgree0 GL (gl 0) [1, 2, 3, 4, 9] = true := by decide +kernel
theorem GL_obs_6 : obsAgree0 GL (gl 6) [1, 2, 3, 4, 9] = true := by decide +kernel
theorem GL_obs_7 : obsAgree0 GL (gl 7) [1, 2, 3, 4, 9] = true := by decide +kernel
theorem GL_obs_9 : obsAgree0 GL (gl 9) [1, 2, 3, 4, 9] = true := by decide +kernel
theorem GL_rank_E : rankAgree GL (σ0 GL) [1, 2, 3, 4] = true := by decide +kernel
theorem GL_rank_loop : rankAgree GL (σ0 GL) [4] = true := by decide +kernel
theorem GL_rank_34 : rankAgree GL (σ0 GL) [3, 4] = true := by decide +kernel
theorem GL_rank_empty : rankAgree GL (σ0 GL) [] = true := by decide +kernel

/-- `U24` states: `u24 2 = {1,2}`, `u24 4 = {1,3}`, `u24 7 = {1,4}`, `u24 10 = {2,4}`. -/
theorem U24_states : alpha (u24 2) = [1, 2] ∧ alpha (u24 4) = [1, 3] ∧ alpha (u24 7) = [1, 4] ∧
    alpha (u24 10) = [2, 4] := by decide +kernel

theorem U24_obs_2 : obsAgree0 U24 (u24 2) [1, 2, 3, 4, 9] = true := by decide +kernel
theorem U24_obs_7 : obsAgree0 U24 (u24 7) [1, 2, 3, 4, 9] = true := by decide +kernel
theorem U24_rank_E : rankAgree U24 (σ0 U24) [1, 2, 3, 4] = true := by decide +kernel
theorem U24_rank_1 : rankAgree U24 (σ0 U24) [1] = true := by decide +kernel

/-! ## Reachability of every state of the runs (A2 is about K-reachable states) -/

theorem runT_reachable {σ : St} (hR : ReachableL L0E σ) :
    ∀ (ops : List Op), ∀ τ ∈ runT σ ops, ReachableL L0E τ := by
  intro ops
  induction ops generalizing σ with
  | nil => intro τ h; simp [runT] at h; subst h; exact hR
  | cons op ops ih =>
    intro τ h
    simp only [runT, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact hR
    · by_cases hok : isOk (invoke L0E σ 2 (opInv op).1 (opInv op).2 [] z0) = true
      · simp only [hok, ↓reduceIte] at h; exact ih (reach_inv hR hok) τ h
      · simp only [hok] at h; exact ih hR τ (by simpa using h)

theorem U24_final_reachable : ∀ τ ∈ runT (σ0 U24) runU24, ReachableL L0E τ :=
  runT_reachable U24_σ0_reachable runU24
theorem GL_final_reachable : ∀ τ ∈ runT (σ0 GL) runGL, ReachableL L0E τ :=
  runT_reachable GL_σ0_reachable runGL

/-! ## Data heads are fixed: re-invoking the loader is a no-op (`Δ = ∅`), by any principal -/

theorem GL_reload_noop :
    invoke L0E (σ0 GL) 3 12 [] [] z0 = .ok (σ0 GL) [] [] := by decide

end Quintessence.Validation.BI4
