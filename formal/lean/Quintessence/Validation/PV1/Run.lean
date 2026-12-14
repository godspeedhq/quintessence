import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D round 2, blind invention B2-1 (lineage-identified cells): template `K_LIC³` on L0E

Status: **Machine-checked on concrete runs only** (closed computations of `invoke L0E` /
`metaCommitRL L0E`, kernel-checked by `decide +kernel`). Not a theorem over all reachable states.
No `sorry`, `admit`, `axiom` or `native_decide`. Result file: `validation/results/round2/PB2-1.md`.

Subject: the **bounded-transaction fragment** of B2-1 on the invention's small model
(`S = ℕ²`, `Σ = {x+, x-, y+}`, `I = {(x±, y+), (y+, x±)}`), single-register reading (§1 of the
result file). FS-13 passes only tuples of atoms, so a transaction `u ∈ Σ⁺` of unbounded length has
no argument domain (L-70); the fragment has one operation per length `k ≤ 3`: `apply_k(a₁..a_k)`.

Representation (opaque, **canonical**): by the projection lemma (`PV1.Trace.eqv_iff_proj`), the
trace class `[w]` is determined by the projection `π_{x±}(w)` and `|w|_{y+}`. Heads:
* `XS(p, a)`: position `p` (1-based) of `π_{x±}(w)` holds letter `a`;
* `VX(x)`, `VY(y)`, `VL(l)`: the value `(x, y)` and `l = |π_{x±}(w)|`; absent = 0, 0 is never stored.
Every stored value is a trace invariant, so `≡`-equivalent histories give equal fact sets,
whatever their split into transactions (`canonical_*`).

`agrees` checks each step against a reference that keeps a **representative word** and replays the
invention's partial semantics (no shared code with the template). Letter patterns are expanded at
the meta level (the program text enumerates the `3^k` letter tuples as constants), so queries bind
no per-letter variables.
-/

set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace Quintessence.Validation.PV1

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

/-! ## Generic run helpers (as in `BI5/Run.lean`) -/

def resSt : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis

def isOk : Res Formula Query → Bool
  | .ok .. => true
  | _ => false

theorem ok_eta {r : Res Formula Query} (h : isOk r = true) : ∃ Z o, r = .ok (resSt r) Z o := by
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
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)
def cI (z : Int) : Term := .const (.int z)
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def ff : Formula := .neg tt
def bigOr : List Formula → Formula
  | [] => ff
  | [φ] => φ
  | φ :: φs => .disj φ (bigOr φs)
def bigAnd : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: φs => .conj φ (bigAnd φs)
def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x

/-! ## The small model's alphabet -/

def letters : List String := ["x+", "x-", "y+"]
def dxOf : String → Int | "x+" => 1 | "x-" => -1 | _ => 0
def dyOf : String → Int | "y+" => 1 | _ => 0
def isX (a : String) : Bool := a == "x+" || a == "x-"

/-- All words of length `k` over `letters`. -/
def words : Nat → List (List String)
  | 0 => [[]]
  | k + 1 => (words k).flatMap fun w => letters.map fun a => w ++ [a]

def sumI (l : List Int) : Int := l.foldl (· + ·) 0

/-- The letter tuple of the arguments is `p` (constants only). -/
def patF (p : List String) : Formula := bigAnd (p.zipIdx.map fun e => .eq (.arg e.2) (cS e.1))

/-! ## Head slots -/

def XSs : Nat := 2000
def VXs : Nat := 2001
def VYs : Nat := 2002
def VLs : Nat := 2003

/-- A counter head (absent = 0) holds `x`. Uses var `y`. -/
def ctr (h : Nat) (x : Term) (y : Nat) : Formula :=
  .disj (R h [x]) (.conj (.eq x (cI 0)) (.neg (.ex y .int (R h [v y]))))

/-! ## `apply_k` -/

def gUnknown (k : Nat) : Formula :=
  bigAnd ((List.range k).map fun i => bigOr (letters.map fun a => .eq (.arg i) (cS a)))

/-- `⟦u⟧(value)` is defined: every prefix keeps `x ≥ 0` (`x-` is undefined at 0). -/
def gDefined (k : Nat) : Formula :=
  .ex 0 .int (.conj (ctr VXs (v 0) 1)
    (bigOr ((words k).map fun p =>
      .conj (patF p)
        (bigAnd ((List.range k).map fun j =>
          .neg (.lt (.add (v 0) (cI (sumI ((p.take (j + 1)).map dxOf)))) (cI 0)))))))

/-- New counter value `c + d(p)`, not stored when 0. -/
def insCtr (h : Nat) (k : Nat) (d : List String → Int) : Nat × Query :=
  (h, ⟨[(0, .int), (1, .int)], [.add (v 0) (v 1)],
    bigAnd [ctr h (v 0) 2, bigOr ((words k).map fun p => .conj (patF p) (.eq (v 1) (cI (d p)))),
      .neg (.eq (.add (v 0) (v 1)) (cI 0))]⟩)

/-- The `x±` letters of the transaction, appended to `π_{x±}` at positions `l + 1, l + 2, …`. -/
def insXS (k : Nat) : Nat × Query :=
  (XSs, ⟨[(0, .int), (1, .int), (2, .str)], [.add (v 0) (v 1), v 2],
    .conj (ctr VLs (v 0) 3)
      (bigOr ((List.range k).flatMap fun j => (words j).flatMap fun q => (letters.filter isX).map fun a =>
        bigAnd [patF q, .eq (.arg j) (cS a), .eq (v 2) (.arg j),
          .eq (v 1) (cI (1 + ((q.filter isX).length : Int)))]))⟩)

def delCtr (h : Nat) : Nat × Query := (h, ⟨[(0, .int)], [v 0], R h [v 0]⟩)

def codeApply (k : Nat) : Code Formula Query :=
  { Asig := (List.range k).map fun _ => .str, W := [XSs, VXs, VYs, VLs], Rd := [XSs, VXs, VYs, VLs],
    Wsig := [], β := (0, 0, 0),
    G := [(lbl "Unknown", gUnknown k), (lbl "Undefined", gDefined k)], N := [],
    Dl := [delCtr VXs, delCtr VYs, delCtr VLs],
    In := [insCtr VXs k (fun p => sumI (p.map dxOf)), insCtr VYs k (fun p => sumI (p.map dyOf)),
           insCtr VLs k (fun p => ((p.filter isX).length : Int)), insXS k],
    Out := [] }

def slots : List (Nat × PH) := [(XSs, .ph 0 0), (VXs, .ph 0 1), (VYs, .ph 0 2), (VLs, .ph 0 3)]

def sealAll (o : Nat) : List MetaOpR := (List.range 4).map fun i => .base (.seal (.ph 0 i) (.ph o 0))

def script : List MetaOpR :=
  [.base (.register [[.int, .str], [.int], [.int], [.int]] .frozen),
   .installOpS (codeApply 1) slots, .installOpS (codeApply 2) slots, .installOpS (codeApply 3) slots]
  ++ sealAll 1 ++ sealAll 2 ++ sealAll 3

/-- `XS = 7, VX = 8, VY = 9, VL = 10`; `apply_1 = 11, apply_2 = 12, apply_3 = 13`. -/
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13]
def pK : Nat := 1
def z0 : Nat × List Val → Nat := fun _ => 0

def σ0 : St := mSt (metaCommitRL L0E genesis pK script M0)

theorem install_ok : isOkM (metaCommitRL L0E genesis pK script M0) M0 = true := by decide

theorem σ0_reachable : ReachableL L0E σ0 := reach_mc (StepsL.refl _) install_ok

/-! ## Runs -/

/-- An `apply` of a transaction of length 1..3 (any principal, here 2). -/
def step (σ : St) (u : List String) : Res Formula Query :=
  invoke L0E σ 2 (10 + u.length) (u.map sv) [] z0

def next (σ : St) (u : List String) : St := if isOk (step σ u) then resSt (step σ u) else σ

def runT (σ : St) : List (List String) → List St
  | [] => [σ]
  | u :: us => σ :: runT (next σ u) us

def final (σ : St) (us : List (List String)) : St := us.foldl next σ

theorem runT_reachable {σ : St} (hR : ReachableL L0E σ) :
    ∀ (us : List (List String)), ∀ τ ∈ runT σ us, ReachableL L0E τ := by
  intro us
  induction us generalizing σ with
  | nil => intro τ h; simp [runT] at h; subst h; exact hR
  | cons u us ih =>
    intro τ h
    simp only [runT, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact hR
    · apply ih _ τ h
      unfold next
      by_cases hok : isOk (step σ u) = true
      · simp only [hok, ↓reduceIte]; exact reach_inv hR hok
      · simp only [hok]; simpa using hR

/-! ## α read from `F|V_K`: (projection rows, `|w|_{y+}`, value `x`) -/

def XSh : Nat := 7
def VXh : Nat := 8
def VYh : Nat := 9
def VLh : Nat := 10
def VK : List Nat := [7, 8, 9, 10]

def ctrVal (σ : St) (h : Nat) : Int :=
  match (rows σ.F h).head? with
  | some [.int z] => z
  | _ => 0

def alphaT (σ : St) : List (List Val) :=
  rows σ.F XSh ++ [[sv "y", .int (ctrVal σ VYh)], [sv "x", .int (ctrVal σ VXh)]]

/-! ## Reference: a representative word, replayed with the invention's semantics -/

def δw (a : String) (s : Int × Int) : Option (Int × Int) :=
  if a = "x+" then some (s.1 + 1, s.2)
  else if a = "x-" then (if s.1 = 0 then none else some (s.1 - 1, s.2))
  else if a = "y+" then some (s.1, s.2 + 1) else none

def semW : List String → Int × Int → Option (Int × Int)
  | [], s => some s
  | a :: w, s => (δw a s).bind (semW w)

def alphaSpec (w : List String) : List (List Val) :=
  let xs := w.filter isX
  (xs.zipIdx.map fun e => [.int (e.2 + 1 : Nat), sv e.1]) ++
  [[sv "y", .int (w.count "y+")], [sv "x", .int ((semW w (0, 0)).map (·.1) |>.getD 0)]]

def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

def specOp (w u : List String) : Sum String (List String) :=
  if !(u.all (· ∈ letters)) then .inl "Unknown"
  else if (semW (w ++ u) (0, 0)).isNone then .inl "Undefined" else .inr (w ++ u)

def tmplLbl (r : Res Formula Query) : Option String :=
  match r with
  | .fail l => some (String.ofList (l.map fun b => Char.ofNat b.toNat))
  | _ => none

/-- Step by step: same success/failure, same label, `α` equal to the reference, and a failed
step leaves the state unchanged (`next` keeps `σ`). -/
def agrees (σ : St) (w : List String) : List (List String) → Bool
  | [] => setEq (alphaT σ) (alphaSpec w)
  | u :: us =>
    setEq (alphaT σ) (alphaSpec w) &&
    match specOp w u, step σ u with
    | .inl l, r => decide (tmplLbl r = some l) && agrees σ w us
    | .inr w', .ok σ' _ _ => agrees σ' w' us
    | _, _ => false

/-- `x+ y+` (one transaction), `x-`, `x+ x- x-` (Undefined although `x+ x-` is fine), `x- `
(Undefined at 0), `z` (Unknown), `y+ x+ x-`, `x+ x+`, `x- y+ x-`, `x-` (Undefined). -/
def run1 : List (List String) :=
  [["x+", "y+"], ["x-"], ["x+", "x-", "x-"], ["x-"], ["z"], ["y+", "x+", "x-"], ["x+", "x+"],
   ["x-", "y+", "x-"], ["x-"]]

theorem run1_agrees : agrees σ0 [] run1 = true := by decide +kernel

theorem run1_reachable : ∀ τ ∈ runT σ0 run1, ReachableL L0E τ := runT_reachable σ0_reachable run1

/-! ## Identity: trace-equivalent histories give equal states, whatever the transaction split -/

def factsEq (σ τ : St) : Bool := σ.F.all (· ∈ τ.F) && τ.F.all (· ∈ σ.F) && decide (σ.alloc = τ.alloc)

/-- `x+ y+ ≡ y+ x+`, as one transaction each way, or as two transactions: equal fact sets. -/
theorem canonical_xy :
    factsEq (final σ0 [["x+", "y+"]]) (final σ0 [["y+", "x+"]]) = true ∧
    factsEq (final σ0 [["x+", "y+"]]) (final σ0 [["y+"], ["x+"]]) = true ∧
    factsEq (final σ0 [["x+"], ["y+"]]) (final σ0 [["y+"], ["x+"]]) = true := by
  decide +kernel

/-- `x+ y+ x- y+ ≡ y+ y+ x+ x-` (the equivalence `PV1.Trace.sm_long` proves), split differently. -/
theorem canonical_long :
    factsEq (final σ0 [["x+", "y+", "x-"], ["y+"]]) (final σ0 [["y+", "y+"], ["x+", "x-"]]) = true := by
  decide +kernel

/-- `ε` and `x+ x-`: equal value, different identity (different fact sets). `x+ x- ≢ x- x+`
also gives different states (`x+ x-` from `(1,0)`). -/
theorem value_not_id :
    factsEq σ0 (final σ0 [["x+", "x-"]]) = false ∧
    ctrVal (final σ0 [["x+", "x-"]]) VXh = 0 ∧ ctrVal (final σ0 [["x+", "x-"]]) VYh = 0 ∧
    factsEq (final σ0 [["x+"], ["x+", "x-"]]) (final σ0 [["x+"], ["x-", "x+"]]) = false := by
  decide +kernel

/-- All-or-nothing: `x+ x- x-` at `(0,0)` fails and leaves the state unchanged (so no prefix is
observable), while its prefix `x+ x-` alone succeeds. `x-` at `(0,0)` is not a cell. -/
theorem atomic_fail :
    tmplLbl (step σ0 ["x+", "x-", "x-"]) = some "Undefined" ∧
    isOk (step σ0 ["x+", "x-"]) = true ∧
    tmplLbl (step σ0 ["x-"]) = some "Undefined" := by
  decide +kernel

/-! ## Observers: `value()`, `occurs(a)`, `id()` -/

def obsQ (σ : St) (q : Query) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

def qValue : Query := ⟨[(0, .int), (1, .int)], [v 0, v 1], .conj (ctr VXh (v 0) 5) (ctr VYh (v 1) 6)⟩

/-- `occurs(a)`: `|w|_a`. For `x±`, the number of `XS(·, a)` facts (bound through the positions,
which lie in the local domain); for `y+`, `VY`; for other letters, 0. -/
def qOccurs : Query :=
  ⟨[(0, .int)], [v 0],
    bigOr [.conj (.disj (.eq (.arg 0) (cS "x+")) (.eq (.arg 0) (cS "x-")))
             (.conj (.disj (.eq (v 0) (cI 0)) (.ex 3 .str (R XSh [v 0, v 3])))
               (.sum (v 0) [(1, .int)] (cI 1) (R XSh [v 1, .arg 0]))),
           .conj (.eq (.arg 0) (cS "y+")) (ctr VYh (v 0) 2),
           bigAnd [.neg (.eq (.arg 0) (cS "x+")), .neg (.eq (.arg 0) (cS "x-")), .neg (.eq (.arg 0) (cS "y+")),
             .eq (v 0) (cI 0)]]⟩

/-- `id()`: the projection signature `(π_{x±}(w), |w|_{y+})`, a complete invariant of `[w]`. -/
def qId : Query :=
  ⟨[(0, .str), (1, .int), (2, .str)], [v 0, v 1, v 2],
    .disj (.conj (.eq (v 0) (cS "x")) (R XSh [v 1, v 2]))
      (bigAnd [.eq (v 0) (cS "y"), .eq (v 2) (cS "y+"), ctr VYh (v 1) 3])⟩

def idSpec (w : List String) : List (List Val) :=
  ((w.filter isX).zipIdx.map fun e => [sv "x", .int (e.2 + 1 : Nat), sv e.1]) ++
  [[sv "y", .int (w.count "y+"), sv "y+"]]

def obsOk (σ : St) (w : List String) : Bool :=
  setEq (obsQ σ qValue []) [[.int ((semW w (0, 0)).map (·.1) |>.getD 0),
    .int ((semW w (0, 0)).map (·.2) |>.getD 0)]] &&
  (["x+", "x-", "y+", "z"].all fun a => setEq (obsQ σ qOccurs [sv a]) [[.int (w.count a)]]) &&
  setEq (obsQ σ qId []) (idSpec w)

theorem obs_empty : obsOk σ0 [] = true := by decide +kernel
theorem obs_s1 : obsOk (final σ0 [["x+", "y+"], ["x+", "x-"]]) ["x+", "y+", "x+", "x-"] = true := by
  decide +kernel
theorem obs_s2 : obsOk (final σ0 [["y+", "x+", "x+"], ["x-", "y+"]]) ["y+", "x+", "x+", "x-", "y+"] = true := by
  decide +kernel

/-- `same(c₁, c₂)` read through `id`: equal `id` answers for `x+ y+` and `y+ x+`, different ones for
`ε` and `x+ x-` (whose `value` answers are equal). -/
theorem same_via_id :
    obsQ (final σ0 [["x+", "y+"]]) qId [] = obsQ (final σ0 [["y+", "x+"]]) qId [] ∧
    setEq (obsQ σ0 qId []) (obsQ (final σ0 [["x+", "x-"]]) qId []) = false ∧
    obsQ σ0 qValue [] = obsQ (final σ0 [["x+", "x-"]]) qValue [] := by
  decide +kernel

#print axioms install_ok
#print axioms run1_agrees
#print axioms run1_reachable
#print axioms canonical_xy
#print axioms canonical_long
#print axioms value_not_id
#print axioms atomic_fail
#print axioms obs_s2
#print axioms same_via_id

end Quintessence.Validation.PV1
