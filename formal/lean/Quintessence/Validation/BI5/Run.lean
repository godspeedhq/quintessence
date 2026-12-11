import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D, blind invention B5 (`TR(Σ, D)`, Trace-Identity Event Store): template `K_TR` on L0E

Status: **Machine-checked on one concrete instance only** (closed computations of `invoke L0E` /
`metaCommitRL L0E`, kernel-checked). Not a theorem over all reachable states.

Frozen version: C-4.12 v1. Result file: `validation/results/round1/BI-5.md`.

Representation (opaque, canonical): `Ev(a, k, h)` — the `k`-th occurrence of letter `a` exists and
lies in Foata step `h`; `Clk(a, k, b, c)` — the down-set of `(a, k)` contains exactly `c ≥ 1`
`b`-events (`b ≠ a`; the own-letter entry is implicit, it is `k`); `Last(a, n)` — `|t|_a = n ≥ 1`.
Every stored value is a **trace invariant**, so trace-equivalent histories give identical fact sets
(`canonical_ab_ba`), and inequivalent ones different fact sets (`distinct_ac_ca`).

Instance: `Σ = {a, b, c}`, `D = id ∪ {(a,c), (c,a)}` (the invention's example).
`agrees` checks, step by step, the template's labels and `α` (the dependency poset `(Ev, ≤)`)
against a reference that stores a **representative word** and computes the poset by brute force;
`before_*`, `count_*`, `foata_*`, `proj_*` check the observers against the same reference.
`canonical_abc` also shows `abc ≢ bca`, contrary to an example sentence in B5's text (a slip there).
-/

set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace Quintessence.Validation.BI5

open Quintessence.C43
open Quintessence.C43.P2
open Quintessence.C412 (L0E)
open Quintessence.C49 (metaCommitRL StepL StepsL ReachableL)

/-! ## Generic run helpers -/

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
def imp (a b : Formula) : Formula := .disj (.neg a) b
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
def a0 : Term := .arg 0
def a1 : Term := .arg 1

/-! ## Parameter -/

structure TParam where
  sigma : List String
  dep : List (String × String)   -- reflexive, symmetric

def depF (P : TParam) (x y : Term) : Formula :=
  bigOr (P.dep.map fun e => .conj (.eq x (cS e.1)) (.eq y (cS e.2)))

/-- The invention's example: `Σ = {a,b,c}`, `D = id ∪ {(a,c),(c,a)}`. -/
def P3 : TParam :=
  { sigma := ["a", "b", "c"], dep := [("a", "a"), ("b", "b"), ("c", "c"), ("a", "c"), ("c", "a")] }

/-! ## Head slots -/

def EV : Nat := 2000
def CLK : Nat := 2001
def LAST : Nat := 2002

/-- `n = |t|_{$1}` (0 if no `Last` fact). -/
def cnt (n m : Nat) : Formula :=
  .disj (R LAST [a0, v n]) (.conj (.eq (v n) (cI 0)) (.neg (.ex m .int (R LAST [a0, v m]))))

/-- `h` = max Foata level of the last events of the letters dependent on `$1` (0 if none). -/
def lv (P : TParam) (h : Nat) : Formula :=
  let body (d m hh : Nat) : Formula := bigAnd [R LAST [v d, v m], depF P (v d) a0, R EV [v d, v m, v hh]]
  .disj
    (.conj (.ex 10 .str (.ex 11 .int (body 10 11 h)))
      (.neg (.ex 12 .str (.ex 13 .int (.ex 14 .int (.conj (body 12 13 14) (.lt (v h) (v 14))))))))
    (.conj (.eq (v h) (cI 0)) (.neg (.ex 10 .str (.ex 11 .int (.conj (R LAST [v 10, v 11]) (depF P (v 10) a0))))))

/-- `c_b(d, m)` including the implicit own-letter entry. -/
def clkOf (d m b c : Nat) : Formula :=
  .disj (R CLK [v d, v m, v b, v c]) (.conj (.eq (v d) (v b)) (.eq (v m) (v c)))

/-- `c` = max over dependent letters `d` of `c_b(last_d)`. -/
def mx (P : TParam) (b c : Nat) : Formula :=
  let body (d m cc : Nat) : Formula := bigAnd [R LAST [v d, v m], depF P (v d) a0, clkOf d m b cc]
  .conj (.ex 10 .str (.ex 11 .int (body 10 11 c)))
    (.neg (.ex 12 .str (.ex 13 .int (.ex 15 .int (.conj (body 12 13 15) (.lt (v c) (v 15)))))))

def codeAppend (P : TParam) : Code Formula Query :=
  { Asig := [.str], W := [EV, CLK, LAST], Rd := [EV, CLK, LAST], Wsig := [], β := (0, 0, 0),
    G := [(lbl "Unknown", bigOr (P.sigma.map fun a => .eq a0 (cS a)))], N := [],
    Dl := [(LAST, ⟨[(0, .int)], [a0, v 0], R LAST [a0, v 0]⟩)],
    In := [(EV, ⟨[(0, .int), (1, .int)], [a0, .add (v 0) (cI 1), .add (v 1) (cI 1)],
              .conj (cnt 0 5) (lv P 1)⟩),
           (CLK, ⟨[(0, .int), (2, .str), (3, .int)], [a0, .add (v 0) (cI 1), v 2, v 3],
              bigAnd [cnt 0 5, .neg (.eq (v 2) a0), mx P 2 3]⟩),
           (LAST, ⟨[(0, .int)], [a0, .add (v 0) (cI 1)], cnt 0 5⟩)],
    Out := [] }

/-- `(a, n)` (`n = $nt`) is maximal: no last event of another letter has `c_a ≥ n`. -/
def maximalAt (nt : Term) : Formula :=
  .neg (.ex 21 .str (.ex 22 .int (.ex 23 .int (bigAnd [R LAST [v 21, v 22], .neg (.eq (v 21) a0),
    R CLK [v 21, v 22, a0, v 23], .neg (.lt (v 23) nt)]))))

def undoDl : List (Nat × Query) :=
  [(EV, ⟨[(0, .int), (1, .int)], [a0, v 0, v 1], .conj (R LAST [a0, v 0]) (R EV [a0, v 0, v 1])⟩),
   (CLK, ⟨[(0, .int), (2, .str), (3, .int)], [a0, v 0, v 2, v 3],
      .conj (R LAST [a0, v 0]) (R CLK [a0, v 0, v 2, v 3])⟩),
   (LAST, ⟨[(0, .int)], [a0, v 0], R LAST [a0, v 0]⟩)]

def undoIn : List (Nat × Query) :=
  [(LAST, ⟨[(0, .int)], [a0, .sub (v 0) (cI 1)], .conj (R LAST [a0, v 0]) (.lt (cI 1) (v 0))⟩)]

def codeUndo : Code Formula Query :=
  { Asig := [.str], W := [EV, CLK, LAST], Rd := [EV, CLK, LAST], Wsig := [], β := (0, 0, 0),
    G := [(lbl "NotLast", .ex 20 .int (.conj (R LAST [a0, v 20]) (maximalAt (v 20))))], N := [],
    Dl := undoDl, In := undoIn, Out := [] }

def codeUndoEvent : Code Formula Query :=
  { Asig := [.str, .int], W := [EV, CLK, LAST], Rd := [EV, CLK, LAST], Wsig := [], β := (0, 0, 0),
    G := [(lbl "NotMaximal", .conj (R LAST [a0, a1]) (maximalAt a1))], N := [],
    Dl := undoDl, In := undoIn, Out := [] }

def sealAll (o : Nat) : List MetaOpR :=
  [.base (.seal (.ph 0 0) (.ph o 0)), .base (.seal (.ph 0 1) (.ph o 0)), .base (.seal (.ph 0 2) (.ph o 0))]

def slots : List (Nat × PH) := [(EV, .ph 0 0), (CLK, .ph 0 1), (LAST, .ph 0 2)]

def script (P : TParam) : List MetaOpR :=
  [.base (.register [[.str, .int, .int], [.str, .int, .str, .int], [.str, .int]] .frozen),
   .installOpS (codeAppend P) slots, .installOpS codeUndo slots, .installOpS codeUndoEvent slots]
  ++ sealAll 1 ++ sealAll 2 ++ sealAll 3

/-- `Ev = 7, Clk = 8, Last = 9`, `append = 10, undo = 11, undoEvent = 12`. -/
def M0 : List Nat := [7, 8, 9, 10, 11, 12]
def pK : Nat := 1
def z0 : Nat × List Val → Nat := fun _ => 0

def σ0 (P : TParam) : St := mSt (metaCommitRL L0E genesis pK (script P) M0)

theorem P3_install : isOkM (metaCommitRL L0E genesis pK (script P3) M0) M0 = true := by decide

theorem P3_σ0_reachable : ReachableL L0E (σ0 P3) := reach_mc (StepsL.refl _) P3_install

/-! ## Operations -/

inductive Op where
  | append (a : String) | undo (a : String) | undoEvent (a : String) (k : Int)

def opInv : Op → Nat × List Val
  | .append a => (10, [sv a])
  | .undo a => (11, [sv a])
  | .undoEvent a k => (12, [sv a, .int k])

def step (σ : St) (op : Op) : Res Formula Query :=
  invoke L0E σ 2 (opInv op).1 (opInv op).2 [] z0

def next (σ : St) (op : Op) : St := if isOk (step σ op) then resSt (step σ op) else σ

def runT (σ : St) : List Op → List St
  | [] => [σ]
  | op :: ops => σ :: runT (next σ op) ops

def final (σ : St) (ops : List Op) : St := ops.foldl next σ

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
    · apply ih _ τ h
      unfold next
      by_cases hok : isOk (step σ op) = true
      · simp only [hok, ↓reduceIte]; exact reach_inv hR hok
      · simp only [hok]; simpa using hR

/-! ## α: the dependency poset `(Ev, ≤)` read from `F|V_K` (a mathematical function) -/

def evH : Nat := 7
def clkH : Nat := 8
def lastH : Nat := 9
def VK : List Nat := [7, 8, 9]

def events (σ : St) : List (Val × Int) :=
  (rows σ.F evH).filterMap fun t => match t with | [a, .int k, _] => some (a, k) | _ => none

def leT (σ : St) (x y : Val × Int) : Bool :=
  decide (x = y) || (decide (x.1 = y.1) && decide (x.2 < y.2)) ||
  (!decide (x.1 = y.1) && (rows σ.F clkH).any fun t => match t with
    | [b, .int j, a, .int c] => decide (b = y.1) && decide (j = y.2) && decide (a = x.1) && decide (x.2 ≤ c)
    | _ => false)

/-- `α` as a list of tuples: `(a, k)` events and `(a, i, b, j)` order pairs. -/
def alphaT (σ : St) : List (List Val) :=
  (events σ).map (fun e => [e.1, .int e.2]) ++
  ((events σ).flatMap fun x => (events σ).filterMap fun y =>
    if leT σ x y then some [x.1, .int x.2, y.1, .int y.2] else none)

/-! ## Reference: a representative word, poset by brute force -/

def depB (P : TParam) (a b : String) : Bool := P.dep.any fun e => decide (e.1 = a ∧ e.2 = b)

def occ (w : List String) (p : Nat) : Int :=
  ((w.take (p + 1)).filter (· = w.getD p "")).length

/-- `p ≤ q` in the dependency order of word `w` (positions), with fuel. -/
def leW (P : TParam) (w : List String) : Nat → Nat → Nat → Bool
  | 0, p, q => decide (p = q)
  | f + 1, p, q => decide (p = q) || (decide (p < q) &&
      (List.range q).any fun r => decide (p ≤ r) && leW P w f p r && depB P (w.getD r "") (w.getD q ""))

def evW (w : List String) : List (Val × Int) :=
  (List.range w.length).map fun p => (sv (w.getD p ""), occ w p)

def posOf (w : List String) (x : Val × Int) : Option Nat :=
  (List.range w.length).find? fun p => decide (sv (w.getD p "") = x.1) && decide (occ w p = x.2)

def leSpec (P : TParam) (w : List String) (x y : Val × Int) : Bool :=
  match posOf w x, posOf w y with
  | some p, some q => leW P w w.length p q
  | _, _ => false

def alphaSpec (P : TParam) (w : List String) : List (List Val) :=
  (evW w).map (fun e => [e.1, .int e.2]) ++
  ((evW w).flatMap fun x => (evW w).filterMap fun y =>
    if leSpec P w x y then some [x.1, .int x.2, y.1, .int y.2] else none)

def setEq (A B : List (List Val)) : Bool := A.all (· ∈ B) && B.all (· ∈ A)

/-- Remove the last occurrence of `a`. -/
def dropLast (w : List String) (a : String) : List String :=
  (w.reverse.eraseIdx ((w.reverse.findIdx? (· = a)).getD w.length)).reverse

def countW (w : List String) (a : String) : Int := (w.filter (· = a)).length

/-- `(a, n)` maximal in the word's poset. -/
def maximalW (P : TParam) (w : List String) (a : String) (n : Int) : Bool :=
  decide (1 ≤ n) && decide (n ≤ countW w a) &&
  (evW w).all fun y => decide (y = (sv a, n)) || !leSpec P w (sv a, n) y

def specOp (P : TParam) (w : List String) : Op → Sum String (List String)
  | .append a => if a ∈ P.sigma then .inr (w ++ [a]) else .inl "Unknown"
  | .undo a => if maximalW P w a (countW w a) then .inr (dropLast w a) else .inl "NotLast"
  | .undoEvent a k =>
    if decide (k = countW w a) && maximalW P w a k then .inr (dropLast w a) else .inl "NotMaximal"

def tmplLbl (r : Res Formula Query) : Option String :=
  match r with
  | .fail l => some (String.mk (l.map fun b => Char.ofNat b.toNat))
  | _ => none

/-- Step by step: same success/failure, same label, and `α(σ′)` = the reference poset. -/
def agrees (P : TParam) (σ : St) (w : List String) : List Op → Bool
  | [] => setEq (alphaT σ) (alphaSpec P w)
  | op :: ops =>
    setEq (alphaT σ) (alphaSpec P w) &&
    match specOp P w op, step σ op with
    | .inl l, r => decide (tmplLbl r = some l) && agrees P σ w ops
    | .inr w', .ok σ' _ _ => agrees P σ' w' ops
    | _, _ => false

/-! ## The run on `P3` -/

/-- `abc`, `undo a` (NotLast: `a < c`), `undo b` (`b` is maximal), `undoEvent c 2` (NotMaximal:
no 2nd `c`), `append b`, `append a`, `undoEvent a 2`, `undoEvent c 1`, `append z` (Unknown),
`undo z` (NotLast), then undo to empty and once more (NotLast). Each verdict is the reference's. -/
def run3 : List Op :=
  [.append "a", .append "b", .append "c", .undo "a", .undo "b", .undoEvent "c" 2, .append "b",
   .append "a", .undoEvent "a" 2, .undoEvent "c" 1, .append "z", .undo "z", .undo "c", .undo "b",
   .undo "a", .undo "a"]

theorem run3_agrees : agrees P3 (σ0 P3) [] run3 = true := by decide +kernel

theorem run3_reachable : ∀ τ ∈ runT (σ0 P3) run3, ReachableL L0E τ :=
  runT_reachable P3_σ0_reachable run3

/-! ## Identity: the stored state is canonical (trace-equivalent histories, equal fact sets) -/

def factsEq (σ τ : St) : Bool := σ.F.all (· ∈ τ.F) && τ.F.all (· ∈ σ.F) && decide (σ.alloc = τ.alloc)

/-- `ab ≡ ba` (independent): the two host states are **equal** as sets of facts (and `Alloc`). -/
theorem canonical_ab_ba :
    factsEq (final (σ0 P3) [.append "a", .append "b"]) (final (σ0 P3) [.append "b", .append "a"]) = true := by
  decide +kernel

/-- `abc ≡ bac ≡ acb`, and `abc ≢ cab`. **`abc ≢ bca`**: in `bca`, `c` precedes `a` and `(a,c) ∈ D`,
so B5's example sentence "`[abc] = [bac] = [bca]`" is a slip in the invention (it should read
`[acb]`); the template, like the reference, separates them. -/
theorem canonical_abc :
    factsEq (final (σ0 P3) [.append "a", .append "b", .append "c"])
      (final (σ0 P3) [.append "b", .append "a", .append "c"]) = true ∧
    factsEq (final (σ0 P3) [.append "a", .append "b", .append "c"])
      (final (σ0 P3) [.append "b", .append "c", .append "a"]) = false ∧
    factsEq (final (σ0 P3) [.append "a", .append "b", .append "c"])
      (final (σ0 P3) [.append "c", .append "a", .append "b"]) = false ∧
    factsEq (final (σ0 P3) [.append "b", .append "a", .append "c"])
      (final (σ0 P3) [.append "a", .append "c", .append "b"]) = true := by
  decide +kernel

/-- `ac ≢ ca` (dependent): different fact sets. -/
theorem distinct_ac_ca :
    factsEq (final (σ0 P3) [.append "a", .append "c"]) (final (σ0 P3) [.append "c", .append "a"]) = false := by
  decide +kernel

/-- Undo after commuted histories: `ab·undo(a)` and `b` give equal states (right cancellation). -/
theorem cancel_ab_undo_a :
    factsEq (final (σ0 P3) [.append "a", .append "b", .undo "a"]) (final (σ0 P3) [.append "b"]) = true := by
  decide +kernel

/-! ## Observers -/

def obsQ (σ : St) (q : Query) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩

def Ro (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts

/-- `x ≤ y`, `x ≠ y`, over terms `(xa, xi)`, `(ya, yj)`; uses var `30`. -/
def ltQ (xa xi ya yj : Term) : Formula :=
  .disj (bigAnd [.eq xa ya, .lt xi yj])
    (bigAnd [.neg (.eq xa ya), .ex 30 .int (.conj (Ro clkH [ya, yj, xa, v 30]) (.neg (.lt (v 30) xi)))])

def qBefore : Query :=
  let a2 : Term := .arg 2
  let a3 : Term := .arg 3
  let ex := .conj (.ex 31 .int (Ro evH [a0, a1, v 31])) (.ex 32 .int (Ro evH [a2, a3, v 32]))
  let same := .conj (.eq a0 a2) (.eq a1 a3)
  ⟨[(0, .str)], [v 0], bigAnd [ex, .neg same,
    bigOr [.conj (.eq (v 0) (cS "<")) (ltQ a0 a1 a2 a3),
           .conj (.eq (v 0) (cS ">")) (ltQ a2 a3 a0 a1),
           bigAnd [.eq (v 0) (cS "co"), .neg (ltQ a0 a1 a2 a3), .neg (ltQ a2 a3 a0 a1)]]]⟩

def qCount : Query :=
  ⟨[(0, .int)], [v 0], .disj (Ro lastH [a0, v 0])
    (.conj (.eq (v 0) (cI 0)) (.neg (.ex 1 .int (Ro lastH [a0, v 1]))))⟩

def qFoata : Query := ⟨[(0, .int), (1, .str)], [v 0, v 1], .ex 2 .int (Ro evH [v 1, v 2, v 0])⟩

def inA (P : TParam) (x : Term) : Formula :=
  bigOr ((P.sigma.zipIdx).map fun e => .conj (.eq x (cS e.1)) (.eq (.arg e.2) (.const (.bool true))))

def depQ (P : TParam) (x y : Term) : Formula :=
  bigOr (P.dep.map fun e => .conj (.eq x (cS e.1)) (.eq y (cS e.2)))

def qProj (P : TParam) : Query :=
  ⟨[(0, .str), (1, .int), (2, .str), (3, .int)], [v 0, v 1, v 2, v 3],
    bigAnd [inA P (v 0), inA P (v 2), depQ P (v 0) (v 2),
      .ex 31 .int (Ro evH [v 0, v 1, v 31]), .ex 32 .int (Ro evH [v 2, v 3, v 32]),
      .disj (.conj (.eq (v 0) (v 2)) (.eq (v 1) (v 3))) (ltQ (v 0) (v 1) (v 2) (v 3))]⟩

/-! ### Reference observers -/

def beforeSpec (P : TParam) (w : List String) (x y : Val × Int) : List (List Val) :=
  if posOf w x = none ∨ posOf w y = none ∨ x = y then [] else
  if leSpec P w x y then [[sv "<"]] else if leSpec P w y x then [[sv ">"]] else [[sv "co"]]

/-- Foata level = length of the longest chain ending at the event (1-based). -/
def levelW (P : TParam) (w : List String) : Nat → Nat → Nat
  | 0, _ => 1
  | f + 1, q => 1 + ((List.range q).filter (fun r => leSpec P w ((evW w).getD r (sv "", 0)) ((evW w).getD q (sv "", 0)))
      |>.map (levelW P w f) |>.foldl max 0)

def foataSpec (P : TParam) (w : List String) : List (List Val) :=
  (List.range w.length).map fun q => [.int (levelW P w w.length q), sv (w.getD q "")]

def projSpec (P : TParam) (w : List String) (A : List String) : List (List Val) :=
  (evW w).flatMap fun x => (evW w).filterMap fun y =>
    if (P.sigma.any fun a => decide (sv a = x.1 ∧ a ∈ A)) && (P.sigma.any fun b => decide (sv b = y.1 ∧ b ∈ A)) &&
       (P.dep.any fun e => decide (sv e.1 = x.1 ∧ sv e.2 = y.1)) && leSpec P w x y
    then some [x.1, .int x.2, y.1, .int y.2] else none

def boolVec (P : TParam) (A : List String) : List Val := P.sigma.map fun a => .bool (decide (a ∈ A))

def evPairs : List (String × Int) := [("a", 1), ("a", 2), ("b", 1), ("c", 1), ("c", 2), ("z", 1)]

def beforeOk (P : TParam) (σ : St) (w : List String) : Bool :=
  evPairs.all fun x => evPairs.all fun y =>
    setEq (obsQ σ qBefore [sv x.1, .int x.2, sv y.1, .int y.2]) (beforeSpec P w (sv x.1, x.2) (sv y.1, y.2))

def countOk (P : TParam) (σ : St) (w : List String) : Bool :=
  (P.sigma ++ ["z"]).all (fun a => setEq (obsQ σ qCount [sv a]) [[.int (countW w a)]])

def foataOk (P : TParam) (σ : St) (w : List String) : Bool := setEq (obsQ σ qFoata []) (foataSpec P w)

def projOk (P : TParam) (σ : St) (w : List String) : Bool :=
  ([["a", "b", "c"], ["a", "c"], ["a", "b"], ["b"], []] : List (List String)).all fun A =>
    setEq (obsQ σ (qProj P) (boolVec P A)) (projSpec P w A)

def w1 : List String := ["a", "b", "c"]
def w2 : List String := ["a", "b", "c", "a"]
def w3 : List String := ["b", "c", "a", "c", "b"]
def s1 : St := final (σ0 P3) (w1.map .append)
def s2 : St := final (σ0 P3) (w2.map .append)
def s3 : St := final (σ0 P3) (w3.map .append)

theorem before_s1 : beforeOk P3 s1 w1 = true := by decide +kernel
theorem before_s2 : beforeOk P3 s2 w2 = true := by decide +kernel
theorem before_s3 : beforeOk P3 s3 w3 = true := by decide +kernel
theorem count_s1 : countOk P3 s1 w1 = true := by decide +kernel
theorem count_s3 : countOk P3 s3 w3 = true := by decide +kernel
theorem foata_s1 : foataOk P3 s1 w1 = true := by decide +kernel
theorem foata_s2 : foataOk P3 s2 w2 = true := by decide +kernel
theorem foata_s3 : foataOk P3 s3 w3 = true := by decide +kernel
theorem proj_s1 : projOk P3 s1 w1 = true := by decide +kernel
theorem proj_s3 : projOk P3 s3 w3 = true := by decide +kernel

/-- The invention's example: in `[abc]`, `a < c`, `b` concurrent with both. -/
theorem example_abc :
    obsQ (final (σ0 P3) (["a", "b", "c"].map .append)) qBefore [sv "a", .int 1, sv "c", .int 1] = [[sv "<"]] ∧
    obsQ (final (σ0 P3) (["a", "b", "c"].map .append)) qBefore [sv "b", .int 1, sv "c", .int 1] = [[sv "co"]] ∧
    obsQ (final (σ0 P3) (["a", "b", "c"].map .append)) qBefore [sv "a", .int 1, sv "b", .int 1] = [[sv "co"]] := by
  decide +kernel

end Quintessence.Validation.BI5
