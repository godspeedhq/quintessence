import Quintessence.C5.Core

/-!
# Stage D round 3, V3-I6: template `K_qcm` (Quantile-Contract Multiset) run on the C5 machine

Status: see `validation/results/round3/V3-I6.md` §6 for the check record.

A **concrete run on the C-5.6 Lean model** (`Quintessence.C5.Core`: FS-6 meta-commit and FS-7
invocation), with the stand-in `H` and zero formula cost, as in `C5/Run.lean`. The allocator
choice `zf` is given per step (fresh Idents), because successful mutations mint one Ident.

* Heads (frozen): `Mult(x, c)` (the multiset: value `x` with multiplicity `c ≥ 1`),
  `CQ(id, n, d)` and `CR(id, lo, hi)` (contract `id` with `q = n/d`, `d ≥ 1`), `NC(k)` (the next
  contract id; absent means 0). Contracts are split over two heads only so that the naive
  evaluator's quantifiers stay small; the split is not observable.
* **Quantile index without division.** With `k = ⌈n·m/d⌉`, `x_k ∈ [lo, hi]` iff
  `#{y < lo} < k ≤ #{y ≤ hi}` iff `#{y < lo}·d < n·m ≤ #{y ≤ hi}·d`. Counts are LET-Σ values
  (Δ9) and the products use Δ8's `·`.
* **`Breach(ids)` carries data**, and FS-7 failure labels are fixed strings. So `insert`,
  `remove`, `replace` return the breach list as their output: an invention query mints one Ident
  iff no contract is breached; Dl/In fire only then; `Out` lists the breached ids iff nothing was
  minted (the post-state is then the pre-state). Empty output = success. (P-A1's pattern.)
  `Absent`, `BadQuantile`, `BadRange`, `Breach([])` of `sign`, `Unknown`, `Empty` are core
  `fail(λ)` labels.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.V3.I6

open Quintessence.C5
open Quintessence.C43 (Val Srt Str Ref PH Mode)

abbrev St := State Formula Query

def Hs (v : Str) : Str := (v ++ List.replicate 32 0).take 32
def Lr : Logic5 Formula Query := L5 Hs (fun _ _ _ => 0)

def lAbsent : Str := [65, 98, 115, 101, 110, 116]
def lBadQ : Str := [66, 97, 100, 81, 117, 97, 110, 116, 105, 108, 101]
def lBadR : Str := [66, 97, 100, 82, 97, 110, 103, 101]
def lBreach : Str := [66, 114, 101, 97, 99, 104]
def lUnknown : Str := [85, 110, 107, 110, 111, 119, 110]
def lEmpty : Str := [69, 109, 112, 116, 121]

def ci (z : Int) : Term := .const (.int z)
def tt : Formula := .eq (ci 0) (ci 0)
def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)
def v (x : Nat) : Term := .var x
def andL : List Formula → Formula
  | [] => tt
  | [φ] => φ
  | φ :: φs => .conj φ (andL φs)
def impl (a b : Formula) : Formula := .disj (.neg a) b

section heads
variable (M Q R N : Nat)

def mult (x c : Term) : Formula := .rel (.pre M) [x, c]

/-- `[y := Σ_{x,c}[c : Mult(x,c) ∧ cond(x)]] k`. Bound variables 80, 81. -/
def cnt (y : Nat) (cond : Term → Formula) (k : Formula) : Formula :=
  .letSum y [(80, .int), (81, .int)] (v 81) (.conj (mult M (v 80) (v 81)) (cond (v 80))) k

/-- `[y := Σ_{}[1 : φ]] k`: the indicator of `φ`. -/
def ind (y : Nat) (φ k : Formula) : Formula := .letSum y [] (ci 1) φ k

/-- I6's satisfaction, `m = 0 ∨ (L·d < n·m ∧ n·m ≤ U·d)`. -/
def satT (n d m L U : Term) : Formula :=
  .disj (.eq m (ci 0)) (.conj (.lt (.mul L d) (.mul n m)) (le (.mul n m) (.mul U d)))

/-- The counts `mm`, `ll = #{y < lo}`, `uu = #{y ≤ hi}`, bound to `b`, `b+1`, `b+2`. -/
def counts (b : Nat) (lo hi : Term) (k : Formula) : Formula :=
  cnt M b (fun _ => tt) (cnt M (b + 1) (fun y => .lt y lo) (cnt M (b + 2) (fun y => le y hi) k))

/-- The adjustment of a mutation: `(Δm, Δ#{<lo}, Δ#{≤hi})` as indicator lets from `b+3` on. -/
inductive Adj | none | ins | rem | rep

def withAdj (b : Nat) (lo hi : Term) : Adj → (Term → Term → Term → Formula) → Formula
  | .none, k => k (ci 0) (ci 0) (ci 0)
  | .ins, k => ind (b + 3) (.lt (.arg 0) lo) (ind (b + 4) (le (.arg 0) hi) (k (ci 1) (v (b + 3)) (v (b + 4))))
  | .rem, k => ind (b + 3) (.lt (.arg 0) lo) (ind (b + 4) (le (.arg 0) hi)
      (k (ci (-1)) (.sub (ci 0) (v (b + 3))) (.sub (ci 0) (v (b + 4)))))
  | .rep, k => ind (b + 3) (.lt (.arg 0) lo) (ind (b + 4) (le (.arg 0) hi)
      (ind (b + 5) (.lt (.arg 1) lo) (ind (b + 6) (le (.arg 1) hi)
        (k (ci 0) (.sub (v (b + 5)) (v (b + 3))) (.sub (v (b + 6)) (v (b + 4)))))))

/-- Contract `(n, d, lo, hi)` holds after the adjustment. -/
def okC (b : Nat) (a : Adj) (n d lo hi : Term) : Formula :=
  counts M b lo hi (withAdj b lo hi a (fun dm dl du =>
    satT n d (.add (v b) dm) (.add (v (b + 1)) dl) (.add (v (b + 2)) du)))

/-- Contract `id` (variables `i, i+1, …, i+4` for `id, n, d, lo, hi`) is breached. -/
def breached (i b : Nat) (a : Adj) (id : Term) : Formula :=
  .ex (i + 1) .int (.ex (i + 2) .int (.conj (.rel (.pre Q) [id, v (i + 1), v (i + 2)])
    (.ex (i + 3) .int (.ex (i + 4) .int (.conj (.rel (.pre R) [id, v (i + 3), v (i + 4)])
      (.neg (okC M b a (v (i + 1)) (v (i + 2)) (v (i + 3)) (v (i + 4)))))))))

def noBreach (a : Adj) : Formula := .neg (.ex 60 .int (breached M Q R 60 70 a (v 60)))

/-- `z_0()` was minted (the success bit). -/
def minted : Formula := .eq (.mint 0 []) (.mint 0 [])

def code (Asig : List ASrt) (W Rd : List Nat) (G : List (Str × Formula)) (Nq : List Query)
    (Dl In : List (Nat × Query)) (Out : List Query) : Code Formula Query :=
  { Asig := Asig, W := W, Rd := Rd, Wsig := [], β := (0, 0, 0), G := G, N := Nq, Dl := Dl,
    In := In, Out := Out }

def a1 : List ASrt := [.atom .int]
def a2 : List ASrt := [.atom .int, .atom .int]
def a4 : List ASrt := [.atom .int, .atom .int, .atom .int, .atom .int]

/-- The breach list (post-state = pre-state when nothing was minted). -/
def breachOut (a : Adj) : Query := ⟨[(60, .int)], [v 60], .conj (.neg (minted)) (breached M Q R 60 70 a (v 60))⟩

def present : Formula := .ex 91 .int (mult M (.arg 0) (v 91))

/-- `insert(x)`. -/
def cInsert : Code Formula Query :=
  code a1 [M] [M, Q, R] [] [⟨[], [], noBreach M Q R .ins⟩]
    [(M, ⟨[(91, .int)], [.arg 0, v 91], .conj (mult M (.arg 0) (v 91)) minted⟩)]
    [(M, ⟨[], [.arg 0, .add (v 90) (ci 1)], .letSum 90 [(91, .int)] (v 91) (mult M (.arg 0) (v 91)) minted⟩)]
    [breachOut M Q R .ins]

/-- `remove(x)`: `Absent`, then the breach list. -/
def cRemove : Code Formula Query :=
  code a1 [M] [M, Q, R] [(lAbsent, present M)] [⟨[], [], noBreach M Q R .rem⟩]
    [(M, ⟨[(91, .int)], [.arg 0, v 91], .conj (mult M (.arg 0) (v 91)) minted⟩)]
    [(M, ⟨[(91, .int)], [.arg 0, .sub (v 91) (ci 1)],
      andL [mult M (.arg 0) (v 91), .lt (ci 1) (v 91), minted]⟩)]
    [breachOut M Q R .rem]

/-- `replace(x, y)`: `Absent`, then the breach list. New count of `w ∈ {x, y}`:
`old(w) + [w = y] − [w = x]`. -/
def cReplace : Code Formula Query :=
  code a2 [M] [M, Q, R] [(lAbsent, present M)] [⟨[], [], noBreach M Q R .rep⟩]
    [(M, ⟨[(92, .int), (91, .int)], [v 92, v 91],
      andL [mult M (v 92) (v 91), .disj (.eq (v 92) (.arg 0)) (.eq (v 92) (.arg 1)), minted]⟩)]
    [(M, ⟨[(92, .int)], [v 92, .sub (.add (v 93) (v 94)) (v 95)],
      .letSum 93 [(91, .int)] (v 91) (mult M (v 92) (v 91))
        (ind 94 (.eq (v 92) (.arg 1)) (ind 95 (.eq (v 92) (.arg 0))
          (andL [minted, .disj (.eq (v 92) (.arg 0)) (.eq (v 92) (.arg 1)),
            .lt (ci 0) (.sub (.add (v 93) (v 94)) (v 95))])))⟩)]
    [breachOut M Q R .rep]

def nextId (y : Nat) (k : Formula) : Formula := .letSum y [(97, .int)] (v 97) (.rel (.pre N) [v 97]) k

/-- `sign(n, d, lo, hi) → id`: `BadQuantile` (`0 < n ≤ d`), `BadRange`, `Breach([])`. -/
def cSign : Code Formula Query :=
  code a4 [Q, R, N] [M, Q, R, N]
    [(lBadQ, .conj (.lt (ci 0) (.arg 0)) (le (.arg 0) (.arg 1))), (lBadR, le (.arg 2) (.arg 3)),
     (lBreach, okC M 70 .none (.arg 0) (.arg 1) (.arg 2) (.arg 3))] []
    [(N, ⟨[(97, .int)], [v 97], .rel (.pre N) [v 97]⟩)]
    [(Q, ⟨[], [v 96, .arg 0, .arg 1], nextId N 96 tt⟩), (R, ⟨[], [v 96, .arg 2, .arg 3], nextId N 96 tt⟩),
     (N, ⟨[], [.add (v 96) (ci 1)], nextId N 96 tt⟩)]
    [⟨[], [.sub (v 96) (ci 1)], nextId N 96 tt⟩]

/-- `release(id)`: `Unknown`. -/
def cRelease : Code Formula Query :=
  code a1 [Q, R] [Q, R]
    [(lUnknown, .ex 61 .int (.ex 62 .int (.rel (.pre Q) [.arg 0, v 61, v 62])))] []
    [(Q, ⟨[(61, .int), (62, .int)], [.arg 0, v 61, v 62], .rel (.pre Q) [.arg 0, v 61, v 62]⟩),
     (R, ⟨[(63, .int), (64, .int)], [.arg 0, v 63, v 64], .rel (.pre R) [.arg 0, v 63, v 64]⟩)] [] []

/-- `quantile(n/d)` (read-only; `Empty`): the `x` with `#{<x}·d < n·m ≤ #{≤x}·d`. -/
def cQuantile : Code Formula Query :=
  code a2 [] [M] [(lEmpty, .ex 90 .int (.ex 91 .int (mult M (v 90) (v 91))))] [] [] []
    [⟨[(30, .int)], [v 30], .conj (.ex 31 .int (mult M (v 30) (v 31)))
      (counts M 70 (v 30) (v 30) (.conj (.lt (.mul (v 71) (.arg 1)) (.mul (.arg 0) (v 70)))
        (le (.mul (.arg 0) (v 70)) (.mul (v 72) (.arg 1)))))⟩]

/-! ### Observers (M-obs queries; no failures) -/

/-- For contract variables at `i`, with insert counts at `b`: `feasible`, `hasLower`, `hasUpper`
(I6 PO2 with `M = n(m+1)`: lower `lo` iff `M ≤ (L+1)d`; upper `hi` iff `U·d < M`; feasible iff
`L·d < M ≤ (U+1)d`). -/
def insInfo (b : Nat) (n d lo hi : Term) (k : Term → Formula → Formula → Formula → Formula) : Formula :=
  counts M b lo hi (k (.mul n (.add (v b) (ci 1)))
    (.conj (.lt (.mul (v (b + 1)) d) (.mul n (.add (v b) (ci 1))))
      (le (.mul n (.add (v b) (ci 1))) (.mul (.add (v (b + 2)) (ci 1)) d)))
    (le (.mul n (.add (v b) (ci 1))) (.mul (.add (v (b + 1)) (ci 1)) d))
    (.lt (.mul (v (b + 2)) d) (.mul n (.add (v b) (ci 1)))))

/-- `∀ contracts c (vars at i, lets at b): body c`. -/
def allC (i b : Nat) (body : Nat → Term → Term → Term → Term → Formula) : Formula :=
  .neg (.ex i .int (.ex (i + 1) .int (.ex (i + 2) .int (.conj (.rel (.pre Q) [v i, v (i + 1), v (i + 2)])
    (.ex (i + 3) .int (.ex (i + 4) .int (.conj (.rel (.pre R) [v i, v (i + 3), v (i + 4)])
      (.neg (body b (v (i + 1)) (v (i + 2)) (v (i + 3)) (v (i + 4)))))))))))

/-- `x` is insert-admissible. -/
def admIns (i b : Nat) (x : Term) : Formula :=
  allC Q R i b (fun b n d lo hi => insInfo M b n d lo hi (fun _ feas hasL hasU =>
    andL [feas, impl hasL (le lo x), impl hasU (le x hi)]))

/-- Some contract (vars at i) has a lower (`sel = true`) / upper bound equal to `x`. -/
def isBound (i b : Nat) (lower : Bool) (x : Term) : Formula :=
  .ex (i + 1) .int (.ex (i + 2) .int (.ex i .int (.conj (.rel (.pre Q) [v i, v (i + 1), v (i + 2)])
    (.ex (i + 3) .int (.ex (i + 4) .int (andL [.rel (.pre R) [v i, v (i + 3), v (i + 4)],
      .eq x (if lower then v (i + 3) else v (i + 4)),
      insInfo M b (v (i + 1)) (v (i + 2)) (v (i + 3)) (v (i + 4))
        (fun _ _ hasL hasU => if lower then hasL else hasU)]))))))

/-- `admissible_insert()` as three outputs: emptiness; the finite lower end (∅ = −∞); the
finite upper end (∅ = +∞). -/
def qInsLower : Query := ⟨[(30, .int)], [v 30], .conj (isBound M Q R 40 50 true (v 30)) (admIns M Q R 60 70 (v 30))⟩
def qInsUpper : Query := ⟨[(30, .int)], [v 30], .conj (isBound M Q R 40 50 false (v 30)) (admIns M Q R 60 70 (v 30))⟩

def insNonEmpty : Formula :=
  .disj (.ex 30 .int (.conj (isBound M Q R 40 50 true (v 30)) (admIns M Q R 60 70 (v 30))))
    (.disj (.ex 31 .int (.conj (isBound M Q R 110 120 false (v 31)) (admIns M Q R 130 140 (v 31))))
      (andL [.neg (.ex 32 .int (isBound M Q R 150 160 true (v 32))),
             .neg (.ex 33 .int (isBound M Q R 170 180 false (v 33))),
             allC Q R 190 200 (fun b n d lo hi => insInfo M b n d lo hi (fun _ feas _ _ => feas))]))

def boolQ (φ : Formula) : Query :=
  ⟨[(20, .bool)], [v 20],
    .disj (.conj (.eq (v 20) (.const (.bool true))) φ) (.conj (.eq (v 20) (.const (.bool false))) (.neg φ))⟩

def qInsEmpty : Query := boolQ (.neg (insNonEmpty M Q R))

/-- `x` (present) is remove-admissible. -/
def admRem (x : Term) (j : Nat) : Formula :=
  .conj (.ex j .int (mult M x (v j)))
    (allC Q R 60 70 (fun b n d lo hi => counts M b lo hi
      (ind (b + 3) (.lt x lo) (ind (b + 4) (le x hi)
        (satT n d (.sub (v b) (ci 1)) (.sub (v (b + 1)) (v (b + 3))) (.sub (v (b + 2)) (v (b + 4))))))))

def qRem : Query := ⟨[(30, .int)], [v 30], admRem M Q R (v 30) 31⟩

def qDeadlock : Query :=
  boolQ (.conj (.neg (insNonEmpty M Q R)) (.neg (.ex 30 .int (admRem M Q R (v 30) 31))))

def qSize : Query := ⟨[], [v 70], cnt M 70 (fun _ => tt) tt⟩

end heads

/-! ## Installation -/

def sub : List (Nat × PH) := [(1000, .ph 0 0), (1001, .ph 0 1), (1002, .ph 0 2), (1003, .ph 0 3)]

def ops : List (MetaOpP Formula Query) :=
  [.register [[.int, .int], [.int, .int, .int], [.int, .int, .int], [.int]] .frozen,
   .installOpS (cInsert 1000 1001 1002) sub, .installOpS (cRemove 1000 1001 1002) sub,
   .installOpS (cReplace 1000 1001 1002) sub, .installOpS (cSign 1000 1001 1002 1003) sub,
   .installOpS (cRelease 1001 1002) sub, .installOpS (cQuantile 1000) sub,
   .seal (.ph 0 0) (.ph 1 0), .seal (.ph 0 0) (.ph 2 0), .seal (.ph 0 0) (.ph 3 0),
   .seal (.ph 0 1) (.ph 4 0), .seal (.ph 0 2) (.ph 4 0), .seal (.ph 0 3) (.ph 4 0),
   .seal (.ph 0 1) (.ph 5 0), .seal (.ph 0 2) (.ph 5 0)]

def Mi : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- Heads 7 `Mult`, 8 `CQ`, 9 `CR`, 10 `NC`; programs 11 `insert`, 12 `remove`, 13 `replace`,
14 `sign`, 15 `release`, 16 `quantile`. -/
def s0 : St :=
  ⟨[.rel 7 1 .frozen [.int, .int], .rel 8 1 .frozen [.int, .int, .int],
    .rel 9 1 .frozen [.int, .int, .int], .rel 10 1 .frozen [.int],
    .op 11 1 (cInsert 7 8 9), .op 12 1 (cRemove 7 8 9), .op 13 1 (cReplace 7 8 9),
    .op 14 1 (cSign 7 8 9 10), .op 15 1 (cRelease 8 9), .op 16 1 (cQuantile 7),
    .seal 7 11, .seal 7 12, .seal 7 13, .seal 8 14, .seal 9 14, .seal 10 14, .seal 8 15, .seal 9 15],
   [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩

theorem install_ok : metaCommitP Lr (genesis : St) 1 ops Mi = .ok s0 Mi := by rfl

/-! ## The run on the C5 machine: not machine-checked (resource)

The example run (`insert` ×3, `sign` ×2, `insert(40) = Breach([1])`, …) was stated here as
`decide +kernel` theorems over `invoke`. The kernel hit a deterministic timeout already on the
first three `insert`s and two `sign`s (491 s, peak 5.8 GB), and the full file ran over 58 min
before being stopped. Following the RAM rule, the instance was not retried. The example is
machine-checked instead on the S-level model `V3/I6/Model.lean`. This file checks only the
installation of the template. -/

end Quintessence.Validation.V3.I6

#print axioms Quintessence.Validation.V3.I6.install_ok
