import Quintessence.Validation.C3.Common

/-!
# Stage D, challenge C3 (Count-Min sketch): the template `K_CM(w, d, c, a)`

Status: **Definitions only.** The installation script, program codes and observer queries of
`validation/results/round1/C3.md` §2, written as ordinary FS-4.2/FS-5.1 objects of
`Quintessence.C43` (no new primitive). The template is a *family* indexed by the shape
`(w, d, c, a)`: `w` buckets `0..w-1`, `d` rows `1..d`, items are `c`-tuples of symbols
`0..a-1` (the universe `U = {0..a-1}^c`), and the hash family is additive tabulation over
`Z_w`: `h_i(x) = (Σ_j T_i[j][x_j]) mod w`. Every shape constant is a template constant.

Slot heads (replaced by the script's batch placeholders, FS-6):
`SK = 1000 (s: Ident, t: Ident)`, `TAB = 1001 (t, i, j, ch, b)`, `CNT = 1002 (s, i, b, n)`,
`TOT = 1003 (s, n)`.
-/

namespace Quintessence.Validation.C3

open Quintessence.C43 Quintessence.C43.P2

structure Shape where
  w : Nat
  d : Nat
  c : Nat
  a : Nat

namespace Shape
def rows (P : Shape) : List Int := (List.range P.d).map (fun (i : Nat) => (i : Int) + 1)
def poss (P : Shape) : List Int := (List.range P.c).map (fun (j : Nat) => (j : Int) + 1)
def bkts (P : Shape) : List Int := (List.range P.w).map (fun (b : Nat) => (b : Int))
def chars (P : Shape) : List Int := (List.range P.a).map (fun (x : Nat) => (x : Int))
/-- `k·w` for `k = 0..c-1`: `Σ_j T_i[j][x_j] < c·w`, so `b = Σ − k·w` for exactly one `k`. -/
def offs (P : Shape) : List Int := (List.range P.c).map (fun (k : Nat) => (k : Int) * (P.w : Int))
/-- `Asig` of `update` and `estimate`: the sketch, the `c` symbols, (for `update`) the count. -/
def itemSorts (P : Shape) : List Srt := List.replicate P.c .int
/-- The table's witness cap: `d·c·a` tuples of four small `Int`s (`cells₆₄ = 5` each). -/
def tabCap (P : Shape) : Nat := 5 * P.d * P.c * P.a
end Shape

def SK : Nat := 1000
def TAB : Nat := 1001
def CNT : Nat := 1002
def TOT : Nat := 1003

/-- The item arguments `$2, …, $(c+1)` (0-based `1..c`). -/
def itemArgs (P : Shape) : List Term := (List.range P.c).map (fun (j : Nat) => a (j + 1))

/-- `cell_s(i, b)`: "row `i` of sketch `s` hashes the item to bucket `b`":
`∃t. SK(s,t) ∧ ∃t₁…t_c. ⋀_j TAB(t, i, j, x_j, t_j) ∧ ⋁_k b = (t₁+…+t_c) − k·w`.
Bound variables 60, 61.. are private to this formula. -/
def cellF (P : Shape) (s i b : Term) (xs : List Term) : Formula :=
  let ts : List Nat := (List.range P.c).map (fun (j : Nat) => 61 + j)
  .ex 60 .ident (.conj (.rel (.pre SK) [s, v 60])
    (exs (ts.map (fun x => (x, .int)))
      (.conj (conjL ((List.range P.c).map (fun (j : Nat) =>
          .rel (.pre TAB) [v 60, i, cI ((j : Int) + 1), xs.getD j (cI 0), v (61 + j)])))
        (disjL (P.offs.map (fun k => .eq b (.sub (sumT (ts.map v)) (cI k))))))))

/-! ## `new(T)`: the seed `T` (a tabulation table) is the witness relation `WIT₁(i, j, ch, b)` -/

/-- `T` is a total function `rows × positions × symbols → buckets`. -/
def tabOK (P : Shape) : Formula :=
  let W4 := fun (i j ch b : Term) => Formula.wit 0 [i, j, ch, b]
  conjL [
    alls [(1, .int), (2, .int), (3, .int), (4, .int)]
      (imp (W4 (v 1) (v 2) (v 3) (v 4))
        (conjL [memI (v 1) P.rows, memI (v 2) P.poss, memI (v 3) P.chars, memI (v 4) P.bkts])),
    alls [(1, .int), (2, .int), (3, .int)]
      (imp (conjL [memI (v 1) P.rows, memI (v 2) P.poss, memI (v 3) P.chars])
        (.ex 4 .int (W4 (v 1) (v 2) (v 3) (v 4)))),
    alls [(1, .int), (2, .int), (3, .int), (4, .int), (5, .int)]
      (imp (.conj (W4 (v 1) (v 2) (v 3) (v 4)) (W4 (v 1) (v 2) (v 3) (v 5))) (.eq (v 4) (v 5)))]

def badTableL : Str := [98, 97, 100, 84, 97, 98, 108, 101]   -- "badTable"
def absentL : Str := [97, 98, 115, 101, 110, 116]           -- "absent"
def badItemL : Str := [98, 97, 100, 73, 116, 101, 109]       -- "badItem"
def negativeL : Str := [110, 101, 103, 97, 116, 105, 118, 101] -- "negative"
def incompatL : Str := [105, 110, 99, 111, 109, 112, 97, 116]  -- "incompat"

def codeNew (P : Shape) : Code Formula Query :=
  { Asig := [], W := [SK, TAB, CNT, TOT], Rd := [SK, TAB, CNT, TOT],
    Wsig := [[.int, .int, .int, .int]], β := (P.tabCap, 0, 0),
    G := [(badTableL, tabOK P)],
    N := [qUnit, qUnit],
    Dl := [],
    In := [(SK, ⟨[], [.mint 0 [], .mint 1 []], tt⟩),
           (TAB, ⟨[(1, .int), (2, .int), (3, .int), (4, .int)], [.mint 1 [], v 1, v 2, v 3, v 4],
              .wit 0 [v 1, v 2, v 3, v 4]⟩),
           (CNT, ⟨[(1, .int), (2, .int)], [.mint 0 [], v 1, v 2, cI 0],
              .conj (memI (v 1) P.rows) (memI (v 2) P.bkts)⟩),
           (TOT, ⟨[], [.mint 0 [], cI 0], tt⟩)],
    Out := [⟨[], [.mint 0 []], tt⟩] }

/-! ## `update(s, x, n)` -/

def cntArg (P : Shape) : Term := a (P.c + 1)

def codeUpd (P : Shape) : Code Formula Query :=
  { Asig := [.ident] ++ P.itemSorts ++ [.int], W := [CNT, TOT], Rd := [SK, TAB, CNT, TOT],
    Wsig := [], β := (0, 0, 0),
    G := [(absentL, .ex 1 .ident (.rel (.pre SK) [a 0, v 1])),
          (badItemL, conjL ((itemArgs P).map (fun t => memI t P.chars))),
          (negativeL, .neg (.lt (cntArg P) (cI 0)))],
    N := [],
    Dl := [(CNT, ⟨[(1, .int), (2, .int), (3, .int)], [a 0, v 1, v 2, v 3],
              .conj (.rel (.pre CNT) [a 0, v 1, v 2, v 3]) (cellF P (a 0) (v 1) (v 2) (itemArgs P))⟩),
           (TOT, ⟨[(1, .int)], [a 0, v 1], .rel (.pre TOT) [a 0, v 1]⟩)],
    In := [(CNT, ⟨[(1, .int), (2, .int), (3, .int)], [a 0, v 1, v 2, .add (v 3) (cntArg P)],
              .conj (.rel (.pre CNT) [a 0, v 1, v 2, v 3]) (cellF P (a 0) (v 1) (v 2) (itemArgs P))⟩),
           (TOT, ⟨[(1, .int)], [a 0, .add (v 1) (cntArg P)], .rel (.pre TOT) [a 0, v 1]⟩)],
    Out := [] }

/-! ## `merge(s₁, s₂)`: a fresh sketch with the entrywise sum; partial (same table) -/

/-- Two table entities denote the same tabulation table. -/
def sameTab (t1 t2 : Term) : Formula :=
  alls [(11, .int), (12, .int), (13, .int), (14, .int)]
    (iff (.rel (.pre TAB) [t1, v 11, v 12, v 13, v 14]) (.rel (.pre TAB) [t2, v 11, v 12, v 13, v 14]))

def codeMerge : Code Formula Query :=
  { Asig := [.ident, .ident], W := [SK, CNT, TOT], Rd := [SK, TAB, CNT, TOT],
    Wsig := [], β := (0, 0, 0),
    G := [(absentL, .conj (.ex 1 .ident (.rel (.pre SK) [a 0, v 1])) (.ex 1 .ident (.rel (.pre SK) [a 1, v 1]))),
          (incompatL, .ex 1 .ident (.ex 2 .ident (conjL [.rel (.pre SK) [a 0, v 1], .rel (.pre SK) [a 1, v 2],
              sameTab (v 1) (v 2)])))],
    N := [qUnit],
    Dl := [],
    In := [(SK, ⟨[(1, .ident)], [.mint 0 [], v 1], .rel (.pre SK) [a 0, v 1]⟩),
           (CNT, ⟨[(1, .int), (2, .int), (3, .int), (4, .int)], [.mint 0 [], v 1, v 2, .add (v 3) (v 4)],
              .conj (.rel (.pre CNT) [a 0, v 1, v 2, v 3]) (.rel (.pre CNT) [a 1, v 1, v 2, v 4])⟩),
           (TOT, ⟨[(1, .int), (2, .int)], [.mint 0 [], .add (v 1) (v 2)],
              .conj (.rel (.pre TOT) [a 0, v 1]) (.rel (.pre TOT) [a 1, v 2])⟩)],
    Out := [⟨[], [.mint 0 []], tt⟩] }

/-! ## Installation script (one meta-commit, FS-6 batch placeholders) -/

def sub : List (Nat × PH) := [(SK, .ph 0 0), (TAB, .ph 0 1), (CNT, .ph 0 2), (TOT, .ph 0 3)]

/-- Mint list `[SK, TAB, CNT, TOT, new, update, merge]`. -/
def script (P : Shape) : List MetaOpR :=
  [.base (.register [[.ident, .ident], [.ident, .int, .int, .int, .int], [.ident, .int, .int, .int],
      [.ident, .int]] .frozen),
   .installOpS (codeNew P) sub, .installOpS (codeUpd P) sub, .installOpS codeMerge sub,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0)),
   .base (.seal (.ph 0 2) (.ph 1 0)), .base (.seal (.ph 0 3) (.ph 1 0)),
   .base (.seal (.ph 0 2) (.ph 2 0)), .base (.seal (.ph 0 3) (.ph 2 0)),
   .base (.seal (.ph 0 0) (.ph 3 0)), .base (.seal (.ph 0 2) (.ph 3 0)), .base (.seal (.ph 0 3) (.ph 3 0))]

/-! ## Observer queries (`Q_q`, observer context: plain heads of `V_K`, `$i` only) -/

/-- `estimate(s, x)`: `{n : ∃i b. CNT(s,i,b,n) ∧ cell(i,b) ∧ ∀i′ b′ n′. (CNT(s,i′,b′,n′) ∧ cell(i′,b′)) → ¬ n′ < n}`,
decoded by `set`: `{min_i C[i][h_i(x)]}`, or `∅` if `s` is not a sketch or `x ∉ U`. -/
def qEstimate (P : Shape) : Query :=
  ⟨[(1, .int)], [v 1],
    .conj (exs [(2, .int), (3, .int)] (.conj (.rel (.pre CNT) [a 0, v 2, v 3, v 1])
              (cellF P (a 0) (v 2) (v 3) (itemArgs P))))
      (alls [(4, .int), (5, .int), (6, .int)]
        (imp (.conj (.rel (.pre CNT) [a 0, v 4, v 5, v 6]) (cellF P (a 0) (v 4) (v 5) (itemArgs P)))
          (.neg (.lt (v 6) (v 1)))))⟩

/-- `total(s)`: `{n : TOT(s, n)}`, decoded by `set` (`∅` if `s` is not a sketch). -/
def qTotal : Query := ⟨[(1, .int)], [v 1], .rel (.pre TOT) [a 0, v 1]⟩

/-- `same(s₁, s₂)`: the challenge's identity (same parameters — fixed by the template —, same
hash table, same matrix), decoded by `bool`. -/
def qSame : Query :=
  ⟨[], [], .ex 1 .ident (.ex 2 .ident (conjL [.rel (.pre SK) [a 0, v 1], .rel (.pre SK) [a 1, v 2],
      sameTab (v 1) (v 2),
      alls [(3, .int), (4, .int), (5, .int)]
        (iff (.rel (.pre CNT) [a 0, v 3, v 4, v 5]) (.rel (.pre CNT) [a 1, v 3, v 4, v 5]))]))⟩

end Quintessence.Validation.C3
