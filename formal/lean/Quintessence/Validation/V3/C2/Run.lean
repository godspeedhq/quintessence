import Quintessence.C5.L5

/-!
# V3-C2: the cuckoo-filter `lookup` observer, evaluated by the C-5 machine's L₅ evaluator

Status: **Machine-checked** by kernel evaluation (`decide`) of `Quintessence.C5.evalQ`, the C5
model's L₅ query evaluator (C-5.6 §1.0F: `evalQ` is EXACT up to the stand-in `H`). Nothing is
installed or invoked here: the query is evaluated on a hand-written structure that is the
template's `V_K` content after step 6 of the example run (`validation/results/round3/V3-C2.md`
§2). This checks that the observer **as written in L₅** returns the challenge's answers; it does
not check A0–A5.

Template heads used (numbers are arbitrary head Idents):
* `10 = Cnt(i:Int, φ:Int, c:Int, j:Int)`: bucket `i` holds `c ≥ 1` copies of fingerprint `φ`,
  and `j = alt(i, φ)` is stored with the entry (computed by `insert` from tables);
* `11 = Vic(i:Int, φ:Int, j:Int)`: the victim, with `j = alt(i, φ)`;
* `12 = SH(s:Str)`: the interior split strings of `h` (`i1(x) = #{s ∈ SH : s ≤ H(ser(x) ++ "h")}`);
* `13 = SF(s:Str)`: the interior split strings of `fp` (`fp(x) = 1 + #{s ∈ SF : s ≤ H(ser(x) ++ "f")}`).

`H` is a parameter of C-5.6 (Δ8). The stand-in `Hx` used here (FA-H-impl, L-108) is a finite
table chosen so that the definable hash family reproduces the challenge's **assumed** hash values
(the challenge also assumes them). `lookup` costs (E₅) `O(|SH| + |SF|)` in this Σ form; the
cost-faithful form replaces each Σ by a TC descent over a balanced split tree
(`O(log m + f)`, V3-C2.md §4), which is not encoded here.
-/

namespace Quintessence.Validation.V3.C2.Run

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

/-- Items as byte strings: x, y, z, u, w, and q (never inserted, no collision). -/
def sx : Str := [120]
def sy : Str := [121]
def sz : Str := [122]
def su : Str := [117]
def sw : Str := [119]
def sq : Str := [113]

def tagH : Str := [104]  -- "h"
def tagF : Str := [102]  -- "f"

/-- `ser(v) ++ tag` for a one-byte item: `[1, v, tag]`. -/
def inp (v : Str) (t : Str) : Str := [1] ++ v ++ t

/-- Stand-in `H`: a finite table of 32-byte outputs whose first byte is the wanted rank. -/
def tbl : List (Str × UInt8) :=
  [ (inp sx tagH, 1), (inp sx tagF, 3), (inp sy tagH, 1), (inp sy tagF, 5),
    (inp sz tagH, 1), (inp sz tagF, 9), (inp su tagH, 3), (inp su tagF, 12),
    (inp sw tagH, 3), (inp sw tagF, 3), (inp sq tagH, 0), (inp sq tagF, 7) ]

def Hx (v : Str) : Str :=
  match tbl.find? (fun e => decide (e.1 = v)) with
  | some e => e.2 :: List.replicate 31 0
  | none => List.replicate 32 0

def one (n : UInt8) : Str := [n]

/-- `V_K` after step 6: B1 = {3, 5}, B2 = {9}, B3 = {C, 3}; no victim. -/
def S6 : Struct
  | .pre 10 => [[.int 1, .int 3, .int 1, .int 3], [.int 1, .int 5, .int 1, .int 0],
                [.int 2, .int 9, .int 1, .int 1], [.int 3, .int 12, .int 1, .int 1],
                [.int 3, .int 3, .int 1, .int 1]]
  | .pre 12 => [[.str (one 1)], [.str (one 2)], [.str (one 3)]]
  | .pre 13 => ((List.range 14).map (fun i => [.str (one (UInt8.ofNat (i + 2)))]))
  | _ => []

/-- The same state with the second copy of `3` parked as the victim `(3, 3)` instead of in B3. -/
def S6v : Struct
  | .pre 10 => [[.int 1, .int 3, .int 1, .int 3], [.int 1, .int 5, .int 1, .int 0],
                [.int 2, .int 9, .int 1, .int 1], [.int 3, .int 12, .int 1, .int 1]]
  | .pre 11 => [[.int 3, .int 3, .int 1]]
  | .pre 12 => [[.str (one 1)], [.str (one 2)], [.str (one 3)]]
  | .pre 13 => ((List.range 14).map (fun i => [.str (one (UInt8.ofNat (i + 2)))]))
  | _ => []

/-- Only the victim `(3, 3)` holds fingerprint 3 (buckets hold 5, 9, C). -/
def SVo : Struct
  | .pre 10 => [[.int 1, .int 5, .int 1, .int 0], [.int 2, .int 9, .int 1, .int 1],
                [.int 3, .int 12, .int 1, .int 1]]
  | .pre 11 => [[.int 3, .int 3, .int 1]]
  | .pre 12 => [[.str (one 1)], [.str (one 2)], [.str (one 3)]]
  | .pre 13 => ((List.range 14).map (fun i => [.str (one (UInt8.ofNat (i + 2)))]))
  | _ => []

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)
def dH : Term := .hash (.cat (.ser (.arg 0)) (.const (.str tagH)))
def dF : Term := .hash (.cat (.ser (.arg 0)) (.const (.str tagF)))

/-- Variables: s = 0, s′ = 1, a = 2 (`i1`), r = 3 (`fp − 1`), c = 4, j = 5, i = 6.
`[a := Σ_s[1 : SH(s) ∧ s ≤ dH]] [r := Σ_{s′}[1 : SF(s′) ∧ s′ ≤ dF]]
 (∃c j. Cnt(a, r+1, c, j)) ∨ (∃i c. Cnt(i, r+1, c, a)) ∨ (∃i j. Vic(i, r+1, j) ∧ (i = a ∨ j = a))`.
The second disjunct finds `fp(x)` in bucket `i2(x)`: an entry of bucket `i` whose stored
`alt(i, φ)` is `i1(x)` (by the involution, `i = i2(x)`). -/
def lookupF : Formula :=
  let φ : Term := .add (.var 3) (.const (.int 1))
  .letSum 2 [(0, .str)] (.const (.int 1)) (.conj (.rel (.pre 12) [.var 0]) (le (.var 0) dH))
    (.letSum 3 [(1, .str)] (.const (.int 1)) (.conj (.rel (.pre 13) [.var 1]) (le (.var 1) dF))
      (.disj (.ex 4 .int (.ex 5 .int (.rel (.pre 10) [.var 2, φ, .var 4, .var 5])))
        (.disj (.ex 6 .int (.ex 4 .int (.rel (.pre 10) [.var 6, φ, .var 4, .var 2])))
          (.ex 6 .int (.ex 5 .int (.conj (.rel (.pre 11) [.var 6, φ, .var 5])
            (.disj (.eq (.var 6) (.var 2)) (.eq (.var 5) (.var 2)))))))))

def lookupQ : Query := ⟨[], [.const (.bool true)], lookupF⟩

def P (x : Str) : Params := ⟨[.atom (.str x)], [], [], .prin 0, none⟩

def look (S : Struct) (x : Str) : List (List Val) := evalQ Hx lookupQ S (P x)

/-- The definable hashes give the assumed values: `i1` and `fp` for x, w and q. -/
def rankQ : Query :=
  ⟨[], [.var 2, .add (.var 3) (.const (.int 1))],
    .letSum 2 [(0, .str)] (.const (.int 1)) (.conj (.rel (.pre 12) [.var 0]) (le (.var 0) dH))
      (.letSum 3 [(1, .str)] (.const (.int 1)) (.conj (.rel (.pre 13) [.var 1]) (le (.var 1) dF))
        (.eq (.const (.int 0)) (.const (.int 0))))⟩

theorem ranks :
    evalQ Hx rankQ S6 (P sx) = [[.int 1, .int 3]] ∧ evalQ Hx rankQ S6 (P sw) = [[.int 3, .int 3]] ∧
    evalQ Hx rankQ S6 (P su) = [[.int 3, .int 12]] ∧ evalQ Hx rankQ S6 (P sq) = [[.int 0, .int 7]] := by
  decide

/-- x is found (in B1); y and z are found; u is found in B3. -/
theorem look_inserted :
    look S6 sx = [[.bool true]] ∧ look S6 sy = [[.bool true]] ∧ look S6 sz = [[.bool true]] ∧
    look S6 su = [[.bool true]] := by decide

/-- Step 5's false positive: `w` (fp 3, i1 = 3) was never inserted, and `lookup(w)` is true. -/
theorem look_false_positive : look S6 sw = [[.bool true]] := by decide

/-- A never-inserted item without a colliding fingerprint is not found. -/
theorem look_absent : look S6 sq = [] := by decide

/-- With the second 3 parked as victim `(3, 3)`, `x` is still found (through the victim slot
or B1), and `q` is still not. -/
theorem look_victim : look S6v sx = [[.bool true]] ∧ look S6v sq = [] := by decide

/-- Victim only: `x` is found through the victim slot alone (`Vic(3, 3, alt = 1)`, `i1(x) = 1`);
after the victim is cleared it would not be (`look_victim_needed`). -/
theorem look_victim_only : look SVo sx = [[.bool true]] := by decide
theorem look_victim_needed : look (fun r => if r = .pre 11 then [] else SVo r) sx = [] := by decide

/-! ## The O(1) hash check used by operations (witnessed rank)

Operations have a witness, so `insert`/`delete` do not count splits: the witness supplies the
rank `r` (`WIT_0(r)`), and two guards check it with index probes on the ranked split table
`14 = SHr(r:Int, s:Str)` (`s_0 = ""`, `s_r = [r]`):
* functional: `¬∃r r′. WIT_0(r) ∧ WIT_0(r′) ∧ ¬(r = r′)`;
* correct: `∃r s. WIT_0(r) ∧ SHr(r, s) ∧ s ≤ dH ∧ ¬∃s′. SHr(r + 1, s′) ∧ s′ ≤ dH`.
Under every witness they pass iff the witness is exactly `{(i1(x))}`. -/

def SR : Struct
  | .pre 14 => [[.int 0, .str []], [.int 1, .str (one 1)], [.int 2, .str (one 2)], [.int 3, .str (one 3)]]
  | _ => []

def gFun : Formula :=
  .neg (.ex 0 .int (.ex 1 .int (.conj (.wit 0 [.var 0]) (.conj (.wit 0 [.var 1])
    (.neg (.eq (.var 0) (.var 1)))))))
def gRank : Formula :=
  .ex 0 .int (.ex 1 .str (.conj (.wit 0 [.var 0]) (.conj (.rel (.pre 14) [.var 0, .var 1])
    (.conj (le (.var 1) dH) (.neg (.ex 2 .str (.conj (.rel (.pre 14) [.add (.var 0) (.const (.int 1)), .var 2])
      (le (.var 2) dH))))))))

def PW (x : Str) (rs : List Int) : Params := ⟨[.atom (.str x)], rs.map (fun r => (0, [.int r])), [], .prin 0, none⟩

def checkRank (x : Str) (rs : List Int) : Bool := eval Hx gFun SR (PW x rs) && eval Hx gRank SR (PW x rs)

/-- The honest witness passes (x: 1, u: 3, q: 0); wrong, missing or double witnesses fail. -/
theorem rank_witness :
    checkRank sx [1] = true ∧ checkRank su [3] = true ∧ checkRank sq [0] = true ∧
    checkRank sx [0] = false ∧ checkRank sx [2] = false ∧ checkRank sx [] = false ∧
    checkRank sx [1, 2] = false := by decide

#print axioms look_false_positive
#print axioms look_victim_needed
#print axioms rank_witness

end Quintessence.Validation.V3.C2.Run
