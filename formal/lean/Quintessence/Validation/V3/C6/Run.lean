import Quintessence.C5.L5

/-!
# V3-C6: term, phrase and docFreq observers on searcher snapshots, evaluated by the C-5 machine's L₅ evaluator

Status: **Machine-checked** by kernel evaluation (`decide +kernel`) of `Quintessence.C5.evalQ`
(C5 model; C-5.6 §1.0F) on a hand-written structure: the template's `V_K` content after steps
1–4 of the example run (`validation/results/round3/V3-C6.md` §2). Nothing is installed or
invoked; this checks the observers **as written in L₅**, on segment-local docIDs that a merge
renumbers. It does not check A0–A5.

Heads (numbers arbitrary): `30 = Post(seg, doc, pos, tok:Str)`, `31 = DocId(seg, doc, id)`,
`32 = Del(seg, doc, gen)` (a live-docs generation: deleted from generation `gen` on),
`33 = SSeg(searcher, seg)` (the searcher's point-in-time segment list), `34 = SGen(searcher, gen)`.
Every column except `tok` is `Int`.

Layout: segment 1 = {doc 0: d1 "the quick brown fox", doc 1: d2 "quick brown dogs"} (refresh →
searcher 1, gen 1). `update_document(1, "lazy fox")`: segment 2 = {doc 0: d1'}, and `Del(1, 0, 2)`
(refresh → searcher 2, gen 2). `force_merge(1)`: segment 3 = {doc 0: d2, doc 1: d1'} (docIDs
renumbered; refresh → searcher 3, gen 3).
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.V3.C6.Run

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def tThe : Str := [116]
def tQuick : Str := [113]
def tBrown : Str := [98]
def tFox : Str := [102]
def tDogs : Str := [100]
def tLazy : Str := [108]

def post (sg d p : Int) (t : Str) : List Val := [.int sg, .int d, .int p, .str t]

def S : Struct
  | .pre 30 => [post 1 0 0 tThe, post 1 0 1 tQuick, post 1 0 2 tBrown, post 1 0 3 tFox,
                post 1 1 0 tQuick, post 1 1 1 tBrown, post 1 1 2 tDogs,
                post 2 0 0 tLazy, post 2 0 1 tFox,
                post 3 0 0 tQuick, post 3 0 1 tBrown, post 3 0 2 tDogs,
                post 3 1 0 tLazy, post 3 1 1 tFox]
  | .pre 31 => [[.int 1, .int 0, .int 1], [.int 1, .int 1, .int 2], [.int 2, .int 0, .int 1],
                [.int 3, .int 0, .int 2], [.int 3, .int 1, .int 1]]
  | .pre 32 => [[.int 1, .int 0, .int 2]]
  | .pre 33 => [[.int 1, .int 1], [.int 2, .int 1], [.int 2, .int 2], [.int 3, .int 3]]
  | .pre 34 => [[.int 1, .int 1], [.int 2, .int 2], [.int 3, .int 3]]
  | _ => []

def le (a b : Term) : Formula := .disj (.lt a b) (.eq a b)

/-- `live($0; sg, d)`: in the searcher's segments and not deleted at the searcher's generation.
Variables: sg = 1, d = 2, g = 5, g0 = 6. -/
def liveF : Formula :=
  .conj (.rel (.pre 33) [.arg 0, .var 1])
    (.neg (.ex 5 .int (.ex 6 .int (.conj (.rel (.pre 32) [.var 1, .var 2, .var 5])
      (.conj (.rel (.pre 34) [.arg 0, .var 6]) (le (.var 5) (.var 6)))))))

/-- `term($1)` on searcher `$0`: `{id : ∃sg d p. live ∧ DocId(sg, d, id) ∧ Post(sg, d, p, $1)}`. -/
def termQ : Query :=
  ⟨[(0, .int)], [.var 0],
    .ex 1 .int (.ex 2 .int (.ex 3 .int (.conj liveF (.conj (.rel (.pre 31) [.var 1, .var 2, .var 0])
      (.rel (.pre 30) [.var 1, .var 2, .var 3, .arg 1])))))⟩

/-- `phrase([$1, $2])`: consecutive positions `p`, `p + 1` in the same document. -/
def phraseQ : Query :=
  ⟨[(0, .int)], [.var 0],
    .ex 1 .int (.ex 2 .int (.ex 3 .int (.conj liveF (.conj (.rel (.pre 31) [.var 1, .var 2, .var 0])
      (.conj (.rel (.pre 30) [.var 1, .var 2, .var 3, .arg 1])
        (.rel (.pre 30) [.var 1, .var 2, .add (.var 3) (.const (.int 1)), .arg 2]))))))⟩

/-- BM25's `docFreq($1)` for searcher `$0`: documents of its segments containing the term,
**deleted or not** (`[n := Σ_{sg,d}[1 : SSeg($0, sg) ∧ ∃p. Post(sg, d, p, $1)]]`). -/
def dfQ : Query :=
  ⟨[], [.var 10],
    .letSum 10 [(1, .int), (2, .int)] (.const (.int 1))
      (.conj (.rel (.pre 33) [.arg 0, .var 1]) (.ex 3 .int (.rel (.pre 30) [.var 1, .var 2, .var 3, .arg 1])))
      (.eq (.const (.int 0)) (.const (.int 0)))⟩

def P1 (s : Int) (t : Str) : Params := ⟨[.atom (.int s), .atom (.str t)], [], [], .prin 0, none⟩
def P2 (s : Int) (t u : Str) : Params := ⟨[.atom (.int s), .atom (.str t), .atom (.str u)], [], [], .prin 0, none⟩

def term (s : Int) (t : Str) := evalQ id termQ S (P1 s t)
def phrase (s : Int) (t u : Str) := evalQ id phraseQ S (P2 s t u)
def df (s : Int) (t : Str) := evalQ id dfQ S (P1 s t)

/-! Hit sets are output as sets (decoder `set`); the evaluator's list order is not observable. -/

/-- Step 2 (S1): term "quick" → {1, 2}. -/
theorem ex_S1_quick : (term 1 tQuick).length = 2 ∧ [.int 1] ∈ term 1 tQuick ∧ [.int 2] ∈ term 1 tQuick := by
  decide +kernel
/-- Step 2 (S1): phrase "brown fox" → {1}. -/
theorem ex_S1_phrase : phrase 1 tBrown tFox = [[.int 1]] := by
  decide +kernel

/-- Step 3 (searcher S2): "quick" → {2}; "fox" → {1}; "brown fox" → {}. -/
theorem ex_S2 : term 2 tQuick = [[.int 2]] ∧ term 2 tFox = [[.int 1]] ∧ phrase 2 tBrown tFox = [] := by
  decide +kernel

/-- Step 4: `docFreq("quick")` is 2 on S2 and 1 on S3 (after `force_merge(1)`), and the hit sets
by external id are equal although the docIDs were renumbered. -/
theorem ex_S3 : df 2 tQuick = [[.int 2]] ∧ df 3 tQuick = [[.int 1]] ∧
    term 3 tQuick = [[.int 2]] ∧ term 3 tFox = [[.int 1]] ∧ phrase 3 tBrown tFox = [] := by
  decide +kernel

#print axioms ex_S1_quick
#print axioms ex_S1_phrase
#print axioms ex_S2
#print axioms ex_S3

end Quintessence.Validation.V3.C6.Run
