/-!
# Stage D round 3, V3-C4: the suffix-automaton template `K_SAM`, modelled as relational updates

Status: **NOT machine-checked in this final form (resource rule).** A check with the binary bound
at 7 was killed by the watchdog (`lowfree`, peak 11 635 MB); per the brief, Lean was then stopped
for this file and the bound was put back to 5 without a re-check. See `V3-C4.md` §6 for the
earlier runs (the example theorems were kernel-checked in run 2).

**What this file is.** A pure-Lean model of the *program semantics* of template `K_SAM`
(V3-C4.md §2). It is **not** a run on the C5 machine.
* States are keyed by `(fe, len)`: the first end position and the length of the longest member of
  the endpos class. That pair is a canonical name of the class. A fresh state at step `i` is
  `(i, i)`. A clone of `q` is `(fe q, len p + 1)`.
* `extend` is written as one simultaneous update, read off the pre-state, in the shape of the
  L₅ programs: the chain is the reflexive suffix-link closure from `last = (n, n)`; the new
  transitions go to every chain member above the first one with a `c`-edge; there is a clone
  branch; and the redirect set is "chain members from `p*` down, while `δ(·, c) = q`".
* `distinct_factors` is maintained incrementally (`df += len cur − len(link cur)`).
* `count` comes from a counts table that a `finalise` witness supplies and the template checks by
  the local equation `cnt q = [q non-clone] + Σ_{link r = q} cnt r`.

**What is checked by `decide`.**
* the challenge's example (`w = "abb"`): states, transitions, links, the clone, and every query;
* an **exhaustive** check for every word over `{a, b}` of length ≤ 5 and every word over
  `{a, b, c}` of length ≤ 3, against brute-force `endpos`. It covers: language (`contains` = factors,
  terminal acceptance = suffixes) for all `u` with `|u| ≤ |w| + 1`; state identity (equal states ⇔ equal
  `endpos`, every state reached); a state count equal to the number of `endpos` classes
  (minimality, through the classical Nerode correspondence [IA]); the size bounds of invariant 4;
  `len(link q) < len q`; determinism; the incremental `distinct_factors`; `count`; `first_end`;
  and the local count equations.

These are finite checks, not theorems for all `w` (obligations 1–4 and 6 are MC only on these
instances). The general statements are classical (Blumer et al. 1985) and are IA here.
-/

namespace Quintessence.Validation.V3.C4

abbrev Stt := Nat × Nat

def q0 : Stt := (0, 0)

structure SAM where
  n : Nat
  w : List Nat
  qs : List Stt
  tr : List (Stt × Nat × Stt)
  lk : List (Stt × Stt)
  df : Nat
  deriving Repr

def init : SAM := ⟨0, [], [q0], [], [], 0⟩

def delta (tr : List (Stt × Nat × Stt)) (s : Stt) (c : Nat) : Option Stt :=
  (tr.find? (fun e => e.1 == s && e.2.1 == c)).map (·.2.2)

def linkOf (lk : List (Stt × Stt)) (s : Stt) : Option Stt := (lk.find? (·.1 == s)).map (·.2)

/-- The reflexive suffix-link chain from `s` (the TC of the L₅ programs); fuel = `len s`. -/
def chain (lk : List (Stt × Stt)) : Nat → Stt → List Stt
  | 0, s => [s]
  | k + 1, s => s :: match linkOf lk s with
    | none => []
    | some t => chain lk k t

/-- `extend(c)` as one simultaneous update over the pre-state. -/
def extend (A : SAM) (c : Nat) : SAM :=
  let last : Stt := (A.n, A.n)
  let cur : Stt := (A.n + 1, A.n + 1)
  let ch := chain A.lk A.n last
  let hasC := fun (s : Stt) => (delta A.tr s c).isSome
  -- new edges: chain members s such that no chain member of len ≥ len s has a c-edge
  let pre := ch.filter (fun s => ch.all (fun s' => decide (s'.2 < s.2) || !hasC s'))
  let tr1 := A.tr ++ pre.map (fun s => (s, c, cur))
  let base : SAM := { A with n := A.n + 1, w := A.w ++ [c], qs := A.qs ++ [cur], tr := tr1 }
  match (ch.filter hasC).head? with
  | none => { base with lk := A.lk ++ [(cur, q0)], df := A.df + cur.2 }
  | some p =>
    match delta A.tr p c with
    | none => base
    | some q =>
      if p.2 + 1 = q.2 then { base with lk := A.lk ++ [(cur, q)], df := A.df + cur.2 - q.2 }
      else
        let cl : Stt := (q.1, p.2 + 1)
        -- copied from the transitions of q *including* a new edge q –c→ cur (when q ∈ pre)
        let copied := (tr1.filter (fun e => e.1 == q)).map (fun e => (cl, e.2.1, e.2.2))
        let red := ch.filter (fun s => decide (s.2 ≤ p.2) &&
          ch.all (fun s' => decide (s'.2 < s.2) || decide (p.2 < s'.2) || delta A.tr s' c == some q))
        let tr2 := tr1.filter (fun e => !(e.2.1 == c && e.2.2 == q && red.contains e.1)) ++
          red.map (fun s => (s, c, cl)) ++ copied
        let lk2 := A.lk.filter (fun e => e.1 != q) ++ [(q, cl), (cur, cl)] ++
          (match linkOf A.lk q with | some l => [(cl, l)] | none => [])
        { base with qs := A.qs ++ [cur, cl], tr := tr2, lk := lk2, df := A.df + cur.2 - cl.2 }

def build (w : List Nat) : SAM := w.foldl extend init

/-! ## Queries -/

def run (A : SAM) : List Nat → Option Stt
  | u => u.foldl (fun s c => s.bind (fun s => delta A.tr s c)) (some q0)

def contains (A : SAM) (u : List Nat) : Bool := (run A u).isSome
def terminals (A : SAM) : List Stt := chain A.lk A.n (A.n, A.n)
def isSuffix (A : SAM) (u : List Nat) : Bool :=
  match run A u with
  | some s => (terminals A).contains s
  | none => false

/-- Non-clone states are exactly `(i, i)`, `i ≥ 1` (one per end position). -/
def nonclone (q : Stt) : Bool := q.1 == q.2 && q.2 != 0

/-- Subtree count: the number of non-clone states whose link chain reaches `q`. -/
def cnt (A : SAM) (q : Stt) : Nat :=
  (List.range A.n).countP (fun i => (chain A.lk (i + 1) (i + 1, i + 1)).contains q)

def count (A : SAM) (u : List Nat) : Nat :=
  if u = [] then A.n + 1 else
  match run A u with
  | some q => cnt A q
  | none => 0

def firstEnd (A : SAM) (u : List Nat) : Option Nat := (run A u).map (·.1)
def stateOf (A : SAM) (u : List Nat) : Option Stt := run A u

/-- `Σ_{q ≠ q0} (len q − len(link q))`. -/
def dfSum (A : SAM) : Nat :=
  ((A.qs.filter (· != q0)).map (fun q => q.2 - ((linkOf A.lk q).getD q0).2)).sum

/-- The local count equation the template's `finalise` guard checks, for the honest table. -/
def cntLocalOK (A : SAM) : Bool :=
  A.qs.all fun q => q == q0 ||
    cnt A q == (if nonclone q then 1 else 0) +
      ((A.qs.filter (fun r => linkOf A.lk r == some q)).map (cnt A)).sum

/-! ## Brute force -/

def isSuffixOf (u w : List Nat) : Bool := decide (u.length ≤ w.length) && w.drop (w.length - u.length) == u
def endpos (w u : List Nat) : List Nat := (List.range (w.length + 1)).filter (fun i => isSuffixOf u (w.take i))
def isFactor (w u : List Nat) : Bool := !(endpos w u).isEmpty

/-- All words over `{0..a-1}` of length ≤ k. -/
def words (a : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => [] :: ((List.range a).flatMap fun c => (words a k).map (c :: ·))

def dedupL {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupL xs else x :: dedupL xs

def factors (w : List Nat) (a : Nat) : List (List Nat) := (words a w.length).filter (isFactor w)

def allOK (a : Nat) (w : List Nat) : Bool :=
  let A := build w
  let n := w.length
  let us := words a (n + 1)
  let fs := dedupL (factors w a)
  -- language and suffixes
  us.all (fun u => contains A u == isFactor w u && isSuffix A u == isSuffixOf u w) &&
  -- count and first_end
  us.all (fun u => count A u == (endpos w u).length && firstEnd A u == (endpos w u).head?) &&
  -- state identity: same state iff same endpos
  fs.all (fun u => fs.all (fun v => (stateOf A u == stateOf A v) == (endpos w u == endpos w v))) &&
  -- every state is reached by a factor; states are distinct; |Q| = number of endpos classes
  A.qs.all (fun q => fs.any (fun u => stateOf A u == some q)) &&
  decide (dedupL A.qs = A.qs) &&
  decide (A.qs.length = (dedupL (fs.map (endpos w))).length) &&
  -- size bounds (invariant 4)
  -- the challenge's literal bound max(1, 2n−1) holds for n ≥ 2; for n = 1 it is false (`inv4_false_n1`)
  (decide (n < 2) || decide (A.qs.length ≤ max 1 (2 * n - 1))) && decide (A.qs.length ≤ max (n + 1) (2 * n - 1)) &&
  (decide (n < 3) || decide (A.tr.length ≤ 3 * n - 4)) &&
  -- links: one per non-initial state, strictly shorter
  A.qs.all (fun q => q == q0 || (A.lk.filter (·.1 == q)).length == 1) &&
  A.lk.all (fun e => decide (e.2.2 < e.1.2)) &&
  -- determinism
  A.tr.all (fun e => (A.tr.filter (fun e' => e'.1 == e.1 && e'.2.1 == e.2.1)).length == 1) &&
  -- distinct_factors, incremental and by formula, equals |F(w) \ {ε}|
  A.df == fs.length - 1 && dfSum A == fs.length - 1 &&
  -- the finalise guard's local equations hold for the true counts
  cntLocalOK A

/-! ## The challenge's example: w = "abb" (a = 0, b = 1) -/

def abb : SAM := build [0, 1, 1]

def sameSet {α : Type} [DecidableEq α] (l m : List α) : Bool :=
  l.all (· ∈ m) && m.all (· ∈ l) && l.length == m.length

/-- States 0..4 of the challenge are `(0,0)`, `(1,1)`, `(2,2)`, `(3,3)` and the clone `(2,1)`. -/
theorem ex_states : sameSet abb.qs [(0, 0), (1, 1), (2, 2), (3, 3), (2, 1)] = true := by decide

/-- Transitions: 0–a→1, 1–b→2, 0–b→4 (redirected), 2–b→3, 4–b→3 (copied). -/
theorem ex_trans : sameSet abb.tr
    [((0, 0), 0, (1, 1)), ((1, 1), 1, (2, 2)), ((0, 0), 1, (2, 1)), ((2, 2), 1, (3, 3)),
     ((2, 1), 1, (3, 3))] = true := by decide

/-- Links: link(1)=0, link(2)=4, link(3)=4, link(4)=0. -/
theorem ex_links : sameSet abb.lk [((1, 1), (0, 0)), ((2, 2), (2, 1)), ((3, 3), (2, 1)), ((2, 1), (0, 0))] = true := by
  decide

theorem ex_df : abb.df = 5 ∧ dfSum abb = 5 := by decide
theorem ex_count : count abb [1] = 2 ∧ count abb [1, 1] = 1 := by decide
theorem ex_first_end : firstEnd abb [1] = some 2 ∧ firstEnd abb [1, 0] = none := by decide
theorem ex_terminals : sameSet (terminals abb) [(3, 3), (2, 1), (0, 0)] = true := by decide
theorem ex_is_suffix : isSuffix abb [1, 1] = true ∧ isSuffix abb [0, 1] = false := by decide
theorem ex_state_of : stateOf abb [1, 1] = stateOf abb [0, 1, 1] ∧ stateOf abb [1, 1] = some (3, 3) := by
  decide

/-! ## Exhaustive finite checks -/

/-- **The challenge's invariant 4 is false at `n = 1`** (counterexample: `w = "a"`, which is the
challenge's own first construction step): the automaton has 2 states, but `max(1, 2n−1) = 1`. Two
states are necessary: `ε` and `a` have different endpos sets (`{0,1}` and `{1}`). -/
theorem inv4_false_n1 : (build [0]).qs.length = 2 ∧ ¬ (2 ≤ max 1 (2 * 1 - 1)) ∧
    endpos [0] [] ≠ endpos [0] [0] := by decide

theorem exhaustive_binary : (words 2 5).all (allOK 2) = true := by decide +kernel
theorem exhaustive_ternary : (words 3 3).all (allOK 3) = true := by decide +kernel

end Quintessence.Validation.V3.C4

#print axioms Quintessence.Validation.V3.C4.exhaustive_binary
#print axioms Quintessence.Validation.V3.C4.ex_trans
