/-!
# V3-I3: Preisach Memory Bank PMB(N, w, m) — inconsistency witness and example run

Status: challenge-specific, standalone. No `sorry`, no `native_decide`.

I3 declares the state of a cell to be "a history modulo the congruence *same relay configuration
and same current input*" (its Identity paragraph, its `config_equal`), and lists `memory(c) = D` as
an observation. `memory` is **not** a function of that state:

* `witness`: with `N = 4`, `w ≡ 1`, `m = 2`, cell 0 receives `apply(0,1); apply(0,0)` and cell 1
  receives nothing. Both cells have every relay at 0 and input 0, so `config_equal(0,1) = true`,
  but `memory(0) = (1, 0)` and `memory(1) = (0)`.
* `witness_N1`: the same with `N = 1` (the smallest instance).

Also checked: I3's example run (relay counts 10, 4, 7, 6, 10, the `D` column, the wiping-out
equivalence, `predict`), and agreement of the history definition of the relays with the incremental
rule on those histories (PO1 on instances).
-/

namespace Quintessence.Validation.V3.I3

/-- Hysterons `(α, β)` with `0 ≤ β < α ≤ N`. -/
def hyst (N : Nat) : List (Nat × Nat) :=
  (List.range (N + 1)).flatMap (fun a => (List.range a).map (fun b => (a, b)))

/-- I3's history definition: `s(α,β) = 1` iff some `h_τ ≥ α` and every later `h_τ' > β`. -/
def relayHist (h : List Nat) (ab : Nat × Nat) : Bool :=
  (List.range h.length).any fun τ =>
    decide (ab.1 ≤ h.getD τ 0) &&
      (List.range h.length).all fun τ' => decide (τ' ≤ τ) || decide (ab.2 < h.getD τ' 0)

/-- The incremental rule: `u ≥ α` sets, `u ≤ β` resets, otherwise unchanged; from all zeros. -/
def relayInc (h : List Nat) (ab : Nat × Nat) : Bool :=
  h.tail.foldl (fun s u => if ab.1 ≤ u then true else if u ≤ ab.2 then false else s) false

def config (N : Nat) (h : List Nat) : List Bool := (hyst N).map (relayHist h)
def output (N : Nat) (h : List Nat) : Nat := ((config N h).filter id).length   -- w ≡ 1

/-- Index of the last occurrence of the max (or min) of `h[start..]`. -/
def lastArg (better : Nat → Nat → Bool) (h : List Nat) (start : Nat) : Nat :=
  (List.range h.length).foldl
    (fun best i => if i < start then best
      else if better (h.getD i 0) (h.getD best 0) || h.getD i 0 == h.getD best 0 then i else best)
    start

/-- I3's dominant-extremum sequence `D` (with consecutive duplicates removed). -/
def memD (h : List Nat) : List Nat :=
  let T := h.length - 1
  let rec go (fuel start : Nat) (isMax : Bool) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let i := lastArg (if isMax then (fun a b => decide (a > b)) else (fun a b => decide (a < b))) h start
      let acc' := if acc.getLast? = some (h.getD i 0) then acc else acc ++ [h.getD i 0]
      if i = T then acc' else go f i (!isMax) acc'
  go (h.length + 1) 0 true []

def configEqual (N : Nat) (h1 h2 : List Nat) : Bool :=
  config N h1 == config N h2 && h1.getLast? == h2.getLast?

/-- **The inconsistency.** Same relay configuration and input (I3's state, `config_equal`),
different `memory`. -/
theorem witness :
    configEqual 4 [0, 1, 0] [0] = true ∧ memD [0, 1, 0] = [1, 0] ∧ memD [0] = [0] := by decide

theorem witness_N1 :
    configEqual 1 [0, 1, 0] [0] = true ∧ memD [0, 1, 0] ≠ memD [0] := by decide

/-- I3's example run (N = 4, w ≡ 1): outputs and `D`. -/
theorem ex_run :
    (output 4 [0, 4], memD [0, 4]) = (10, [4]) ∧
    (output 4 [0, 4, 1], memD [0, 4, 1]) = (4, [4, 1]) ∧
    (output 4 [0, 4, 1, 3], memD [0, 4, 1, 3]) = (7, [4, 1, 3]) ∧
    (output 4 [0, 4, 1, 3, 2], memD [0, 4, 1, 3, 2]) = (6, [4, 1, 3, 2]) ∧
    (output 4 [0, 4, 1, 3, 2, 4], memD [0, 4, 1, 3, 2, 4]) = (10, [4]) := by decide

/-- The wiping-out equivalence of the example, and `predict(0, [2, 4])` from `D = (4,1,3)`. -/
theorem ex_equiv :
    configEqual 4 [0, 4, 2, 1, 3] [0, 4, 1, 3] = true ∧ memD [0, 4, 2, 1, 3] = [4, 1, 3] ∧
    [output 4 [0, 4, 1, 3, 2], output 4 [0, 4, 1, 3, 2, 4]] = [6, 10] := by decide

/-- PO1 on the example histories and the witness: history definition = incremental rule. -/
theorem po1_instances :
    [[0, 4], [0, 4, 1], [0, 4, 1, 3], [0, 4, 1, 3, 2], [0, 4, 1, 3, 2, 4], [0, 4, 2, 1, 3],
      [0, 1, 0], [0]].all (fun h => (hyst 4).all (fun ab => relayHist h ab == relayInc h ab))
      = true := by decide

end Quintessence.Validation.V3.I3

#print axioms Quintessence.Validation.V3.I3.witness
#print axioms Quintessence.Validation.V3.I3.ex_run
