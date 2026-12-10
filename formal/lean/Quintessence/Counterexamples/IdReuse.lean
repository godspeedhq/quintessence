/-!
# R1-T2 (X5): identity reuse in C-D1, made precise

Status: **Machine-checked counterexample, with a precisely identified hidden
assumption** (Partially confirmed; see F-003).

Informal claim (R1 §3 X5, Lean target R1-T2): "Under 'fresh ∉ adom', there exists
a trace of D1's tree spec on which the representation's `relabel` succeeds and the
spec's fails."

Clauses of C-D1 modelled (quoted from `foundations/candidates/C-D1-observational.md`):
* P4: "For each tuple t in the result of Q-query `q_j`, the core allocates one fresh
  `z_j(t) ∈ Id` **not in the active domain**."
* G5: "Ids are only created by the core, never reused **while present**, never forged."
* §2.2: "the result is unique up to Id-renaming fixing `adom(s)`"; P2: "States are
  compared up to renaming of Ids".
* §4.3 (tree S): "Identity is *referential*: nodes persist across moves." `relabel(n, l)`
  and `deleteSubtree(n)` fail (`absent`) if `n` is not a node.
* A1: "there is a bijection `ι_s : ent_σ(s) ≅ ent(α(s))_σ`" (per state `s`).
* A3: "an input translation that is itself an equality-preserving map on atoms and
  entities, such that for all reachable s: … `m(α(s), in) = err(e)` iff
  `m̂(s, in^) = err(e^)`".
* A6: "If an entity of S persists across m …, then ι maps it to the *same* Id before
  and after m̂."

Model (a fragment of the §4.3 tree, closed under the operations used): the root
plus a list of leaf children `(id, label)`; `insertChild(root, 1, l)`,
`deleteSubtree(n)` for a leaf `n`, and `relabel(n, l)`. The root has the fixed Id
`0`. Sibling order plays no role in the trace and is not modelled. S and E share
this code and differ only in allocation:
* S (the spec): referential identity, so a newly inserted node is a new entity
  (entity supply is a counter). **This reading of S is an assumption**: it is what
  makes `relabel(n)` fail after `n` is deleted and another node is inserted.
* E (C-D1's representation): the core picks any Id not in `adom`, modelled by an
  oracle `alloc` with `alloc ids ∉ ids`.

Findings, all machine-checked below:
1. `maxPlusOne` (Id = 1 + largest Id in adom) is an admissible P4 allocator, and on
   the R1 trace it re-issues the deleted node's Id (`E_trace`); S's step 4 fails
   with `absent` while E's succeeds and relabels the *new* node.
2. G5 and A6 are **not** violated (G5 only forbids reuse "while present";
   `g5_holds`).
3. A3 fails under the reading where the input translation is a single map on
   entities consistent with `ι` (clients hold Ids as handles):
   `A3_fails_global_translation`, `no_injective_global_translation`.
4. A3 does **not** fail under a per-state input translation `in ↦ in^_s`, which
   can send the deleted entity to a dead Id (`per_state_translation_escapes`). Such
   a translation is not computable by a client holding Ids: it depends on the S
   history. So X5 depends on the unstated assumption that handles (Ids) outlive
   the operation that returned them.
5. The two post-states under two admissible allocators are equal up to a renaming
   fixing `adom` (exactly C-D1's state equality), yet the stale handle gives
   different results: C-D1's notion of state equality is not a congruence for
   operations whose inputs are retained Ids (`renaming_but_distinguishable`).
6. A monotone allocator (C-D2's `Alloc`) removes the counterexample
   (`monotone_fix`).
-/

namespace Quintessence.Counterexamples.D1Reuse

/-- Leaf children of the root: `(id, label)`. The root itself is Id `0`. -/
abbrev Leaves := List (Nat × Nat)

/-- Active domain of Ids (root included). -/
def adom (l : Leaves) : List Nat := 0 :: l.map Prod.fst

def live (l : Leaves) (x : Nat) : Bool := (l.map Prod.fst).contains x

/-- `deleteSubtree(x)` on a leaf: fails (`none` = `absent`) if `x` is not a node. -/
def del (l : Leaves) (x : Nat) : Option Leaves :=
  if live l x then some (l.filter (·.1 != x)) else none

/-- `relabel(x, b)`: fails (`absent`) if `x` is not a node. -/
def relabel (l : Leaves) (x b : Nat) : Option Leaves :=
  if live l x then some (l.map fun e => if e.1 == x then (e.1, b) else e) else none

/-- E's `insertChild(root, 1, b)`: the core allocates `z := alloc (adom l)`. -/
def insE (alloc : List Nat → Nat) (l : Leaves) (b : Nat) : Nat × Leaves :=
  let z := alloc (adom l); (z, (z, b) :: l)

/-- An allocator is admissible for C-D1 P4 iff it never returns an Id in `adom`. -/
def Admissible (alloc : List Nat → Nat) : Prop := ∀ ids, alloc ids ∉ ids

/-- One admissible allocator: one more than the largest Id in the active domain. -/
def maxPlusOne (ids : List Nat) : Nat := ids.foldr max 0 + 1

theorem le_foldr_max : ∀ (ids : List Nat) x, x ∈ ids → x ≤ ids.foldr max 0
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max ys x h) (Nat.le_max_right _ _)

theorem maxPlusOne_admissible : Admissible maxPlusOne := by
  intro ids h
  have := le_foldr_max ids _ h
  simp [maxPlusOne] at this; omega

/-- S's state: live leaves (entity, label) and the entity supply. -/
structure SState where
  leaves : Leaves
  next : Nat

/-- S's `insertChild`: a new node is a new entity (referential identity). -/
def insS (s : SState) (b : Nat) : Nat × SState := (s.next, ⟨(s.next, b) :: s.leaves, s.next + 1⟩)

/-! ## The R1 trace: `insertChild a; deleteSubtree n; insertChild b; relabel n c` -/

def a : Nat := 10
def b : Nat := 20
def c : Nat := 30

-- E (C-D1 representation, allocator `maxPlusOne`)
def e0 : Leaves := []
def h : Nat := (insE maxPlusOne e0 a).1          -- handle returned by step 1
def e1 : Leaves := (insE maxPlusOne e0 a).2
def e2 : Leaves := (del e1 h).getD []
def hm : Nat := (insE maxPlusOne e2 b).1         -- Id of the new node m
def e3 : Leaves := (insE maxPlusOne e2 b).2

-- S (spec)
def s0 : SState := ⟨[], 1⟩
def n : Nat := (insS s0 a).1                     -- entity n
def s1 : SState := (insS s0 a).2
def s2 : SState := ⟨(del s1.leaves n).getD [], s1.next⟩
def m : Nat := (insS s2 b).1                     -- entity m
def s3 : SState := (insS s2 b).2

/-- **E side.** Step 2 succeeds, the new node gets the *same* Id as the deleted
one, and step 4 (`relabel h c`) succeeds, relabelling the new node. -/
theorem E_trace :
    (del e1 h).isSome ∧ hm = h ∧ relabel e3 h c = some [(h, c)] := by decide

/-- **S side.** `n ≠ m`, and step 4 (`relabel n c`) fails with `absent`. -/
theorem S_trace : (del s1.leaves n).isSome ∧ n ≠ m ∧ relabel s3.leaves n c = none := by
  decide

/-- **G5 holds** along the trace: each allocation is outside the active domain,
so Ids are never reused *while present*. -/
theorem g5_holds : h ∉ adom e0 ∧ hm ∉ adom e2 :=
  ⟨maxPlusOne_admissible _, maxPlusOne_admissible _⟩

/-- `ι` at the two states after the insertions (each a bijection onto the single
live non-root entity): `ι_{s1} n = h` and `ι_{s3} m = hm`. A6 constrains `ι`
only for entities that persist across a step; `n` does not persist past step 2
and `m` is new at step 3, so A6 imposes nothing here. -/
def ι1 (e : Nat) : Option Nat := if e = n then some h else none
def ι3 (e : Nat) : Option Nat := if e = m then some hm else none

theorem ι_bijective_on_live :
    s1.leaves.map Prod.fst = [n] ∧ e1.map Prod.fst = [h] ∧ ι1 n = some h ∧
    s3.leaves.map Prod.fst = [m] ∧ e3.map Prod.fst = [hm] ∧ ι3 m = some hm := by decide

/-- **A3 fails under a global input translation.** If the input translation is one
map `tr` on entities that agrees with `ι` where the entity is live (so a client's
handle for `n` is `h`), then at the reachable state `s3` the S-operation
`relabel(n, c)` fails with `absent` while `relabel(tr n, c)` succeeds in E. -/
theorem A3_fails_global_translation (tr : Nat → Nat) (htr : tr n = h) :
    relabel s3.leaves n c = none ∧ (relabel e3 (tr n) c).isSome := by
  rw [htr]; decide

/-- No *injective* ("equality-preserving") global translation agrees with `ι` on
both live entities. -/
theorem no_injective_global_translation (tr : Nat → Nat) (h1 : tr n = h) (h3 : tr m = hm) :
    ¬ (∀ x y, tr x = tr y → x = y) := by
  intro hinj
  have : n = m := hinj n m (by rw [h1, h3]; decide)
  exact absurd this (by decide)

/-- **Hidden assumption.** With a *per-state* input translation, A3 survives on this
trace: at `s3`, send the dead entity `n` to a dead Id (`99`) and `m` to `hm`. This
translation is injective on `{n, m}` and makes E fail exactly as S does. It cannot
be computed from the client's handle `h` alone. -/
theorem per_state_translation_escapes :
    ∃ tr3 : Nat → Nat, tr3 m = hm ∧ tr3 n ≠ tr3 m ∧
      relabel e3 (tr3 n) c = none ∧ relabel s3.leaves n c = none :=
  ⟨fun e => if e = m then hm else 99, by decide, by decide, by decide, by decide⟩

/-- A different admissible allocator: always pick an Id larger than any ever used
in this trace (here: `1 + max adom + 1`). -/
def maxPlusTwo (ids : List Nat) : Nat := ids.foldr max 0 + 2

theorem maxPlusTwo_admissible : Admissible maxPlusTwo := by
  intro ids hm
  have := le_foldr_max ids _ hm
  simp [maxPlusTwo] at this; omega

/-- Same step 3 under `maxPlusTwo` from the same `e2`. -/
def e3' : Leaves := (insE maxPlusTwo e2 b).2

/-- Swap two Ids. -/
def swap (x y z : Nat) : Nat := if z = x then y else if z = y then x else z

/-- **C-D1's state equality is not a congruence for retained handles.** `e3` and
`e3'` arise from the same state by admissible allocations, and are equal up to a
renaming that fixes `adom e2` (the swap of `h` and `h+1`, i.e. C-D1 §2.2's "unique
up to Id-renaming fixing `adom(s)`"). Yet `relabel h c` succeeds on one and fails
on the other. -/
theorem renaming_but_distinguishable :
    (∀ x ∈ adom e2, swap h (h + 1) x = x) ∧
    e3.map (fun e => (swap h (h + 1) e.1, e.2)) = e3' ∧
    (relabel e3 h c).isSome ∧ relabel e3' h c = none := by decide

/-- **Repair.** With a monotone allocator (C-D2's `Alloc`, which is exactly S's
entity supply), the stale handle fails as the spec requires. -/
theorem monotone_fix : relabel s3.leaves n c = none := by decide

/-- **Theorem R1-T2.** There is a C-D1-admissible allocator and a trace of the tree
fragment on which the representation's `relabel` with the handle returned by
step 1 succeeds (and modifies the node created at step 3), while the spec's
`relabel` fails with `absent`; G5 holds throughout, and any global input
translation consistent with `ι` violates A3 on this trace. -/
theorem R1_T2 :
    Admissible maxPlusOne ∧
    (relabel e3 h c).isSome ∧ hm = h ∧
    relabel s3.leaves n c = none ∧
    (h ∉ adom e0 ∧ hm ∉ adom e2) ∧
    (∀ tr : Nat → Nat, tr n = h →
      relabel s3.leaves n c = none ∧ (relabel e3 (tr n) c).isSome) :=
  ⟨maxPlusOne_admissible, by decide, by decide, by decide, g5_holds,
    A3_fails_global_translation⟩

end Quintessence.Counterexamples.D1Reuse
