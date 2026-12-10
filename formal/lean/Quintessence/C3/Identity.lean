import Quintessence.C3.Core

/-!
# C-3 identity: monotone allocation, no re-minting, forgery, R1-T2 blocked

Status: **Machine-checked theorems** about the model in `Core.lean`.

Clauses (quoted from C-3):
* §2.2: "Freshness = `∉ Alloc`, and `Alloc` is monotone and private. Only the core
  tests membership, and only while minting."
* P2: "`Alloc ⊇ idents(F)`, monotone, private."
* R3 Rq-NOABA: "An identity is never re-minted."
* §2.2: "A stale handle can never refer to a new entity. R1-X5's trace now ends
  with `relabel(h, c)` failing with `absent`." (Lean target LT3-4.)
* §2.3: "Because identities are never reused (§2.2), a reference to a deleted
  entity is *detectably dangling*: it can never silently resolve to a new entity."
* §6: "The core guarantees to K: … identities are never reused".

Results:
* `Step.alloc_mono`, `Steps.alloc_mono`, `never_reminted` (Rq-NOABA) hold for
  every core instance, every program semantics and every admissible allocator.
* `forged_reference_resolves_to_new_entity`: **C-3 §4 as written does not enforce
  P2's `Alloc ⊇ idents(F)`.** A program may insert a fact mentioning a
  client-supplied identity that was never allocated; a later minting (by
  another extension) picks that identity as "fresh"; the planted reference then
  resolves to the new entity. This refutes §2.3's "can never silently resolve to
  a new entity" for the literal §4 semantics.
* `forgery_check_blocks`, `IdInv_reachable`, `minted_not_in_state`: with the
  repair (an inserted fact may mention only allocated identities, `noForge`),
  P2's invariant holds in every reachable state and minted identities never
  occur in the pre-state.
* `R1_T2_blocked`: on the leaf-tree fragment, R1-X5's trace ends with `relabel`
  of the stale handle failing (`fail absent`) **for every admissible allocator,
  every logic and every installed constraint set** (no forgery check needed).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C3

variable {P G : Type} [DecidableEq P] [DecidableEq G]

/-! ## Monotone allocation and no re-minting (Rq-NOABA) -/

theorem Step.alloc_mono {C : Core P G} {σ σ' : State P G} (h : Step C σ σ') :
    ∀ i ∈ σ.alloc, i ∈ σ'.alloc := by
  obtain ⟨_, _, zs, _, _, rfl⟩ := h.shape
  intro i hi; exact List.mem_append_left _ hi

theorem Steps.alloc_mono {C : Core P G} {σ σ' : State P G} (h : Steps C σ σ') :
    ∀ i ∈ σ.alloc, i ∈ σ'.alloc := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ hs ih => exact fun i hi => hs.alloc_mono i (ih i hi)

/-- `i` is minted by the commit `σ → σ'`. -/
def MintedAt (σ σ' : State P G) (i : Nat) : Prop := i ∈ σ'.alloc ∧ i ∉ σ.alloc

/-- **Rq-NOABA (no re-minting).** An identity allocated at any point of a run is
never minted again later in that run, whatever programs, constraints,
principals and admissible allocator choices are involved. -/
theorem never_reminted {C : Core P G} {σa σb σc : State P G} {i : Nat}
    (hab : Steps C σa σb) (_ : Step C σb σc) (hi : i ∈ σa.alloc) :
    ¬ MintedAt σb σc i :=
  fun ⟨_, hn⟩ => hn (hab.alloc_mono i hi)

/-- Each commit mints a duplicate-free list of identities disjoint from
everything allocated before. -/
theorem Step.mint_fresh {C : Core P G} {σ σ' : State P G} (h : Step C σ σ') :
    ∃ zs, zs.Nodup ∧ (∀ z ∈ zs, z ∉ σ.alloc) ∧ σ'.alloc = σ.alloc ++ zs := by
  obtain ⟨_, _, zs, hn, hz, rfl⟩ := h.shape
  exact ⟨zs, hn, hz, rfl⟩

/-! ## P2's invariant `Alloc ⊇ idents(F)` -/

/-- P2: "`Alloc ⊇ idents(F)`". -/
def IdInv (σ : State P G) : Prop := ∀ f ∈ σ.F, ∀ i ∈ f.idents, i ∈ σ.alloc

theorem noForgeOK_spec {alloc : List Nat} {ins : List (Fact P G)}
    (h : noForgeOK alloc ins = true) : ∀ f ∈ ins, ∀ i ∈ f.idents, i ∈ alloc := by
  intro f hf i hi
  unfold noForgeOK at h
  rw [List.all_eq_true] at h
  have := h f hf
  rw [List.all_eq_true] at this
  simpa using this i hi

/-- With the forgery check, every commit preserves P2's invariant. -/
theorem Step.idInv {C : Core P G} (hC : C.noForge = true) {σ σ' : State P G}
    (h : Step C σ σ') (hI : IdInv σ) : IdInv σ' := by
  have key : ∀ (del ins : List (Fact P G)) (zs : List Nat),
      noForgeOK (σ.alloc ++ zs) ins = true →
      IdInv (⟨applyΔ σ.F del ins, σ.alloc ++ zs⟩ : State P G) := by
    intro del ins zs hn f hf i hi
    rcases mem_applyΔ.mp hf with ⟨hf, _⟩ | hf
    · exact List.mem_append_left _ (hI f hf i hi)
    · exact noForgeOK_spec hn f hf i hi
  cases h with
  | inv p o args w zs h =>
    obtain ⟨_, _, del, ins, _, _, hn, _, rfl⟩ := invoke_ok h
    exact key del ins zs (hn hC)
  | mc p del ins zs h =>
    obtain ⟨_, _, _, _, hn, _, _, rfl⟩ := metaCommit_ok h
    exact key del ins zs (hn hC)

theorem IdInv_genesis : IdInv (genesis : State P G) := by
  intro f hf; simp [genesis] at hf

theorem Steps.idInv {C : Core P G} (hC : C.noForge = true) {σ σ' : State P G}
    (h : Steps C σ σ') (hI : IdInv σ) : IdInv σ' := by
  induction h with
  | refl => exact hI
  | tail _ hs ih => exact hs.idInv hC ih

/-- **P2 holds in every reachable state** (with the forgery check). -/
theorem IdInv_reachable {C : Core P G} (hC : C.noForge = true) {σ : State P G}
    (h : Reachable C σ) : IdInv σ :=
  h.idInv hC IdInv_genesis

/-- **Minted identities are new to the state** (with the forgery check): no fact
of the pre-state mentions an identity minted by the commit. -/
theorem minted_not_in_state {C : Core P G} (hC : C.noForge = true) {σ σ' : State P G}
    (hr : Reachable C σ) (_h : Step C σ σ') :
    ∀ i, MintedAt σ σ' i → ∀ f ∈ σ.F, i ∉ f.idents :=
  fun _ ⟨_, hn⟩ f hf hi => hn (IdInv_reachable hC hr f hf _ hi)

/-- **LT3-4 (no resurrection), core part.** If an allocated identity `i` occurs in
no fact before a commit and in some fact after it, then `i` was *not* minted by
that commit: it was supplied explicitly by the program's delta (from the
pre-state, the arguments or the witness). -/
theorem resurrection_is_explicit {C : Core P G} {σ σ' : State P G} (_h : Step C σ σ')
    {i : Nat} (hi : i ∈ σ.alloc) (_ : ∀ f ∈ σ.F, i ∉ f.idents)
    (_ : ∃ f ∈ σ'.F, i ∈ f.idents) : ¬ MintedAt σ σ' i :=
  fun ⟨_, hn⟩ => hn hi

/-! ## Forgery: C-3 §4 as written does not enforce `Alloc ⊇ idents(F)` -/

namespace Forge

/-- Two programs: `plant` (installed by extension K2, principal 2, on head 6)
inserts `ref(id i)` for a client-supplied identity `i`; `mintP` (installed by
extension K, principal 1, on head 5) mints one entity and inserts `ent(id z)`. -/
inductive FP where
  | plant
  | mintP
  deriving DecidableEq, Repr

/-- No constraints are needed for the counterexample. -/
inductive FG where
  | trivial
  deriving DecidableEq, Repr

def progs : Progs FP FG where
  writes
    | .plant => [6]
    | .mintP => [5]
  bound _ := 4
  nmint
    | .plant, _, _, _ => 0
    | .mintP, _, _, _ => 1
  run
    | .plant, _, args, _, _ => .ok [] [.user 6 args]
    | .mintP, _, _, _, zs => .ok [] (zs.map fun z => .user 5 [.id z])

def lang : Lang FP FG := ⟨fun _ _ => true, fun _ => []⟩

/-- The literal C-3 §4 core (no forgery check). -/
def C3lit : Core FP FG := ⟨lang, progs, false⟩
/-- The repaired core. -/
def C3fix : Core FP FG := ⟨lang, progs, true⟩

/-- K (principal 1) registers head 5 and installs `mintP`. -/
def σ1 : State FP FG := ⟨[.rel 5 1, .op .mintP 1], [0, 1, 2, 3, 4, 5]⟩
/-- K2 (principal 2) registers head 6 and installs `plant`. -/
def σ2 : State FP FG :=
  ⟨[.rel 5 1, .op .mintP 1, .rel 6 2, .op .plant 2], [0, 1, 2, 3, 4, 5, 6]⟩
/-- K2 plants a reference to the never-allocated identity `7`. -/
def σ3 : State FP FG :=
  ⟨[.rel 5 1, .op .mintP 1, .rel 6 2, .op .plant 2, .user 6 [.id 7]],
    [0, 1, 2, 3, 4, 5, 6]⟩
/-- K mints a "fresh" entity: the core picks `7 ∉ Alloc`. -/
def σ4 : State FP FG :=
  ⟨[.rel 5 1, .op .mintP 1, .rel 6 2, .op .plant 2, .user 6 [.id 7], .user 5 [.id 7]],
    [0, 1, 2, 3, 4, 5, 6, 7]⟩

theorem c1 : metaCommit C3lit genesis 1 [] [.rel 5 1, .op .mintP 1] [5] = .ok σ1 := by decide
theorem c2 : metaCommit C3lit σ1 2 [] [.rel 6 2, .op .plant 2] [6] = .ok σ2 := by decide
theorem c3 : invoke C3lit σ2 2 .plant [.id 7] [] [] = .ok σ3 := by decide
theorem c4 : invoke C3lit σ3 1 .mintP [] [] [7] = .ok σ4 := by decide

theorem reach3 : Reachable C3lit σ3 :=
  .tail (.tail (.tail (.refl _) (.mc _ _ _ _ c1)) (.mc _ _ _ _ c2)) (.inv _ _ _ _ _ c3)

/-- **Theorem (forgery; refutes §2.3's weak-reference claim for §4 as written).**
In a state reachable from genesis, extension K2's fact `ref(7)` mentions an
identity that is not allocated (P2's `Alloc ⊇ idents(F)` fails), and K's next
minting commit is admitted with `7` as its "fresh" identity. After it, K2's
reference resolves to K's new entity. -/
theorem forged_reference_resolves_to_new_entity :
    Reachable C3lit σ3 ∧ ¬ IdInv σ3 ∧
    Step C3lit σ3 σ4 ∧ MintedAt σ3 σ4 7 ∧
    Fact.user 6 [.id 7] ∈ σ3.F ∧ Fact.user 6 [.id 7] ∈ σ4.F ∧ Fact.user 5 [.id 7] ∈ σ4.F := by
  refine ⟨reach3, ?_, .inv _ _ _ _ _ c4, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩
  intro h
  have := h (.user 6 [.id 7]) (by decide) 7 (by decide)
  exact absurd this (by decide)

/-- With the forgery check, K2's planting commit is rejected (`forged`). -/
theorem forgery_check_blocks :
    metaCommit C3fix genesis 1 [] [.rel 5 1, .op .mintP 1] [5] = .ok σ1 ∧
    metaCommit C3fix σ1 2 [] [.rel 6 2, .op .plant 2] [6] = .ok σ2 ∧
    invoke C3fix σ2 2 .plant [.id 7] [] [] = .forged := by decide

end Forge

/-! ## R1-T2 (X5) under C-3: the stale handle fails for every allocator -/

namespace Tree

/-- The leaf-tree fragment of §10.3 used by R1-X5: facts `T(id x, atom l)`
("node `x` with label `l`") on a head `T`. -/
inductive TP where
  | ins
  | del
  | relab
  deriving DecidableEq, Repr

variable (T : Nat)

/-- `f` is a node fact for identity `x`. -/
def isNode {P G : Type} (x : Nat) : Fact P G → Bool
  | .user r (.id y :: _) => decide (r = T ∧ y = x)
  | _ => false

/-- `insertChild(root, l)` mints `z` and inserts `T(z, l)`; `deleteSubtree(x)` and
`relabel(x, l)` have the guard "`x` is a node", label `1` (`absent`). -/
def progs (G : Type) : Progs TP G where
  writes _ := [T]
  bound _ := 2
  nmint
    | .ins, _, _, _ => 1
    | _, _, _, _ => 0
  run
    | .ins, _, args, _, zs => .ok [] [.user T (.id (zs.headD 0) :: args)]
    | .del, F, [.id x], _, _ =>
        if F.any (isNode T x) then .ok (F.filter (isNode T x)) [] else .fail 1
    | .relab, F, [.id x, .atom l], _, _ =>
        if F.any (isNode T x) then .ok (F.filter (isNode T x)) [.user T [.id x, .atom l]]
        else .fail 1
    | _, _, _, _, _ => .fail 2

variable {T}

theorem invoke_ok_tree {G : Type} [DecidableEq G] {C : Core TP G} (hC : C.progs = progs T G)
    {σ σ' : State TP G} {p o args w zs} (h : invoke C σ p o args w zs = .ok σ') :
    ∃ del ins, (progs T G).run o σ.F args w zs = .ok del ins ∧
      (zs.length = (progs T G).nmint o σ.F args w ∧ zs.Nodup ∧ ∀ z ∈ zs, z ∉ σ.alloc) ∧
      σ' = ⟨applyΔ σ.F del ins, σ.alloc ++ zs⟩ := by
  obtain ⟨_, hz, del, ins, hrun, _, _, _, rfl⟩ := invoke_ok h
  rw [hC] at hrun hz
  exact ⟨del, ins, hrun, hz, rfl⟩

/-- Programs never delete `OP` facts, so an installed program stays installed. -/
theorem installed_persists {G : Type} [DecidableEq G] {C : Core TP G}
    (_hC : C.progs = progs T G) {σ σ' : State TP G} {p o args w zs} {o'}
    (h : invoke C σ p o args w zs = .ok σ') (hi : installedOp σ.F o' = true) :
    installedOp σ'.F o' = true := by
  obtain ⟨_, _, del, ins, hrun, hw, _, _, rfl⟩ := invoke_ok h
  simp only [installedOp, List.any_eq_true] at hi ⊢
  obtain ⟨f, hf, hfo⟩ := hi
  refine ⟨f, mem_applyΔ.mpr (Or.inl ⟨hf, fun hd => ?_⟩), hfo⟩
  have := (hw f (List.mem_append_left _ hd)).2
  cases f <;> simp_all [Fact.head, isMeta, OP]

/-- **Theorem (R1-T2 blocked; LT3-4 corollary).** Take any C-3 core whose programs
are the leaf-tree programs (any logic, any installed constraints, forgery
check on or off), any state σ0 in which `relabel` is installed, and the R1-X5
trace `insertChild a; deleteSubtree n; insertChild b; relabel n c`, where `n` is
the identity returned by step 1. If steps 1–3 are admitted, **with any
admissible choices of fresh identities**, then step 4 fails with `absent`
(label `1`): the stale handle does not reach the node created at step 3. -/
theorem R1_T2_blocked {G : Type} [DecidableEq G] (C : Core TP G) (hC : C.progs = progs T G)
    (σ0 σ1 σ2 σ3 : State TP G) (p q a b c : Nat) (zs1 zs2 : List Nat)
    (hrel : installedOp σ0.F .relab = true)
    (h1 : invoke C σ0 p .ins [.atom a] [] zs1 = .ok σ1)
    (h2 : invoke C σ1 p .del [.id (zs1.headD 0)] [] [] = .ok σ2)
    (h3 : invoke C σ2 p .ins [.atom b] [] zs2 = .ok σ3) :
    invoke C σ3 q .relab [.id (zs1.headD 0), .atom c] [] [] = .fail 1 := by
  -- step 1: the minted identity `n` is allocated in σ1
  obtain ⟨d1, i1, hr1, ⟨hl1, _, _⟩, rfl⟩ := invoke_ok_tree hC h1
  simp only [progs] at hl1
  obtain ⟨n, rfl⟩ : ∃ n, zs1 = [n] := by
    match zs1, hl1 with
    | [n], _ => exact ⟨n, rfl⟩
  simp only [List.headD] at h2 ⊢
  have hnA : n ∈ σ0.alloc ++ [n] := by simp
  -- step 2: no node `n` remains in σ2
  obtain ⟨d2, i2, hr2, _, rfl⟩ := invoke_ok_tree hC h2
  simp only [progs] at hr2
  split at hr2
  · rename_i hany
    simp only [PRes.ok.injEq] at hr2
    obtain ⟨rfl, rfl⟩ := hr2
    -- step 3: the new identity differs from `n`
    obtain ⟨d3, i3, hr3, ⟨hl3, _, hz3⟩, rfl⟩ := invoke_ok_tree hC h3
    simp only [progs] at hl3 hr3
    obtain ⟨m, rfl⟩ : ∃ m, zs2 = [m] := by
      match zs2, hl3 with
      | [m], _ => exact ⟨m, rfl⟩
    have hmn : m ≠ n := by
      intro e; subst e
      exact hz3 m (by simp) (by simp)
    simp only [List.headD, PRes.ok.injEq] at hr3
    obtain ⟨rfl, rfl⟩ := hr3
    -- step 4
    have hrel3 : installedOp (applyΔ (applyΔ (applyΔ σ0.F d1 i1)
        ((applyΔ σ0.F d1 i1).filter (isNode T n)) []) [] [.user T [.id m, .atom b]])
        .relab = true :=
      installed_persists hC h3 (installed_persists hC h2 (installed_persists hC h1 hrel))
    have hnone : (applyΔ (applyΔ (applyΔ σ0.F d1 i1)
        ((applyΔ σ0.F d1 i1).filter (isNode T n)) []) [] [.user T [.id m, .atom b]]).any
        (isNode T n) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      rw [List.any_eq_true] at hc
      obtain ⟨f, hf, hfn⟩ := hc
      rcases mem_applyΔ.mp hf with ⟨hf, _⟩ | hf
      · rcases mem_applyΔ.mp hf with ⟨hf, hnd⟩ | hf
        · exact hnd (List.mem_filter.mpr ⟨hf, hfn⟩)
        · simp at hf
      · simp only [List.mem_singleton] at hf
        subst hf
        simp [isNode] at hfn
        exact hmn hfn
    unfold invoke
    simp only [hrel3, Bool.not_true, Bool.false_eq_true, ite_false, hC, progs,
      List.length_cons, List.length_nil, freshB]
    simp [hnone]
  · cases hr2

end Tree

end Quintessence.C3
