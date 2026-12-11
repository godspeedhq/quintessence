/-!
# Stage D, challenge C2 (RGA): subject-level join-semilattice and convergence obligations

Status: **Machine-checked**, for the subject's mathematics only (the template is connected to it
on concrete runs, `C2.Run`). Lean core only.

A replica's element set with tombstones is modelled extensionally by two predicates on ids
(`has`, `tomb`); element contents are a function of the id (the global message log, FS-13 state
component `Log`), so they do not vary between replicas.

* `merge_comm`, `merge_assoc`, `merge_idem`: merge (union of element sets, OR of tombstones) is a
  join-semilattice (obligation 1); `merge_infl`: it is inflationary;
* `apply_mem`: applying a list of messages (each causally ready when applied) gives the state whose
  `has`/`tomb` are exactly "some message in the list"; hence
* `sec`: two replicas that applied the same *set* of messages, in any orders, are equal — and so is
  every observer that is a function of the state (`read`), obligation 2 (strong eventual
  consistency, the causal-readiness part being the buffer of the template, checked on runs);
* `tomb_monotone`: a tombstone is never removed by applying further messages (obligation 6).
-/

namespace Quintessence.Validation.C2.Spec

abbrev Id := Int × Int

structure Rep where
  has : Id → Bool
  tomb : Id → Bool

def merge (s t : Rep) : Rep := ⟨fun i => s.has i || t.has i, fun i => s.tomb i || t.tomb i⟩

theorem merge_comm (s t : Rep) : merge s t = merge t s := by
  simp only [merge, Bool.or_comm]

theorem merge_assoc (s t u : Rep) : merge (merge s t) u = merge s (merge t u) := by
  simp only [merge, Bool.or_assoc]

theorem merge_idem (s : Rep) : merge s s = s := by
  cases s; simp only [merge, Bool.or_self]

theorem merge_infl (s t : Rep) (i : Id) : (s.has i = true → (merge s t).has i = true) ∧
    (s.tomb i = true → (merge s t).tomb i = true) := by
  simp only [merge]; constructor <;> intro h <;> simp [h]

inductive Msg where
  | ins (i : Id)
  | del (i : Id)
  deriving DecidableEq

def applyMsg (s : Rep) : Msg → Rep
  | .ins i => ⟨fun j => s.has j || decide (j = i), s.tomb⟩
  | .del i => ⟨s.has, fun j => s.tomb j || decide (j = i)⟩

def applyAll (s : Rep) (l : List Msg) : Rep := l.foldl applyMsg s

def empty : Rep := ⟨fun _ => false, fun _ => false⟩

theorem apply_mem (l : List Msg) (s : Rep) :
    applyAll s l = ⟨fun j => s.has j || decide (Msg.ins j ∈ l), fun j => s.tomb j || decide (Msg.del j ∈ l)⟩ := by
  induction l generalizing s with
  | nil => cases s; simp [applyAll]
  | cons m l ih =>
    simp only [applyAll, List.foldl_cons] at ih ⊢
    rw [ih]
    cases m with
    | ins i =>
      simp only [applyMsg, Rep.mk.injEq]
      constructor <;> funext j
      · by_cases h : j = i <;> simp [h, Bool.or_assoc]
      · simp
    | del i =>
      simp only [applyMsg, Rep.mk.injEq]
      constructor <;> funext j
      · simp
      · by_cases h : j = i <;> simp [h, Bool.or_assoc]

/-- **Strong eventual consistency**: the same set of delivered messages, in any order, gives the
same replica state; any observer `read : Rep → α` then agrees. -/
theorem sec {α : Type} (read : Rep → α) (l₁ l₂ : List Msg) (h : ∀ m, m ∈ l₁ ↔ m ∈ l₂) :
    applyAll empty l₁ = applyAll empty l₂ ∧ read (applyAll empty l₁) = read (applyAll empty l₂) := by
  have : applyAll empty l₁ = applyAll empty l₂ := by
    rw [apply_mem, apply_mem]
    simp only [Rep.mk.injEq]
    constructor <;> funext j <;> simp [h]
  exact ⟨this, by rw [this]⟩

theorem tomb_monotone (s : Rep) (l : List Msg) (i : Id) (h : s.tomb i = true) :
    (applyAll s l).tomb i = true := by
  rw [apply_mem]; simp [h]

end Quintessence.Validation.C2.Spec
