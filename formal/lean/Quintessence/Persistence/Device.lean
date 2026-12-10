/-!
# A crash-prone storage device, parameterised by a failure model (F-010)

Status: **Definition** + machine-checked lemmas. Candidate-neutral: nothing here
mentions any foundational candidate.

The device is a map from addresses (`Nat`) to block values (`V`), with a
volatile write cache:

* `Act.write a v` appends `(a, v)` to the *pending* list (volatile);
* `Act.flush` (a barrier that also waits for completion) moves pending writes to
  the *durable* image, *as the failure model allows*;
* a *crash* replaces the whole device by some image the failure model allows,
  computed from the durable image and the pending writes; all volatile state
  (pending writes, program counter, memory) is lost.

The **atomic unit of physical write** is one `(address, value)` pair: a block.
Sub-block tearing is not representable unless a failure model introduces it
explicitly (see `fmTorn`, which lets a block land with an arbitrary value).

Every hardware assumption used by a mechanism proof is a *hypothesis* about the
failure model (`HonestFlush`, `CrashSubset`), never a built-in fact. Nothing in
this file, or in any theorem that uses it, claims anything about physical
devices: a proof shows only that the *model* has the property under the stated
hypotheses.
-/

namespace Quintessence.Persistence

/-- Device actions issued by a program. -/
inductive Act (V : Type) where
  | write (a : Nat) (v : V)
  | flush

/-- A disk image: every address holds a value. Unbounded: resource exhaustion
is *not* modelled (recorded as a limitation in F-010). -/
abbrev Img (V : Type) := Nat → V

/-- Point update. -/
def upd {V : Type} (d : Img V) (a : Nat) (v : V) : Img V :=
  fun x => if x = a then v else d x

/-- Apply a list of block writes, left to right. -/
def applyW {V : Type} (d : Img V) : List (Nat × V) → Img V
  | [] => d
  | w :: ws => applyW (upd d w.1 w.2) ws

/-- Device state: durable image plus volatile pending writes (issue order). -/
structure Dev (V : Type) where
  dur : Img V
  pend : List (Nat × V)

/-- **Failure model.** `flushes d p d'`: after a flush of pending writes `p`
over durable image `d`, the durable image may be `d'`. `crashes d p img`: after
a crash with durable image `d` and pending writes `p`, the medium may hold `img`.
Both are relations: the device is nondeterministic. -/
structure FailureModel (V : Type) where
  flushes : Img V → List (Nat × V) → Img V → Prop
  crashes : Img V → List (Nat × V) → Img V → Prop

/-- Executions of an action list (relational; flush outcomes come from the
failure model). -/
inductive Exec {V : Type} (fm : FailureModel V) : Dev V → List (Act V) → Dev V → Prop
  | nil (d : Dev V) : Exec fm d [] d
  | write {dur : Img V} {pend : List (Nat × V)} {a : Nat} {v : V} {acts : List (Act V)}
      {d' : Dev V} :
      Exec fm ⟨dur, pend ++ [(a, v)]⟩ acts d' → Exec fm ⟨dur, pend⟩ (.write a v :: acts) d'
  | flush {dur dur' : Img V} {pend : List (Nat × V)} {acts : List (Act V)} {d' : Dev V} :
      fm.flushes dur pend dur' → Exec fm ⟨dur', []⟩ acts d' →
      Exec fm ⟨dur, pend⟩ (.flush :: acts) d'

/-- **A crash at any point.** Starting from a quiescent device with image `d`,
the program `prog` runs for `k` actions and then the machine crashes, leaving
`img` on the medium. `k` ranges over *all* naturals: `k ≥ prog.length` is a
crash after the program finished. -/
def CrashAfter {V : Type} (fm : FailureModel V) (d : Img V) (prog : List (Act V))
    (k : Nat) (img : Img V) : Prop :=
  ∃ dev : Dev V, Exec fm ⟨d, []⟩ (prog.take k) dev ∧ fm.crashes dev.dur dev.pend img

/-! ## Hardware assumptions, as explicit predicates on a failure model -/

/-- **HA-FLUSH.** A completed flush makes *every* pending write durable, in issue
order. (Excludes lying caches and lost writes.) -/
def HonestFlush {V : Type} (fm : FailureModel V) : Prop :=
  ∀ d p d', fm.flushes d p d' → d' = applyW d p

/-- **HA-CRASH.** At a crash, the medium holds the durable image updated by some
list of writes drawn from the pending writes: any subset, any order, any
repetition (so writes may be reordered or lost *before* a flush), but every
block that reaches the medium carries a value that was actually written to that
address (no torn blocks, no silent corruption, no rollback of durable data). -/
def CrashSubset {V : Type} (fm : FailureModel V) : Prop :=
  ∀ d p img, fm.crashes d p img → ∃ s : List (Nat × V), (∀ w ∈ s, w ∈ p) ∧ img = applyW d s

/-! ## Named failure models -/

/-- Honest flush. -/
def honestFlushes {V : Type} : Img V → List (Nat × V) → Img V → Prop :=
  fun d p d' => d' = applyW d p

/-- Crash in which any sub-collection of pending writes, in any order, persists. -/
def reorderCrash {V : Type} : Img V → List (Nat × V) → Img V → Prop :=
  fun d p img => ∃ s : List (Nat × V), (∀ w ∈ s, w ∈ p) ∧ img = applyW d s

/-- **FM-R** (reordering cache, honest flush, block-atomic writes). -/
def fmReorder (V : Type) : FailureModel V := ⟨honestFlushes, reorderCrash⟩

/-- **FM-O** (in-order persistence: a crash keeps a prefix of pending writes). -/
def fmOrdered (V : Type) : FailureModel V :=
  ⟨honestFlushes, fun d p img => ∃ k, img = applyW d (p.take k)⟩

/-- **FM-T** (torn writes): a write to a pending address may reach the medium
with an *arbitrary* value. -/
def fmTorn (V : Type) : FailureModel V :=
  ⟨honestFlushes, fun d p img => ∃ s : List (Nat × V),
    (∀ w ∈ s, w.1 ∈ p.map Prod.fst) ∧ img = applyW d s⟩

/-- **FM-L** (lost writes / lying flush): a completed flush may make only some
of the pending writes durable. -/
def fmLostFlush (V : Type) : FailureModel V := ⟨reorderCrash, reorderCrash⟩

/-- **FM-C** (unbounded silent corruption): a crash may leave any image. -/
def fmCorrupt (V : Type) : FailureModel V := ⟨honestFlushes, fun _ _ _ => True⟩

theorem fmReorder_honest (V : Type) : HonestFlush (fmReorder V) := fun _ _ _ h => h
theorem fmReorder_subset (V : Type) : CrashSubset (fmReorder V) := fun _ _ _ h => h
theorem fmOrdered_honest (V : Type) : HonestFlush (fmOrdered V) := fun _ _ _ h => h
theorem fmOrdered_subset (V : Type) : CrashSubset (fmOrdered V) := by
  intro d p img ⟨k, hk⟩
  exact ⟨p.take k, fun w hw => List.mem_of_mem_take hw, hk⟩

/-! ## Lemmas about images -/

theorem applyW_append {V : Type} (d : Img V) (s t : List (Nat × V)) :
    applyW d (s ++ t) = applyW (applyW d s) t := by
  induction s generalizing d with
  | nil => rfl
  | cons w s ih => exact ih _

theorem applyW_other {V : Type} (d : Img V) (s : List (Nat × V)) (x : Nat)
    (h : ∀ w ∈ s, w.1 ≠ x) : applyW d s x = d x := by
  induction s generalizing d with
  | nil => rfl
  | cons w s ih =>
    simp only [applyW]
    rw [ih (upd d w.1 w.2) (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))]
    have : x ≠ w.1 := fun e => h w (List.mem_cons_self) e.symm
    simp [upd, this]

theorem applyW_nil_of_sub {V : Type} (d : Img V) (s : List (Nat × V))
    (h : ∀ w ∈ s, w ∈ ([] : List (Nat × V))) : applyW d s = d := by
  cases s with
  | nil => rfl
  | cons w s => exact absurd (h w List.mem_cons_self) (by simp)

theorem upd_upd_same {V : Type} (d : Img V) (a : Nat) (v : V) :
    upd (upd d a v) a v = upd d a v := by
  funext x; simp only [upd]; split <;> rfl

/-- Survivors drawn from a single pending write leave the image either
unchanged or updated by that write. -/
theorem applyW_single {V : Type} (d : Img V) (a : Nat) (v : V) (s : List (Nat × V))
    (h : ∀ w ∈ s, w ∈ [(a, v)]) : applyW d s = d ∨ applyW d s = upd d a v := by
  induction s generalizing d with
  | nil => exact Or.inl rfl
  | cons w s ih =>
    have hw : w = (a, v) := by simpa using h w List.mem_cons_self
    subst hw
    simp only [applyW]
    rcases ih (upd d a v) (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) with e | e
    · exact Or.inr e
    · rw [e, upd_upd_same]; exact Or.inr rfl

theorem upd_same {V : Type} (d : Img V) (a : Nat) (v : V) : upd d a v a = v := by
  simp [upd]

theorem upd_other {V : Type} (d : Img V) (a x : Nat) (v : V) (h : x ≠ a) :
    upd d a v x = d x := by
  simp [upd, h]

/-! ## Programs made of flush-terminated epochs -/

/-- Issue a list of writes. -/
def wr {V : Type} (ws : List (Nat × V)) : List (Act V) := ws.map (fun w => .write w.1 w.2)

/-- A program made of *epochs*: each epoch is a batch of writes followed by a
flush. -/
def epochProg {V : Type} : List (List (Nat × V)) → List (Act V)
  | [] => []
  | e :: es => wr e ++ .flush :: epochProg es

/-- Durable image after the given epochs complete under an honest flush. -/
def durAfter {V : Type} (d : Img V) : List (List (Nat × V)) → Img V
  | [] => d
  | e :: es => durAfter (applyW d e) es

theorem length_wr {V : Type} (ws : List (Nat × V)) : (wr ws).length = ws.length := by
  simp [wr]

theorem exec_nil_inv {V : Type} {fm : FailureModel V} {d d' : Dev V}
    (h : Exec fm d [] d') : d' = d := by
  cases h; rfl

theorem exec_wr {V : Type} {fm : FailureModel V} (ws : List (Nat × V)) :
    ∀ (dur : Img V) (p : List (Nat × V)) (rest : List (Act V)) (dev : Dev V),
      Exec fm ⟨dur, p⟩ (wr ws ++ rest) dev → Exec fm ⟨dur, p ++ ws⟩ rest dev := by
  induction ws with
  | nil => intro dur p rest dev h; simpa [wr] using h
  | cons w ws ih =>
    intro dur p rest dev h
    have h' : Exec fm ⟨dur, p⟩ (.write w.1 w.2 :: (wr ws ++ rest)) dev := by
      simpa [wr] using h
    cases h' with
    | write h2 =>
      have := ih dur (p ++ [(w.1, w.2)]) rest dev h2
      simpa using this

theorem exec_wr_only {V : Type} {fm : FailureModel V} (ws : List (Nat × V))
    (dur : Img V) (p : List (Nat × V)) (dev : Dev V)
    (h : Exec fm ⟨dur, p⟩ (wr ws) dev) : dev = ⟨dur, p ++ ws⟩ := by
  have := exec_wr (fm := fm) ws dur p [] dev (by simpa using h)
  exact exec_nil_inv this

theorem exec_flush_inv {V : Type} {fm : FailureModel V} (hf : HonestFlush fm)
    {dur : Img V} {p : List (Nat × V)} {acts : List (Act V)} {dev : Dev V}
    (h : Exec fm ⟨dur, p⟩ (.flush :: acts) dev) : Exec fm ⟨applyW dur p, []⟩ acts dev := by
  cases h with
  | flush hfl h2 => rw [hf _ _ _ hfl] at h2; exact h2

/-- Completed epoch programs, under an honest flush, end quiescent at
`durAfter`. -/
theorem exec_epochs {V : Type} {fm : FailureModel V} (hf : HonestFlush fm) :
    ∀ (es : List (List (Nat × V))) (d : Img V) (dev : Dev V),
      Exec fm ⟨d, []⟩ (epochProg es) dev → dev = ⟨durAfter d es, []⟩ := by
  intro es
  induction es with
  | nil => intro d dev h; exact exec_nil_inv h
  | cons e es ih =>
    intro d dev h
    have h1 := exec_wr (fm := fm) e d [] _ dev h
    have h2 := exec_flush_inv hf (by simpa using h1)
    exact ih _ dev h2

theorem take_wr_le {V : Type} (e : List (Nat × V)) (x : List (Act V)) (k : Nat)
    (hk : k ≤ e.length) : (wr e ++ x).take k = wr (e.take k) := by
  rw [List.take_append_of_le_length (by rw [length_wr]; exact hk)]
  simp [wr, List.map_take]

theorem take_wr_gt {V : Type} (e : List (Nat × V)) (a : Act V) (r : List (Act V)) (j : Nat) :
    (wr e ++ a :: r).take (e.length + 1 + j) = wr e ++ a :: r.take j := by
  rw [List.take_append]
  have h1 : (wr e).take (e.length + 1 + j) = wr e :=
    List.take_of_length_le (by rw [length_wr]; omega)
  rw [h1, length_wr]
  have h2 : e.length + 1 + j - e.length = j + 1 := by omega
  rw [h2]; rfl

/-- **Crash anatomy of an epoch program** (machine-checked, under HA-FLUSH and
HA-CRASH). A crash after any prefix leaves the durable image of some number `i`
of *completed* epochs, overwritten by some writes drawn from epoch `i + 1` only.
Moreover, a crash after the first `j` epochs' actions have all been issued has
`i ≥ j`. -/
theorem crash_epochs {V : Type} {fm : FailureModel V} (hf : HonestFlush fm)
    (hc : CrashSubset fm) :
    ∀ (es : List (List (Nat × V))) (d : Img V) (k : Nat) (img : Img V),
      CrashAfter fm d (epochProg es) k img →
      ∃ i s, i ≤ es.length ∧ (∀ w ∈ s, w ∈ (es.drop i).headD []) ∧
        img = applyW (durAfter d (es.take i)) s ∧
        (∀ j, j ≤ es.length → (epochProg (es.take j)).length ≤ k → j ≤ i) := by
  intro es
  induction es with
  | nil =>
    intro d k img ⟨dev, hx, hcr⟩
    have hx' : Exec fm ⟨d, []⟩ [] dev := by simpa [epochProg] using hx
    have := exec_nil_inv hx'; subst this
    obtain ⟨s, hs, himg⟩ := hc _ _ _ hcr
    exact ⟨0, s, Nat.le_refl _, by simpa using hs, by simpa [durAfter] using himg,
      fun j hj _ => by simp at hj; omega⟩
  | cons e es ih =>
    intro d k img ⟨dev, hx, hcr⟩
    by_cases hk : k ≤ e.length
    · -- crash inside the first epoch
      have hx' : Exec fm ⟨d, []⟩ (wr (e.take k)) dev := by
        rw [epochProg, take_wr_le e _ k hk] at hx; exact hx
      have := exec_wr_only _ _ _ _ hx'; subst this
      obtain ⟨s, hs, himg⟩ := hc _ _ _ hcr
      refine ⟨0, s, Nat.zero_le _, ?_, by simpa [durAfter] using himg, ?_⟩
      · intro w hw
        have := hs w hw
        simp at this
        exact List.mem_of_mem_take this
      · intro j _ hjk
        cases j with
        | zero => exact Nat.le_refl _
        | succ j =>
          simp [epochProg, length_wr] at hjk
          omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = e.length + 1 + j := ⟨k - e.length - 1, by omega⟩
      have hx1 : Exec fm ⟨d, []⟩ (wr e ++ .flush :: (epochProg es).take j) dev := by
        rw [epochProg, take_wr_gt] at hx; exact hx
      have hx2 := exec_wr (fm := fm) e d [] _ dev hx1
      have hx3 := exec_flush_inv hf (by simpa using hx2)
      obtain ⟨i, s, hi, hs, himg, hj⟩ := ih (applyW d e) j img ⟨dev, hx3, hcr⟩
      refine ⟨i + 1, s, by simp; omega, by simpa using hs, by simpa [durAfter] using himg, ?_⟩
      intro j' hj' hlen
      cases j' with
      | zero => omega
      | succ j' =>
        simp [epochProg, length_wr] at hlen
        have := hj j' (by simp at hj'; omega) (by omega)
        omega

end Quintessence.Persistence
