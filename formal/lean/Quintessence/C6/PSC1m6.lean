import Quintessence.Persistence.Contract

/-!
# M6-6 (C6-P), piece 4: delayed programs and SC-1m (prefix atomicity)

Status: **Definitions** and one machine-checked lemma. Spec: `foundations/candidates/C-6.5.md`,
C-6.4 Δ-P3(v) (logical image, Fix 90; SC-1m amended, Fix 89; landed, V19 E1/E2), C-6.3 Δ-P3(v)
(delayed programs, SC-1m (a)–(c)).

* `DMech S V` is a C-4.12 `Mechanism` over **indexed states** `Nat × S`, plus a **delayed program**
  `progD`, which issues a commit's writes with no flush. A backend's recovery returns the index of
  the state it recovers on the current lineage, together with the state. That index is
  implementation data. FS-16.6 is respected, because no formula reads it.
* `segW M d i ss` gives the per-commit writes of the delayed commits `i+1, …, i+|ss|`. Commit `j`'s
  `progD` receives the **logical image** `applyW d (writes of i+1..j−1)` (Fix 90), not the visible
  image.
* **`PrefixAtomic6`** is SC-1m. **(a)** Power: every crash-model outcome over the issued writes
  yields some `σ_j` with `i ≤ j ≤ m`, and `j ≥ j′` whenever every write of commits `i+1..j′` has
  landed. **(b)** Flush: an `ok` flush after commit `m` gives a clean image that recovers `σ_m`.
  **(c)** Process: after SC-9's flush, the image recovers the last commit whose writes were all
  issued.

  The issued writes are complete commits `i+1..m` followed by a **strict prefix** of commit `m+1`
  (`Issued`). SC-1m's text speaks only of complete commits. Crashes in the middle of a commit's
  writes are real, so the model states (a) and (c) for them too. This is a precision, not a change:
  a backend whose commits issue one write each (`redoGroup6`) meets it at no cost. **[Spec gap,
  reported]**
* `prefixAtomic_durable6`: with no delayed commits (`Ok = ⊥`), every backend under HA-CRASH and
  HA-FLUSH meets SC-1m. So C6-P(v)'s durable-class instances need nothing more.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

open Quintessence.Persistence

variable {S V : Type}

/-- A backend over indexed states, with a delayed program. -/
structure DMech (S V : Type) extends Mechanism (Nat × S) V where
  /-- The delayed program: the writes of one commit, computed on the logical image. -/
  progD : Img V → Nat × S → List (Nat × V)

/-- The per-commit writes of delayed commits `j+1, j+2, …` with target states `ss`, each computed on
the logical image left by the previous ones (Fix 90). -/
def segW (M : DMech S V) : Img V → Nat → List S → List (List (Nat × V))
  | _, _, [] => []
  | d, j, s :: ss => M.progD d (j + 1, s) :: segW M (applyW d (M.progD d (j + 1, s))) (j + 1) ss

theorem segW_length (M : DMech S V) (d : Img V) (j : Nat) (ss : List S) : (segW M d j ss).length = ss.length := by
  induction ss generalizing d j with
  | nil => rfl
  | cons s ss ih => simp [segW, ih]

/-- An admissible chain of target states. -/
def SChain (Ok : S → S → Prop) : S → List S → Prop
  | _, [] => True
  | s, s' :: ss => Ok s s' ∧ SChain Ok s' ss

/-- The issued writes: complete commits `1..m` of the segment, then a strict prefix `q` of commit
`m+1` (empty if `m` is the last). -/
def Issued (W : List (List (Nat × V))) (m : Nat) (q : List (Nat × V)) : Prop :=
  m ≤ W.length ∧ (m < W.length → q <+: W.getD m [] ∧ q ≠ W.getD m []) ∧ (m = W.length → q = [])

/-- The issued pending list. -/
def pre (W : List (List (Nat × V))) (m : Nat) (q : List (Nat × V)) : List (Nat × V) := (W.take m).flatten ++ q

/-- **SC-1m (prefix atomicity)** for delayed commits whose steps satisfy `Ok`. -/
structure PrefixAtomic6 (fm : FailureModel V) (M : DMech S V) (Ok : S → S → Prop) : Prop where
  /-- (a) power: a crash-model outcome over the issued writes. -/
  power : ∀ d i s ss, M.clean d → M.recover d = some (i, s) → SChain Ok s ss →
    ∀ m q, Issued (segW M d i ss) m q → ∀ img, fm.crashes d (pre (segW M d i ss) m q) img →
      ∃ j, j ≤ m ∧ M.recover img = some (i + j, (s :: ss).getD j s) ∧
        ∀ j', j' ≤ m → (∀ w ∈ ((segW M d i ss).take j').flatten, img w.1 = w.2) → j' ≤ j
  /-- (b) flush: an `ok` flush after commit `m`, before commit `m+1`'s first write. -/
  flush : ∀ d i s ss, M.clean d → M.recover d = some (i, s) → SChain Ok s ss →
    ∀ m, m ≤ ss.length → M.clean (applyW d ((segW M d i ss).take m).flatten) ∧
      M.recover (applyW d ((segW M d i ss).take m).flatten) = some (i + m, (s :: ss).getD m s)
  /-- (c) process: every issued write landed (SC-9's flush). -/
  proc : ∀ d i s ss, M.clean d → M.recover d = some (i, s) → SChain Ok s ss →
    ∀ m q, Issued (segW M d i ss) m q →
      M.recover (applyW d (pre (segW M d i ss) m q)) = some (i + m, (s :: ss).getD m s)

/-- With no delayed commits, SC-1m holds for every backend under HA-CRASH. -/
theorem prefixAtomic_durable6 {fm : FailureModel V} (hc : CrashSubset fm) (M : DMech S V) :
    PrefixAtomic6 fm M (fun _ _ => False) := by
  have hnil : ∀ (s : S) (ss : List S), SChain (fun _ _ => False) s ss → ss = [] := by
    intro s ss h; cases ss with
    | nil => rfl
    | cons s' ss => exact h.1.elim
  have hm : ∀ d i (m : Nat) (q : List (Nat × V)), Issued (segW M d i []) m q → m = 0 ∧ q = [] := by
    intro d i m q ⟨h1, _, h3⟩
    simp [segW] at h1; subst h1; exact ⟨rfl, h3 rfl⟩
  refine ⟨fun d i s ss hcl hr hch m q hI img hcr => ?_, fun d i s ss hcl hr hch m hm' => ?_,
    fun d i s ss hcl hr hch m q hI => ?_⟩
  · obtain rfl := hnil s ss hch
    obtain ⟨rfl, rfl⟩ := hm d i m q hI
    obtain ⟨sub, hs, rfl⟩ := hc _ _ _ hcr
    rw [applyW_nil_of_sub _ _ (by simpa [pre, segW] using hs)]
    exact ⟨0, Nat.le_refl _, by simpa using hr, fun j' hj' _ => hj'⟩
  · obtain rfl := hnil s ss hch
    simp at hm'; subst hm'
    simpa [segW, applyW] using And.intro hcl hr
  · obtain rfl := hnil s ss hch
    obtain ⟨rfl, rfl⟩ := hm d i m q hI
    simpa [pre, segW, applyW] using hr

end Quintessence.C6.P
