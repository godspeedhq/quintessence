import Quintessence.C6.NcKMapGrade6

/-!
# F-86: A2's τ-clause for nc templates (`RzTau6`, `rz_tau6`)

Status: **Machine-checked.** Spec: C-6.5 §1.0F6 F-86 (V20-N7), C-6.6 Δ-K3 note.

`ncStep6` charges an honest event at its own `(o, ā)` and applies `rz` only to non-honest attempted
commits. That matches FS-12.12 only under A2's τ-clause: an admitted invocation of `τ(o)` with the
template's encoding of `ā` induces exactly `(o, ā)`.

* `RzTau6 K Ok` states the τ-clause for an nc template `K` on the S-steps satisfying `Ok`. It is a
  hypothesis that any nc template can be asked to satisfy.
* **`rz_tau6`**: `K_map`'s nc template (`KMapNc6`, the template of `kmap_grade_nc6`) satisfies it on
  every `S_KV` step whenever `o₁ ≠ o₂`. This is the Core6 port of C-5's `KM.rz_tau5`.
* **`kmap_grade_nc6_tau`**: `kmap_grade_nc6` restated with the τ-clause as part of its conclusion.
  `Gd` gives `o₁ ≠ o₂`.
-/

set_option linter.unusedVariables false

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Str)
open Quintessence.C5
open Quintessence.C5.Coop
open Quintessence.C45Cost (SStep SArg argVals putS remS sv)

/-- **A2's τ-clause** for an nc template on the S-steps `Ok`: an admitted invocation of `τ(o)` with
the template's encoding of `ā` induces `(o, ā)`. -/
def RzTau6 (K : NcT6) (Ok : SStep → Prop) : Prop :=
  ∀ σ (s : SStep) p w o, Ok s → K.tau s.op = some o →
    K.rz σ (.inv p o (K.inp s.op (argVals s)) w) = some s

/-- **F-86: `K_map`'s nc template satisfies the τ-clause** on every `S_KV` step. -/
theorem rz_tau6 (H : Str → Str) {m o1 o2 c : Nat} (h12 : o1 ≠ o2) :
    RzTau6 (KMapNc6 H m o1 o2 c) C47Cost.KVStep := by
  intro σ s p w o hs ht
  cases hs with
  | put k v =>
    have : o = o1 := by
      simp only [KMapNc6, putS] at ht
      rw [kT_tau] at ht; simp at ht; exact ht.symm
    subst this
    simp [KMapNc6, kRz6, kT_inp, putS, sv, argVals, AVal.atomOr]
  | rem k =>
    have : o = o2 := by
      simp only [KMapNc6, remS] at ht
      rw [kT_tau] at ht; simp at ht; exact ht.symm
    subst this
    simp [KMapNc6, kRz6, kT_inp, remS, sv, argVals, AVal.atomOr, h12.symm]
  | get k =>
    simp only [KMapNc6] at ht; rw [kT_tau] at ht; simp [C45Cost.getS] at ht
  | keys =>
    simp only [KMapNc6] at ht; rw [kT_tau] at ht; simp [C45Cost.keysS] at ht

/-- **`kmap_grade_nc6` with the τ-clause stated.** The template of the positive grade satisfies A2's
τ-clause on every `S_KV` step, so F-86's reading of `ncStep6` is exact for it. -/
theorem kmap_grade_nc6_tau (H : Str → Str) {A : Alloc5 Formula6 Query6} (hA : Adm5 (L6K H) A) :
    ∃ m o1 o2 c, C44.Acc.Gd m o1 o2 c ∧
      metaCommitP (L6K H) genesis C44.Acc.pK (script6 H) (A.mc genesis C44.Acc.pK (script6 H)) =
        .ok (σK6 H m o1 o2 c) [m, o1, o2, c] ∧
      (KMapNc6 H m o1 o2 c).σ₀ = σK6 H m o1 o2 c ∧
      RzTau6 (KMapNc6 H m o1 o2 c) C47Cost.KVStep ∧
      ∀ cw, 1 ≤ cw → ∀ evs : List NcEv, (∀ s, NcEv.honest s ∈ evs → C47Cost.KVStep s) →
        gradeNc6 H C47Cost.RHash7 (KMapNc6 H m o1 o2 c) cw C47Cost.cMap (fun _ => 1) evs = true := by
  obtain ⟨m, o1, o2, c, hg, h1, h2, h3⟩ := kmap_grade_nc6 H hA
  exact ⟨m, o1, o2, c, hg, h1, h2, rz_tau6 H hg.2.2.2.2.1, h3⟩

end Quintessence.C6.Coop
