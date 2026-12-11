import Quintessence.C411.Dep
import Quintessence.C411.InvState

/-!
# F-024, part 4: MC-T2b(b′, c) (set-extensionality, same state ⇒ same result) on the corrected machine

Status: **Machine-checked.**

* `installFails_congrC`, `metaCommit_setextC` — C43's `installFails_congr`/`metaCommit_setext` with
  `L0C` (the installation check reads `evalC`; `set_extensionalityC`);
* `meta_setextRC` — **`meta_setextR` (MC-T2b(b′), FS-6 meta-commits) for `metaCommitRL L0C`**, with
  `install` payloads compared as sets (the C45 form); `meta_setextRC_install_eq` — equal lists;
* `same_state_same_resultC`, `same_state_same_result_metaC` — MC-T2b(c) over C410's `Reachable`;
* `Dep.invoke_setext` (`Dep.lean`) — invocations.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C411

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2 (St MetaOpR admissibleMR resolveR litsR)
open Quintessence.C48

theorem installFails_congrC {p : Nat} {ws1 ws2 : WS Formula Query} (hr : WSRel ws1 ws2) :
    installFails L0C p ws1 = installFails L0C p ws2 := by
  obtain ⟨hF, _, _, hN⟩ := hr
  unfold installFails
  rw [hN]
  congr 2
  apply List.filter_congr
  intro e _
  rw [show L0C.eval e.2.2 (idS ws1.F) (metaParams p) = L0C.eval e.2.2 (idS ws2.F) (metaParams p) from
    (set_extensionalityC e.2.2 (idS_congr hF) (metaParams p)).symm]
  simp only [hF (Fact.guard e.1 p e.2.1 e.2.2)]

/-- **MC-T2b(b′) for resolved meta-commits, `L0C`.** -/
theorem metaCommit_setextC {σ1 σ2 : StL} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p : Nat) (ops : List (MetaOp Formula Query)) :
    MResEquiv (metaCommit L0C σ1 p ops) (metaCommit L0C σ2 p ops) := by
  unfold metaCommit admissibleM
  rw [fresh_congr hA]
  split
  · trivial
  have hr : WSRel (⟨σ1.F, σ1.alloc, [], []⟩ : WS Formula Query) ⟨σ2.F, σ2.alloc, [], []⟩ :=
    ⟨hF, hA, rfl, rfl⟩
  rcases applyOps_congr (L := L0C) (p := p) ops 0 hr with ⟨k, h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only
    rw [installFails_congrC hab]
    split
    · exact SetEq.refl _
    · exact ⟨hab.1, hab.2.1, rfl⟩

theorem liftIdx_equivC (ops : List (MetaOp Formula Query)) {r1 r2 : MRes Formula Query}
    (h : MResEquiv r1 r2) :
    MResEquiv (Quintessence.C45.liftIdx ops r1) (Quintessence.C45.liftIdx ops r2) := by
  cases r1 <;> cases r2 <;> simp only [Quintessence.C45.liftIdx, MResEquiv] at h ⊢ <;> try exact h
  rename_i C1 C2
  rw [Quintessence.C45.guardIdx_congr (fun x => h x) 0 ops]
  exact SetEq.refl _

/-- **MC-T2b(b′), corrected-machine meta-commits (`meta_setextR` for `metaCommitRL L0C`)**, every
pair of states with set-equal facts and `Alloc`. -/
theorem meta_setextRC {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    MResEquiv (Quintessence.C49.metaCommitRL L0C σ1 p ops M) (Quintessence.C49.metaCommitRL L0C σ2 p ops M) := by
  unfold Quintessence.C49.metaCommitRL admissibleMR
  rw [admissible_seteq (σ1 := σ1) (σ2 := σ2) hF hA (litsR ops) (zs1 := M) (zs2 := M) (List.Perm.refl _)]
  split
  · trivial
  split
  · rfl
  · rw [Quintessence.C45.metaCommit5_eq, Quintessence.C45.metaCommit5_eq]
    exact liftIdx_equivC _ (metaCommit_setextC hF hA p _)

/-- Stronger: on set-equal states the `install` payloads are equal lists. -/
theorem meta_setextRC_install_eq {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    {p : Nat} {ops : List MetaOpR} {M : List Nat} {I1 I2 : List Nat}
    (h1 : Quintessence.C49.metaCommitRL L0C σ1 p ops M = .install I1)
    (h2 : Quintessence.C49.metaCommitRL L0C σ2 p ops M = .install I2) : I1 = I2 := by
  unfold Quintessence.C49.metaCommitRL admissibleMR at h1 h2
  rw [admissible_seteq (σ1 := σ1) (σ2 := σ2) hF hA (litsR ops) (zs1 := M) (zs2 := M) (List.Perm.refl _)] at h1
  split at h1
  · cases h1
  rename_i hadm
  simp only [hadm, Bool.false_eq_true, ↓reduceIte] at h2
  split at h1
  · cases h1
  rename_i ops' hres
  rw [hres] at h2
  simp only at h1 h2
  rw [Quintessence.C45.metaCommit5_eq] at h1 h2
  have := metaCommit_setextC hF hA p ops'
  cases e1 : metaCommit L0C σ1 p ops' <;> cases e2 : metaCommit L0C σ2 p ops' <;>
    rw [e1] at h1 this <;> rw [e2] at h2 this <;>
    simp only [Quintessence.C45.liftIdx, MResEquiv, MRes.install.injEq, reduceCtorEq] at h1 h2 this
  subst h1 h2
  exact Quintessence.C45.guardIdx_congr (fun x => this x) 0 ops'

/-- **MC-T2b(c), invocations**, on the corrected machine. -/
theorem same_state_same_resultC {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : Quintessence.C410.Reachable σ1) (_h2 : Quintessence.C410.Reachable σ2) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv (invoke L0C σ1 p o args w zf) (invoke L0C σ2 p o args w zf) :=
  Dep.invoke_setext hF hA p o args w zf

/-- **MC-T2b(c), meta-commits**, on the corrected machine. -/
theorem same_state_same_result_metaC {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : Quintessence.C410.Reachable σ1) (_h2 : Quintessence.C410.Reachable σ2) (p : Nat) (ops : List MetaOpR)
    (M : List Nat) :
    MResEquiv (Quintessence.C49.metaCommitRL L0C σ1 p ops M) (Quintessence.C49.metaCommitRL L0C σ2 p ops M) :=
  meta_setextRC hF hA p ops M

end Quintessence.C411
