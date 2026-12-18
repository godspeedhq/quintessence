import Quintessence.C5.Reach
import Quintessence.C5.ObsGen
import Quintessence.C44.Accommodation2.ThGDec

/-!
# RC-20 (Th-G, observer half): FS-14 accommodation bookkeeping on C-5's machine

Status: **Machine-checked** (phase 5) for the bookkeeping and the observer half; **non-vacuity
open**. Spec: `foundations/candidates/C-5.4.md` FS-14 (A4), FS-15 G1b, §3.3 RC-20. C-4.12 originals:
`C49/MachineL.lean` (`runCL`, `runScriptL`, `instantiateL`, `KReachRL`), `C413/ThGE.lean`
(`AccKE`, `KFix`, `runCL_conjE`, `kreachRL_conjE`, `instantiateL_conjE`, `thG_obsGE`).

The C-5 versions are **generic in the logic** (any `LRen L π` with `MetaOK`, as in `Reach.lean`):

* `Commit5`, `Alloc5`, `runC5` (one commit with an allocator), `runScript5` (FS-11.1 script run;
  slot instantiation is modelled by letting each script commit be a **function of `θ`**, the list
  of Ident lists minted by the earlier commits), `instantiate5`, `KReach5` (K-reachability with an
  abstract "allowed commit" predicate, C-4.12's `allowedCR`);
* `Conj5 R A A′` — `A′` is a π-conjugate of `A` (its choices at `π·σ`, `π·κ` are π of `A`'s);
  `runC5_conj`, `runScript5_conj`, `instantiate5_conj`, `kreach5_conj` — every run of `A` renamed
  by π is a run of `A′`;
* `Tmpl5`, `KFix5` (π fixes the template: script commits commute with π on θ, `Q` fixed, `VK(π·θ) =
  π·VK(θ)`), `A4_5` (FS-14 A4 over a reach set), `AccObs5` (the part of `AccK` Th-G's observer
  half reads: instantiation succeeds and A4 holds on the K-reach set, for every allocator of a
  class `Adm`);
* **`thG_obs5`** — Th-G observer half (MC-T10b, raw form): for an allocator class containing a
  π-conjugate of each member, every K-reachable σ and every observer argument,
  `Obs_q(α(π·θ, π·σ), π·arg) ≡ π·Obs_q(α(θ, σ), arg)`; L₅/E₅ instance `thG_obs5_L5E`.

**Phase 6:** `Tmpl5.Q` now depends on θ (`Q_q[θ]`, as C-4.12's `Query.ren (K.inst θ)`), so an
observer may read a minted head; the open items of phase 5 are closed in `ThGA.lean` (conjugation
closure of FS-0's class `Adm5`, clean G1b form, domains, non-vacuity) and `ThGOp.lean` (A0–A3, A5,
T1, operation half). T2 is not modelled.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## Commits, allocators, runs -/

/-- A commit: an invocation (`Rel` arguments allowed) or a meta-commit with placeholders. -/
inductive Commit5 (Fm Qm : Type) where
  | inv (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
  | mc (p : Nat) (ops : List (MetaOpP Fm Qm))

/-- An allocator: FS-0's choice of minted Idents, per state and commit. -/
structure Alloc5 (Fm Qm : Type) where
  inv : State Fm Qm → Nat → Nat → List AVal → List (Nat × List Val) → (Nat × List Val → Nat)
  mc : State Fm Qm → Nat → List (MetaOpP Fm Qm) → List Nat

/-- One commit run with allocator `A`: post-state, outputs, Idents minted. -/
def runC5 (L : Logic5 Fm Qm) (A : Alloc5 Fm Qm) (σ : State Fm Qm) :
    Commit5 Fm Qm → Option (State Fm Qm × List (List (List Val)) × List Nat)
  | .inv p o args w => match invoke L σ p o args w (A.inv σ p o args w) with
    | .ok σ' Z outs => some (σ', outs, Z.map (fun e => e.2.2))
    | _ => none
  | .mc p ops => match metaCommitP L σ p ops (A.mc σ p ops) with
    | .ok σ' M => some (σ', [], M)
    | _ => none

/-- `θ`: the Idents minted by each earlier script commit (FS-11.1 slots). -/
abbrev Theta5 := List (List Nat)

def thetaRen5 (π : Nat → Nat) (θ : Theta5) : Theta5 := θ.map (List.map π)

/-- FS-11.1 script run: each script commit is a function of the earlier mints `θ`. -/
def runScript5 (L : Logic5 Fm Qm) (A : Alloc5 Fm Qm) :
    State Fm Qm → Theta5 → List (Theta5 → Commit5 Fm Qm) → Option (Theta5 × State Fm Qm)
  | σ, θ, [] => some (θ, σ)
  | σ, θ, c :: cs => match runC5 L A σ (c θ) with
    | some (σ', _, ms) => runScript5 L A σ' (θ ++ [ms]) cs
    | none => none

/-- K-reachability (FS-14): runs from `σ₀` of commits allowed at the current state. -/
inductive KReach5 (L : Logic5 Fm Qm) (A : Alloc5 Fm Qm) (allowed : State Fm Qm → Commit5 Fm Qm → Prop)
    (σ₀ : State Fm Qm) : State Fm Qm → Prop
  | refl : KReach5 L A allowed σ₀ σ₀
  | step {σ σ' : State Fm Qm} {κ : Commit5 Fm Qm} {outs} {ms} : KReach5 L A allowed σ₀ σ → allowed σ κ →
      runC5 L A σ κ = some (σ', outs, ms) → KReach5 L A allowed σ₀ σ'

/-! ## Renaming commits; conjugate allocators -/

namespace LRen
variable {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π)

/-- π on a commit (the principal is not an Ident). -/
def commit : Commit5 Fm Qm → Commit5 Fm Qm
  | .inv p o args w => .inv p (π o) (args.map (AVal.ren π)) (wren5 π w)
  | .mc p ops => .mc p (ops.map R.mopP)

/-- `A′` is a π-conjugate of `A`: at `π·σ` and `π·κ` its choices are π of `A`'s (on the step-6
mint requests, for invocations). -/
structure Conj5 (A A' : Alloc5 Fm Qm) : Prop where
  inv : ∀ σ p o args w, ∀ c, findOp σ.F o = some c → ∀ e ∈ Tof L c p args w σ.F,
    A'.inv (R.st σ) p (π o) (args.map (AVal.ren π)) (wren5 π w) (Tg5 π e) = π (A.inv σ p o args w e)
  mc : ∀ σ p ops, A'.mc (R.st σ) p (ops.map R.mopP) = (A.mc σ p ops).map π

section Conj
variable (hM : R.MetaOK) (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hM hπ hG

/-- One commit of `A`, renamed, is a commit of a π-conjugate `A′` (C-4.12 `runCL_conjE`). -/
theorem runC5_conj {A A' : Alloc5 Fm Qm} (hc : R.Conj5 A A') {σ σ' : State Fm Qm} {κ : Commit5 Fm Qm}
    {outs : List (List (List Val))} {ms : List Nat} (h : runC5 L A σ κ = some (σ', outs, ms)) :
    runC5 L A' (R.st σ) (R.commit κ) = some (R.st σ', outs.map (renLL π), ms.map π) := by
  cases κ with
  | inv p o args w =>
    simp only [runC5] at h
    split at h
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [commit, runC5]
      rw [R.invoke_ren hπ hG σ p o args w (A.inv σ p o args w) _ (hc.inv σ p o args w), hI]
      simp [res, List.map_map, Function.comp_def, Zg5]
    · cases h
  | mc p ops =>
    simp only [runC5] at h
    split at h
    · rename_i σ1 M1 hMc
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [commit, runC5]
      rw [hc.mc σ p ops, R.metaCommitP_ren hM hπ hG, hMc]
      rfl
    · cases h

/-- K-reachability is closed under renaming, with a conjugate allocator and an allowed-commit
predicate closed under π (C-4.12 `kreachRL_conjE`). -/
theorem kreach5_conj {A A' : Alloc5 Fm Qm} (hc : R.Conj5 A A')
    {allowed allowed' : State Fm Qm → Commit5 Fm Qm → Prop}
    (hall : ∀ σ κ, allowed σ κ → allowed' (R.st σ) (R.commit κ)) {σ₀ σ : State Fm Qm}
    (h : KReach5 L A allowed σ₀ σ) : KReach5 L A' allowed' (R.st σ₀) (R.st σ) := by
  induction h with
  | refl => exact .refl
  | step _ ha hr ih => exact .step ih (hall _ _ ha) (R.runC5_conj hM hπ hG hc hr)

/-- A script run of `A`, renamed, is the run of the renamed script under `A′`
(C-4.12 `runScriptL_conjE`). -/
theorem runScript5_conj {A A' : Alloc5 Fm Qm} (hc : R.Conj5 A A') :
    ∀ (cs : List (Theta5 → Commit5 Fm Qm)) (σ : State Fm Qm) (θ θ' : Theta5) (σ' : State Fm Qm),
      (∀ c ∈ cs, ∀ θ, c (thetaRen5 π θ) = R.commit (c θ)) →
      runScript5 L A σ θ cs = some (θ', σ') →
      runScript5 L A' (R.st σ) (thetaRen5 π θ) cs = some (thetaRen5 π θ', R.st σ') := by
  intro cs
  induction cs with
  | nil => intro σ θ θ' σ' _ h; simp only [runScript5, Option.some.injEq, Prod.mk.injEq] at h ⊢
           obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro σ θ θ' σ' hfix h
    simp only [runScript5] at h ⊢
    split at h
    · rename_i σ1 outs1 ms1 hr
      rw [hfix c (by simp), R.runC5_conj hM hπ hG hc hr]
      have := ih σ1 (θ ++ [ms1]) θ' σ' (fun c' hc' => hfix c' (by simp [hc'])) h
      simpa [thetaRen5] using this
    · cases h

end Conj
end LRen

/-! ## Templates, A4, the observer half of Th-G -/

/-- The part of an FS-11 template that Th-G's observer half reads (C-5 form). -/
structure Tmpl5 (Fm Qm : Type) (S : Spec) where
  script : List (Theta5 → Commit5 Fm Qm)
  VK : Theta5 → List Nat
  alpha : Theta5 → State Fm Qm → SSt
  /-- `Q_q[θ]`: the observer query, instantiated by the script's mints (phase 6: θ-dependent, as
  C-4.12's `Query.ren (K.inst θ) (K.Q q)`) -/
  Q : Theta5 → S.Ob → Qm
  /-- M-in: the observer's argument list from the spec argument (`Rel` values allowed) -/
  inpQ : S.Ob → List Val → List AVal
  decQ : S.Ob → Dec

def instantiate5 {S : Spec} (L : Logic5 Fm Qm) (Γ : State Fm Qm) (K : Tmpl5 Fm Qm S) (A : Alloc5 Fm Qm) :
    Option (Theta5 × State Fm Qm) :=
  runScript5 L A Γ [] K.script

/-- π fixes the template (C-4.12 `KFix`). -/
structure KFix5 {S : Spec} {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π) (K : Tmpl5 Fm Qm S) : Prop where
  script : ∀ c ∈ K.script, ∀ θ, c (thetaRen5 π θ) = R.commit (c θ)
  VK : ∀ θ, K.VK (thetaRen5 π θ) = (K.VK θ).map π
  Q : ∀ θ q, R.rQ (K.Q θ q) = K.Q (thetaRen5 π θ) q
  inpQ : ∀ q arg, K.inpQ q (arg.map (Val.ren π)) = (K.inpQ q arg).map (AVal.ren π)

/-- FS-14 **A4** over a reach set: on every reachable state, for every well-sorted argument whose
Idents are allocated, the decoded observer answer equals the spec observer. -/
def A4_5 {S : Spec} (L : Logic5 Fm Qm) (K : Tmpl5 Fm Qm S) (θ : Theta5) (reach : State Fm Qm → Prop) : Prop :=
  ∀ σ, reach σ → ∀ q arg, sortsMatch (S.argQ q) arg = true → (∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) →
    OutEq ((K.decQ q).runQ (L.evalQ (K.Q θ q) (progS σ.F (K.VK θ)) (obsParams (K.inpQ q arg))))
      (S.obs q (K.alpha θ σ) arg)

/-- The observer-relevant part of FS-14's per-template body, over an allocator class `Adm` and an
allowed-commit predicate. -/
def AccObs5 {S : Spec} (L : Logic5 Fm Qm) (Adm : Alloc5 Fm Qm → Prop)
    (allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop)
    (Γ : State Fm Qm) (K : Tmpl5 Fm Qm S) : Prop :=
  ∀ A, Adm A → ∃ θ σ₀, instantiate5 L Γ K A = some (θ, σ₀) ∧
    A4_5 L K θ (KReach5 L A (allowed A θ) σ₀)

theorem sortsMatch_ren5 (π : Nat → Nat) (ss : List Srt) (vs : List Val) :
    sortsMatch ss (vs.map (Val.ren π)) = sortsMatch ss vs := by
  simp [sortsMatch, List.map_map, Function.comp_def]

theorem identsV_ren5 (π : Nat → Nat) (vs : List Val) :
    (vs.map (Val.ren π)).filterMap Val.ident? = (vs.filterMap Val.ident?).map π := by
  exact C43.filterMap_ident_ren π vs

/-- **Th-G, observer half (raw form), on C-5's machine, any logic with `LRen` + `MetaOK`**
(MC-T10b; C-4.12 `thG_obsGE`). If `A` and a π-conjugate `A′` are in the class, π fixes `Γ`, `Gen`
and the template, and the allowed-commit predicate is closed under π, then on every K-reachable
σ of `A`, for every admissible observer argument, the spec answer at `π·σ` (with `π·θ`) on
`π·arg` is π of the answer at σ on `arg` (up to `OutEq`). -/
theorem thG_obs5 {S : Spec} {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π) (hM : R.MetaOK)
    (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    {Adm : Alloc5 Fm Qm → Prop} {allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop}
    {Γ : State Fm Qm} {K : Tmpl5 Fm Qm S} (hK : AccObs5 L Adm allowed Γ K)
    {A A' : Alloc5 Fm Qm} (hA : Adm A) (hA' : Adm A') (hc : R.Conj5 A A')
    (hall : ∀ θ σ κ, allowed A θ σ κ → allowed A' (thetaRen5 π θ) (R.st σ) (R.commit κ))
    (hΓ : R.st Γ = Γ) (hF : KFix5 R K) {θ : Theta5} {σ₀ : State Fm Qm}
    (hI : instantiate5 L Γ K A = some (θ, σ₀))
    {σ : State Fm Qm} (hσ : KReach5 L A (allowed A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen5 π θ) (R.st σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) := by
  obtain ⟨θ1, σ1, hI1, hA4⟩ := hK A hA
  rw [hI] at hI1
  simp only [Option.some.injEq, Prod.mk.injEq] at hI1
  obtain ⟨rfl, rfl⟩ := hI1
  obtain ⟨θ2, σ2, hI2, hB4⟩ := hK A' hA'
  have hrun := R.runScript5_conj hM hπ hG hc K.script Γ [] θ σ₀ hF.script hI
  rw [hΓ] at hrun
  have e2 : instantiate5 L Γ K A' = some (thetaRen5 π θ, R.st σ₀) := hrun
  rw [e2] at hI2
  simp only [Option.some.injEq, Prod.mk.injEq] at hI2
  obtain ⟨rfl, rfl⟩ := hI2
  have hσ' : KReach5 L A' (allowed A' (thetaRen5 π θ)) (R.st σ₀) (R.st σ) :=
    R.kreach5_conj hM hπ hG hc (hall θ) hσ
  have h1 := hA4 σ hσ q arg hs ha
  have h2 := hB4 (R.st σ) hσ' q (arg.map (Val.ren π)) (by rw [sortsMatch_ren5]; exact hs) (by
    intro i hi
    rw [identsV_ren5] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (List.mem_map.2 ⟨j, ha j hj, rfl⟩ : π j ∈ σ.alloc.map π))
  have hR : L.evalQ (K.Q (thetaRen5 π θ) q) (progS (R.st σ).F (K.VK (thetaRen5 π θ))) (obsParams (K.inpQ q (arg.map (Val.ren π)))) =
      renLL π (L.evalQ (K.Q θ q) (progS σ.F (K.VK θ)) (obsParams (K.inpQ q arg))) := by
    have e := R.evalQ (K.Q θ q) _ _ (obsParams (K.inpQ q arg)) (R.progS_ren hπ σ.F (K.VK θ))
    rw [hF.Q θ q] at e
    rw [hF.VK, hF.inpQ, ← obsParams_ren]
    exact e
  rw [hR, Quintessence.C44.ThG.Dec.runQ_ren hπ] at h2
  exact Quintessence.C44.ThG.OutEq.trans (Quintessence.C44.ThG.OutEq.symm h2)
    (Quintessence.C44.ThG.OutEq.ren π h1)

/-- **Th-G observer half on L₅ with E₅, every `H`** (RC-20). -/
theorem thG_obs5_L5E {S : Spec} (H : Str → Str) {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
    (hG : ∀ i ∈ genesisIds, π i = i)
    {Adm : Alloc5 Formula Query → Prop}
    {allowed : Alloc5 Formula Query → Theta5 → State Formula Query → Commit5 Formula Query → Prop}
    {Γ : State Formula Query} {K : Tmpl5 Formula Query S} (hK : AccObs5 (L5 H (cost5 H)) Adm allowed Γ K)
    {A A' : Alloc5 Formula Query} (hA : Adm A) (hA' : Adm A') (hc : (renL5E hπ H).Conj5 A A')
    (hall : ∀ θ σ κ, allowed A θ σ κ → allowed A' (thetaRen5 π θ) ((renL5E hπ H).st σ) ((renL5E hπ H).commit κ))
    (hΓ : (renL5E hπ H).st Γ = Γ) (hF : KFix5 (renL5E hπ H) K) {θ : Theta5} {σ₀ : State Formula Query}
    (hI : instantiate5 (L5 H (cost5 H)) Γ K A = some (θ, σ₀))
    {σ : State Formula Query} (hσ : KReach5 (L5 H (cost5 H)) A (allowed A θ) σ₀ σ)
    (q : S.Ob) (arg : List Val) (hs : sortsMatch (S.argQ q) arg = true)
    (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) :
    OutEq (S.obs q (K.alpha (thetaRen5 π θ) ((renL5E hπ H).st σ)) (arg.map (Val.ren π)))
      (SOut.ren π (S.obs q (K.alpha θ σ) arg)) :=
  thG_obs5 (renL5E hπ H) (metaOK_L5E hπ H) hπ hG hK hA hA' hc hall hΓ hF hI hσ q arg hs ha

end Quintessence.C5
