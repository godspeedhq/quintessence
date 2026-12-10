import Quintessence.Accommodation
import Quintessence.Stage1.Program

/-!
# Stage 1: accommodation `Acc F M Γ S`

Status: **Definition** + **machine-checked theorems** (soundness).

`Acc F M Γ S` — structure `S` is accommodated by foundation `F`, using only
mechanisms permitted by `M`, in the installed context `Γ`:

* **Translation** (`Translation F S`): each `S`-operation becomes a `Prog F`
  (a finite program over `F`'s primitive operations, executed atomically by the
  core); each `S`-observation becomes a finite list of `F`'s primitive
  observations plus a decoder.
* **Mechanisms** (`Mech F`): predicates saying which programs, observation lists
  and decoders are permitted. Cost bounds live here (`Mech.bounded k`).
* **Context** (`Ctx F`): the guards already installed by *other* extensions.
  The core checks every guard on the (pre, post) pair of each committed
  program; any rejection aborts the program (`execIn`). This is the formal
  "installed context" demanded by R1-X7.
* **Simulation** (`Simulates`): an `Accommodation₀`-style representation
  relation, but against `execIn Γ` instead of a single arbitrary host step.

Design choice recorded: guards are commit-time *transition* predicates
(`pre → post → Bool`); state invariants are the special case that ignores
`pre`. Guards are checked once per translated `S`-operation (one commit).
-/

namespace Quintessence
namespace Stage1

open Prog

/-- A guard installed by some other extension: accepts or rejects a commit. -/
abbrev Guard (F : Spec) := F.State → F.State → Bool

/-- The installed context: the list of guards the core enforces. -/
abbrev Ctx (F : Spec) := List (Guard F)

/-- Atomic execution of a program followed by the context's guard check. -/
def execIn {F : Spec} (Γ : Ctx F) (p : Prog F) (t : F.State) : Option F.State :=
  match p.exec t with
  | none => none
  | some t' => if Γ.all (fun g => g t t') then some t' else none

/-- Permitted mechanisms over a foundation `F`. -/
structure Mech (F : Spec) : Type 1 where
  progOK : Prog F → Prop
  obsOK : List F.Obs → Prop
  decOK : (β : Type) → (List F.Out → β) → Prop

/-- Translation data of `S` into `F`. -/
structure Translation (F S : Spec) where
  opMap : S.Op → Prog F
  obsMap : S.Obs → List F.Obs
  dec : S.Obs → List F.Out → S.Out

/-- The translation uses only permitted mechanisms. -/
structure Admits {F S : Spec} (M : Mech F) (tr : Translation F S) : Prop where
  ops : ∀ o, M.progOK (tr.opMap o)
  obs : ∀ q, M.obsOK (tr.obsMap q)
  dec : ∀ q, M.decOK S.Out (tr.dec q)

/-- Simulation conditions for translation `tr` with representation `R` in
context `Γ`. -/
structure Simulates (F : Spec) (Γ : Ctx F) (S : Spec) (tr : Translation F S)
    (R : S.State → F.State → Prop) : Prop where
  init_rel : R S.init F.init
  step_fail : ∀ s t o, R s t →
    ((S.step s o).isNone ↔ (execIn Γ (tr.opMap o) t).isNone)
  step_rel : ∀ s t o s' t', R s t →
    S.step s o = some s' → execIn Γ (tr.opMap o) t = some t' → R s' t'
  obs_rel : ∀ s t q, R s t → tr.dec q (obsAll F t (tr.obsMap q)) = S.observe s q

/-- **Definition (Stage 1 accommodation).** -/
structure Acc (F : Spec) (M : Mech F) (Γ : Ctx F) (S : Spec) where
  tr : Translation F S
  R : S.State → F.State → Prop
  admits : Admits M tr
  sim : Simulates F Γ S tr R

/-! ## Standard mechanism classes -/

/-- Read-free finite programs of depth and observation width at most `k`;
observations translate to at most `k` primitive observations; any decoder. -/
def Mech.bounded (F : Spec) (k : Nat) : Mech F where
  progOK p := p.Bounded k
  obsOK qs := qs.length ≤ k
  decOK _ _ := True

/-- Read-free finite programs of any size; any observation list or decoder. -/
def Mech.readFree (F : Spec) : Mech F where
  progOK p := p.NoRead
  obsOK _ := True
  decOK _ _ := True

/-- Everything permitted, including data-dependent continuations (`read`):
the formal analogue of R1-X2's client-side τ. -/
def Mech.client (F : Spec) : Mech F where
  progOK _ := True
  obsOK _ := True
  decOK _ _ := True

/-! ## Basic facts about `execIn` -/

theorem execIn_nil {F : Spec} (p : Prog F) (t : F.State) : execIn [] p t = p.exec t := by
  unfold execIn; cases p.exec t <;> rfl

theorem execIn_eq_some {F : Spec} {Γ : Ctx F} {p : Prog F} {t t' : F.State} :
    execIn Γ p t = some t' ↔ p.exec t = some t' ∧ Γ.all (fun g => g t t') = true := by
  unfold execIn
  cases he : p.exec t with
  | none => simp
  | some t'' =>
    by_cases hg : Γ.all (fun g => g t t'') = true
    · simp only [hg, ite_true, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨rfl, hg⟩
      · intro h; exact h.1
    · simp only [hg]
      constructor
      · intro h; cases h
      · intro h; cases h.1; exact absurd h.2 hg

theorem exec_of_execIn {F : Spec} {Γ : Ctx F} {p : Prog F} {t t' : F.State}
    (h : execIn Γ p t = some t') : p.exec t = some t' :=
  (execIn_eq_some.mp h).1

/-! ## Soundness: reduction to `Accommodation₀` -/

/-- The host seen as a `Spec` whose operations are programs executed under
context `Γ`. Observations carry an inert tag (`Tag`) so that decoders may depend
on which source observation is being answered; the host never inspects it. -/
def ProgHost (F : Spec) (Γ : Ctx F) (Tag : Type) : Spec where
  State := F.State
  Op := Prog F
  Obs := Tag × List F.Obs
  Out := Tag × List F.Out
  init := F.init
  step t p := execIn Γ p t
  observe t q := (q.1, obsAll F t q.2)
  inv _ := True

namespace Acc

variable {F S : Spec} {M : Mech F} {Γ : Ctx F}

/-- **Theorem (soundness, structural).** Every Stage-1 accommodation is an
`Accommodation₀` of `S` by the program host. -/
def toAcc0 (A : Acc F M Γ S) : Accommodation₀ S (ProgHost F Γ S.Obs) where
  opMap := A.tr.opMap
  obsMap q := (q, A.tr.obsMap q)
  dec r := A.tr.dec r.1 r.2
  R := A.R
  init_rel := A.sim.init_rel
  step_fail := A.sim.step_fail
  step_rel := A.sim.step_rel
  obs_rel := A.sim.obs_rel

/-- **Theorem (observational preservation).** If a run of `S` succeeds, the
translated programs, executed one commit each under context `Γ`, succeed, and
every decoded primitive observation equals the `S`-observation. -/
theorem observe_after_run (A : Acc F M Γ S) (os : List S.Op) (s : S.State)
    (hs : S.run S.init os = some s) :
    ∃ t, (ProgHost F Γ S.Obs).run F.init (os.map A.tr.opMap) = some t ∧
      ∀ q, A.tr.dec q (obsAll F t (A.tr.obsMap q)) = S.observe s q :=
  A.toAcc0.observe_after_run os s hs

/-- **Theorem.** Translated runs fail exactly when source runs fail. -/
theorem run_fail_iff (A : Acc F M Γ S) (os : List S.Op) :
    (S.run S.init os).isNone ↔
      ((ProgHost F Γ S.Obs).run F.init (os.map A.tr.opMap)).isNone :=
  A.toAcc0.run_fail_iff os

/-- **Theorem (no hidden power, operation side).** Each successful
`S`-transition from a related state is realised by the core executing the
permitted program `tr.opMap o` over `F`'s primitives, accepted by every guard
of `Γ`. -/
theorem op_realised (A : Acc F M Γ S) {s s' : S.State} {t : F.State} {o : S.Op}
    (hR : A.R s t) (hs : S.step s o = some s') :
    M.progOK (A.tr.opMap o) ∧ ∃ t', (A.tr.opMap o).exec t = some t' ∧
      Γ.all (fun g => g t t') = true ∧ A.R s' t' := by
  refine ⟨A.admits.ops o, ?_⟩
  have hf := A.sim.step_fail s t o hR
  rw [hs] at hf
  cases he : execIn Γ (A.tr.opMap o) t with
  | none => rw [he] at hf; simp at hf
  | some t' =>
    exact ⟨t', exec_of_execIn he, (execIn_eq_some.mp he).2,
      A.sim.step_rel s t o s' t' hR hs he⟩

end Acc

end Stage1
end Quintessence
