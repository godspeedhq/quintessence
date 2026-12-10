import Quintessence.C43.Phase2.FrozenLit

/-!
# Phase 2 (F-011): Th-NV (MC-T11) — the orbit family and the Lean-core reduction

Status: **Theorem** (the parts expressible in Lean core) + **[IA]** (the
computability step).

* `orb_fA`, `fA_recovers` (§3.5 `f_A`): `orb_{f_A}(t) = 2t + χ_A(t)` for `t ≥ 1`, and
  `χ_A(t) = orb_{f_A}(t) mod 2`. So `orb_{f_A}` and `A` are inter-definable by explicit
  primitive-recursive maps.
* `thnv_traj`: if `RegF f` is accommodated (any τ, κ, `ν = strict`, any Γ, any `mr`
  of the two models) via K, then for every admissible allocator A, from `σ₀(A)`, **any**
  sequence of successful invocations of `τ(step)[θ]` (each with *any* witness that
  makes it succeed, and A's mint choice) visits states whose `Q_get` answer decodes
  to `orb_f(t)`; and (`thnv_traj_exists`) such a sequence of every length exists.
  This is exactly MC-T11's route minus the computability step: the search over
  witnesses, `invoke`, `evalQ` and `dec` are computable, so `orb_f` would be.
* **Not in Lean core:** "computable" and "an uncomputable `A ⊆ ℕ` exists" (no
  computability theory in core Lean 4 without Mathlib). These are the [IA]/[Known]
  steps of MC-T11.

`RegF f` deviation (recorded in F-011): `Inv_RegF` is taken as `[]` (Σ = all
structures over `Reg`); `thnv_traj` does not use A1(ii), so this only weakens the
hypothesis.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43.P2

open Quintessence.C43

/-! ## The orbit family -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

def orb (f : Nat → Nat) (t : Nat) : Nat := iter f t 0

/-- §3.5: `f_A(v) := 2(⌊v/2⌋ + 1) + χ_A(⌊v/2⌋ + 1)`. -/
def fA (A : Nat → Bool) (v : Nat) : Nat := 2 * (v / 2 + 1) + (if A (v / 2 + 1) then 1 else 0)

theorem orb_succ (f : Nat → Nat) (t : Nat) : orb f (t + 1) = f (orb f t) := by
  rfl

/-- **§3.5 orbit of `f_A`**: `orb_{f_A}(t) = 2t + χ_A(t)` for `t ≥ 1`. -/
theorem orb_fA (A : Nat → Bool) : ∀ t, 1 ≤ t → orb (fA A) t = 2 * t + (if A t then 1 else 0) := by
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
    rw [orb_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [orb, iter, fA]
    · rw [ih hn]
      have : (2 * n + (if A n then 1 else 0)) / 2 = n := by split <;> omega
      simp only [fA, this]

/-- `χ_A` is recovered from the orbit. -/
theorem fA_recovers (A : Nat → Bool) (t : Nat) (ht : 1 ≤ t) : A t = decide (orb (fA A) t % 2 = 1) := by
  rw [orb_fA A t ht]
  cases A t <;> simp <;> omega

/-! ## `RegF f` (§3.5) over `Int` -/

inductive RegOp where | step
inductive RegOb where | get

def REGR : Nat := 0

def regOps (f : Int → Int) : RegOp → SSt → List Val → Outcome → Prop
  | .step, s, arg, out => arg = [] ∧ ∀ v, (∀ t, t ∈ s REGR ↔ t = [.int v]) →
      ∃ s', out = .ok s' .unit ∧ (∀ t, t ∈ s' REGR ↔ t = [.int (f v)]) ∧
        ∀ r, r ≠ REGR → SetEq (s' r) (s r)

def regObs : RegOb → SSt → List Val → SOut
  | .get, s, _ => match dedup (s REGR) with
    | [[x]] => .val x
    | _ => .bot

/-- **§3.5 `RegF f`**: `Reg(v: Int)`, `init = {Reg(0)}`, `step: Reg(v) ↦ Reg(f v)`,
`get() = v`. -/
def RegF (f : Int → Int) : Spec where
  Op := RegOp
  Ob := RegOb
  rels := [REGR]
  sorts := fun _ => [.int]
  ents := fun _ => []
  inv := []
  init := fun r => if r = REGR then [[.int 0]] else []
  argS := fun _ => []
  argQ := fun _ => []
  prin := fun _ => none
  ops := regOps f
  obs := regObs

def orbI (f : Int → Int) (t : Nat) : Int := iter f t 0

/-- A trajectory of successful `τ(step)` invocations from `σ₀`, each with any
witness `w` and any principal, and the allocator's mint choice. -/
inductive Traj {S : Spec} (K : Tmpl S) (θ : Theta) (A : Allocator) (o : S.Op) (σ₀ : St) : Nat → St → Prop
  | zero : Traj K θ A o σ₀ 0 σ₀
  | succ {t : Nat} {σ σ' : St} {p : Nat} {w : List (Nat × List Val)} {Z : List (Nat × List Val × Nat)}
      {outs : Outs} : Traj K θ A o σ₀ t σ →
      invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o []) w (A.inv σ p (K.inst θ (K.tau o)) (K.inp o []) w) =
        .ok σ' Z outs → Traj K θ A o σ₀ (t + 1) σ'

theorem traj_kreach {S : Spec} {K : Tmpl S} {θ : Theta} {A : Allocator} {o : S.Op} {σ₀ : St}
    {mr : MRun} {τ : Mode} {t : Nat} {σ : St} (h : Traj K θ A o σ₀ t σ) :
    KReach mr A τ K.pK (K.VKθ θ) σ₀ σ := by
  induction h with
  | zero => exact .refl
  | @succ t σ σ' p w Z outs _ hI ih =>
    exact .step (κ := .inv p (K.inst θ (K.tau o)) (K.inp o []) w) (outs := outs) ih trivial (by simp [runC, hI])

theorem setEq_single {R : List (List Val)} {x : List Val} (h : ∀ t, t ∈ R ↔ t = x) : dedup R = [x] := by
  have hx : x ∈ dedup R := mem_dedup.2 ((h x).2 rfl)
  have hnd := nodup_dedup R
  have hall : ∀ y ∈ dedup R, y = x := fun y hy => (h y).1 (mem_dedup.1 hy)
  match hd : dedup R, hx, hnd, hall with
  | [y], _, _, hall => rw [hall y List.mem_cons_self]
  | [], hx, _, _ => cases hx
  | y :: z :: l, _, hnd, hall =>
    have h1 := hall y List.mem_cons_self
    have h2 := hall z (List.mem_cons_of_mem _ List.mem_cons_self)
    have : y ≠ z := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.mem_cons_self)
    exact absurd (h1.trans h2.symm) this

/-- **MC-T11 reduction (Lean core part).** Under `Acc` for `RegF f` with ν = strict:
every trajectory of successful `τ(step)` invocations from `σ₀(A)` (any witnesses)
reaches, after `t` steps, a state whose `α` is `Reg(orb_f t)` and whose `Q_get`
answer decodes to `orb_f(t)`. -/
theorem thnv_alpha {f : Int → Int} {mr : MRun} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)} {A : Allocator}
    {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀)) :
    ∀ t σ, Traj K θ A RegOp.step σ₀ t σ → ∀ x, x ∈ K.alpha θ σ REGR ↔ x = [.int (orbI f t)] := by
  intro t σ hT
  induction hT with
  | zero =>
    obtain ⟨π, _, hi⟩ := h0.init
    intro x; rw [hi REGR x]
    simp [SSt.ren, RegF, renLL, Val.ren, orbI, REGR, iter]
  | @succ t σ σ' p w Z outs hT' hI ih =>
    have hR : KReach mr A τ K.pK (K.VKθ θ) σ₀ σ := traj_kreach hT'
    have hrun : runC mr A σ (.inv p (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) w) =
        some (σ', outs) := by simp [runC, hI]
    have hA2 := h2 σ hR (.inv p (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) w) σ' outs trivial hrun
    have hrz := hA2.2.2 RegOp.step [] ⟨p, w, rfl⟩
    obtain ⟨_, s', ret, hop, hseq, _⟩ := hA2.2.1 RegOp.step [] hrz
    obtain ⟨_, hv⟩ := hop
    obtain ⟨s'', hout, hmem, _⟩ := hv _ ih
    cases hout
    intro x
    rw [← hseq REGR x, hmem x]
    rfl

/-- **MC-T11 reduction (Lean core part).** Under A0, A2 and A4 for `RegF f` (any τ,
ν, `mr`): every trajectory of successful `τ(step)` invocations from `σ₀(A)`, with
any witnesses, reaches after `t` steps a state whose `Q_get` answer decodes to
`orb_f(t)`. -/
theorem thnv_traj {f : Int → Int} {mr : MRun} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)} {A : Allocator}
    {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀))
    (h4 : A4 K θ (KReach mr A τ K.pK (K.VKθ θ) σ₀)) :
    ∀ t σ, Traj K θ A RegOp.step σ₀ t σ →
      OutEq ((K.decQ RegOb.get).runQ (evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
        (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  intro t σ hT
  have hα := thnv_alpha h0 h2 t σ hT
  have h := h4 σ (traj_kreach hT) RegOb.get [] rfl (by simp [argIds])
  have hobs : (RegF f).obs RegOb.get (K.alpha θ σ) [] = .val (.int (orbI f t)) := by
    simp only [RegF, regObs, setEq_single hα]
  rw [hobs] at h; exact h

/-- **Existence of trajectories** (A3(a) with ν = strict and an admissible
allocator): for every `t` there is a trajectory of length `t`; its witnesses are
`W_K`'s, but any witness that makes the invocation succeed would do (`thnv_traj`). -/
theorem thnv_traj_exists {f : Int → Int} {mr : MRun} {τ : Mode} {Γ : St} {K : Tmpl (RegF f)}
    {A : Allocator} (hA : AdmAlloc A) {θ : Theta} {σ₀ : St} {ν : Nu}
    (h0 : A0 K θ Γ σ₀ τ ν) (h2 : A2 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀))
    (h3 : A3 K θ .strict (KReach mr A τ K.pK (K.VKθ θ) σ₀)) :
    ∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ := by
  intro t
  induction t with
  | zero => exact ⟨σ₀, .zero⟩
  | succ t ih =>
    obtain ⟨σ, hT⟩ := ih
    have hα := thnv_alpha h0 h2 t σ hT
    have hen : ∃ s' ret, (RegF f).ops RegOp.step (K.alpha θ σ) [] (.ok s' ret) := by
      refine ⟨fun r => if r = REGR then [[.int (f (orbI f t))]] else K.alpha θ σ r, .unit, rfl, ?_⟩
      intro v hv
      have hvv : v = orbI f t := by
        have := (hv [.int (orbI f t)]).1 ((hα _).2 rfl)
        simp at this; exact this.symm
      subst hvv
      refine ⟨_, rfl, fun x => by simp [REGR], fun r hr => by simp [hr]; exact SetEq.refl _⟩
    have := (h3 σ (traj_kreach hT) RegOp.step [] rfl (by simp [argIds])).1 hen 0 trivial
      (A.inv σ 0 (K.inst θ (K.tau RegOp.step)) (K.inp RegOp.step []) (K.WK θ σ RegOp.step []))
    rcases this with ⟨σ', Z, outs, hI⟩ | hbad | ⟨hν, _⟩
    · exact ⟨σ', .succ hT hI⟩
    · exact absurd hbad (hA.2 _ _ _ _ _)
    · cases hν

/-- **MC-T11, Lean-core form**: under `Acc` with ν = strict (any τ, κ, Γ, either
model), for every admissible allocator the trajectory exists and every trajectory's
`t`-th state decodes `orb_f(t)`. -/
theorem thnv_core {f : Int → Int} {mr : MRun} {τ : Mode} {κ : Kap} {Γ : St}
    (hacc : Acc mr τ κ .strict Γ (RegF f)) {A : Allocator} (hA : AdmAlloc A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiate mr Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K, hK⟩ := hacc
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hK A hA
  exact ⟨K, θ, σ₀, hI, thnv_traj_exists hA h0 h2 h3, thnv_traj h0 h2 h4⟩

end Quintessence.C43.P2
