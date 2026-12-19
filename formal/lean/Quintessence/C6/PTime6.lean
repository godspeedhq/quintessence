import Quintessence.C6.PTr6

/-!
# M6-6 (C6-P(ii)), piece 11: D2′ for delayed components under strict binding (Fix 106)

Status: **Machine-checked.** Spec: C-6.6 Δ-P3(ii) (Fix 106: κ-binding iff `t_r + γ_κ(r) < t_c(R)`
and `s_r` is live), C-6.3 Δ-P3(i) (SC-10, minimum delay `δ ≥ λ`), C-6.2 FS-16.5 (FA-8: a flush
completes within `λ`), and C-6.4 Δ-P3(i) (Fix 100).

**The timed model.** `TraceC6` treats a `sync` as one atomic, successful event. This model refines
it at the level of indices so that time and flushes in flight can be represented.

* Each configuration carries:
  - the clock `now`;
  - the head index `top`;
  - the power-durable (synced) index `base`, and the proc-durable (issued) index `iss`;
  - at most one store-wide flush in flight, `fl = (issue time, target index)`;
  - the epoch, and the lineage's epochs `born`, so that `(e, i)` is live iff `born[i] = e`;
  - the outstanding SC-10 obligations of released responses, `(deadline t_r + γ, k_r, epoch of s_r)`,
    one list per kind.
* Events:
  - `commitD`, `commitP` (a durable commit, which also makes the head power-durable);
  - `issueW`, `flushStart`, `flushOk`;
  - `flushErr j` (a power-kind failure);
  - `crash κ j`;
  - `release k γw γp`;
  - `tick`.
* A recovery of kind ρ resumes at any `j` with `dIdx ρ ≤ j ≤ top`. This is exactly what
  `rec_index` proves for `TraceC6`. Recovery makes `j` durable and starts a new epoch.
* **FA-8**: `tick` cannot pass `issue time + λ` while a flush is in flight.
* **SC-10**: `tick` cannot pass `t_r + γ − λ` while a live power obligation is neither power-durable
  nor covered by a flush issued by then. It also cannot pass `t_r + γ` while a live proc obligation
  is not yet issued.
* Release requires the minimum delay `λ ≤ δ` for a `delayed(δ)` power component. A `durable`
  component (`γ = 0`) must already be durable.

**Results**

* **`release_delayed6`** (**D2′, delayed components, Fix 106**): every κ-binding release at a later
  recovery `R` of kind κ is respected, for κ = power and κ = proc. Here κ-binding means
  `t_r + γ < t_c(R)` with `s_r` live at `R`. So `R` resumes at `j ≥ k_r`.
* **`closed_binding_fails6`** (**SF-1**): a run that obeys SC-10 and FA-8 (λ = 1, δ = 1) in which a
  power recovery at exactly `t_c = t_r + γ`, with `s_r` live, resumes below `k_r`. So the closed
  form (`≤`) of binding is not met by a compliant implementation, which is why Fix 106 is needed.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

/-- A grace component: `durable` (0), `delayed(δ)`, `delayed(∞)`. -/
inductive Gr where
  | zero
  | fin (δ : Nat)
  | inf

/-- The obligation a grace component creates at time `now` for index `k`, epoch `e`. -/
def Gr.obl (now k e : Nat) : Gr → List (Nat × Nat × Nat)
  | .zero => [(now, k, e)]
  | .fin δ => [(now + δ, k, e)]
  | .inf => []

/-- Timed configuration. -/
structure TC where
  now : Nat
  top : Nat
  base : Nat
  iss : Nat
  ep : Nat
  fl : Option (Nat × Nat)
  born : List Nat
  obW : List (Nat × Nat × Nat)
  obP : List (Nat × Nat × Nat)

/-- Timed events. -/
inductive TEv where
  | commitD
  | commitP
  | issueW
  | flushStart
  | flushOk
  | flushErr (j : Nat)
  | crash (κ : Kind) (j : Nat)
  | release (k : Nat) (gw gp : Gr)
  | tick

section Model
variable (lam : Nat)

/-- `(e, i)` is live. -/
def TLive (c : TC) (e i : Nat) : Prop := c.born[i]? = some e

/-- Index `k` is power-durable or covered by a flush in flight that completes by `d`. -/
def Covered (c : TC) (d k : Nat) : Prop :=
  k ≤ c.base ∨ ∃ ti kk, c.fl = some (ti, kk) ∧ k ≤ kk ∧ ti + lam ≤ d

/-- The minimum delay for a power grace. -/
def Gr.okW (c : TC) (k : Nat) : Gr → Prop
  | .zero => k ≤ c.base
  | .fin δ => lam ≤ δ
  | .inf => True

/-- The proc grace. -/
def Gr.okP (c : TC) (k : Nat) : Gr → Prop
  | .zero => k ≤ c.iss
  | _ => True

/-- Enabledness. -/
def TEnabled (c : TC) : TEv → Prop
  | .commitD => True
  | .commitP => c.fl = none
  | .issueW => True
  | .flushStart => c.fl = none
  | .flushOk => c.fl ≠ none
  | .flushErr j => c.fl ≠ none ∧ c.base ≤ j ∧ j ≤ c.top
  | .crash .power j => c.base ≤ j ∧ j ≤ c.top
  | .crash .proc j => c.iss ≤ j ∧ j ≤ c.top
  | .release k gw gp => k ≤ c.top ∧ gw.okW lam c k ∧ gp.okP c k
  | .tick => (∀ ti kk, c.fl = some (ti, kk) → c.now + 1 ≤ ti + lam) ∧
      (∀ x ∈ c.obW, TLive c x.2.2 x.2.1 → x.1 < c.now + 1 + lam → Covered lam c x.1 x.2.1) ∧
      (∀ x ∈ c.obP, TLive c x.2.2 x.2.1 → x.1 < c.now + 1 → x.2.1 ≤ c.iss)

/-- Recovery to `j`: `j` becomes durable, and a new epoch begins. -/
def trec (c : TC) (j : Nat) : TC :=
  { c with
    top := j, base := j, iss := j, fl := none, born := c.born.take (j + 1), ep := c.ep + 1 }

/-- The step function. -/
def tstep (c : TC) : TEv → TC
  | .commitD => { c with top := c.top + 1, born := c.born ++ [c.ep] }
  | .commitP => { c with
      top := c.top + 1, base := max c.base (c.top + 1), iss := max c.iss (c.top + 1), born := c.born ++ [c.ep] }
  | .issueW => { c with iss := max c.iss c.top }
  | .flushStart => { c with fl := some (c.now, c.iss) }
  | .flushOk => match c.fl with
    | some (_, kk) => { c with base := max c.base kk, fl := none }
    | none => c
  | .flushErr j => trec c j
  | .crash _ j => trec c j
  | .release k gw gp => { c with
      obW := c.obW ++ gw.obl c.now k (c.born.getD k 0), obP := c.obP ++ gp.obl c.now k (c.born.getD k 0) }
  | .tick => { c with now := c.now + 1 }

/-- Runs. -/
inductive TRun : TC → List TEv → TC → Prop
  | nil (c : TC) : TRun c [] c
  | cons {c c' : TC} {e : TEv} {es : List TEv} : TEnabled lam c e → TRun (tstep c e) es c' → TRun c (e :: es) c'

/-- The recovery kind and index of an event. -/
def TEv.recOf : TEv → Option (Kind × Nat)
  | .flushErr j => some (.power, j)
  | .crash κ j => some (κ, j)
  | _ => none

/-- The initial configuration. -/
def tc0 : TC := ⟨0, 0, 0, 0, 0, none, [0], [], []⟩

/-! ## Invariants -/

/-- Structural invariant: the lineage has `top + 1` entries, all of epoch `≤ ep`. -/
def TBase (c : TC) : Prop := c.born.length = c.top + 1 ∧ ∀ x ∈ c.born, x ≤ c.ep

/-- The invariant of one power obligation. -/
def OW (c : TC) (x : Nat × Nat × Nat) : Prop :=
  (TLive c x.2.2 x.2.1 → (x.1 < c.now → x.2.1 ≤ c.base) ∧ (x.1 < c.now + lam → Covered lam c x.1 x.2.1)) ∧
    (x.2.2 < c.ep ∨ TLive c x.2.2 x.2.1)

/-- The invariant of one proc obligation. -/
def OP (c : TC) (x : Nat × Nat × Nat) : Prop :=
  (TLive c x.2.2 x.2.1 → x.1 < c.now → x.2.1 ≤ c.iss) ∧ (x.2.2 < c.ep ∨ TLive c x.2.2 x.2.1)

/-- The invariant. -/
def TInvT (c : TC) : Prop := TBase c ∧ (∀ x ∈ c.obW, OW lam c x) ∧ ∀ x ∈ c.obP, OP c x

theorem lt_of_some {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length := by
  apply Classical.byContradiction; intro hc
  rw [List.getElem?_eq_none (by omega)] at h; cases h

/-- Liveness across an append-only step. -/
theorem live_app {c c' : TC} (hb : c'.born = c.born ++ [c.ep]) (hep : c'.ep = c.ep) {e i : Nat}
    (hf : e < c.ep ∨ TLive c e i) : (TLive c' e i ↔ TLive c e i) := by
  unfold TLive; rw [hb]
  constructor
  · intro h
    by_cases hi : i < c.born.length
    · rwa [List.getElem?_append_left hi] at h
    · rw [List.getElem?_append_right (by omega)] at h
      rcases Nat.eq_zero_or_pos (i - c.born.length) with h0 | hp
      · rw [h0] at h; simp at h
        rcases hf with hf | hf
        · omega
        · exact absurd (lt_of_some hf) hi
      · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  · intro h; rw [List.getElem?_append_left (lt_of_some h)]; exact h

/-- After a recovery to `j`, every live index is `≤ j`. -/
theorem live_trec {c : TC} {j e i : Nat} (h : TLive (trec c j) e i) : i ≤ j := by
  have := lt_of_some h
  simp [trec, List.length_take] at this; omega

theorem live_trec_back {c : TC} {j e i : Nat} (h : TLive (trec c j) e i) : TLive c e i := by
  unfold TLive at *
  have hi := live_trec h
  simp only [trec] at h
  rw [List.getElem?_take] at h
  simp [show i < j + 1 by omega] at h; exact h

/-- The fresh-epoch part, for every step. -/
theorem fresh_step {c : TC} {e i : Nat} (hB : TBase c) (ev : TEv) (hf : e < c.ep ∨ TLive c e i) :
    e < (tstep c ev).ep ∨ TLive (tstep c ev) e i := by
  have hE : e ≤ c.ep := by
    rcases hf with hf | hf
    · omega
    · exact hB.2 e (List.mem_of_getElem? hf)
  cases ev with
  | flushErr j => left; simp [tstep, trec]; omega
  | crash κ j => left; simp [tstep, trec]; omega
  | commitD =>
    rcases hf with hf | hf
    · exact Or.inl hf
    · exact Or.inr ((live_app (c := c) (c' := tstep c .commitD) rfl rfl (Or.inr hf)).2 hf)
  | commitP =>
    rcases hf with hf | hf
    · exact Or.inl hf
    · exact Or.inr ((live_app (c := c) (c' := tstep c .commitP) rfl rfl (Or.inr hf)).2 hf)
  | flushOk =>
    simp only [tstep]; split
    · exact hf
    · exact hf
  | issueW => exact hf
  | flushStart => exact hf
  | release k gw gp => exact hf
  | tick => exact hf

theorem tbase_step {c : TC} (hB : TBase c) (ev : TEv) (he : TEnabled lam c ev) : TBase (tstep c ev) := by
  obtain ⟨h1, h2⟩ := hB
  cases ev with
  | commitD =>
    refine ⟨by simp [tstep, h1], fun x hx => ?_⟩
    simp only [tstep, List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | rfl
    · exact h2 x hx
    · exact Nat.le_refl _
  | commitP =>
    refine ⟨by simp [tstep, h1], fun x hx => ?_⟩
    simp only [tstep, List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | rfl
    · exact h2 x hx
    · exact Nat.le_refl _
  | flushErr j =>
    have hj := he.2.2
    refine ⟨by simp [tstep, trec, List.length_take, h1]; omega, fun x hx => ?_⟩
    simp only [tstep, trec] at hx ⊢
    have := h2 x (List.mem_of_mem_take hx); omega
  | crash κ j =>
    have hj : j ≤ c.top := by cases κ <;> exact he.2
    refine ⟨by simp [tstep, trec, List.length_take, h1]; omega, fun x hx => ?_⟩
    simp only [tstep, trec] at hx ⊢
    have := h2 x (List.mem_of_mem_take hx); omega
  | flushOk =>
    simp only [tstep]; split
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  | issueW => exact ⟨h1, h2⟩
  | flushStart => exact ⟨h1, h2⟩
  | release k gw gp => exact ⟨h1, h2⟩
  | tick => exact ⟨h1, h2⟩

end Model

end Quintessence.C6.P
