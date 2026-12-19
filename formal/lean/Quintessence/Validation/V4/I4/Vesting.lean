/-!
# V4-I4: Clock-Fed Vesting Ledger, S-level model over core `Rat`

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

Failure priority (declared): `ClockRegression` first (the example's row 5 has both
`ClockRegression` and an insufficient balance and returns `ClockRegression`), then the
operation's own failures in the order the challenge lists them.

Machine-checked:
* `tau_mono`: every operation leaves `τ` non-decreasing; `fail_unchanged`: every failing
  operation leaves the whole state unchanged (obligation 3).
* `settled_stable`, `settled_stable_run`: once `vested_at(id, t)` returns `(x, Settled)`, it
  returns `(x, Settled)` after any operation and any finite sequence of operations (V3,
  obligation 5).
* `clawback_sum`: if `freeze(t, id)` returns `clawback`, then `clawback + vested(id, f) = A`
  in the new state (obligation 4).
* `example_run`: all sixteen rows (kernel `decide`).
-/

namespace Quintessence.Validation.V4.I4

structure Grant where
  A : Rat
  s : Rat
  c : Rat
  e : Rat
  created : Rat
  f : Option Rat
  W : Rat

def Grant.u (g : Grant) (t : Rat) : Rat :=
  match g.f with
  | some f => min t f
  | none => t

def vested (g : Grant) (t : Rat) : Rat :=
  if g.u t < g.c then 0 else g.A * (min (g.u t) g.e - g.s) / (g.e - g.s)

structure St where
  tau : Rat
  G : Nat → Option Grant

def St.init : St := ⟨0, fun _ => none⟩

inductive Op where
  | grant (t : Rat) (id : Nat) (A s c e : Rat)
  | withdraw (t : Rat) (id : Nat) (q : Rat)
  | freeze (t : Rat) (id : Nat)

inductive Res where
  | ok
  | clawback (x : Rat)
  | clockRegression
  | duplicate
  | badSchedule
  | unknown
  | badAmount
  | insufficient (avail : Rat)
  | alreadyFrozen
  deriving DecidableEq

def Res.success : Res → Bool
  | .ok => true
  | .clawback _ => true
  | _ => false

def upd (G : Nat → Option Grant) (id : Nat) (g : Grant) : Nat → Option Grant :=
  fun j => if j = id then some g else G j

def apply (st : St) : Op → St × Res
  | .grant t id A s c e =>
    if t < st.tau then (st, .clockRegression)
    else if (st.G id).isSome then (st, .duplicate)
    else if ¬ (0 < A ∧ s ≤ c ∧ c ≤ e ∧ s < e) then (st, .badSchedule)
    else (⟨t, upd st.G id ⟨A, s, c, e, t, none, 0⟩⟩, .ok)
  | .withdraw t id q =>
    if t < st.tau then (st, .clockRegression)
    else match st.G id with
      | none => (st, .unknown)
      | some g =>
        if q ≤ 0 then (st, .badAmount)
        else if vested g t < g.W + q then (st, .insufficient (vested g t - g.W))
        else (⟨t, upd st.G id { g with W := g.W + q }⟩, .ok)
  | .freeze t id =>
    if t < st.tau then (st, .clockRegression)
    else match st.G id with
      | none => (st, .unknown)
      | some g =>
        if g.f.isSome then (st, .alreadyFrozen)
        else (⟨t, upd st.G id { g with f := some t }⟩, .clawback (g.A - vested g t))

inductive VA where
  | val (x : Rat) (settled : Bool)
  | unknown
  | notYet
  deriving DecidableEq

def vestedAt (st : St) (id : Nat) (t : Rat) : VA :=
  match st.G id with
  | none => .unknown
  | some g => if t < g.created then .notYet else .val (vested g t) (decide (t ≤ st.tau) || g.f.isSome)

def available (st : St) (id : Nat) : Option Rat := (st.G id).map fun g => vested g st.tau - g.W

/-! ## Clock monotonicity and atomic failure (obligation 3) -/

theorem tau_mono (st : St) (op : Op) : st.tau ≤ (apply st op).1.tau := by
  cases op with
  | grant t id A s c e =>
    simp only [apply]
    split
    · exact Rat.le_refl
    · split
      · exact Rat.le_refl
      · split
        · exact Rat.le_refl
        · exact Rat.not_lt.mp (by assumption)
  | withdraw t id q =>
    simp only [apply]
    split
    · exact Rat.le_refl
    · rename_i ht
      split
      · exact Rat.le_refl
      · split
        · exact Rat.le_refl
        · split
          · exact Rat.le_refl
          · exact Rat.not_lt.mp ht
  | freeze t id =>
    simp only [apply]
    split
    · exact Rat.le_refl
    · rename_i ht
      split
      · exact Rat.le_refl
      · split
        · exact Rat.le_refl
        · exact Rat.not_lt.mp ht

theorem fail_unchanged (st : St) (op : Op) (h : (apply st op).2.success = false) :
    (apply st op).1 = st := by
  cases op with
  | grant t id A s c e =>
    simp only [apply] at h ⊢
    split <;> (try rfl)
    split <;> (try rfl)
    split <;> (try rfl)
    rename_i h1 h2 h3
    simp [h1, h2, h3, Res.success] at h
  | withdraw t id q =>
    simp only [apply] at h ⊢
    split <;> (try rfl)
    rename_i h1
    split <;> (try rfl)
    rename_i g hg
    split <;> (try rfl)
    split <;> (try rfl)
    rename_i h3 h4
    simp [h1, hg, h3, h4, Res.success] at h
  | freeze t id =>
    simp only [apply] at h ⊢
    split <;> (try rfl)
    rename_i h1
    split <;> (try rfl)
    rename_i g hg
    split <;> (try rfl)
    rename_i h3
    simp [h1, hg, h3, Res.success] at h

/-! ## Historical stability of `Settled` (V3) -/

theorem vested_W (g : Grant) (w : Rat) (t : Rat) : vested { g with W := w } t = vested g t := rfl

theorem u_freeze (g : Grant) (hf : g.f = none) (t t' : Rat) (h : t ≤ t') :
    ({ g with f := some t' } : Grant).u t = g.u t := by
  simp only [Grant.u, hf, Rat.min_def, h, ite_true]

theorem vested_freeze (g : Grant) (hf : g.f = none) (t t' : Rat) (h : t ≤ t') :
    vested { g with f := some t' } t = vested g t := by
  have hu := u_freeze g hf t t' h
  unfold vested
  rw [hu]

theorem vestedAt_of (st : St) (id : Nat) (g : Grant) (t : Rat) (hg : st.G id = some g)
    (hc : ¬ t < g.created) :
    vestedAt st id t = .val (vested g t) (decide (t ≤ st.tau) || g.f.isSome) := by
  simp only [vestedAt, hg, hc, ite_false]

theorem settled_stable (st : St) (op : Op) (id : Nat) (t x : Rat)
    (h : vestedAt st id t = .val x true) : vestedAt (apply st op).1 id t = .val x true := by
  have horig := h
  unfold vestedAt at h
  cases hg : st.G id with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h
    by_cases hc : t < g.created
    · simp [hc] at h
    · simp only [hc, ite_false, VA.val.injEq] at h
      obtain ⟨hx, hs⟩ := h
      have flag : ∀ τ' : Rat, st.tau ≤ τ' → (decide (t ≤ τ') || g.f.isSome) = true := by
        intro τ' hτ
        cases hf : g.f with
        | some _ => simp
        | none =>
          rw [hf] at hs
          simp at hs
          simp [Rat.le_trans hs hτ]
      have keep : ∀ (st' : St), st.tau ≤ st'.tau → st'.G id = some g →
          vestedAt st' id t = .val x true := by
        intro st' hτ hg'
        rw [vestedAt_of st' id g t hg' hc, flag _ hτ, hx]
      cases op with
      | grant t' id' A s c e =>
        by_cases h1 : t' < st.tau
        · simp [apply, h1, horig]
        · by_cases h2 : (st.G id').isSome = true
          · simp [apply, h1, h2, horig]
          · by_cases h3 : (0 < A ∧ s ≤ c ∧ c ≤ e ∧ s < e)
            · have hne : id ≠ id' := by
                intro he; subst he; simp [hg] at h2
              have happ : (apply st (.grant t' id' A s c e)).1 =
                  ⟨t', upd st.G id' ⟨A, s, c, e, t', none, 0⟩⟩ := by
                simp [apply, h1, h2, h3]
              rw [happ]
              exact keep _ (Rat.not_lt.mp h1) (by simp [upd, hne, hg])
            · simp [apply, h1, h2, h3, horig]
      | withdraw t' id' q =>
        by_cases h1 : t' < st.tau
        · simp [apply, h1, horig]
        · cases hg' : st.G id' with
          | none => simp [apply, h1, hg', horig]
          | some g' =>
            by_cases h3 : q ≤ 0
            · simp [apply, h1, hg', h3, horig]
            · by_cases h4 : vested g' t' < g'.W + q
              · simp [apply, h1, hg', h3, h4, horig]
              · have happ : (apply st (.withdraw t' id' q)).1 =
                    ⟨t', upd st.G id' { g' with W := g'.W + q }⟩ := by
                  simp [apply, h1, hg', h3, h4]
                rw [happ]
                by_cases he : id = id'
                · subst he
                  rw [hg] at hg'
                  cases hg'
                  have hn : (upd st.G id { g with W := g.W + q }) id = some { g with W := g.W + q } := by
                    simp [upd]
                  rw [vestedAt_of _ id { g with W := g.W + q } t hn hc, ← hx]
                  exact congrArg (VA.val (vested g t)) (flag t' (Rat.not_lt.mp h1))
                · exact keep _ (Rat.not_lt.mp h1) (by simp [upd, he, hg])
      | freeze t' id' =>
        by_cases h1 : t' < st.tau
        · simp [apply, h1, horig]
        · cases hg' : st.G id' with
          | none => simp [apply, h1, hg', horig]
          | some g' =>
            by_cases h3 : g'.f.isSome = true
            · simp [apply, h1, hg', h3, horig]
            · have happ : (apply st (.freeze t' id')).1 =
                  ⟨t', upd st.G id' { g' with f := some t' }⟩ := by
                simp [apply, h1, hg', h3]
              rw [happ]
              by_cases he : id = id'
              · subst he
                rw [hg] at hg'
                cases hg'
                have hfn : g.f = none := by
                  cases hf : g.f with
                  | none => rfl
                  | some _ => simp [hf] at h3
                have htt : t ≤ t' := by
                  have h5 := hs
                  rw [hfn] at h5
                  simp at h5
                  exact Rat.le_trans h5 (Rat.not_lt.mp h1)
                have hn : (upd st.G id { g with f := some t' }) id = some { g with f := some t' } := by
                  simp [upd]
                rw [vestedAt_of _ id { g with f := some t' } t hn hc, vested_freeze g hfn t t' htt, hx]
                simp
              · exact keep _ (Rat.not_lt.mp h1) (by simp [upd, he, hg])

def run (st : St) : List Op → St
  | [] => st
  | op :: ops => run (apply st op).1 ops

theorem settled_stable_run (ops : List Op) (st : St) (id : Nat) (t x : Rat)
    (h : vestedAt st id t = .val x true) : vestedAt (run st ops) id t = .val x true := by
  induction ops generalizing st with
  | nil => exact h
  | cons op ops ih => exact ih _ (settled_stable st op id t x h)

/-! ## Clawback (obligation 4) -/

theorem clawback_sum (st : St) (t : Rat) (id : Nat) (x : Rat)
    (h : (apply st (.freeze t id)).2 = .clawback x) :
    ∃ g, (apply st (.freeze t id)).1.G id = some g ∧ g.f = some t ∧ x + vested g t = g.A := by
  by_cases h1 : t < st.tau
  · simp [apply, h1] at h
  · cases hg : st.G id with
    | none => simp [apply, h1, hg] at h
    | some g =>
      by_cases h3 : g.f.isSome = true
      · simp [apply, h1, hg, h3] at h
      · have hfn : g.f = none := by
          cases hf : g.f with
          | none => rfl
          | some _ => simp [hf] at h3
        have hx : g.A - vested g t = x := by simpa [apply, h1, hg, h3] using h
        refine ⟨{ g with f := some t }, ?_, rfl, ?_⟩
        · simp [apply, h1, hg, h3, upd]
        · rw [vested_freeze g hfn t t Rat.le_refl, ← hx, Rat.sub_add_cancel]

/-! ## Example run -/

def g0 := Op.grant 0 0 1200 0 3 12
def r1 := apply St.init g0
def r3 := apply r1.1 (.withdraw 2 0 1)
def r4 := apply r3.1 (.withdraw 3 0 300)
def r5 := apply r4.1 (.withdraw 2 0 1)
def r7 := apply r5.1 (.freeze 7 0)
def r10 := apply r7.1 (.withdraw 10 0 400)
def r11 := apply r10.1 (.withdraw 11 0 (1/3))
def r12 := apply r11.1 (.grant 10 1 100 10 10 13)
def r13 := apply r12.1 (.withdraw 11 1 (100/3))

theorem example_run :
    r1.2 = .ok ∧ r1.1.tau = 0 ∧
    vestedAt r1.1 0 2 = .val 0 false ∧
    r3.2 = .insufficient 0 ∧ r3.1.tau = 0 ∧
    r4.2 = .ok ∧ r4.1.tau = 3 ∧
    r5.2 = .clockRegression ∧ r5.1.tau = 3 ∧
    vestedAt r5.1 0 (11/2) = .val 550 false ∧
    r7.2 = .clawback 500 ∧ r7.1.tau = 7 ∧
    vestedAt r7.1 0 10 = .val 700 true ∧
    vestedAt r7.1 0 5 = .val 500 true ∧
    r10.2 = .ok ∧ r10.1.tau = 10 ∧
    r11.2 = .insufficient 0 ∧ r11.1.tau = 10 ∧
    r12.2 = .ok ∧ r12.1.tau = 10 ∧
    r13.2 = .ok ∧ r13.1.tau = 11 ∧
    available r13.1 1 = some 0 ∧
    vestedAt r13.1 1 12 = .val (200/3) false ∧
    vestedAt r13.1 1 9 = .notYet := by
  decide +kernel

end Quintessence.Validation.V4.I4
