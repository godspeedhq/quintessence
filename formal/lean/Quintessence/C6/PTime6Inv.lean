import Quintessence.C6.PTime6

/-!
# M6-6 (C6-P(ii)), piece 12: `release_delayed6` (D2′ for delayed components, Fix 106) and SF-1

Status: **Machine-checked.** Spec: as `PTime6.lean`.

* `tinvT_step`, `tinvT_run`: the invariant of the timed model. For every live obligation of a
  released response, whose deadline is `t_r + γ` for kind κ:
  - power: once the clock has passed the deadline, `k_r` is power-durable, and once it has passed
    `deadline − λ`, `k_r` is durable or covered by a flush in flight that completes by the deadline;
  - proc: once the clock has passed the deadline, `k_r` is issued.
* **`release_delayed6`**: D2′ under strict binding (Fix 106), for both kinds and for every finite
  grace (durable or `delayed(δ)`). Every κ-binding response at a recovery of kind κ is respected.
* **`closed_binding_fails6`**: SF-1 as a theorem. A run that obeys SC-10 and FA-8 with `λ = δ = 1`
  has a power recovery at `t_c = t_r + γ` in which `s_r` is live, and it resumes below `k_r`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

section Inv
variable {lam : Nat}

theorem ow_step (hlam : 0 < lam) {c : TC} {x : Nat × Nat × Nat} (hx : x ∈ c.obW) (hB : TBase c)
    (h : OW lam c x) (ev : TEv) (he : TEnabled lam c ev) : OW lam (tstep c ev) x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fresh_step hB ev h2⟩
  cases ev with
  | flushErr j =>
    intro hl; have := live_trec hl
    exact ⟨fun _ => by simp [tstep, trec]; omega, fun _ => Or.inl (by simp [tstep, trec]; omega)⟩
  | crash κ j =>
    intro hl; have := live_trec hl
    exact ⟨fun _ => by simp [tstep, trec]; omega, fun _ => Or.inl (by simp [tstep, trec]; omega)⟩
  | commitD =>
    intro hl
    have hl0 := (live_app (c := c) (c' := tstep c .commitD) rfl rfl h2).1 hl
    exact h1 hl0
  | commitP =>
    intro hl
    have hl0 := (live_app (c := c) (c' := tstep c .commitP) rfl rfl h2).1 hl
    obtain ⟨a, b⟩ := h1 hl0
    refine ⟨fun hd => by have := a hd; simp [tstep]; omega, fun hd => ?_⟩
    rcases b hd with b | ⟨ti, kk, hf, hk, ht⟩
    · exact Or.inl (by simp [tstep]; omega)
    · exact Or.inr ⟨ti, kk, hf, hk, ht⟩
  | issueW => exact h1
  | release k gw gp => exact h1
  | flushStart =>
    intro hl
    obtain ⟨a, b⟩ := h1 hl
    refine ⟨a, fun hd => ?_⟩
    rcases b hd with b | ⟨ti, kk, hf, _, _⟩
    · exact Or.inl b
    · simp [TEnabled] at he; rw [he] at hf; cases hf
  | flushOk =>
    simp only [TEnabled] at he
    obtain ⟨⟨ti, kk⟩, hfl⟩ := Option.ne_none_iff_exists'.1 he
    have hs : tstep c .flushOk = { c with base := max c.base kk, fl := none } := by simp [tstep, hfl]
    rw [hs]
    intro hl
    obtain ⟨a, b⟩ := h1 hl
    refine ⟨fun hd => by have := a hd; simp; omega, fun hd => Or.inl ?_⟩
    rcases b hd with b | ⟨ti', kk', hf, hk, _⟩
    · simp; omega
    · rw [hfl] at hf; simp at hf; obtain ⟨rfl, rfl⟩ := hf; simp; omega
  | tick =>
    intro hl
    obtain ⟨hfa, hW, _⟩ := he
    obtain ⟨a, b⟩ := h1 hl
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · simp only [tstep] at hd ⊢
      rcases Nat.lt_or_ge x.1 c.now with hlt | hge
      · exact a hlt
      · rcases b (by omega) with b | ⟨ti, kk, hf, _, ht⟩
        · exact b
        · have := hfa ti kk hf; omega
    · exact hW x hx hl hd

theorem op_step {c : TC} {x : Nat × Nat × Nat} (hx : x ∈ c.obP) (hB : TBase c) (h : OP c x) (ev : TEv)
    (he : TEnabled lam c ev) : OP (tstep c ev) x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fresh_step hB ev h2⟩
  cases ev with
  | flushErr j => intro hl _; have := live_trec hl; simp [tstep, trec]; omega
  | crash κ j => intro hl _; have := live_trec hl; simp [tstep, trec]; omega
  | commitD => intro hl; exact h1 ((live_app (c := c) (c' := tstep c .commitD) rfl rfl h2).1 hl)
  | commitP =>
    intro hl hd; have := h1 ((live_app (c := c) (c' := tstep c .commitP) rfl rfl h2).1 hl) hd; simp [tstep]; omega
  | issueW => intro hl hd; have := h1 hl hd; simp [tstep]; omega
  | release k gw gp => exact h1
  | flushStart => exact h1
  | flushOk =>
    simp only [TEnabled] at he
    obtain ⟨⟨ti, kk⟩, hfl⟩ := Option.ne_none_iff_exists'.1 he
    have hs : tstep c .flushOk = { c with base := max c.base kk, fl := none } := by simp [tstep, hfl]
    rw [hs]; exact h1
  | tick => intro hl hd; exact he.2.2 x hx hl hd

/-- New obligations created by a release satisfy the invariant. -/
theorem new_obl {c : TC} (hB : TBase c) {k : Nat} {gw gp : Gr} (he : TEnabled lam c (.release k gw gp)) :
    (∀ x ∈ gw.obl c.now k (c.born.getD k 0), OW lam (tstep c (.release k gw gp)) x) ∧
      ∀ x ∈ gp.obl c.now k (c.born.getD k 0), OP (tstep c (.release k gw gp)) x := by
  obtain ⟨hk, hw, hp⟩ := he
  have hlv : TLive c (c.born.getD k 0) k := by
    unfold TLive
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hB.1]; omega)]; rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · cases gw with
    | zero =>
      simp [Gr.obl] at hx; subst hx
      exact ⟨fun _ => ⟨fun hd => by simp [tstep] at hd, fun _ => Or.inl hw⟩, Or.inr hlv⟩
    | fin δ =>
      simp [Gr.obl] at hx; subst hx
      simp only [Gr.okW] at hw
      exact ⟨fun _ => ⟨fun hd => by simp [tstep] at hd; omega, fun hd => by simp [tstep] at hd; omega⟩, Or.inr hlv⟩
    | inf => simp [Gr.obl] at hx
  · cases gp with
    | zero =>
      simp [Gr.obl] at hx; subst hx
      exact ⟨fun _ hd => by simp [tstep] at hd, Or.inr hlv⟩
    | fin δ =>
      simp [Gr.obl] at hx; subst hx
      exact ⟨fun _ hd => by simp [tstep] at hd; omega, Or.inr hlv⟩
    | inf => simp [Gr.obl] at hx

theorem ob_step_eq {c : TC} (ev : TEv) (h : ∀ k gw gp, ev ≠ .release k gw gp) :
    (tstep c ev).obW = c.obW ∧ (tstep c ev).obP = c.obP := by
  cases ev with
  | release k gw gp => exact absurd rfl (h k gw gp)
  | flushOk => simp only [tstep]; split <;> exact ⟨rfl, rfl⟩
  | commitD => exact ⟨rfl, rfl⟩
  | commitP => exact ⟨rfl, rfl⟩
  | issueW => exact ⟨rfl, rfl⟩
  | flushStart => exact ⟨rfl, rfl⟩
  | flushErr j => exact ⟨rfl, rfl⟩
  | crash κ j => exact ⟨rfl, rfl⟩
  | tick => exact ⟨rfl, rfl⟩

theorem tinvT_step (hlam : 0 < lam) {c : TC} (h : TInvT lam c) (ev : TEv) (he : TEnabled lam c ev) :
    TInvT lam (tstep c ev) := by
  obtain ⟨hB, hW, hP⟩ := h
  refine ⟨tbase_step lam hB ev he, ?_, ?_⟩
  · intro x hx
    by_cases hrel : ∃ k gw gp, ev = TEv.release k gw gp
    · obtain ⟨k, gw, gp, rfl⟩ := hrel
      simp only [tstep, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ow_step hlam hx hB (hW x hx) _ he
      · exact (new_obl hB he).1 x hx
    · have e1 := (ob_step_eq (c := c) ev (fun k gw gp h => hrel ⟨k, gw, gp, h⟩)).1
      rw [e1] at hx
      exact ow_step hlam hx hB (hW x hx) ev he
  · intro x hx
    by_cases hrel : ∃ k gw gp, ev = TEv.release k gw gp
    · obtain ⟨k, gw, gp, rfl⟩ := hrel
      simp only [tstep, List.mem_append] at hx
      rcases hx with hx | hx
      · exact op_step hx hB (hP x hx) _ he
      · exact (new_obl hB he).2 x hx
    · have e2 := (ob_step_eq (c := c) ev (fun k gw gp h => hrel ⟨k, gw, gp, h⟩)).2
      rw [e2] at hx
      exact op_step hx hB (hP x hx) ev he

theorem tinvT_run (hlam : 0 < lam) {c c' : TC} {es : List TEv} (hr : TRun lam c es c') (h : TInvT lam c) :
    TInvT lam c' := by
  induction hr with
  | nil => exact h
  | cons he _ ih => exact ih (tinvT_step hlam h _ he)

theorem ob_run {c c' : TC} {es : List TEv} (hr : TRun lam c es c') :
    (∀ x ∈ c.obW, x ∈ c'.obW) ∧ ∀ x ∈ c.obP, x ∈ c'.obP := by
  induction hr with
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | @cons c c' e es he _ ih =>
    have : (∀ x ∈ c.obW, x ∈ (tstep c e).obW) ∧ ∀ x ∈ c.obP, x ∈ (tstep c e).obP := by
      cases e with
      | flushOk => simp only [tstep]; split <;> exact ⟨fun _ h => h, fun _ h => h⟩
      | release k gw gp => exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h⟩
      | _ => exact ⟨fun _ h => h, fun _ h => h⟩
    exact ⟨fun x hx => ih.1 x (this.1 x hx), fun x hx => ih.2 x (this.2 x hx)⟩

theorem tinvT_init : TInvT lam tc0 :=
  ⟨⟨rfl, fun x hx => by simp [tc0] at hx; omega⟩, fun _ h => by simp [tc0] at h, fun _ h => by simp [tc0] at h⟩

/-- The value of a finite grace. -/
def Gr.val : Gr → Option Nat
  | .zero => some 0
  | .fin δ => some δ
  | .inf => none

theorem obl_mem {now k e γ : Nat} {g : Gr} (h : g.val = some γ) : (now + γ, k, e) ∈ g.obl now k e := by
  cases g <;> simp [Gr.val, Gr.obl] at h ⊢ <;> omega

/-- **D2′ for delayed (and durable) components under strict binding (Fix 106).** Let `r` be a
response released at `t_r = c_r.now` revealing `k`, whose κ-component has finite grace `γ`. If a later
recovery `R` of kind κ happens at `t_c = c'.now` with `t_r + γ < t_c`, and `s_r` (the name
`(born[k], k)` at release) is live at `R`, then `R` resumes at `j ≥ k`. -/
theorem release_delayed6 (hlam : 0 < lam) {c_r c' : TC} {es1 es2 : List TEv} {k : Nat} {gw gp : Gr}
    {ev : TEv} {κ : Kind} {j γ : Nat}
    (h1 : TRun lam tc0 es1 c_r) (hrel : TEnabled lam c_r (.release k gw gp))
    (h2 : TRun lam (tstep c_r (.release k gw gp)) es2 c')
    (hev : TEnabled lam c' ev) (hk : ev.recOf = some (κ, j))
    (hg : (κ = .power ∧ gw.val = some γ) ∨ (κ = .proc ∧ gp.val = some γ))
    (hbind : c_r.now + γ < c'.now) (hlive : TLive c' (c_r.born.getD k 0) k) : k ≤ j := by
  have hI0 := tinvT_run hlam h1 tinvT_init
  have hI1 := tinvT_step hlam hI0 _ hrel
  have hI := tinvT_run hlam h2 hI1
  obtain ⟨hoW, hoP⟩ := ob_run h2
  rcases hg with ⟨rfl, hγ⟩ | ⟨rfl, hγ⟩
  · have hx : (c_r.now + γ, k, c_r.born.getD k 0) ∈ c'.obW :=
      hoW _ (List.mem_append_right _ (obl_mem hγ))
    have hb := ((hI.2.1 _ hx).1 hlive).1 hbind
    cases ev with
    | flushErr j' => simp [TEv.recOf] at hk; subst hk; exact Nat.le_trans hb hev.2.1
    | crash κ' j' =>
      simp [TEv.recOf] at hk; obtain ⟨rfl, rfl⟩ := hk; exact Nat.le_trans hb hev.1
    | _ => simp [TEv.recOf] at hk
  · have hx : (c_r.now + γ, k, c_r.born.getD k 0) ∈ c'.obP :=
      hoP _ (List.mem_append_right _ (obl_mem hγ))
    have hb := (hI.2.2 _ hx).1 hlive hbind
    cases ev with
    | crash κ' j' =>
      simp [TEv.recOf] at hk; obtain ⟨rfl, rfl⟩ := hk; exact Nat.le_trans hb hev.1
    | _ => simp [TEv.recOf] at hk

end Inv

/-- **SF-1 as a theorem: the closed form of binding fails.** With `λ = 1`, the following run obeys
SC-10 and FA-8: a delayed commit; its writes issued; a response revealing it released at `t_r = 0`
with power grace `δ = 1`; a flush issued at `t_r + δ − λ = 0`; one tick. At `t_c = 1 = t_r + γ`,
with `s_r` live and the flush still in flight, the flush may complete with `err`. The power recovery
may then resume at `j = 0 < k = 1`. So under `t_r + γ ≤ t_c` that recovery would have to respect
`r`, and it does not. -/
theorem closed_binding_fails6 :
    ∃ c_r c', TRun 1 tc0 [.commitD, .issueW] c_r ∧ TEnabled 1 c_r (.release 1 (.fin 1) .inf) ∧
      TRun 1 (tstep c_r (.release 1 (.fin 1) .inf)) [.flushStart, .tick] c' ∧
      TEnabled 1 c' (.flushErr 0) ∧ c'.now = c_r.now + 1 ∧ TLive c' (c_r.born.getD 1 0) 1 ∧
      (TEv.flushErr 0).recOf = some (.power, 0) := by
  refine ⟨⟨0, 1, 0, 1, 0, none, [0, 0], [], []⟩, ⟨1, 1, 0, 1, 0, some (0, 1), [0, 0], [(1, 1, 0)], []⟩,
    ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact .cons trivial (.cons trivial (.nil _))
  · exact ⟨by decide, by simp [Gr.okW], trivial⟩
  · refine .cons rfl (.cons ⟨?_, ?_, ?_⟩ (.nil _))
    · intro ti kk h; simp [tstep] at h ⊢; try omega
    · intro x hx _ _
      simp [tstep, Gr.obl] at hx; subst hx
      exact Or.inr ⟨0, 1, rfl, by decide, by decide⟩
    · intro x hx; simp [tstep, Gr.obl] at hx
  · exact ⟨by simp, by decide, by decide⟩

end Quintessence.C6.P
