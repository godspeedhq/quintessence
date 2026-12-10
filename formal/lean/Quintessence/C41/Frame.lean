import Quintessence.C41.Sealing

/-!
# MC-T5 on Model-C4.1: the frame theorem (FS-9.1) and Inv-STATE

Status: **Machine-checked.**
* `frame` (FS-9.1) holds for every L₀ formula (R-DOM is the only domain in C-4.1).
* `inv_state` (FS-8 Inv-STATE) holds for every installed state constraint
  (`Formula.stateC`: only `h^post` atoms, no `principal`, no `invoked`), whether
  own or under a grant, in every reachable state of the core running L₀ — the
  F-006 counterexample (`Checks.inv_state_attack_blocked`) is rejected because a
  foreign guard whose charge exceeds its fuel now fails the commit with
  `budget(c)` instead of being skipped.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C41

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem mem_rows {F : List (Fact Fm Qm)} {h : Nat} {vs : List Val} :
    vs ∈ rows F h ↔ Fact.user h vs ∈ F := by
  unfold rows
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | user h' vs' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e; exact hf
      · cases he
    | _ => simp at he
  · intro hf; exact ⟨_, hf, by simp⟩

theorem rows_append (A B : List (Fact Fm Qm)) (h : Nat) :
    rows (A ++ B) h = rows A h ++ rows B h := by
  simp [rows, List.filterMap_append]

theorem rows_filter {F : List (Fact Fm Qm)} {h : Nat} {keep : Fact Fm Qm → Bool}
    (hk : ∀ vs, Fact.user h vs ∈ F → keep (.user h vs) = true) :
    rows (F.filter keep) h = rows F h := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    have ih' := ih (fun vs hv => hk vs (List.mem_cons_of_mem _ hv))
    simp only [List.filter_cons]
    split
    · simp only [rows, List.filterMap_cons] at ih' ⊢; rw [ih']
    · rename_i hkf
      cases f with
      | user h' vs =>
        by_cases e : h' = h
        · subst e; exact absurd (hk vs (by simp)) hkf
        · simp only [rows, List.filterMap_cons, e, ite_false] at ih' ⊢; exact ih'
      | _ => simp only [rows, List.filterMap_cons] at ih' ⊢; exact ih'

theorem rows_nonuser {new : List (Fact Fm Qm)} (hn : ∀ f ∈ new, f.isUser = false) (h : Nat) :
    rows new h = [] := by
  induction new with
  | nil => rfl
  | cons f new ih =>
    have := hn f (by simp)
    cases f with
    | user => simp [Fact.isUser] at this
    | _ => simp only [rows, List.filterMap_cons] at ih ⊢; exact ih (fun g hg => hn g (by simp [hg]))

theorem rows_untouched {F del ins : List (Fact Fm Qm)} {h : Nat}
    (hu : ∀ vs, (Fact.user h vs ∈ F ↔ Fact.user h vs ∈ applyΔ F del ins)) :
    rows (applyΔ F del ins) h = rows F h := by
  unfold applyΔ
  rw [rows_append]
  have h2 : rows (dedup (ins.filter (fun f => decide (f ∉ F)))) h = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro vs hv
    rw [mem_rows, mem_dedup, List.mem_filter] at hv
    have h3 : Fact.user h vs ∈ applyΔ F del ins := by
      rw [mem_applyΔ]; exact Or.inr hv.1
    exact absurd ((hu vs).2 h3) (by simpa using hv.2)
  rw [h2, List.append_nil]
  apply rows_filter
  intro vs hv
  have h1 := (hu vs).1 hv
  rw [mem_applyΔ] at h1
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases h1 with h1 | h1
  · exact Or.inl h1.2
  · exact Or.inr h1

/-- The shape of one meta-operation: it appends non-user facts or filters
keeping every user fact; and its new guards are recorded for the check. -/
theorem op_shape {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hop : applyOp L p ws op = some ws') :
    ((∃ new, ws'.F = ws.F ++ new ∧ ∀ f ∈ new, f.isUser = false) ∨
      (∃ keep : Fact Fm Qm → Bool, ws'.F = ws.F.filter keep ∧ ∀ h vs, keep (.user h vs) = true)) ∧
    (∀ e ∈ ws.newGuards, e ∈ ws'.newGuards) ∧
    (∀ c q g n code, Fact.guard c q g n code ∈ ws'.F → Fact.guard c q g n code ∉ ws.F →
      q = p ∧ (c, code) ∈ ws'.newGuards) := by
  have appN : ∀ (new : List (Fact Fm Qm)), (∀ f ∈ new, ∀ c q g n code, f ≠ .guard c q g n code) →
      ∀ c q g n code, Fact.guard c q g n code ∈ ws.F ++ new → Fact.guard c q g n code ∉ ws.F →
      q = p ∧ (c, code) ∈ ws'.newGuards := by
    intro new hn c q g n code h1 h2
    rcases List.mem_append.1 h1 with h1 | h1
    · exact absurd h1 h2
    · exact absurd rfl (hn _ h1 c q g n code)
  have filtN : ∀ (keep : Fact Fm Qm → Bool),
      ∀ c q g n code, Fact.guard c q g n code ∈ ws.F.filter keep → Fact.guard c q g n code ∉ ws.F →
      q = p ∧ (c, code) ∈ ws'.newGuards :=
    fun keep c q g n code h1 h2 => absurd (List.mem_filter.1 h1).1 h2
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at hop; split at hop
    · cases hop
      have hn : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          f.isUser = false := by
        intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; rfl
      refine ⟨Or.inl ⟨_, rfl, hn⟩, fun _ h => h, appN _ ?_⟩
      intro f hf c q g n code he; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; cases he
    · cases hop
  | installOp o code =>
    simp only [applyOp] at hop; split at hop
    · cases hop
      exact ⟨Or.inl ⟨_, rfl, by simp [Fact.isUser]⟩, fun _ h => h, appN _ (by simp)⟩
    · cases hop
  | «seal» r o =>
    simp only [applyOp] at hop
    cases hfo : findOp ws.F o with
    | none => simp [hfo] at hop
    | some code =>
      simp only [hfo] at hop; split at hop
      · injection hop with hop; subst hop
        rcases addF_eq ws.F (.seal r o) with he | he
        · refine ⟨Or.inl ⟨[], by simp only [he, List.append_nil], by simp⟩, fun _ h => h, ?_⟩
          intro c q g n code h1 h2; simp only [he] at h1; exact absurd h1 h2
        · refine ⟨Or.inl ⟨_, he, by simp [Fact.isUser]⟩, fun _ h => h, ?_⟩
          intro c q g n code h1 h2; simp only [he] at h1; exact appN _ (by simp) c q g n code h1 h2
      · cases hop
  | «unseal» r o =>
    simp only [applyOp] at hop; split at hop
    · cases hop
      exact ⟨Or.inr ⟨_, rfl, by simp⟩, fun _ h => h, filtN _⟩
    · cases hop
  | installGuard c code g =>
    simp only [applyOp] at hop; split at hop
    · cases hop
      refine ⟨Or.inl ⟨_, rfl, by simp [Fact.isUser]⟩, fun _ h => List.mem_append_left _ h, ?_⟩
      intro c' q g' n code' h1 h2
      rcases List.mem_append.1 h1 with h1 | h1
      · exact absurd h1 h2
      · simp only [List.mem_singleton, Fact.guard.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h1
        exact ⟨rfl, by simp⟩
    · cases hop
  | removeGuard c =>
    simp only [applyOp] at hop; split at hop
    · split at hop
      · cases hop
        exact ⟨Or.inr ⟨_, rfl, by simp⟩, fun _ h => h, filtN _⟩
      · cases hop
    · cases hop
  | grant g b H Cs kind b0 b1 rev =>
    simp only [applyOp] at hop; split at hop
    · cases hop
      exact ⟨Or.inl ⟨_, rfl, by simp [Fact.isUser]⟩, fun _ h => h, appN _ (by simp)⟩
    · cases hop
  | revoke g =>
    simp only [applyOp] at hop; split at hop
    · cases hop
      exact ⟨Or.inr ⟨_, rfl, by simp⟩, fun _ h => h, filtN _⟩
    · cases hop
  | name s r =>
    simp only [applyOp] at hop; split at hop
    · cases hop
      exact ⟨Or.inl ⟨_, rfl, by simp [Fact.isUser]⟩, fun _ h => h, appN _ (by simp)⟩
    · cases hop
  | unname s =>
    simp only [applyOp] at hop; split at hop
    · cases hop
      exact ⟨Or.inr ⟨_, rfl, by simp⟩, fun _ h => h, filtN _⟩
    · cases hop

/-- Meta-commits leave every `F|h` unchanged, as a list. -/
theorem meta_rows {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) : ∀ x, rows σ'.F x = rows σ.F x := by
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ x, rows b.F x = rows a.F x)
    (fun _ _ => rfl) (fun a b c hab hbc x => (hbc x).trans (hab x))
    (fun ws op ws' _ hop => ⟨trivial, fun x => by
      rcases (op_shape hop).1 with ⟨new, he, hn⟩ | ⟨keep, he, hk⟩
      · rw [he, rows_append, rows_nonuser hn, List.append_nil]
      · rw [he]; exact rows_filter (fun vs _ => hk x vs)⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2

/-- New guards of a meta-commit are installed by its principal and pass the
installation check. -/
theorem meta_new_guards {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat}
    {ops : List (MetaOp Fm Qm)} {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∀ c q g n code, Fact.guard c q g n code ∈ σ'.F → Fact.guard c q g n code ∉ σ.F →
      q = p ∧ L.eval code (idS σ'.F) (metaParams p) = true := by
  obtain ⟨ws, hws, rfl, _, hchk, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => (∀ e ∈ a.newGuards, e ∈ b.newGuards) ∧
      ∀ c q g n code, Fact.guard c q g n code ∈ b.F → Fact.guard c q g n code ∉ a.F →
        q = p ∧ (c, code) ∈ b.newGuards)
    (fun _ => ⟨fun _ h => h, fun _ _ _ _ _ h1 h2 => absurd h1 h2⟩)
    (fun a b c hab hbc => ⟨fun x hx => hbc.1 x (hab.1 x hx), fun c' q g n code h1 h2 => by
      by_cases hb : Fact.guard c' q g n code ∈ b.F
      · obtain ⟨hq, hc⟩ := hab.2 c' q g n code hb h2; exact ⟨hq, hbc.1 _ hc⟩
      · exact hbc.2 c' q g n code h1 hb⟩)
    (fun ws op ws' _ hop => ⟨trivial, (op_shape hop).2⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  intro c q g n code h1 h2
  obtain ⟨hq, hc⟩ := this.2.2 c q g n code h1 h2
  exact ⟨hq, hchk _ hc⟩

/-! ## FS-9.1 Frame -/

/-- A formula read on a single state: every head tag reads `F|h`. -/
def stS (F : List (Fact Fm Qm)) : Struct := fun r => rows F r.head

theorem step_rows {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : Step L σ σ') {x : Nat}
    (hu : ∀ vs, Fact.user x vs ∈ σ.F ↔ Fact.user x vs ∈ σ'.F) : rows σ'.F x = rows σ.F x := by
  cases hs with
  | mc p ops M h => exact meta_rows h x
  | inv p o args w zf Z outs h =>
    obtain ⟨code, del, ins, hI⟩ := invoke_ok h
    rw [hI.hF] at hu ⊢
    exact rows_untouched hu

/-- **MC-T5 / FS-9.1 (Frame).** "If a commit's effective delta does not touch
`heads(φ)`, φ evaluates identically before and after": for every L₀ formula, its
value and its E₀ charge are unchanged. No locality hypothesis is needed. -/
theorem frame {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : Step L σ σ') (φ : Formula)
    (hu : ∀ x ∈ φ.refs.map Ref.head, ∀ vs, Fact.user x vs ∈ σ.F ↔ Fact.user x vs ∈ σ'.F)
    (P : Params) :
    eval φ (stS σ'.F) P = eval φ (stS σ.F) P ∧ cost φ (stS σ'.F) P = cost φ (stS σ.F) P := by
  have hag : ∀ r ∈ φ.refs, stS σ'.F r = stS σ.F r := fun r hr =>
    step_rows hs (hu r.head (List.mem_map_of_mem hr))
  exact ⟨eval_congr hag, cost_congr hag⟩

/-! ## Inv-STATE -/

theorem post_agree {φ : Formula} (hφ : φ.refs.all isPost = true) {S S' : Struct}
    (h : ∀ x, S (.post x) = S' (.post x)) : ∀ r ∈ φ.refs, S r = S' r := by
  intro r hr
  have := List.all_eq_true.1 hφ r hr
  cases r with
  | post x => exact h x
  | _ => simp [isPost] at this

/-- **Inv-STATE (FS-8, MC-T5).** "For every `GUARD(c, q, g, n, code) ∈ F` with
`stateC(code)` … `eval(code, idS(F), principal = q)` is true" — in every reachable
state of the core running L₀, every installed state constraint (own or under a
grant) holds on the identity transition, from installation until removal. -/
theorem inv_state {σ : State Formula Query} (hr : Reachable L0 σ) :
    ∀ c q g n code, Fact.guard c q g n code ∈ σ.F → code.stateC = true →
      eval code (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', Steps L0 genesis σ' → ∀ c q g n code, Fact.guard c q g n code ∈ σ'.F →
      code.stateC = true → eval code (idS σ'.F) (metaParams q) = true from this σ hr
  intro σ' hs
  induction hs with
  | refl => intro c q g n code hm; simp [genesis] at hm
  | @tail σ1 σ2 _ st ih =>
    intro c q g n code hm hst
    have hst' := hst
    simp only [Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at hst'
    obtain ⟨⟨hpost, hprin⟩, hinvk⟩ := hst'
    cases st with
    | mc p ops M h =>
      by_cases hold : Fact.guard c q g n code ∈ σ1.F
      · rw [← ih c q g n code hold hst]
        apply eval_congr
        apply post_agree hpost
        intro x; exact meta_rows h x
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g n code hm hold
        exact hev
    | inv p o args w zf Z outs h =>
      have hold : Fact.guard c q g n code ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      obtain ⟨code0, del, ins, hI⟩ := invoke_ok h
      have hnone := checkGuards_none hI.hguards _ hold
      simp only [guardStep] at hnone
      split at hnone
      · rename_i htouch
        split at hnone
        · cases hnone
        · split at hnone
          · rename_i hev
            have e1 : eval code (idS σ2.F) (metaParams q) =
                eval code (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
                  (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (metaParams q) :=
              eval_congr (post_agree hpost (fun x => rfl))
            rw [e1, eval_params (P := metaParams q) (P' := conParams p o) rfl rfl rfl hprin hinvk]
            exact hev
          · cases hnone
      · rename_i hnt
        rw [← ih c q g n code hold hst]
        apply eval_congr
        intro r hr
        have hp := List.all_eq_true.1 hpost r hr
        cases r with
        | post x =>
          have hx : x ∈ scope L0 code := List.mem_map.2 ⟨_, hr, rfl⟩
          show rows σ2.F x = rows σ1.F x
          apply step_rows (Step.inv p o args w zf Z outs h)
          intro vs
          constructor
          · intro h1
            refine Classical.byContradiction fun h2 => ?_
            apply hnt
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
          · intro h1
            refine Classical.byContradiction fun h2 => ?_
            apply hnt
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_right _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
        | _ => simp [isPost] at hp

end Quintessence.C41
