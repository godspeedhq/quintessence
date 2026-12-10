import Quintessence.C4.Sealing

/-!
# MC-T5: the frame theorem (FS-9.1) and Inv-STATE

Status: **Machine-checked.**
* `frame` (FS-9.1) holds for every L₀ formula, under both readings of the local
  domain, with no `Local` hypothesis.
* `inv_state` (FS-8 Inv-STATE) holds for the **repaired** local domain
  (`lit = false`, R-DOM). For the literal domain it is false
  (`Counterexamples.inv_state_false`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C4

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

/-- An invocation leaves `F|h` unchanged, as a list, for every head `h` that its
effective delta does not touch. -/
theorem rows_untouched {F del ins : List (Fact Fm Qm)} {h : Nat}
    (hu : ∀ vs, (Fact.user h vs ∈ F ↔ Fact.user h vs ∈ applyΔ F del ins)) :
    rows (applyΔ F del ins) h = rows F h := by
  unfold applyΔ
  rw [rows_append]
  have h2 : rows (ins.filter (fun f => decide (f ∉ F))) h = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro vs hv
    rw [mem_rows, List.mem_filter] at hv
    have h3 : Fact.user h vs ∈ applyΔ F del ins := by
      unfold applyΔ; exact List.mem_append_right _ (List.mem_filter.2 hv)
    exact absurd ((hu vs).2 h3) (by simpa using hv.2)
  rw [h2, List.append_nil]
  apply rows_filter
  intro vs hv
  have h1 := (hu vs).1 hv
  unfold applyΔ at h1
  rcases List.mem_append.1 h1 with h1 | h1
  · exact (List.mem_filter.1 h1).2
  · exact absurd hv (by simpa using (List.mem_filter.1 h1).2)

/-- Meta-commits leave every `F|h` unchanged, as a list. -/
theorem meta_rows {C : Core Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    (h : metaCommit C σ p ops = .ok σ') : ∀ x, rows σ'.F x = rows σ.F x := by
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (C := C) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ x, rows b.F x = rows a.F x)
    (fun _ _ => rfl) (fun a b c hab hbc x => (hbc x).trans (hab x))
    (fun ws op ws' _ hop => ⟨trivial, fun x => by
      cases op with
      | register rs sorts mode =>
        simp only [applyOp] at hop; split at hop
        · cases hop
          have hn : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
              f.isUser = false := by
            intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; rfl
          rw [rows_append, rows_nonuser hn, List.append_nil]
        · cases hop
      | «seal» r o =>
        simp only [applyOp] at hop
        cases hfo : findOp ws.F o with
        | none => simp [hfo] at hop
        | some code =>
          simp only [hfo] at hop; split at hop
          · cases hop; simp [rows, List.filterMap_append]
          · cases hop
      | removeGuard c =>
        simp only [applyOp] at hop; split at hop
        · split at hop
          · cases hop; exact rows_filter (fun vs _ => by simp)
          · cases hop
        · cases hop
      | unname s =>
        simp only [applyOp] at hop; cases hop; exact rows_filter (fun vs _ => by simp)
      | _ =>
        simp only [applyOp] at hop; split at hop
        · cases hop
          first
          | (simp [rows, List.filterMap_append]; done)
          | exact rows_filter (fun vs _ => by simp)
        · cases hop⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2

/-- New guards of a meta-commit are installed by its principal and checked. -/
theorem meta_new_guards {C : Core Fm Qm} {σ σ' : State Fm Qm} {p : Nat}
    {ops : List (MetaOp Fm Qm)} (h : metaCommit C σ p ops = .ok σ') :
    ∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F →
      q = p ∧ C.L.eval code (idS σ'.F) (metaParams p) = true := by
  obtain ⟨ws, hws, rfl, hchk⟩ := metaCommit_ok h
  have := applyOps_induct (C := C) (p := p) (P := fun _ => True)
    (R := fun a b => (∀ c ∈ a.newGuards, c ∈ b.newGuards) ∧
      ∀ c q g code, Fact.guard c q g code ∈ b.F → Fact.guard c q g code ∉ a.F →
        q = p ∧ code ∈ b.newGuards)
    (fun _ => ⟨fun _ h => h, fun _ _ _ _ h1 h2 => absurd h1 h2⟩)
    (fun a b c hab hbc => ⟨fun x hx => hbc.1 x (hab.1 x hx), fun c' q g code h1 h2 => by
      by_cases hb : Fact.guard c' q g code ∈ b.F
      · obtain ⟨hq, hc⟩ := hab.2 c' q g code hb h2; exact ⟨hq, hbc.1 _ hc⟩
      · exact hbc.2 c' q g code h1 hb⟩)
    (fun ws op ws' _ hop => ⟨trivial, by
      cases op with
      | installGuard c code g =>
        simp only [applyOp] at hop; split at hop
        · cases hop
          refine ⟨fun x hx => List.mem_append_left _ hx, fun c' q g' code' h1 h2 => ?_⟩
          rcases List.mem_append.1 h1 with h1 | h1
          · exact absurd h1 h2
          · simp only [List.mem_singleton, Fact.guard.injEq] at h1
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
            exact ⟨rfl, by simp⟩
        · cases hop
      | «seal» r o =>
        simp only [applyOp] at hop
        cases hfo : findOp ws.F o with
        | none => simp [hfo] at hop
        | some code =>
          simp only [hfo] at hop; split at hop
          · cases hop
            exact ⟨fun _ h => h, fun c q g code h1 h2 => by
              rcases List.mem_append.1 h1 with h1 | h1; exact absurd h1 h2; simp at h1⟩
          · cases hop
      | register rs sorts mode =>
        simp only [applyOp] at hop; split at hop
        · cases hop
          exact ⟨fun _ h => h, fun c q g code h1 h2 => by
            rcases List.mem_append.1 h1 with h1 | h1
            · exact absurd h1 h2
            · obtain ⟨_, _, he⟩ := List.mem_map.1 h1; cases he⟩
        · cases hop
      | removeGuard c =>
        simp only [applyOp] at hop; split at hop
        · split at hop
          · cases hop
            exact ⟨fun _ h => h, fun c q g code h1 h2 => absurd (List.mem_filter.1 h1).1 h2⟩
          · cases hop
        · cases hop
      | unname s =>
        simp only [applyOp] at hop; cases hop
        exact ⟨fun _ h => h, fun c q g code h1 h2 => absurd (List.mem_filter.1 h1).1 h2⟩
      | _ =>
        simp only [applyOp] at hop; split at hop
        · cases hop
          first
          | exact ⟨fun _ h => h, fun c q g code h1 h2 => by
              rcases List.mem_append.1 h1 with h1 | h1; exact absurd h1 h2; simp at h1⟩
          | exact ⟨fun _ h => h, fun c q g code h1 h2 => absurd (List.mem_filter.1 h1).1 h2⟩
        · cases hop⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  intro c q g code h1 h2
  obtain ⟨hq, hc⟩ := this.2.2 c q g code h1 h2
  exact ⟨hq, hchk code hc⟩

/-! ## Parameter independence (repaired domain) -/

theorem evalT_params {P P' : Params} (ha : P.args = P'.args) (hm : P.minted = P'.minted)
    (env : Nat → Val) : ∀ t : Term, t.usesPrin = false → evalT P env t = evalT P' env t := by
  intro t
  induction t with
  | var | const => intro _; rfl
  | arg i => intro _; simp [evalT, ha]
  | mint j xs => intro _; simp [evalT, mintLookup, hm]
  | principal => intro h; simp [Term.usesPrin] at h
  | add a b iha ihb | sub a b iha ihb =>
    intro h; simp only [Term.usesPrin, Bool.or_eq_false_iff] at h
    simp only [evalT, iha h.1, ihb h.2]
  | len a ih => intro h; simp only [Term.usesPrin] at h; simp only [evalT, ih h]

theorem evalTs_params {P P' : Params} (ha : P.args = P'.args) (hm : P.minted = P'.minted)
    (env : Nat → Val) (ts : List Term) (h : Terms.usesPrin ts = false) :
    ts.map (evalT P env) = ts.map (evalT P' env) := by
  apply List.map_congr_left
  intro t ht
  apply evalT_params ha hm env t
  simp only [Terms.usesPrin, List.any_eq_false] at h
  simpa using h t ht

theorem evalD_params {D : List Val} {S : Struct} {P P' : Params} (ha : P.args = P'.args)
    (hw : P.wit = P'.wit) (hm : P.minted = P'.minted) :
    ∀ φ : Formula, φ.usesPrin = false → φ.usesInvk = false →
      ∀ env ρ, evalD D S P φ env ρ = evalD D S P' φ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro hp _ env ρ; simp only [evalD, evalTs_params ha hm env ts hp]
  | wit j ts => intro hp _ env ρ; simp only [evalD, evalTs_params ha hm env ts hp, hw]
  | xrel X ts => intro hp _ env ρ; simp only [evalD, evalTs_params ha hm env ts hp]
  | eq a b | lt a b =>
    intro hp _ env ρ
    simp only [Formula.usesPrin, Bool.or_eq_false_iff] at hp
    simp only [evalD, evalT_params ha hm env a hp.1, evalT_params ha hm env b hp.2]
  | invk o => intro _ hi; simp [Formula.usesInvk] at hi
  | neg φ ih => intro hp hi env ρ; simp only [evalD, ih hp hi]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih1 hp.1 hi.1, ih2 hp.2 hi.2]
  | ex x s φ ih | all x s φ ih => intro hp hi env ρ; simp only [evalD, ih hp hi]
  | ifp X xs φ ts ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.1 hi, evalTs_params ha hm env ts hp.2]
  | tc xs ys φ ss ts ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.1.1 hi, evalTs_params ha hm env ss hp.1.2,
      evalTs_params ha hm env ts hp.2]
  | count t xs φ ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.2 hi, evalT_params ha hm env t hp.1]
  | sum t xs u φ ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.2 hi, evalT_params ha hm _ t hp.1.1, evalT_params ha hm _ u hp.1.2]

/-- Under the repaired local domain, a formula that mentions neither `principal`
nor `invoked` does not depend on them. (False for the literal domain:
`Counterexamples.inv_state_false`.) -/
theorem eval_params {S : Struct} {P P' : Params} (ha : P.args = P'.args) (hw : P.wit = P'.wit)
    (hm : P.minted = P'.minted) {φ : Formula} (hp : φ.usesPrin = false) (hi : φ.usesInvk = false) :
    eval false φ S P = eval false φ S P' := by
  unfold eval dom
  have : paramVals false (φ.args ++ Terms.args []) (φ.mints ++ Terms.mints []) φ.wits
      (φ.usesPrin || Terms.usesPrin []) φ.usesInvk P =
      paramVals false (φ.args ++ Terms.args []) (φ.mints ++ Terms.mints []) φ.wits
      (φ.usesPrin || Terms.usesPrin []) φ.usesInvk P' := by
    simp only [paramVals, hp, hi, Terms.usesPrin, List.any_nil, Bool.or_false, ha, hw, hm]
    rfl
  rw [this, evalD_params ha hw hm φ hp hi]

/-! ## FS-9.1 Frame -/

/-- A formula read on a single state: every head tag reads `F|h`. -/
def stS (F : List (Fact Fm Qm)) : Struct := fun r => rows F r.head

theorem step_rows {C : Core Fm Qm} {σ σ' : State Fm Qm} (hs : Step C σ σ') {x : Nat}
    (hu : ∀ vs, Fact.user x vs ∈ σ.F ↔ Fact.user x vs ∈ σ'.F) : rows σ'.F x = rows σ.F x := by
  cases hs with
  | mc p ops h => exact meta_rows h x
  | inv p o args w zs outs h =>
    obtain ⟨code, del, ins, hI⟩ := invoke_ok h
    rw [hI.hF] at hu ⊢
    exact rows_untouched hu

/-- **MC-T5 / FS-9.1 (Frame).** If a commit's effective delta does not touch
`heads(φ)`, then every L₀ formula φ evaluates identically before and after, for
both readings of the local domain, and so does its E₀ charge. No locality
hypothesis is needed: locality is a property of the semantics (MC-T4). In
particular the C-4 analogue of F-004's `domain_dependence_breaks_frame` (a
constraint whose truth is changed by a commit to an unrelated head) cannot be
built. -/
theorem frame {C : Core Fm Qm} {σ σ' : State Fm Qm} (hs : Step C σ σ') (lit : Bool) (φ : Formula)
    (hu : ∀ x ∈ φ.refs.map Ref.head, ∀ vs, Fact.user x vs ∈ σ.F ↔ Fact.user x vs ∈ σ'.F)
    (P : Params) :
    eval lit φ (stS σ'.F) P = eval lit φ (stS σ.F) P ∧ cost lit φ (stS σ'.F) P = cost lit φ (stS σ.F) P := by
  have hag : ∀ r ∈ φ.refs, stS σ'.F r = stS σ.F r := fun r hr =>
    step_rows hs (hu r.head (List.mem_map_of_mem hr))
  exact ⟨eval_congr hag, cost_congr hag⟩

/-! ## Inv-STATE (repaired) -/

/-- A state constraint: names only `h^post` heads, and neither `principal` nor
`invoked` (MO5's `kind = state` restriction plus the parameter restriction that
Inv-STATE needs; see F-006 U-6). -/
def StateC (φ : Formula) : Prop :=
  φ.refs.all isPost = true ∧ φ.usesPrin = false ∧ φ.usesInvk = false

theorem post_agree {φ : Formula} (hφ : φ.refs.all isPost = true) {S S' : Struct}
    (h : ∀ x, S (.post x) = S' (.post x)) : ∀ r ∈ φ.refs, S r = S' r := by
  intro r hr
  have := List.all_eq_true.1 hφ r hr
  cases r with
  | post x => exact h x
  | _ => simp [isPost] at this

/-- **Inv-STATE (FS-8, MC-T5), for the repaired local domain.** In every
reachable state of a core running L₀ with the repaired domain, every installed
state constraint holds (on the identity transition, as the installation check
reads "holds"), from its installation until its removal. -/
theorem inv_state {C : Core Formula Query} (hL : C.L = L0 false) {σ : State Formula Query}
    (hr : Reachable C σ) :
    ∀ c q g code, Fact.guard c q g code ∈ σ.F → StateC code →
      eval false code (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', Steps C genesis σ' → ∀ c q g code, Fact.guard c q g code ∈ σ'.F → StateC code →
      eval false code (idS σ'.F) (metaParams q) = true from this σ hr
  intro σ' hs
  induction hs with
  | refl => intro c q g code hm; simp [genesis] at hm
  | @tail σ1 σ2 _ st ih =>
    intro c q g code hm hst
    cases st with
    | mc p ops h =>
      by_cases hold : Fact.guard c q g code ∈ σ1.F
      · rw [← ih c q g code hold hst]
        apply eval_congr
        apply post_agree hst.1
        intro x; exact meta_rows h x
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g code hm hold
        rw [hL] at hev; exact hev
    | inv p o args w zs outs h =>
      have hold : Fact.guard c q g code ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      obtain ⟨code0, del, ins, hI⟩ := invoke_ok h
      have hnone := List.findSome?_eq_none_iff.1 hI.hguards _ hold
      simp only [hL, guardStep] at hnone
      split at hnone
      · rename_i htouch
        split at hnone
        · cases hnone
        · split at hnone
          · rename_i hev
            have e1 : eval false code (idS σ2.F) (metaParams q) =
                eval false code (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
                  (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (metaParams q) :=
              eval_congr (post_agree hst.1 (fun x => rfl))
            rw [e1, eval_params (P := metaParams q) (P' := conParams p o) rfl rfl rfl hst.2.1 hst.2.2]
            exact hev
          · cases hnone
      · rename_i hnt
        rw [← ih c q g code hold hst]
        apply eval_congr
        intro r hr
        have hpost := List.all_eq_true.1 hst.1 r hr
        cases r with
        | post x =>
          have hx : x ∈ scope (L0 false) code := List.mem_map.2 ⟨_, hr, rfl⟩
          show rows σ2.F x = rows σ1.F x
          apply step_rows (Step.inv p o args w zs outs h)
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
        | _ => simp [isPost] at hpost

end Quintessence.C4
