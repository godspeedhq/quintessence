import Quintessence.C43.L0

/-!
# MC-T5 (frame, Inv-STATE) and MC-T21(c) on Model-C4.3

Status: **Machine-checked.**
* `frame`: FS-9.1 for **any two states** (no step hypothesis is needed, since
  L₀ is set-extensional, MC-T4(d)): if no user fact of a head of `φ` differs,
  `eval` and `E₀^u` (every `u`) agree.
* `inv_state` (Inv-STATE, MC-T5(b)) and `inv_state_holds` (MC-T21(c)).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C43

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem mem_rows {F : List (Fact Fm Qm)} {h : Nat} {vs : List Val} :
    vs ∈ rows F h ↔ Fact.user h vs ∈ F := by
  unfold rows
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f <;> simp at he
    rename_i h' vs'
    obtain ⟨rfl, rfl⟩ := he; exact hf
  · intro hm; exact ⟨_, hm, by simp⟩

/-- The plain state structure: every reference to `h` reads `F|h`. -/
def stS (F : List (Fact Fm Qm)) : Struct := fun r => rows F r.head

theorem rows_seteq {F F' : List (Fact Fm Qm)} {h : Nat}
    (hu : ∀ vs, Fact.user h vs ∈ F ↔ Fact.user h vs ∈ F') : SetEq (rows F' h) (rows F h) :=
  fun vs => by rw [mem_rows, mem_rows]; exact (hu vs).symm

/-- **MC-T5(a) / FS-9.1 (Frame).** "If a commit's effective delta does not touch
`heads(φ)`, φ evaluates identically before and after." Proved for any two
states (hence for every step), for `eval` and `E₀^u` at every `u`. -/
theorem frame {F F' : List (Fact Fm Qm)} (φ : Formula)
    (hu : ∀ x ∈ φ.refs.map Ref.head, ∀ vs, Fact.user x vs ∈ F ↔ Fact.user x vs ∈ F')
    (P : Params) (u : Nat) :
    eval φ (stS F') P = eval φ (stS F) P ∧ costU u φ (stS F') P = costU u φ (stS F) P :=
  eval_congr (fun r hr => rows_seteq (hu r.head (List.mem_map_of_mem hr))) (PRel.refl P) u

/-! ## Parameter independence (for Inv-STATE) -/

theorem evalT_params {P P' : Params} (ha : P'.args = P.args) (hm : P'.minted = P.minted)
    (env : Nat → Val) : ∀ t : Term, t.usesPrin = false → evalT P' env t = evalT P env t := by
  intro t ht
  induction t with
  | principal => simp [Term.usesPrin] at ht
  | add a b iha ihb =>
    simp only [Term.usesPrin, Bool.or_eq_false_iff] at ht
    simp only [evalT, iha ht.1, ihb ht.2]
  | sub a b iha ihb =>
    simp only [Term.usesPrin, Bool.or_eq_false_iff] at ht
    simp only [evalT, iha ht.1, ihb ht.2]
  | len a ih => simp only [Term.usesPrin] at ht; simp only [evalT, ih ht]
  | arg i => simp [evalT, ha]
  | mint j xs => simp [evalT, mintLookup, hm]
  | var x => rfl
  | const v => rfl

theorem evalTs_params {P P' : Params} (ha : P'.args = P.args) (hm : P'.minted = P.minted)
    (env : Nat → Val) (ts : List Term) (ht : Terms.usesPrin ts = false) :
    ts.map (evalT P' env) = ts.map (evalT P env) := by
  apply List.map_congr_left
  intro t hmem
  apply evalT_params ha hm env t
  simp only [Terms.usesPrin, List.any_eq_false] at ht
  simpa using ht t hmem

theorem evalD_params {D : List Val} {N : Nat} {S : Struct} {P P' : Params}
    (ha : P'.args = P.args) (hw : P'.wit = P.wit) (hm : P'.minted = P.minted) :
    ∀ φ : Formula, φ.usesPrin = false → φ.usesInvk = false →
      ∀ env ρ, evalD D N S P' φ env ρ = evalD D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hp _ env ρ; simp only [Formula.usesPrin] at hp
    simp only [evalD, evalTs_params ha hm env ts hp]
  | wit j ts =>
    intro hp _ env ρ; simp only [Formula.usesPrin] at hp
    simp only [evalD, evalTs_params ha hm env ts hp, witRel, hw]
  | xrel X ts =>
    intro hp _ env ρ; simp only [Formula.usesPrin] at hp
    simp only [evalD, evalTs_params ha hm env ts hp]
  | eq a b =>
    intro hp _ env ρ; simp only [Formula.usesPrin, Bool.or_eq_false_iff] at hp
    simp only [evalD, evalT_params ha hm env a hp.1, evalT_params ha hm env b hp.2]
  | lt a b =>
    intro hp _ env ρ; simp only [Formula.usesPrin, Bool.or_eq_false_iff] at hp
    simp only [evalD, evalT_params ha hm env a hp.1, evalT_params ha hm env b hp.2]
  | invk o => intro _ hi; simp [Formula.usesInvk] at hi
  | invkBot => intro _ hi; simp [Formula.usesInvk] at hi
  | neg φ ih =>
    intro hp hi env ρ; simp only [Formula.usesPrin, Formula.usesInvk] at hp hi
    simp only [evalD, ih hp hi]
  | conj φ ψ ih1 ih2 =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih1 hp.1 hi.1, ih2 hp.2 hi.2]
  | disj φ ψ ih1 ih2 =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih1 hp.1 hi.1, ih2 hp.2 hi.2]
  | ex x s φ ih =>
    intro hp hi env ρ; simp only [Formula.usesPrin, Formula.usesInvk] at hp hi
    simp only [evalD, ih hp hi]
  | all x s φ ih =>
    intro hp hi env ρ; simp only [Formula.usesPrin, Formula.usesInvk] at hp hi
    simp only [evalD, ih hp hi]
  | ifp X xs φ ts ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.1 hi, evalTs_params ha hm env ts hp.2]
  | tc xs ys φ ss ts ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.1.1 hi, evalTs_params ha hm env ss hp.1.2, evalTs_params ha hm env ts hp.2]
  | count t xs φ ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.2 hi, evalT_params ha hm env t hp.1]
  | sum t xs u φ ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.2 hi, evalT_params ha hm env t hp.1.1, evalT_params ha hm _ u hp.1.2]

/-- A formula with no `principal` term and no `invoked` atom depends on `π̄` only
through `args`, `w` and `Z`. -/
theorem eval_params {φ : Formula} (hp : φ.usesPrin = false) (hi : φ.usesInvk = false) (S : Struct)
    {P P' : Params} (ha : P'.args = P.args) (hw : P'.wit = P.wit) (hm : P'.minted = P.minted) :
    eval φ S P' = eval φ S P := by
  have hd : dom φ [] S P' = dom φ [] S P := by
    simp only [dom, mvals, hp, hi, ha, hw, hm, Terms.usesPrin, List.any_nil, Bool.or_false]
    rfl
  simp only [eval, hd]
  exact evalD_params ha hw hm φ hp hi _ _

/-! ## New guards of a meta-commit -/

theorem op_new_guard {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') :
    (∀ c q g κ, Fact.guard c q g κ ∈ ws'.F → Fact.guard c q g κ ∉ ws.F → q = p ∧ (c, g, κ) ∈ ws'.newGuards) ∧
      (∀ e ∈ ws.newGuards, e ∈ ws'.newGuards) := by
  cases op <;> simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;>
    refine ⟨fun c q g κ h1 h2 => ?_, fun e he => ?_⟩ <;> simp_all [addF] <;>
    (try split at h1) <;> simp_all

theorem meta_new_guards {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F → Fact.guard c q g κ ∉ σ.F →
      q = p ∧ L.eval κ (idS σ'.F) (metaParams p) = true := by
  obtain ⟨ws, hws, rfl, _, hev, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => (∀ c q g κ, Fact.guard c q g κ ∈ b.F → Fact.guard c q g κ ∉ a.F →
        q = p ∧ (c, g, κ) ∈ b.newGuards) ∧ (∀ e ∈ a.newGuards, e ∈ b.newGuards))
    (fun _ => ⟨fun _ _ _ _ h1 h2 => absurd h1 h2, fun _ h => h⟩)
    (fun a b c hab hbc => ⟨fun c' q g κ h1 h2 => by
        by_cases hb : Fact.guard c' q g κ ∈ b.F
        · obtain ⟨e1, e2⟩ := hab.1 c' q g κ hb h2; exact ⟨e1, hbc.2 _ e2⟩
        · exact hbc.1 c' q g κ h1 hb,
      fun e he => hbc.2 e (hab.2 e he)⟩)
    (fun ws op ws' _ hop => ⟨trivial, op_new_guard hop⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  intro c q g κ h1 h2
  obtain ⟨e1, e2⟩ := this.2.1 c q g κ h1 h2
  subst e1
  exact ⟨rfl, hev _ e2 h1⟩

/-! ## Inv-STATE -/

theorem post_seteq {φ : Formula} (hφ : φ.refs.all isPost = true) {S S' : Struct}
    (h : ∀ x, SetEq (S' (.post x)) (S (.post x))) : ∀ r ∈ φ.refs, SetEq (S' r) (S r) := by
  intro r hr
  have := List.all_eq_true.1 hφ r hr
  cases r with
  | post x => exact h x
  | _ => simp [isPost] at this

/-- **Inv-STATE (FS-8, MC-T5(b)).** In every reachable state of the core running
L₀, every installed state constraint (own or under a grant) holds on the
identity transition with its installer as principal, from installation until
removal. -/
theorem inv_state {σ : State Formula Query} (hr : Reachable L0 σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      eval κ (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', Steps L0 genesis σ' → ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F →
      κ.stateC = true → eval κ (idS σ'.F) (metaParams q) = true from this σ hr
  intro σ' hs
  induction hs with
  | refl => intro c q g κ hm; simp [genesis] at hm
  | @tail σ1 σ2 _ st ih =>
    intro c q g κ hm hst
    have hst' := hst
    simp only [Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at hst'
    obtain ⟨⟨hpost, hprin⟩, hinvk⟩ := hst'
    cases st with
    | mc p ops M h =>
      obtain ⟨_, _, h, _⟩ := metaCommitP_ok h
      by_cases hold : Fact.guard c q g κ ∈ σ1.F
      · rw [← ih c q g κ hold hst]
        refine (eval_congr (post_seteq hpost fun x => ?_) (PRel.refl _) 64).1
        exact rows_seteq fun vs => ((meta_user h _ rfl).symm)
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g κ hm hold
        exact hev
    | inv p o args w zf Z outs h =>
      have hold : Fact.guard c q g κ ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      by_cases ht : touches (scope L0 κ) (σ1.F.filter (fun f => decide (f ∉ σ2.F)) ++
          σ2.F.filter (fun f => decide (f ∉ σ1.F))) = true
      · have hev := (fuel_respected h hold ht).2
        have e1 : eval κ (idS σ2.F) (metaParams q) =
            eval κ (conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (metaParams q) :=
          (eval_congr (S := conS σ1.F σ2.F (σ1.F.filter (fun f => decide (f ∉ σ2.F)))
              (σ2.F.filter (fun f => decide (f ∉ σ1.F)))) (S' := idS σ2.F)
            (post_seteq hpost fun x => SetEq.refl (rows σ2.F x)) (PRel.refl _) 64).1
        rw [e1, ← eval_params hprin hinvk _ (P := metaParams q) (P' := conParams p o) rfl rfl rfl]
        exact hev
      · rw [← ih c q g κ hold hst]
        refine (eval_congr (fun r hr => ?_) (PRel.refl _) 64).1
        have hp := List.all_eq_true.1 hpost r hr
        cases r with
        | post x =>
          have hx : x ∈ scope L0 κ := List.mem_map.2 ⟨_, hr, rfl⟩
          refine rows_seteq fun vs => ⟨fun h1 => ?_, fun h1 => ?_⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_right _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
        | _ => simp [isPost] at hp

/-- **MC-T21(c).** For every reachable σ, every installed state constraint holds
in `F` (alias of `inv_state`). -/
theorem inv_state_holds {σ : State Formula Query} (hr : Reachable L0 σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0.stateC κ = true) :
    L0.eval κ (idS σ.F) (metaParams q) = true :=
  inv_state hr c q g κ hm hst

/-- **MC-T1 Inv-TYPE for the core running L₀** (unconditional: `L0_qsound`). -/
theorem inv_type {σ : State Formula Query} (h : Reachable L0 σ) : Typed σ.F :=
  typed_reachable L0_qsound h

end Quintessence.C43
