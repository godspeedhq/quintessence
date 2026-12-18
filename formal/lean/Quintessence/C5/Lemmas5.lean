import Quintessence.C5.ThGW5

/-!
# RC-33 (template / run-class lemmas) and RC-34 (invocation lemmas, C-4.1-CTX-O) for every logic

Status: **Machine-checked** (phase 10). Spec: `foundations/candidates/C-5.4.md` §3.3 RC-33, RC-34;
§3.4 rows C-0-ADM-INV, C-4.1-CTX-O, C-6-IC, C-6-MO5, C-7-7S, C-7-8, C-7-10 (invocation lemmas
"for every L") and C-14-RUNS, C-14-KR, C-14-A2..A5, C-11.1-INST (template lemmas "for every L").
C-4.12 originals: `C412/Gen.lean` (`invoke_inadmissible_iffL`, `invoke_outsL`,
`invoke_sealed_specL`, `invoke_dead_specL`), `C412/CoreLogic.lean` (`metaCommitRL_install_iffL`,
`instantiateL_spec`), `C43/Spec.lean` (`installFails_spec`, `guardAuth_iff`), `C412/Tmpl.lean`
(`KReachL_spec`, `runs_KReachRL`, `runs_frozenL`, `A2L_def` … `A5L_def`).

Every statement is over C-5's `invoke` (arguments `List AVal`, `Rel` allowed) for **every
`Logic5`**. **C-4.1-CTX-O** (`invoke_outs5`): on `ok`, the outputs are `code.Out` evaluated on
the post-state's program structure `progS F′ Rd` with the parameters `P1 = (args, w, Z, p, ⊥)` —
the argument tuple (with its `Rel` values) is visible to output queries, `invoked` is `⊥`
(Δ2's context table: `$i`/`ARG_i` in `Out`). `invoke_ctx5` gives the four other contexts
(guards: `P0`; mint requests: `P0`; deltas: `P1`; constraints: `conParams p o`, no arguments).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq mem_dedup genesisIds Mode SELF GrantP Kind isMetaHead)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec SEq Outcome prinOK Kap Nu Star)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## RC-34: invocation lemmas for every logic -/

section Inv
variable {L : Logic5 Fm Qm} {σ : State Fm Qm} {p o : Nat} {args : List AVal}
  {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}

theorem core9_inadmissible5 {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V : List Nat}
    {F' : List (Fact Fm Qm)} {al : List Nat} {Z : List (Nat × List Val × Nat)} {os : List (List (List Val))}
    (h : core9 wsh tb allA ff fr H I B V F' al Z os = .inadmissible) :
    wsh = true ∧ tb = false ∧ allA = true ∧ ff = none ∧ fr = false := by
  unfold core9 at h
  cases wsh <;> cases tb <;> cases allA <;> simp at h
  cases ff with
  | some l => simp at h
  | none =>
    cases fr
    · simp
    · simp at h; repeat' split at h <;> (try cases h)

/-- **C-0-ADM-INV for every logic** (C-5's `invoke`, `Rel` arguments). -/
theorem invoke_inadmissible_iff5 :
    invoke L σ p o args w zf = .inadmissible ↔
      ∃ code, findOp σ.F o = some code ∧ wellShaped code args w = true ∧
        tooBig code σ.F args w = false ∧ (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true ∧
        firstFail L code.G (progS σ.F code.Rd) (P0of p args w) = none ∧
        admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F) = false := by
  constructor
  · intro h
    cases hop : findOp σ.F o with
    | none => unfold invoke at h; rw [hop] at h; cases h
    | some code =>
      rw [invoke_core L code p o args w zf σ hop] at h
      obtain ⟨h2, h3, h4, h5, h6⟩ := core9_inadmissible5 h
      exact ⟨code, rfl, h2, h3, h4, h5, h6⟩
  · rintro ⟨code, hop, h2, h3, h4, h5, h6⟩
    rw [invoke_core L code p o args w zf σ hop]
    simp only [core9, h2, h3, h4, h5, h6, Bool.not_true, Bool.false_eq_true, ite_false, Bool.not_false,
      ite_true]

/-- **C-7-10 / C-4.1-CTX-O for every logic**: on `ok`, the outputs are `code.Out` evaluated on the
post-state's program structure with `P1 = (args, w, Z, p, ⊥)` (the argument tuple, `Rel` values
included, is in the output context; `invoked = ⊥`), and the post-state is `(F′, Alloc ++ zs)`. -/
theorem invoke_outs5 {σ' : State Fm Qm} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    {code : Code Fm Qm} (hop : findOp σ.F o = some code) (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    outs = code.Out.map (fun q => L.evalQ q (progS (FpOf L code p args w zf σ.F) code.Rd)
      (P1of L code p args w zf σ.F)) ∧
    σ' = ⟨FpOf L code p args w zf σ.F, σ.alloc ++ zsOf L code p args w zf σ.F⟩ ∧
    Z = Zof L code p args w zf σ.F ∧
    P1of L code p args w zf σ.F = ⟨args, w, Zof L code p args w zf σ.F, .prin p, none⟩ := by
  rw [invoke_core L code p o args w zf σ hop] at h
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩) | cases h

/-- **C-4.1-CTX-O, the other contexts**: step-5 guards and step-6 mint requests read
`P0 = (args, w, ∅, p, ⊥)`; step-7 deltas read `P1`; step-9 constraints read `conParams p o =
([], (), ∅, p, o)` (no argument, `invoked = o`). Definitional (C-5's FS-7 as written). -/
theorem invoke_ctx5 (code : Code Fm Qm) :
    P0of p args w = (⟨args, w, [], .prin p, none⟩ : Params) ∧
    Tof L code p args w σ.F = mintReqs L code.N (progS σ.F code.Rd) (P0of p args w) ∧
    delOf L code p args w zf σ.F = deltaFacts L code code.Dl (progS σ.F code.Rd) (P1of L code p args w zf σ.F) ∧
    insOf L code p args w zf σ.F = deltaFacts L code code.In (progS σ.F code.Rd) (P1of L code p args w zf σ.F) ∧
    conParams p o = (⟨[], [], [], .prin p, some o⟩ : Params) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **C-7-7S for every logic**. -/
theorem invoke_sealed_spec5 {code : Code Fm Qm} (hop : findOp σ.F o = some code) {H' : List Nat}
    (h : invoke L σ p o args w zf = .sealed H') :
    H' = HOf L code p o args w zf σ.F ∧ HOf L code p o args w zf σ.F ≠ [] ∧
      admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F) = true := by
  rw [invoke_core L code p o args w zf σ hop] at h
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, by assumption, by simp_all⟩) | cases h

/-- **C-7-8 for every logic**. -/
theorem invoke_dead_spec5 {code : Code Fm Qm} (hop : findOp σ.F o = some code) {I' : List Nat}
    (h : invoke L σ p o args w zf = .dead I') :
    I' = IOf L code p args w zf σ.F ∧ IOf L code p args w zf σ.F ≠ [] ∧ HOf L code p o args w zf σ.F = [] := by
  rw [invoke_core L code p o args w zf σ hop] at h
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, by assumption, by simp_all⟩) | cases h

end Inv

/-- **C-6-IC for every logic**: a guard Ident is in `C′` iff it is a new guard of the commit, still
present, and false at `S_F′` (FS-6's installation check; `metaCommit` then returns
`install(guardIdx C′ 0 ops)`). -/
theorem installFails_spec5 {L : Logic5 Fm Qm} {p : Nat} {ws : WS Fm Qm} {c : Nat} :
    c ∈ installFails L p ws ↔ ∃ g κ, (c, g, κ) ∈ ws.newGuards ∧ Fact.guard c p g κ ∈ ws.F ∧
      L.eval κ (idS ws.F) (metaParams p) = false := by
  unfold installFails
  rw [mem_dedup]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨c', g, κ⟩, ⟨hm, h1, h2⟩, rfl⟩; exact ⟨g, κ, hm, h1, h2⟩
  · rintro ⟨g, κ, hm, h1, h2⟩; exact ⟨⟨c, g, κ⟩, ⟨hm, h1, h2⟩, rfl⟩

/-- **C-6-MO5 for every logic**: MO5's authorisation (`self` guard by the owner of every scope
head, or one guard under a grant to `p` covering the scope; state grants need a state constraint). -/
theorem guardAuth_iff5 {L : Logic5 Fm Qm} {p : Nat} {ws : WS Fm Qm} {code : Fm} {g : Nat} :
    guardAuth L p ws code g = true ↔
      L.cvocab code = true ∧ scope L code ≠ [] ∧ (∀ h ∈ scope L code, isMetaHead h = false) ∧
      ((g = SELF ∧ ∀ h ∈ scope L code, owns ws.F p h = true ∧
          (hasMode ws.F h .owner = true ∨ h ∈ ws.regc)) ∨
       (g ≠ SELF ∧ ∃ e, grantOf ws.F g = some e ∧ e.b = p ∧ (∀ h ∈ scope L code, h ∈ e.H) ∧
          (e.kind = .state → L.stateC code = true) ∧ guardUnder ws.F g = false)) := by
  constructor
  · exact G.guardAuth_spec
  · rintro ⟨h1, h2, h3, h4⟩
    unfold guardAuth
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true]
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    rcases h4 with ⟨hs, ho⟩ | ⟨hs, e, he, hb, hH, hk, hu⟩
    · exact Or.inl ⟨hs, fun h hh => ⟨(ho h hh).1, by simpa using (ho h hh).2⟩⟩
    · refine Or.inr ⟨⟨hs, ?_⟩, by simpa using hu⟩
      rw [he]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨hb, hH⟩, ?_⟩
      cases hkd : e.kind
      · exact Or.inr (hk hkd)
      · exact Or.inl (by simp)

/-! ## RC-33: template and run-class lemmas for every logic -/

section Tmpl
variable (L : Logic5 Fm Qm) (A : Alloc5 Fm Qm)

/-- **C-14-KR for every logic**: K-reachability is the reflexive-transitive closure of "one
allowed commit, admitted under A's choice". -/
theorem KReach5_spec (allowed : State Fm Qm → Commit5 Fm Qm → Prop) (σ₀ σ : State Fm Qm) :
    KReach5 L A allowed σ₀ σ ↔
      Star (fun σ σ' => ∃ κ outs ms, allowed σ κ ∧ runC5 L A σ κ = some (σ', outs, ms)) σ₀ σ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | step _ ha hr ih => exact .tail ih ⟨_, _, _, ha, hr⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => obtain ⟨κ, outs, ms, ha, hr⟩ := hs; exact .step ih ha hr

/-- **C-14-RUNS (frozen) for every logic**: `Runs_frozen` allows every commit. -/
theorem runs_frozen5 {θ : Theta5} {σ₀ σ σ' : State Fm Qm} {κ : Commit5 Fm Qm} {outs ms}
    (h : KReach5 L A (frozen5 A θ) σ₀ σ) (hr : runC5 L A σ κ = some (σ', outs, ms)) :
    KReach5 L A (frozen5 A θ) σ₀ σ' := .step h trivial hr

/-- **C-14-RUNS, one step**: what `runC5` admits. -/
theorem runC5_spec (σ : State Fm Qm) :
    (∀ p o args w, runC5 L A σ (.inv p o args w) = match invoke L σ p o args w (A.inv σ p o args w) with
      | .ok σ' Z outs => some (σ', outs, Z.map (fun e => e.2.2))
      | _ => none) ∧
    (∀ p ops, runC5 L A σ (.mc p ops) = match metaCommitP L σ p ops (A.mc σ p ops) with
      | .ok σ' M => some (σ', [], M)
      | _ => none) := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- **C-11.1-INST for every logic**: instantiation runs the script, each commit a function of the
earlier mints θ (FS-11.1's two clauses). -/
theorem instantiate5_spec {S : Spec} (Γ : State Fm Qm) (K : Tmpl5 Fm Qm S) :
    instantiate5 L Γ K A = runScript5 L A Γ [] K.script ∧
    (∀ σ θ, runScript5 L A σ θ [] = some (θ, σ)) ∧
    (∀ σ θ c cs, runScript5 L A σ θ (c :: cs) = match runC5 L A σ (c θ) with
      | some (σ', _, ms) => runScript5 L A σ' (θ ++ [ms]) cs
      | none => none) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Instantiation reaches its σ₀ by machine steps (so σ₀ is reachable from a reachable Γ). -/
theorem instantiate5_reachable {S : Spec} {Γ : State Fm Qm} {K : Tmpl5 Fm Qm S} {θ : Theta5}
    {σ₀ : State Fm Qm} (hΓ : Reachable L Γ) (h : instantiate5 L Γ K A = some (θ, σ₀)) : Reachable L σ₀ :=
  reachable_of_steps5 hΓ (runScript5_steps _ _ _ _ _ h)

/-- Every K-reachable state of a reachable σ₀ is reachable (any run class). -/
theorem kreach5_reachable {allowed : State Fm Qm → Commit5 Fm Qm → Prop} {σ₀ σ : State Fm Qm}
    (h0 : Reachable L σ₀) (h : KReach5 L A allowed σ₀ σ) : Reachable L σ :=
  reachable_of_steps5 h0 (kreach5_steps h)


/-! ### `Runs_owner` (C-4.5 S17's resolved owner-mode exclusions, C-4.12 `C45.allowedCR`) -/

/-- An operation of a resolved batch that touches `V_K` (C-4.12 `opExcluded` on resolved operations). -/
def opExcl5 (L : Logic5 Fm Qm) (VK : List Nat) (σ : State Fm Qm) : MetaOp Fm Qm → Prop
  | .seal r _ => r ∈ VK
  | .unseal r _ => r ∈ VK
  | .installGuard _ code _ => ∃ h ∈ scope L code, h ∈ VK
  | .removeGuard c => ∃ q g κ, guardOf σ.F c = some (q, g, κ) ∧ ∃ h ∈ scope L κ, h ∈ VK
  | .grant _ _ H _ _ _ _ => ∃ h ∈ H, h ∈ VK
  | .revoke g => ∃ e, grantOf σ.F g = some e ∧ ∃ h ∈ e.H, h ∈ VK
  | _ => False

/-- **FS-14 `Runs_τ` on C-5's machine** (C-4.12 `C45.allowedCR`): every invocation; a meta-commit
unless τ = owner, it is `p_K`'s, and its resolved batch (at A's choice) has an excluded operation. -/
def allowedR5 (L : Logic5 Fm Qm) (τ : Mode) (pK : Nat) (VK : List Nat) (A : Alloc5 Fm Qm)
    (σ : State Fm Qm) : Commit5 Fm Qm → Prop
  | .mc p ops => τ = .frozen ∨ p ≠ pK ∨
      ¬ (∀ ops', resolveP L ops (A.mc σ p ops) = .ok ops' → ∃ op ∈ ops', opExcl5 L VK σ op)
  | .inv .. => True

/-- **C-14-RUNS, frozen case**: `Runs_frozen` allows every commit, so it is `frozen5`. -/
theorem allowedR5_frozen (L : Logic5 Fm Qm) (pK : Nat) (VK : List Nat) (A : Alloc5 Fm Qm)
    (σ : State Fm Qm) (κ : Commit5 Fm Qm) : allowedR5 L .frozen pK VK A σ κ := by
  cases κ <;> simp [allowedR5]

/-- **C-14-RUNS, owner case** (C-4.12 `runs_owner`, `runs_owner_ops`): invocations are always allowed;
a meta-commit of another principal is allowed; `p_K`'s meta-commit is allowed iff its resolved
batch has no excluded operation (or fails to resolve). -/
theorem allowedR5_owner (L : Logic5 Fm Qm) (pK : Nat) (VK : List Nat) (A : Alloc5 Fm Qm) (σ : State Fm Qm) :
    (∀ p o args w, allowedR5 L .owner pK VK A σ (.inv p o args w)) ∧
    (∀ p ops, p ≠ pK → allowedR5 L .owner pK VK A σ (.mc p ops)) ∧
    (∀ ops ops', resolveP L ops (A.mc σ pK ops) = .ok ops' →
      (allowedR5 L .owner pK VK A σ (.mc pK ops) ↔ ∀ op ∈ ops', ¬ opExcl5 L VK σ op)) := by
  refine ⟨fun _ _ _ _ => trivial, fun p ops h => Or.inr (Or.inl h), fun ops ops' hr => ?_⟩
  simp [allowedR5, hr]

end Tmpl

section Items
variable {S : Spec} (K : TmplOp5 Fm Qm S) (L : Logic5 Fm Qm)

/-- **C-14-A2 for every logic** (definitional unfolding, C-4.12 `A2L_def`). -/
theorem A2_5_def (θ : Theta5) (A : Alloc5 Fm Qm) (allowed : State Fm Qm → Commit5 Fm Qm → Prop)
    (reach : State Fm Qm → Prop) :
    K.A2_5 L θ A allowed reach ↔
      ∀ σ, reach σ → ∀ κ σ' outs ms, allowed σ κ → runC5 L A σ κ = some (σ', outs, ms) →
        (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
        (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) ∧
          ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
            (K.IsTau θ κ o arg → OutEq ((K.decO o).runO outs) ret)) ∧
        (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg)) := Iff.rfl

/-- **C-14-A3 for every logic**. -/
theorem A3_5_def (θ : Theta5) (ν : Nu) (reach : State Fm Qm → Prop) :
    K.A3_5 L θ ν reach ↔ ∀ σ, reach σ → ∀ o arg, sortsMatch (S.argS o) arg = true →
      (∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) →
      ((∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) → ∀ p, prinOK S o arg p → ∀ zf,
        (∃ σ' Z outs, invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf = .ok σ' Z outs) ∨
        invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
        (ν = .upToVeto ∧ K.vetoByGrant θ σ (invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf))) ∧
      (∀ ℓ, S.ops o (K.alpha θ σ) arg (.fail ℓ) →
        (∀ p w zf, invoke L σ p (K.tau θ o) (K.inp o arg) w zf = .inadmissible ∨
          K.lam o ℓ (invoke L σ p (K.tau θ o) (K.inp o arg) w zf) ∨
          K.LamW (invoke L σ p (K.tau θ o) (K.inp o arg) w zf)) ∧
        (∀ p zf, invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
          K.lam o ℓ (invoke L σ p (K.tau θ o) (K.inp o arg) (K.WK θ σ o arg) zf))) := Iff.rfl

/-- **C-14-A4 for every logic** (observers with `L.evalQ`, `Rel` observer arguments via `inpQ`). -/
theorem A4_5_def (θ : Theta5) (reach : State Fm Qm → Prop) :
    A4_5 L K.toTmpl5 θ reach ↔ ∀ σ, reach σ → ∀ q arg, sortsMatch (S.argQ q) arg = true →
      (∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) →
      OutEq ((K.decQ q).runQ (L.evalQ (K.Q θ q) (progS σ.F (K.VK θ)) (obsParams (K.inpQ q arg))))
        (S.obs q (K.alpha θ σ) arg) := Iff.rfl

/-- **C-14-A4 over domains (Δ13)**: A4 required only on `arg ∈ Dom_q`. -/
theorem A4D_5_def (D : S.Ob → List Val → Prop) (θ : Theta5) (reach : State Fm Qm → Prop) :
    A4D_5 L K.toTmpl5 D θ reach ↔ ∀ σ, reach σ → ∀ q arg, D q arg → sortsMatch (S.argQ q) arg = true →
      (∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc) →
      OutEq ((K.decQ q).runQ (L.evalQ (K.Q θ q) (progS σ.F (K.VK θ)) (obsParams (K.inpQ q arg))))
        (S.obs q (K.alpha θ σ) arg) := Iff.rfl

/-- **C-14-A5 for every logic**. -/
theorem A5_5_def (θ : Theta5) (A : Alloc5 Fm Qm) (allowed : State Fm Qm → Commit5 Fm Qm → Prop)
    (reach : State Fm Qm → Prop) :
    K.A5_5 L θ A allowed reach ↔
      ∀ σ, reach σ → ∀ κ σ' outs ms, allowed σ κ → runC5 L A σ κ = some (σ', outs, ms) →
        ∀ e ∈ S.ents (K.alpha θ σ'), e ∉ S.ents (K.alpha θ σ) →
          ∃ o arg s' ret, K.rz θ σ κ = some (o, arg) ∧ S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧
            SEq s' (K.alpha θ σ') ∧ e ∈ S.ents s' := Iff.rfl

end Items

/-! ## Concrete checks on L₅/E₅ (the witness `Kid`) -/

/-- C-4.1-CTX-O on the concrete run: invoking `τ(step)` at σK 7 outputs `[]` (no `Out` queries)
under `P1 = ([], [], [], 1, ⊥)`; a non-empty argument tuple is `malformed` (step 2). -/
theorem ctx_o_instance5 :
    invoke (L5 id (cost5 id)) (σK 7) 1 7 [] [] (fun _ => 0) = .ok (σK 7) [] [] ∧
    invoke (L5 id (cost5 id)) (σK 7) 1 7 [.atom (.int 3)] [] (fun _ => 0) = .malformed :=
  ⟨invoke_code0 (by decide) [] [] _, by rw [invoke_code0 (by decide)]; simp⟩

end Quintessence.C5
