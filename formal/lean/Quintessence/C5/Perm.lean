import Quintessence.C5.SetExt

/-!
# RC-17 (FS-3/FS-6 permanence, MC-T7 revocation) and the FS-8 Inv-META frame halves

Status: **Machine-checked** (phase 5), for **every** C-5 logic (`Logic5`), every state. Spec:
`foundations/candidates/C-5.4.md` FS-3, FS-6 (copied unchanged from C-4.12 except the code type),
FS-7 (Δ4), §3.3 RC-13, RC-17. C-4.12 originals: `C43/Targets.lean` (`perm_op`, `perm_grant_irrev`,
`steps_*`), `C43/Sovereignty.lean` (`sovereignty`), `C43/Preservation.lean` (`invoke_nonuser`,
`meta_user`), `C43/Inversion.lean` (`invoke_ok`, `metaCommit_ok`, `metaCommitP_ok`,
`applyOps_induct`). The proofs are re-run on C-5's own `Fact`/`invoke`/`metaCommitP`.

* `invoke_ok5` — an admitted invocation: `OP[o] = code`, steps 2–9 pass, `F′ = FpOf`,
  `Alloc′ = Alloc ++ zs`, `Z`, `outs`, and `HOf = IOf = BOf = VOf = []`;
* `invoke_nonuser5` / `meta_user5` — invocations change only user facts; meta-commits never
  change user facts (Inv-META's frame halves, MC-T1(a));
* `perm_op5`, `perm_grant_irrev5`, `steps_perm_op5`, `steps_perm_grant_irrev5` — **FS-3
  permanence**: `OP` facts and irrevocable `GRANT` facts are never deleted, by any step;
* `sovereignty5` — **MC-T7**: a revocable grant's grantor can revoke it in every state, removing
  exactly the grant and the guards under it, `Alloc` unchanged.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq LRel SELF renLL mem_dedup GrantP Kind)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## Inversion -/

/-- An admitted invocation, step by step (C-4.12 `invoke_ok`). -/
theorem invoke_ok5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    ∃ code, findOp σ.F o = some code ∧ wellShaped code args w = true ∧ tooBig code σ.F args w = false ∧
      (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true ∧
      firstFail L code.G (progS σ.F code.Rd) (P0of p args w) = none ∧
      admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F) = true ∧
      HOf L code p o args w zf σ.F = [] ∧ IOf L code p args w zf σ.F = [] ∧
      BOf L code p o args w zf σ.F = [] ∧ VOf L code p o args w zf σ.F = [] ∧
      σ' = ⟨FpOf L code p args w zf σ.F, σ.alloc ++ zsOf L code p args w zf σ.F⟩ ∧
      Z = Zof L code p args w zf σ.F ∧ outs = outsOf L code p args w zf σ.F := by
  cases hop : findOp σ.F o with
  | none => unfold invoke at h; rw [hop] at h; cases h
  | some code =>
    rw [invoke_core L code p o args w zf σ hop] at h
    unfold core9 at h
    split at h; · cases h
    next h2 =>
    split at h; · cases h
    next h3 =>
    split at h; · cases h
    next h4 =>
    split at h; · cases h
    next ff hff =>
    split at h; · cases h
    next h6 =>
    split at h; · cases h
    next h7 =>
    split at h; · cases h
    next h8 =>
    split at h; · cases h
    next h9 =>
    injection h with hσ hZ ho
    refine ⟨code, rfl, by simpa using h2, by simpa using h3, by simpa using h4, hff, by simpa using h6,
      by simpa using h7, by simpa using h8, ?_, ?_, hσ.symm, hZ.symm, ho.symm⟩
    · exact Classical.byContradiction fun hb => h9 (Or.inl hb)
    · exact Classical.byContradiction fun hb => h9 (Or.inr hb)

/-- Invocations change only user facts (C-4.12 `invoke_nonuser`). -/
theorem invoke_nonuser5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L σ p o args w zf = .ok σ' Z outs)
    {g : Fact Fm Qm} (hg : g.isUser = false) : g ∈ σ'.F ↔ g ∈ σ.F := by
  obtain ⟨code, -, -, -, -, -, -, -, -, -, -, rfl, -, -⟩ := invoke_ok5 h
  show g ∈ applyΔ σ.F _ _ ↔ g ∈ σ.F
  rw [mem_applyΔ5]
  have nu : ∀ {E : List (Nat × Qm)} {S : Struct} {P : Params}, g ∉ deltaFacts L code E S P := by
    intro E S P hm
    obtain ⟨h', vs, rfl, -, -⟩ := delta_user5 hm
    cases hg
  constructor
  · rintro (⟨hm, -⟩ | hm)
    · exact hm
    · exact absurd hm nu
  · intro hm; exact Or.inl ⟨hm, nu⟩

theorem applyOps_induct5 {L : Logic5 Fm Qm} {p : Nat} {P : WS Fm Qm → Prop}
    {R : WS Fm Qm → WS Fm Qm → Prop}
    (hrefl : ∀ ws, R ws ws) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hstep : ∀ ws op ws', P ws → applyOp L p ws op = some ws' → P ws' ∧ R ws ws') :
    ∀ ops ws i ws', P ws → applyOps L p ws ops i = .ok ws' → P ws' ∧ R ws ws' := by
  intro ops
  induction ops with
  | nil => intro ws i ws' hP h; cases h; exact ⟨hP, hrefl _⟩
  | cons op ops ih =>
    intro ws i ws' hP h
    simp only [applyOps] at h
    split at h
    · rename_i ws1 h1
      obtain ⟨hP1, hR1⟩ := hstep ws op ws1 hP h1
      obtain ⟨hP2, hR2⟩ := ih ws1 (i + 1) ws' hP1 h
      exact ⟨hP2, htrans _ _ _ hR1 hR2⟩
    · cases h

theorem metaCommit_ok5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∃ ws, applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 = .ok ws ∧ σ' = ⟨ws.F, ws.alloc⟩ ∧
      M = ops.flatMap MetaOp.mints := by
  unfold metaCommit at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ws hws
  split at h
  · cases h
  injection h with hσ hM
  exact ⟨ws, hws, hσ.symm, hM.symm⟩

theorem metaCommitP_ok5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOpP Fm Qm)}
    {M M' : List Nat} (h : metaCommitP L σ p ops M = .ok σ' M') :
    ∃ ops', resolveP L ops M = .ok ops' ∧ metaCommit L σ p ops' = .ok σ' M' := by
  unfold metaCommitP at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ops' hres
  exact ⟨ops', hres, h⟩

/-- A property of facts kept by every applicable MO is kept by every admitted meta-commit. -/
theorem meta_keeps5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOpP Fm Qm)}
    {M M' : List Nat} (h : metaCommitP L σ p ops M = .ok σ' M') (Q : Fact Fm Qm → Prop)
    (hop : ∀ ws op ws', applyOp L p ws op = some ws' → ∀ f, Q f → f ∈ ws.F → f ∈ ws'.F) :
    ∀ f, Q f → f ∈ σ.F → f ∈ σ'.F := by
  obtain ⟨ops', -, h⟩ := metaCommitP_ok5 h
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok5 h
  have := applyOps_induct5 (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ f, Q f → f ∈ a.F → f ∈ b.F)
    (fun _ _ _ h => h) (fun a b c hab hbc f hq h => hbc f hq (hab f hq h))
    (fun ws op ws' _ h1 => ⟨trivial, hop ws op ws' h1⟩)
    ops' ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2

/-- **Meta-commits never change user facts** (Inv-META frame half, C-4.12 `meta_user`). -/
theorem meta_user5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOpP Fm Qm)}
    {M M' : List Nat} (h : metaCommitP L σ p ops M = .ok σ' M') :
    ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F) := by
  intro f hf
  obtain ⟨ops', -, h⟩ := metaCommitP_ok5 h
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok5 h
  have := applyOps_induct5 (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ b.F ↔ f ∈ a.F))
    (fun _ _ _ => Iff.rfl) (fun a b c hab hbc f hf => (hbc f hf).trans (hab f hf))
    (fun ws op ws' _ hop => ⟨trivial, fun f hf => by
      cases op <;> simp only [applyOp] at hop <;>
        (try split at hop) <;> (try split at hop) <;> (try cases hop) <;>
        (try cases f) <;> (try simp only [Fact.isUser] at hf) <;> simp_all [addF] <;>
        (try split) <;> simp_all⟩)
    ops' ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2 f hf

/-! ## FS-3 permanence -/

theorem op_perm_op5 {L : Logic5 Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ∀ o q c, Fact.op o q c ∈ ws.F → Fact.op o q c ∈ ws'.F := by
  intro o q c hr
  cases op <;> simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [addF] <;>
    (try split) <;> simp_all

theorem op_grant_irrev5 {L : Logic5 Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ∀ g a b H k b0 b1,
      Fact.grant g a b H k b0 b1 false ∈ ws.F → Fact.grant g a b H k b0 b1 false ∈ ws'.F := by
  intro g a b H k b0 b1 hr
  cases op
  case revoke g' =>
    simp only [applyOp] at h
    cases he : grantOf ws.F g' with
    | none => simp [he] at h
    | some e =>
      simp only [he] at h
      by_cases hc : (decide (e.a = p) && e.rev) = true
      · rw [if_pos hc] at h; cases h
        simp only [List.mem_filter]
        refine ⟨hr, ?_⟩
        by_cases hg : g = g'
        · subst hg
          exfalso
          have hmem : (⟨a, b, H, k, b0, b1, false⟩ : GrantP) ∈ ws.F.filterMap (fun f => match f with
              | .grant g'' a b H kind b0 b1 rev => if g'' = g then some ⟨a, b, H, kind, b0, b1, rev⟩ else none
              | _ => none) := List.mem_filterMap.2 ⟨_, hr, by simp⟩
          have := C43.uniq?_some_unique he _ hmem
          subst this
          simp at hc
        · simp [hg]
      · rw [if_neg hc] at h; cases h
  all_goals
    simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [addF] <;>
    (try split) <;> simp_all

/-- **FS-3 permanence: `OP` facts are never deleted** (every step, every state, every logic). -/
theorem perm_op5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (hs : Step L σ σ') :
    ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F := by
  intro o q c hm
  cases hs with
  | inv p o' args w zf Z outs h => exact (invoke_nonuser5 h rfl).2 hm
  | mc p ops M h =>
    exact meta_keeps5 h (fun f => ∃ o q c, f = .op o q c)
      (fun ws op ws' h1 f ⟨o, q, c, he⟩ hf => by subst he; exact op_perm_op5 h1 o q c hf) _ ⟨o, q, c, rfl⟩ hm

/-- **FS-3 permanence: an irrevocable `GRANT` is never deleted.** -/
theorem perm_grant_irrev5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (hs : Step L σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F := by
  intro g a b H k b0 b1 hm
  cases hs with
  | inv p o' args w zf Z outs h => exact (invoke_nonuser5 h rfl).2 hm
  | mc p ops M h =>
    exact meta_keeps5 h (fun f => ∃ g a b H k b0 b1, f = .grant g a b H k b0 b1 false)
      (fun ws op ws' h1 f ⟨g, a, b, H, k, b0, b1, he⟩ hf => by
        subst he; exact op_grant_irrev5 h1 g a b H k b0 b1 hf) _ ⟨g, a, b, H, k, b0, b1, rfl⟩ hm

theorem steps_perm_op5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (hs : Steps L σ σ') :
    ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F := by
  induction hs with
  | refl => exact fun _ _ _ h => h
  | tail _ h2 ih => exact fun o q c h => perm_op5 h2 o q c (ih o q c h)

theorem steps_perm_grant_irrev5 {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (hs : Steps L σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F := by
  induction hs with
  | refl => exact fun _ _ _ _ _ _ _ h => h
  | tail _ h2 ih => exact fun g a b H k b0 b1 h => perm_grant_irrev5 h2 g a b H k b0 b1 (ih g a b H k b0 b1 h)

/-! ## MC-T7 (revocation), every state -/

/-- **MC-T7 (sovereignty / revocation), every state, every logic.** For `GRANT[g]` defined,
revocable, granted by `e.a`: `metaCommitP(σ, e.a, [revoke g])` is `ok`, the result has no
`GUARD(·,·,g,·)` and no `GRANT(g, …)`, nothing else is removed, nothing is added, `Alloc` is
unchanged. -/
theorem sovereignty5 (L : Logic5 Fm Qm) (σ : State Fm Qm) {g : Nat} {e : GrantP}
    (hg : grantOf σ.F g = some e) (hrev : e.rev = true) :
    ∃ σ', metaCommitP L σ e.a [.revoke (.lit g)] [] = .ok σ' [] ∧
      (∀ c q κ, Fact.guard c q g κ ∉ σ'.F) ∧
      (∀ a' b' H' k' b0' b1' rev', Fact.grant g a' b' H' k' b0' b1' rev' ∉ σ'.F) ∧
      (∀ f ∈ σ.F, f ∉ σ'.F → (∃ a' b' H' k' b0' b1' rev', f = .grant g a' b' H' k' b0' b1' rev') ∨
        ∃ c q κ, f = .guard c q g κ) ∧
      (∀ f ∈ σ'.F, f ∈ σ.F) ∧
      σ'.alloc = σ.alloc := by
  refine ⟨⟨σ.F.filter (fun f => match f with
      | .grant g' .. => !decide (g' = g)
      | .guard _ _ g' _ => !decide (g' = g)
      | _ => true), σ.alloc⟩, ?_, ?_, ?_, ?_, fun f hf => (List.mem_filter.1 hf).1, rfl⟩
  · have hadm : admissibleM σ.alloc [(MetaOp.revoke g : MetaOp Fm Qm)] = true := by
      simp [admissibleM, fresh, MetaOp.mints]
    have hadmP : admissibleMP L σ [(MetaOpP.revoke (.lit g) : MetaOpP Fm Qm)] [] = true := by
      simp [admissibleMP, admissible, fresh, MetaOpP.nMints]
    have hres : resolveP L [(MetaOpP.revoke (.lit g) : MetaOpP Fm Qm)] [] = .ok [.revoke g] := rfl
    simp only [metaCommitP, hadmP, hres, Bool.not_true, Bool.false_eq_true, ite_false]
    simp only [metaCommit, hadm, Bool.not_true, Bool.false_eq_true, ite_false, applyOps, applyOp, hg,
      hrev, decide_true, Bool.and_true, ite_true]
    simp [installFails, MetaOp.mints] <;> rfl
  · intro c q κ h; simpa using (List.mem_filter.1 h).2
  · intro a' b' H' k' b0' b1' rev' h; simpa using (List.mem_filter.1 h).2
  · intro f hf hn
    cases f with
    | grant g' a' b' H' k' b0' b1' rev' =>
      by_cases e : g' = g
      · subst e; exact Or.inl ⟨_, _, _, _, _, _, _, rfl⟩
      · exact absurd (List.mem_filter.2 ⟨hf, by simp [e]⟩) hn
    | guard c q g' κ =>
      by_cases e : g' = g
      · subst e; exact Or.inr ⟨_, _, _, rfl⟩
      · exact absurd (List.mem_filter.2 ⟨hf, by simp [e]⟩) hn
    | _ => exact absurd (List.mem_filter.2 ⟨hf, rfl⟩) hn

end Quintessence.C5
