import Quintessence.C42.Core

/-!
# Inversion lemmas for Model-C4.2 (what an admitted commit did)

Status: **Machine-checked.** Adapted from `C41/Inversion.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C42

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem mem_applyΔ {F del ins : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ applyΔ F del ins ↔ (f ∈ F ∧ f ∉ del) ∨ f ∈ ins := by
  unfold applyΔ
  simp only [List.mem_append, List.mem_filter, mem_dedup, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h1 : f ∈ F <;> by_cases h2 : f ∈ ins <;> simp [h1, h2]

theorem mem_deltaFacts {L : Logic Fm Qm} {code : Code Fm Qm} {E : List (Nat × Qm)} {S : Struct}
    {P : Params} {f : Fact Fm Qm} :
    f ∈ deltaFacts L code E S P ↔
      ∃ e ∈ E, e.1 ∈ code.W ∧ e.1 ∈ code.Rd ∧ ∃ vs ∈ L.evalQ e.2 S P, f = .user e.1 vs := by
  unfold deltaFacts
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, hw, hr⟩, vs, hvs, rfl⟩; exact ⟨e, he, hw, hr, vs, hvs, rfl⟩
  · rintro ⟨e, he, hw, hr, vs, hvs, rfl⟩; exact ⟨e, ⟨he, hw, hr⟩, vs, hvs, rfl⟩

theorem mem_trig {L : Logic Fm Qm} {F dm dp : List (Fact Fm Qm)} {x : Nat × Nat × Fm} :
    x ∈ trig L F dm dp ↔ ∃ q, Fact.guard x.1 q x.2.1 x.2.2 ∈ F ∧ touches (scope L x.2.2) (dm ++ dp) = true := by
  unfold trig
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | guard c q g κ =>
      simp only at he
      split at he
      · cases he; exact ⟨q, hf, by assumption⟩
      · cases he
    | _ => simp at he
  · rintro ⟨q, hf, ht⟩
    exact ⟨_, hf, by simp [ht]⟩

/-- What an admitted invocation did (FS-7 steps 1–10). -/
structure InvokeOK (L : Logic Fm Qm) (σ σ' : State Fm Qm) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (Z : List (Nat × List Val × Nat)) (code : Code Fm Qm)
    (del ins : List (Fact Fm Qm)) : Prop where
  hop : findOp σ.F o = some code
  hshape : wellShaped code args w = true
  hF : σ'.F = applyΔ σ.F del ins
  halloc : σ'.alloc = σ.alloc ++ Z.map (fun e => e.2.2)
  hfresh : fresh σ.alloc (Z.map (fun e => e.2.2)) = true
  hdel : del = deltaFacts L code code.Dl (progS σ.F code.Rd) ⟨args, w, Z, .prin p, none⟩
  hins : ins = deltaFacts L code code.In (progS σ.F code.Rd) ⟨args, w, Z, .prin p, none⟩
  hsealed : ∀ f ∈ σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F)),
    sealedBy σ.F f.head o = true
  hdead : ∀ f ∈ σ'.F.filter (fun f => decide (f ∉ σ.F)), ∀ i ∈ Fact.vals f,
    i ∈ liveRd code.Rd σ.F ∨ i ∈ Z.map (fun e => e.2.2)
  hB : vetoB L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
    (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o = []
  hV : vetoV L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
    (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o = []

theorem InvokeOK.del_user {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o args w Z code del ins}
    (h : InvokeOK L σ σ' p o args w Z code del ins) :
    ∀ f ∈ del, f.isUser = true ∧ f.head ∈ code.W ∧ f.head ∈ code.Rd := by
  intro f hf; rw [h.hdel, mem_deltaFacts] at hf
  obtain ⟨e, _, hw, hr, vs, _, rfl⟩ := hf; exact ⟨rfl, hw, hr⟩

theorem InvokeOK.ins_user {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o args w Z code del ins}
    (h : InvokeOK L σ σ' p o args w Z code del ins) :
    ∀ f ∈ ins, f.isUser = true ∧ f.head ∈ code.W ∧ f.head ∈ code.Rd := by
  intro f hf; rw [h.hins, mem_deltaFacts] at hf
  obtain ⟨e, _, hw, hr, vs, _, rfl⟩ := hf; exact ⟨rfl, hw, hr⟩

theorem invoke_ok {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    ∃ code del ins, InvokeOK L σ σ' p o args w Z code del ins := by
  unfold invoke at h
  split at h
  · cases h
  rename_i code hop
  split at h
  · cases h
  rename_i hsh
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hmint
  split at h
  · cases h
  rename_i hseal
  split at h
  · cases h
  rename_i hdead
  split at h
  · cases h
  rename_i hBV
  injection h with hσ hZ _
  subst hσ hZ
  refine ⟨code, _, _, ⟨hop, by simpa using hsh, rfl, rfl, by simpa using hmint, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro f hf
    have hn := dedup_eq_nil.1 (Classical.byContradiction fun hc => hseal hc)
    have := List.eq_nil_iff_forall_not_mem.1 hn f.head
    simp only [List.mem_filter, List.mem_map, Bool.not_eq_true'] at this
    exact Classical.byContradiction fun hc => this ⟨⟨f, hf, rfl⟩, by simpa using hc⟩
  · intro f hf i hi
    have hn := dedup_eq_nil.1 (Classical.byContradiction fun hc => hdead hc)
    have := List.eq_nil_iff_forall_not_mem.1 hn i
    rw [List.mem_filter] at this
    by_cases h1 : i ∈ liveRd code.Rd σ.F
    · exact Or.inl h1
    · exact Or.inr (Classical.byContradiction fun h2 =>
        this ⟨List.mem_flatMap.2 ⟨f, hf, hi⟩, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩⟩)
  · exact Classical.byContradiction fun hc => hBV (Or.inl hc)
  · exact Classical.byContradiction fun hc => hBV (Or.inr hc)

/-- What an admitted meta-commit did. -/
theorem metaCommit_ok {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∃ ws, applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 = .ok ws ∧ σ' = ⟨ws.F, ws.alloc⟩ ∧
      M = ops.flatMap MetaOp.mints ∧
      (∀ e ∈ ws.newGuards, L.eval e.2 (idS ws.F) (metaParams p) = true) ∧
      admissibleM σ.alloc ops = true := by
  unfold metaCommit at h
  split at h
  · cases h
  rename_i hadm
  split at h
  · cases h
  rename_i ws hws
  split at h
  · cases h
  rename_i hf
  injection h with hσ hM
  refine ⟨ws, hws, hσ.symm, hM.symm, fun e he => ?_, by simpa using hadm⟩
  have hn : installFails L p ws = [] := Classical.byContradiction hf
  unfold installFails at hn
  rw [dedup_eq_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hn
  simpa using hn e he

/-- Induction principle for the op sequence of a meta-commit. -/
theorem applyOps_induct {L : Logic Fm Qm} {p : Nat} {P : WS Fm Qm → Prop}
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

end Quintessence.C42
