import Quintessence.C4.Core

/-!
# Inversion lemmas for `invoke` and `metaCommit`

Status: **Machine-checked** helper lemmas (no new definitions).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C4

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem mem_applyΔ {F del ins : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ applyΔ F del ins ↔ (f ∈ F ∧ f ∉ del) ∨ f ∈ ins := by
  simp only [applyΔ, List.mem_append, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h1 : f ∈ F <;> by_cases h2 : f ∈ del <;> by_cases h3 : f ∈ ins <;> simp [h1, h2, h3]

theorem checkGuards_some {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o : Nat}
    {r : Res Fm Qm} (h : checkGuards L F F' dm dp p o = some r) :
    ∃ c q g code, Fact.guard c q g code ∈ F ∧ (r = .budget c ∨ r = .violation c) := by
  obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some h
  cases f with
  | guard c q g code =>
    refine ⟨c, q, g, code, hf, ?_⟩
    simp only [guardStep] at he
    split at he
    · split at he
      · cases he; exact Or.inl rfl
      · split at he
        · cases he
        · cases he; exact Or.inr rfl
    · cases he
  | _ => simp [guardStep] at he

/-- What an admitted invocation did (FS-7 steps 1–9). -/
structure InvokeOK (C : Core Fm Qm) (σ σ' : State Fm Qm) (p o : Nat) (zs : List Nat)
    (code : Code Fm Qm) (del ins : List (Fact Fm Qm)) : Prop where
  hop : findOp σ.F o = some code
  hF : σ'.F = applyΔ σ.F del ins
  halloc : σ'.alloc = σ.alloc ++ zs
  hfresh : fresh σ.alloc zs = true
  huser : ∀ f ∈ del ++ ins, f.isUser = true
  hsealed : ∀ f ∈ σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F)),
    sealedBy σ.F f.head o = true
  hdead : ∀ f ∈ σ'.F.filter (fun f => decide (f ∉ σ.F)), ∀ i ∈ Fact.idents C.L f,
    i ∈ live C.L σ.F ∨ i ∈ zs
  hguards : checkGuards C.L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
    (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o = none

theorem invoke_ok {C : Core Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zs : List Nat} {outs : List (List (List Val))}
    (h : invoke C σ p o args w zs = .ok σ' outs) :
    ∃ code del ins, InvokeOK C σ σ' p o zs code del ins := by
  unfold invoke at h
  split at h
  next => cases h
  next code hop =>
  split at h
  next => cases h
  split at h
  next => cases h
  dsimp only at h
  split at h
  next => cases h
  split at h
  next => cases h
  next hmint =>
  have hmint' : fresh σ.alloc zs = true := by
    revert hmint; cases fresh σ.alloc zs <;> simp
  split at h
  next => cases h
  next hseal =>
  split at h
  next => cases h
  next hdead =>
  split at h
  next r hr =>
    obtain ⟨_, _, _, _, _, hr'⟩ := checkGuards_some hr
    rcases hr' with rfl | rfl <;> cases h
  next hg =>
  injection h with hσ
  subst hσ
  refine ⟨code, _, _, hop, rfl, rfl, ?_, ?_, ?_, ?_, hg⟩
  · exact hmint'
  · intro f hf
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hf
    rcases hf with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  · intro f hf
    have := List.find?_eq_none.1 hseal f hf
    simpa using this
  · intro f hf i hi
    have := List.find?_eq_none.1 hdead i (List.mem_flatMap.2 ⟨f, hf, hi⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Decidable.not_not] at this
    by_cases hl : i ∈ live C.L σ.F
    · exact Or.inl hl
    · exact Or.inr (this hl)

/-- What an admitted meta-commit did. -/
theorem metaCommit_ok {C : Core Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    (h : metaCommit C σ p ops = .ok σ') :
    ∃ ws, applyOps C p ⟨σ.F, σ.alloc, [], []⟩ ops 0 = some ws ∧ σ' = ⟨ws.F, ws.alloc⟩ ∧
      ∀ c ∈ ws.newGuards, C.L.eval c (idS ws.F) (metaParams p) = true := by
  unfold metaCommit at h
  try dsimp only at h
  split at h
  · cases h
  rename_i ws hws
  try dsimp only at h
  split at h
  · cases h
  rename_i hf
  injection h with hσ
  refine ⟨ws, hws, hσ.symm, fun c hc => ?_⟩
  have := List.find?_eq_none.1 hf c hc
  simpa using this

/-- Induction principle for the op sequence of a meta-commit. -/
theorem applyOps_induct {C : Core Fm Qm} {p : Nat} {P : WS Fm Qm → Prop}
    {R : WS Fm Qm → WS Fm Qm → Prop}
    (hrefl : ∀ ws, R ws ws) (htrans : ∀ a b c, R a b → R b c → R a c)
    (hstep : ∀ ws op ws', P ws → applyOp C p ws op = some ws' → P ws' ∧ R ws ws') :
    ∀ ops ws i ws', P ws → applyOps C p ws ops i = some ws' → P ws' ∧ R ws ws' := by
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

end Quintessence.C4
