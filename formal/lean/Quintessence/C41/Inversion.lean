import Quintessence.C41.Core

/-!
# Inversion lemmas for Model-C4.1's `invoke` and `metaCommit`

Status: **Machine-checked** helper lemmas.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C41

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem mem_dedup {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | b :: l => by
    unfold dedup
    split
    · rename_i h; rw [mem_dedup]; constructor
      · intro h'; exact List.mem_cons_of_mem _ h'
      · intro h'; rcases List.mem_cons.1 h' with rfl | h'; exact h; exact h'
    · simp [mem_dedup]

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => by simp [dedup]
  | b :: l => by
    unfold dedup
    split
    · exact nodup_dedup l
    · rename_i h
      exact List.nodup_cons.2 ⟨fun h' => h (mem_dedup.1 h'), nodup_dedup l⟩

theorem dedup_eq_nil {α : Type} [DecidableEq α] {l : List α} : dedup l = [] ↔ l = [] := by
  constructor
  · intro h; apply List.eq_nil_iff_forall_not_mem.2; intro a ha
    have := mem_dedup.2 ha; rw [h] at this; simp at this
  · intro h; subst h; rfl

theorem mem_applyΔ {F del ins : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ applyΔ F del ins ↔ (f ∈ F ∧ f ∉ del) ∨ f ∈ ins := by
  simp only [applyΔ, List.mem_append, List.mem_filter, mem_dedup, Bool.or_eq_true,
    decide_eq_true_eq]
  by_cases h1 : f ∈ F <;> by_cases h2 : f ∈ del <;> by_cases h3 : f ∈ ins <;> simp [h1, h2, h3]

theorem pickMin_mem {α : Type} : ∀ {l : List (Nat × α)} {x}, pickMin l = some x → x ∈ l
  | [], _, h => by simp [pickMin] at h
  | a :: l, x, h => by
    simp only [pickMin] at h
    split at h
    · cases h; simp
    · rename_i y hy
      split at h
      · cases h; exact List.mem_cons_of_mem _ (pickMin_mem hy)
      · cases h; simp

theorem pickMin_none {α : Type} : ∀ {l : List (Nat × α)}, pickMin l = none ↔ l = []
  | [] => by simp [pickMin]
  | a :: l => by
    simp only [pickMin]
    constructor
    · intro h; split at h
      · cases h
      · split at h <;> cases h
    · intro h; cases h

theorem pickMin_le {α : Type} : ∀ {l : List (Nat × α)} {x}, pickMin l = some x → ∀ y ∈ l, x.1 ≤ y.1
  | [], _, h => by simp [pickMin] at h
  | a :: l, x, h => by
    simp only [pickMin] at h
    intro y hy
    split at h
    · rename_i hn; cases h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Nat.le_refl _
      · rw [pickMin_none] at hn; subst hn; simp at hy
    · rename_i z hz
      have ih := pickMin_le hz
      split at h
      · rename_i hlt; cases h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.le_of_lt hlt
        · exact ih y hy
      · rename_i hlt; cases h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_of_not_lt hlt) (ih y hy)

theorem checkGuards_none {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o : Nat}
    (h : checkGuards L F F' dm dp p o = none) : ∀ f ∈ F, guardStep L F F' dm dp p o f = none := by
  unfold checkGuards at h
  have : pickMin (F.filterMap (guardStep L F F' dm dp p o)) = none := by
    cases hp : pickMin (F.filterMap (guardStep L F F' dm dp p o)) with
    | none => rfl
    | some x => rw [hp] at h; cases h
  rw [pickMin_none, List.filterMap_eq_nil_iff] at this
  exact this

theorem checkGuards_some {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o : Nat}
    {r : Res Fm Qm} (h : checkGuards L F F' dm dp p o = some r) :
    ∃ c q g n code, Fact.guard c q g n code ∈ F ∧ (r = .budget c ∨ r = .violation c) := by
  unfold checkGuards at h
  cases hp : pickMin (F.filterMap (guardStep L F F' dm dp p o)) with
  | none => rw [hp] at h; cases h
  | some x =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := pickMin_mem hp
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
    cases f with
    | guard c q g n code =>
      refine ⟨c, q, g, n, code, hf, ?_⟩
      simp only [guardStep] at he
      split at he
      · split at he
        · cases he; exact Or.inl h.symm
        · split at he
          · cases he
          · cases he; exact Or.inr h.symm
      · cases he
    | _ => simp [guardStep] at he

/-- What an admitted invocation did (FS-7 steps 1–10). -/
structure InvokeOK (L : Logic Fm Qm) (σ σ' : State Fm Qm) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zs : List Nat) (code : Code Fm Qm) (del ins : List (Fact Fm Qm)) :
    Prop where
  hop : findOp σ.F o = some code
  hshape : wellShaped code args w = true
  hF : σ'.F = applyΔ σ.F del ins
  halloc : σ'.alloc = σ.alloc ++ zs
  hfresh : fresh σ.alloc zs = true
  hdel : ∀ f ∈ del, f.isUser = true ∧ f.head ∈ code.Dl.map Prod.fst
  hins : ∀ f ∈ ins, f.isUser = true ∧ f.head ∈ code.In.map Prod.fst
  hsealed : ∀ f ∈ σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F)),
    sealedBy σ.F f.head o = true
  hdead : ∀ f ∈ σ'.F.filter (fun f => decide (f ∉ σ.F)), ∀ i ∈ Fact.vals f,
    i ∈ liveRd code.Rd σ.F ∨ i ∈ zs
  hguards : checkGuards L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
    (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o = none

theorem invoke_ok {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    ∃ code del ins, InvokeOK L σ σ' p o args w (Z.map (fun e => e.2.2)) code del ins := by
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
  have hmint' : fresh σ.alloc ((mintReqs L code.N (progS σ.F code.Rd) ⟨args, w, [], .prin p, none⟩).map
      (fun e => (e.1, e.2, zf e)) |>.map (fun e => e.2.2)) = true := by
    revert hmint; cases fresh _ _ <;> simp
  split at h
  · cases h
  rename_i hseal
  split at h
  · cases h
  rename_i hdead
  split at h
  · rename_i r hr
    obtain ⟨_, _, _, _, _, _, hr'⟩ := checkGuards_some hr
    rcases hr' with rfl | rfl <;> cases h
  rename_i hg
  injection h with hσ hZ _
  subst hσ hZ
  refine ⟨code, _, _, hop, ?_, rfl, rfl, hmint', ?_, ?_, ?_, ?_, hg⟩
  · simpa using hsh
  · intro f hf
    simp only [List.mem_flatMap, List.mem_map] at hf
    obtain ⟨e, he, _, _, rfl⟩ := hf
    exact ⟨rfl, List.mem_map_of_mem he⟩
  · intro f hf
    simp only [List.mem_flatMap, List.mem_map] at hf
    obtain ⟨e, he, _, _, rfl⟩ := hf
    exact ⟨rfl, List.mem_map_of_mem he⟩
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
  have := List.find?_eq_none.1 hf e he
  simpa using this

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

end Quintessence.C41
