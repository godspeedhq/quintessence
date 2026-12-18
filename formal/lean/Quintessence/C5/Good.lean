import Quintessence.C5.Perm

/-!
# RC-13: FS-8 core invariants on C-5's machine (`Good`), preserved by every step

Status: **Machine-checked** (phase 6), for **every** C-5 logic (`Logic5`), every principal and
every allocator choice. Spec: `foundations/candidates/C-5.4.md` FS-8 (unchanged from C-4.12), FS-6,
FS-7 (Δ4), §3.3 RC-13. **Port** of C-4.12's `C43/Inversion.lean`, `C43/Invariants.lean`,
`C43/Preservation.lean` to C-5's `Fact`/`Code`/`invoke`/`metaCommitP` (namespace `C5.G`; the
proofs are C-4.12's, re-checked on C-5's definitions).

`G.Good` bundles Inv-META, Inv-ID, Inv-ENT, Inv-UNIQ across the four defining forms, **Inv-CONSENT**
with `scope ⊆ H` (MC-T8′(a)), Inv-GPG and the facts needed for Inv-TYPE; `G.good_reachable`:
every reachable C-5 state is `Good`. Also `G.MetaInv_reachable`, `G.typed_reachable` (Inv-TYPE,
given `QSound`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C5

/-- The subject of a defining fact (FS-2.4/FS-2.5). -/
def Fact.subj {Fm Qm : Type} : Fact Fm Qm → Option Nat
  | .rel r .. => some r
  | .op o .. => some o
  | .guard c .. => some c
  | .grant g .. => some g
  | _ => none

namespace G

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq Mode Kind GrantP SELF REL OP SEAL GUARD GRANT
  NAME genesisIds isMetaHead storable mem_dedup nodup_dedup PH dedup_eq_nil uniq?_mem uniq?_of_unique)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem fresh_iff {alloc zs : List Nat} :
    fresh alloc zs = true ↔ zs.Nodup ∧ ∀ z ∈ zs, z ∉ alloc := by
  simp [fresh, List.all_eq_true]

/-- **C-0-ADM `admissible_iff`.** -/
theorem admissible_iff {L : Logic5 Fm Qm} {σ : State Fm Qm} {ls zs : List Nat} :
    admissible L σ ls zs = true ↔ zs.Nodup ∧ ∀ z ∈ zs, z ∉ σ.alloc ∧ z ∉ live L σ.F ∧ z ∉ ls := by
  unfold admissible; rw [fresh_iff]
  simp only [List.mem_append, not_or, and_assoc]

theorem admissible_fresh {L : Logic5 Fm Qm} {σ : State Fm Qm} {ls zs : List Nat}
    (h : admissible L σ ls zs = true) : fresh σ.alloc zs = true :=
  fresh_iff.2 ⟨(admissible_iff.1 h).1, fun z hz => ((admissible_iff.1 h).2 z hz).1⟩

theorem mem_applyΔ {F del ins : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ applyΔ F del ins ↔ (f ∈ F ∧ f ∉ del) ∨ f ∈ ins := by
  unfold applyΔ
  simp only [List.mem_append, List.mem_filter, mem_dedup, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h1 : f ∈ F <;> by_cases h2 : f ∈ ins <;> simp [h1, h2]

theorem mem_deltaFacts {L : Logic5 Fm Qm} {code : Code Fm Qm} {E : List (Nat × Qm)} {S : Struct}
    {P : Params} {f : Fact Fm Qm} :
    f ∈ deltaFacts L code E S P ↔
      ∃ e ∈ E, e.1 ∈ code.W ∧ e.1 ∈ code.Rd ∧ ∃ vs ∈ L.evalQ e.2 S P, f = .user e.1 vs := by
  unfold deltaFacts
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, hw, hr⟩, vs, hvs, rfl⟩; exact ⟨e, he, hw, hr, vs, hvs, rfl⟩
  · rintro ⟨e, he, hw, hr, vs, hvs, rfl⟩; exact ⟨e, ⟨he, hw, hr⟩, vs, hvs, rfl⟩

theorem mem_trig {L : Logic5 Fm Qm} {F dm dp : List (Fact Fm Qm)} {x : Nat × Nat × Fm} :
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
structure InvokeOK (L : Logic5 Fm Qm) (σ σ' : State Fm Qm) (p o : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (Z : List (Nat × List Val × Nat)) (code : Code Fm Qm)
    (del ins : List (Fact Fm Qm)) : Prop where
  hop : findOp σ.F o = some code
  hshape : wellShaped code args w = true
  hF : σ'.F = applyΔ σ.F del ins
  halloc : σ'.alloc = σ.alloc ++ Z.map (fun e => e.2.2)
  hfresh : fresh σ.alloc (Z.map (fun e => e.2.2)) = true
  hadm : admissible L σ (litsI o args w) (Z.map (fun e => e.2.2)) = true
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

theorem InvokeOK.del_user {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o args w Z code del ins}
    (h : InvokeOK L σ σ' p o args w Z code del ins) :
    ∀ f ∈ del, f.isUser = true ∧ f.head ∈ code.W ∧ f.head ∈ code.Rd := by
  intro f hf; rw [h.hdel, mem_deltaFacts] at hf
  obtain ⟨e, _, hw, hr, vs, _, rfl⟩ := hf; exact ⟨rfl, hw, hr⟩

theorem InvokeOK.ins_user {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o args w Z code del ins}
    (h : InvokeOK L σ σ' p o args w Z code del ins) :
    ∀ f ∈ ins, f.isUser = true ∧ f.head ∈ code.W ∧ f.head ∈ code.Rd := by
  intro f hf; rw [h.hins, mem_deltaFacts] at hf
  obtain ⟨e, _, hw, hr, vs, _, rfl⟩ := hf; exact ⟨rfl, hw, hr⟩

theorem invoke_ok {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List AVal}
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
  refine ⟨code, _, _, ⟨hop, by simpa using hsh, rfl, rfl, admissible_fresh (by simpa using hmint),
    by simpa using hmint, rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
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
theorem metaCommit_ok {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∃ ws, applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 = .ok ws ∧ σ' = ⟨ws.F, ws.alloc⟩ ∧
      M = ops.flatMap MetaOp.mints ∧
      (∀ e ∈ ws.newGuards, Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F →
        L.eval e.2.2 (idS ws.F) (metaParams p) = true) ∧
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
  refine ⟨ws, hws, hσ.symm, hM.symm, fun e he hmem => ?_, by simpa using hadm⟩
  have hn : installFails L p ws = [] := Classical.byContradiction fun h' => hf ((installIdx_ne_nil_iff hws).2 h')
  unfold installFails at hn
  rw [dedup_eq_nil, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hn
  have := hn e he
  simp only [hmem, decide_true, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at this
  simpa using this

/-! ## Placeholder resolution (C-6-PH) -/

theorem resolveOne_mints' {L : Logic5 Fm Qm} {prev : List (List Nat)} {mine : List Nat} {op : MetaOpP Fm Qm}
    {op' : MetaOp Fm Qm} (h : resolveOne L prev mine op = some op') (hl : mine.length = op.nMints) :
    op'.mints = mine := by
  cases op with
  | register sorts mode => simp only [resolveOne, Option.some.injEq] at h; subst h; rfl
  | installOp code =>
    simp only [resolveOne] at h; split at h
    · cases h; rfl
    · cases h
  | installGuard code g =>
    simp only [resolveOne] at h; split at h
    · obtain ⟨g', _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h
  | grant b H kind b0 b1 rev =>
    simp only [resolveOne] at h; split at h
    · obtain ⟨g', _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h
  | «seal» r o =>
    simp only [MetaOpP.nMints, List.length_eq_zero_iff] at hl; subst hl
    simp only [resolveOne, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | «unseal» r o =>
    simp only [MetaOpP.nMints, List.length_eq_zero_iff] at hl; subst hl
    simp only [resolveOne, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | removeGuard c =>
    simp only [MetaOpP.nMints, List.length_eq_zero_iff] at hl; subst hl
    simp only [resolveOne] at h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | revoke g =>
    simp only [MetaOpP.nMints, List.length_eq_zero_iff] at hl; subst hl
    simp only [resolveOne] at h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | name s r =>
    simp only [MetaOpP.nMints, List.length_eq_zero_iff] at hl; subst hl
    simp only [resolveOne] at h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  | unname s =>
    simp only [MetaOpP.nMints, List.length_eq_zero_iff] at hl; subst hl
    simp only [resolveOne, Option.some.injEq] at h; subst h; rfl
  | installOpS code sub =>
    simp only [resolveOne] at h; split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h
  | installGuardS code sub g =>
    simp only [resolveOne] at h; split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h

theorem resolveGo_mints {L : Logic5 Fm Qm} : ∀ (ops : List (MetaOpP Fm Qm)) (prev : List (List Nat)) (i : Nat)
    (M : List Nat) (ops' : List (MetaOp Fm Qm)), resolveGo L prev i ops M = .ok ops' →
    M.length = (ops.map MetaOpP.nMints).sum → ops'.flatMap MetaOp.mints = M := by
  intro ops
  induction ops with
  | nil =>
    intro prev i M ops' h hl
    simp only [resolveGo, Except.ok.injEq] at h; subst h
    simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hl; subst hl; rfl
  | cons op ops ih =>
    intro prev i M ops' h hl
    simp only [resolveGo] at h
    split at h
    · cases h
    · rename_i op' hop
      split at h
      · rename_i l hl'
        cases h
        simp only [List.map_cons, List.sum_cons] at hl
        have h1 : (M.take op.nMints).length = op.nMints := by simp [List.length_take]; omega
        rw [List.flatMap_cons, resolveOne_mints' hop h1,
          ih _ _ _ _ hl' (by simp [List.length_drop]; omega), List.take_append_drop]
      · cases h

/-- Resolution preserves the mint list: the resolved batch mints exactly `M`, in
operation order (given the syntactic length). -/
theorem resolveP_mints {L : Logic5 Fm Qm} {ops : List (MetaOpP Fm Qm)} {M : List Nat} {ops' : List (MetaOp Fm Qm)}
    (h : resolveP L ops M = .ok ops') (hl : M.length = (ops.map MetaOpP.nMints).sum) :
    ops'.flatMap MetaOp.mints = M :=
  resolveGo_mints ops [] 0 M ops' h hl

theorem admissibleMP_iff {L : Logic5 Fm Qm} {σ : State Fm Qm} {ops : List (MetaOpP Fm Qm)} {M : List Nat} :
    admissibleMP L σ ops M = true ↔ (M.Nodup ∧ ∀ z ∈ M, z ∉ σ.alloc ∧ z ∉ live L σ.F ∧ z ∉ litsP L ops) ∧
      M.length = (ops.map MetaOpP.nMints).sum := by
  unfold admissibleMP; rw [Bool.and_eq_true, admissible_iff, decide_eq_true_eq]

/-- What an admitted meta-commit (as written) did: placeholders resolved, the
resolved batch admitted, minting exactly `M`. -/
theorem metaCommitP_ok {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOpP Fm Qm)}
    {M M' : List Nat} (h : metaCommitP L σ p ops M = .ok σ' M') :
    ∃ ops', resolveP L ops M = .ok ops' ∧ metaCommit L σ p ops' = .ok σ' M' ∧ M' = M ∧
      admissibleMP L σ ops M = true := by
  unfold metaCommitP at h
  split at h
  · cases h
  rename_i hadm
  split at h
  · cases h
  rename_i ops' hres
  have hadm' : admissibleMP L σ ops M = true := by simpa using hadm
  refine ⟨ops', hres, h, ?_, hadm'⟩
  unfold metaCommit at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  injection h with _ hM
  rw [← hM]; exact resolveP_mints hres (admissibleMP_iff.1 hadm').2

theorem applyOp_alloc {L : Logic5 Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ws'.alloc = ws.alloc ++ op.mints := by
  cases op <;> simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [MetaOp.mints] <;>
    (try split at h) <;> (try cases h) <;> simp_all

theorem applyOps_alloc {L : Logic5 Fm Qm} {p : Nat} : ∀ {ops : List (MetaOp Fm Qm)} {ws ws' : WS Fm Qm} {i : Nat},
    applyOps L p ws ops i = .ok ws' → ws'.alloc = ws.alloc ++ ops.flatMap MetaOp.mints
  | [], ws, ws', i, h => by simp only [applyOps, Except.ok.injEq] at h; subst h; simp
  | op :: ops, ws, ws', i, h => by
    simp only [applyOps] at h
    split at h
    · rename_i ws1 h1
      rw [applyOps_alloc h, applyOp_alloc h1, List.flatMap_cons, List.append_assoc]
    · cases h

/-- Induction principle for the op sequence of a meta-commit. -/
theorem applyOps_induct {L : Logic5 Fm Qm} {p : Nat} {P : WS Fm Qm → Prop}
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



/-! ## Inv-UNIQ and the unique-or-undefined lookups -/

/-- **Inv-UNIQ**: "For every Ident `i`, at most one fact in `F` has the form
`REL(i, …)`, `OP(i, …)`, `GUARD(i, …)` or `GRANT(i, …)` (across all four
forms)." -/
def Uniq (F : List (Fact Fm Qm)) : Prop :=
  ∀ f ∈ F, ∀ f' ∈ F, ∀ i, f.subj = some i → f'.subj = some i → f = f'

theorem Uniq.of_sub {F F' : List (Fact Fm Qm)} (h : Uniq F) (hs : ∀ f ∈ F', f ∈ F) : Uniq F' :=
  fun f hf f' hf' i h1 h2 => h f (hs f hf) f' (hs f' hf') i h1 h2

theorem relOf_mem {F : List (Fact Fm Qm)} {r : Nat} {x : Nat × Mode × List Srt}
    (h : relOf F r = some x) : Fact.rel r x.1 x.2.1 x.2.2 ∈ F := by
  have hm := uniq?_mem h
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
  cases f with
  | rel r' p m s =>
    simp only at he; split at he
    · cases he; rename_i e; subst e; exact hf
    · cases he
  | _ => simp at he

theorem relOf_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {r p : Nat} {m : Mode} {s : List Srt} :
    relOf F r = some (p, m, s) ↔ Fact.rel r p m s ∈ F := by
  refine ⟨fun h => relOf_mem h, fun h => ?_⟩
  apply uniq?_of_unique
  · exact List.mem_filterMap.2 ⟨_, h, by simp⟩
  · intro y hy
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hy
    cases f with
    | rel r' p' m' s' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e
        have := hU _ hf _ h r' rfl rfl
        cases this; rfl
      · cases he
    | _ => simp at he

theorem relOf_none {F : List (Fact Fm Qm)} (hU : Uniq F) {r : Nat} :
    relOf F r = none ↔ ∀ p m s, Fact.rel r p m s ∉ F := by
  constructor
  · intro h p m s hm; rw [(relOf_iff hU).2 hm] at h; cases h
  · intro h
    cases e : relOf F r with
    | none => rfl
    | some x => exact absurd (relOf_mem e) (h _ _ _)

theorem opOf_mem {F : List (Fact Fm Qm)} {o : Nat} {x : Nat × Code Fm Qm}
    (h : opOf F o = some x) : Fact.op o x.1 x.2 ∈ F := by
  have hm := uniq?_mem h
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
  cases f with
  | op o' p c =>
    simp only at he; split at he
    · cases he; rename_i e; subst e; exact hf
    · cases he
  | _ => simp at he

theorem opOf_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {o p : Nat} {c : Code Fm Qm} :
    opOf F o = some (p, c) ↔ Fact.op o p c ∈ F := by
  refine ⟨fun h => opOf_mem h, fun h => ?_⟩
  apply uniq?_of_unique
  · exact List.mem_filterMap.2 ⟨_, h, by simp⟩
  · intro y hy
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hy
    cases f with
    | op o' p' c' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e
        have := hU _ hf _ h o' rfl rfl
        cases this; rfl
      · cases he
    | _ => simp at he

theorem guardOf_mem {F : List (Fact Fm Qm)} {c : Nat} {x : Nat × Nat × Fm}
    (h : guardOf F c = some x) : Fact.guard c x.1 x.2.1 x.2.2 ∈ F := by
  have hm := uniq?_mem h
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
  cases f with
  | guard c' p g κ =>
    simp only at he; split at he
    · cases he; rename_i e; subst e; exact hf
    · cases he
  | _ => simp at he

theorem guardOf_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {c q g : Nat} {κ : Fm} :
    guardOf F c = some (q, g, κ) ↔ Fact.guard c q g κ ∈ F := by
  refine ⟨fun h => guardOf_mem h, fun h => ?_⟩
  apply uniq?_of_unique
  · exact List.mem_filterMap.2 ⟨_, h, by simp⟩
  · intro y hy
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hy
    cases f with
    | guard c' q' g' κ' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e
        have := hU _ hf _ h c' rfl rfl
        cases this; rfl
      · cases he
    | _ => simp at he

theorem grantOf_mem {F : List (Fact Fm Qm)} {g : Nat} {x : GrantP}
    (h : grantOf F g = some x) : Fact.grant g x.a x.b x.H x.kind x.b0 x.b1 x.rev ∈ F := by
  have hm := uniq?_mem h
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
  cases f with
  | grant g' a b H k b0 b1 rev =>
    simp only at he; split at he
    · cases he; rename_i e; subst e; exact hf
    · cases he
  | _ => simp at he

theorem grantOf_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {g a b : Nat} {H : List Nat} {k : Kind}
    {b0 b1 : Nat} {rev : Bool} :
    grantOf F g = some ⟨a, b, H, k, b0, b1, rev⟩ ↔ Fact.grant g a b H k b0 b1 rev ∈ F := by
  refine ⟨fun h => grantOf_mem h, fun h => ?_⟩
  apply uniq?_of_unique
  · exact List.mem_filterMap.2 ⟨_, h, by simp⟩
  · intro y hy
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hy
    cases f with
    | grant g' a' b' H' k' b0' b1' rev' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e
        have := hU _ hf _ h g' rfl rfl
        cases this; rfl
      · cases he
    | _ => simp at he

theorem grantOf_some_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {g : Nat} {x : GrantP} :
    grantOf F g = some x ↔ Fact.grant g x.a x.b x.H x.kind x.b0 x.b1 x.rev ∈ F := by
  cases x; exact grantOf_iff hU

theorem owns_mem {F : List (Fact Fm Qm)} {p r : Nat} (h : owns F p r = true) :
    ∃ m s, Fact.rel r p m s ∈ F := by
  unfold owns at h
  split at h
  · rename_i x hx
    simp only [decide_eq_true_eq] at h; subst h
    exact ⟨_, _, relOf_mem hx⟩
  · cases h

theorem owns_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {p r : Nat} :
    owns F p r = true ↔ ∃ m s, Fact.rel r p m s ∈ F := by
  refine ⟨owns_mem, fun ⟨m, s, h⟩ => ?_⟩
  unfold owns; rw [(relOf_iff hU).2 h]; simp

theorem hasMode_mem {F : List (Fact Fm Qm)} {r : Nat} {m : Mode} (h : hasMode F r m = true) :
    ∃ p s, Fact.rel r p m s ∈ F := by
  unfold hasMode at h
  split at h
  · rename_i x hx
    simp only [decide_eq_true_eq] at h; subst h
    exact ⟨_, _, relOf_mem hx⟩
  · cases h

theorem hasMode_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {r : Nat} {m : Mode} :
    hasMode F r m = true ↔ ∃ p s, Fact.rel r p m s ∈ F := by
  refine ⟨hasMode_mem, fun ⟨p, s, h⟩ => ?_⟩
  unfold hasMode; rw [(relOf_iff hU).2 h]; simp

theorem registered_mem {F : List (Fact Fm Qm)} {r : Nat} (h : registered F r = true) :
    ∃ p m s, Fact.rel r p m s ∈ F := by
  unfold registered at h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact ⟨_, _, _, relOf_mem hx⟩

theorem registered_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {r : Nat} :
    registered F r = true ↔ ∃ p m s, Fact.rel r p m s ∈ F := by
  refine ⟨registered_mem, fun ⟨p, m, s, h⟩ => ?_⟩
  unfold registered; rw [(relOf_iff hU).2 h]; rfl

theorem sortsOf_mem {F : List (Fact Fm Qm)} {r : Nat} {s : List Srt} (h : sortsOf F r = some s) :
    ∃ p m, Fact.rel r p m s ∈ F := by
  unfold sortsOf at h
  cases hx : relOf F r with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨_, _, relOf_mem hx⟩

theorem findOp_mem {F : List (Fact Fm Qm)} {o : Nat} {code : Code Fm Qm}
    (h : findOp F o = some code) : ∃ q, Fact.op o q code ∈ F := by
  unfold findOp at h
  cases hx : opOf F o with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨_, opOf_mem hx⟩

theorem findOp_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {o : Nat} {code : Code Fm Qm} :
    findOp F o = some code ↔ ∃ q, Fact.op o q code ∈ F := by
  refine ⟨findOp_mem, fun ⟨q, h⟩ => ?_⟩
  unfold findOp; rw [(opOf_iff hU).2 h]; rfl

theorem mem_live {L : Logic5 Fm Qm} {F : List (Fact Fm Qm)} {i : Nat} :
    i ∈ live L F ↔ ∃ f ∈ F, i ∈ Fact.idents L f := by
  simp [live, List.mem_flatMap]

theorem vals_sub_idents {L : Logic5 Fm Qm} {f : Fact Fm Qm} {i : Nat} (h : i ∈ f.vals) :
    i ∈ Fact.idents L f := by
  cases f with
  | user hh vs => exact List.mem_cons_of_mem _ h
  | _ => simp [Fact.vals] at h

theorem subj_mem_idents {L : Logic5 Fm Qm} {f : Fact Fm Qm} {i : Nat} (h : f.subj = some i) :
    i ∈ Fact.idents L f := by
  cases f <;> simp [Fact.subj] at h <;> subst h <;> simp [Fact.idents]

theorem mem_liveRd {X : List Nat} {F : List (Fact Fm Qm)} {i : Nat} :
    i ∈ liveRd X F ↔ i ∈ X ∨ ∃ f ∈ F, f.isUser = true ∧ f.head ∈ X ∧ i ∈ f.vals := by
  simp [liveRd, List.mem_flatMap, List.mem_filter, and_assoc]

theorem H1_true {L : Logic5 Fm Qm} {F : List (Fact Fm Qm)} {ids minted : List Nat}
    (h : H1 L F ids minted = true) : ∀ i ∈ ids, i ∈ live L F ∨ i ∈ minted ∨ i ∈ genesisIds := by
  simp only [H1, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem live_of_rel {L : Logic5 Fm Qm} {F : List (Fact Fm Qm)} {r q m s}
    (h : Fact.rel r q m s ∈ F) : r ∈ live L F :=
  mem_live.2 ⟨_, h, by simp [Fact.idents]⟩

/-! ## The bundled invariant -/

/-- FS-8 core invariants (all but the step properties). -/
structure Good (L : Logic5 Fm Qm) (F : List (Fact Fm Qm)) (alloc : List Nat) : Prop where
  gen : ∀ i ∈ genesisIds, i ∈ alloc
  /-- every object Ident is allocated and not genesis (Inv-META: "Every registered
  head is in `Alloc`"; no principal owns a meta head) -/
  subjA : ∀ f ∈ F, ∀ i, f.subj = some i → i ∈ alloc ∧ i ∉ genesisIds
  /-- Inv-UNIQ -/
  uniq : Uniq F
  sealR : ∀ r o, Fact.seal r o ∈ F → ∃ q m s, Fact.rel r q m s ∈ F
  userR : ∀ f ∈ F, f.isUser = true → ∃ q m s, Fact.rel f.head q m s ∈ F
  opM : ∀ o q code, Fact.op o q code ∈ F → ∀ h ∈ code.W ++ code.Rd, isMetaHead h = false
  opR : ∀ o q code, Fact.op o q code ∈ F → ∀ h ∈ code.Rd, ∃ q m s, Fact.rel h q m s ∈ F
  /-- FS-5.2(5) persists: output sorts of every `D_h`/`I_h` equal `sorts(h)` -/
  opS : ∀ o q code, Fact.op o q code ∈ F → ∀ e ∈ code.Dl ++ code.In,
    ∃ q m s, Fact.rel e.1 q m s ∈ F ∧ L.outSorts code.Asig e.2 = some s
  guardM : ∀ c q g code, Fact.guard c q g code ∈ F → ∀ h ∈ scope L code, isMetaHead h = false
  /-- **Inv-CONSENT** (MC-T8′(a)): "if `g = self`, then `q` owns every head in
  `scope(c)`; otherwise `GRANT[g] = GRANT(g, a, q, H, …)` is defined and
  `scope(c) ⊆ H`". -/
  consent : ∀ c q g code, Fact.guard c q g code ∈ F →
    (g = SELF ∧ ∀ h ∈ scope L code, ∃ m s, Fact.rel h q m s ∈ F) ∨
    (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ F ∧ ∀ h ∈ scope L code, h ∈ H)
  liveA : ∀ i ∈ live L F, i ∈ alloc
  /-- **Inv-ENT** (state form) -/
  ent : ∀ f ∈ F, f.isUser = true → ∀ v ∈ f.vals,
    (∃ q m s, Fact.rel v q m s ∈ F) ∨ (v ∉ genesisIds ∧ ∀ f' ∈ F, f'.subj ≠ some v)
  /-- **Inv-GPG** (C-4.3): "For every `g ≠ self`, at most one fact of the form
  `GUARD(·, ·, g, ·)` is in `F`". -/
  gpg : ∀ c q g κ c' q' κ', Fact.guard c q g κ ∈ F → Fact.guard c' q' g κ' ∈ F → g ≠ SELF →
    c = c' ∧ q = q' ∧ κ = κ'

theorem good_genesis (L : Logic5 Fm Qm) : Good L ([] : List (Fact Fm Qm)) genesisIds where
  gen := fun i hi => hi
  subjA := by simp
  uniq := by simp [Uniq]
  sealR := by simp
  userR := by simp
  opM := by simp
  opR := by simp
  opS := by simp
  guardM := by simp
  consent := by simp
  liveA := by simp [live]
  ent := by simp
  gpg := by simp

theorem not_meta_of_not_gen {h : Nat} (hg : h ∉ genesisIds) : isMetaHead h = false := by
  simp only [isMetaHead, decide_eq_false_iff_not]
  intro hl
  apply hg
  simp only [genesisIds, List.mem_cons, List.not_mem_nil]
  omega

/-! ### Appending facts -/

theorem good_append {L : Logic5 Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hG : Good L F alloc) (hz : ∀ z ∈ zs, z ∉ alloc)
    (nS : ∀ f ∈ new, ∀ i, f.subj = some i → i ∈ zs)
    (nU : Uniq new)
    (n2 : ∀ r o, Fact.seal r o ∈ new → ∃ q m s, Fact.rel r q m s ∈ F)
    (n3 : ∀ f ∈ new, f.isUser = false)
    (n4 : ∀ o q code, Fact.op o q code ∈ new →
      (∀ h ∈ code.W ++ code.Rd, isMetaHead h = false) ∧
      (∀ h ∈ code.Rd, ∃ q m s, Fact.rel h q m s ∈ F) ∧
      (∀ e ∈ code.Dl ++ code.In, ∃ q m s, Fact.rel e.1 q m s ∈ F ∧ L.outSorts code.Asig e.2 = some s))
    (n5 : ∀ c q g code, Fact.guard c q g code ∈ new →
      (∀ h ∈ scope L code, isMetaHead h = false) ∧
      ((g = SELF ∧ ∀ h ∈ scope L code, ∃ m s, Fact.rel h q m s ∈ F) ∨
       (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ F ∧ ∀ h ∈ scope L code, h ∈ H)))
    (n7 : ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ alloc ++ zs)
    (n8 : ∀ c q g κ, Fact.guard c q g κ ∈ new → g ≠ SELF →
      (∀ c' q' κ', Fact.guard c' q' g κ' ∉ F) ∧
      ∀ c' q' κ', Fact.guard c' q' g κ' ∈ new → c = c' ∧ q = q' ∧ κ = κ') :
    Good L (F ++ new) (alloc ++ zs) := by
  have sub : ∀ f ∈ F, f ∈ F ++ new := fun _ h => List.mem_append_left _ h
  have zsNG : ∀ z ∈ zs, z ∉ genesisIds := fun z hz' hg => hz z hz' (hG.gen z hg)
  refine ⟨?gen, ?subjA, ?uniq, ?sealR, ?userR, ?opM, ?opR, ?opS, ?guardM, ?consent, ?liveA, ?ent, ?gpg⟩
  case gpg =>
    intro c q g κ c' q' κ' h1 h2 hg
    rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
    · exact hG.gpg c q g κ c' q' κ' h1 h2 hg
    · exact absurd h1 ((n8 c' q' g κ' h2 hg).1 c q κ)
    · exact absurd h2 ((n8 c q g κ h1 hg).1 c' q' κ')
    · exact (n8 c q g κ h1 hg).2 c' q' κ' h2
  case gen => intro i hi; exact List.mem_append_left _ (hG.gen i hi)
  case subjA =>
    intro f hf i hi
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨h1, h2⟩ := hG.subjA f hf i hi; exact ⟨List.mem_append_left _ h1, h2⟩
    · have := nS f hf i hi; exact ⟨List.mem_append_right _ this, zsNG i this⟩
  case uniq =>
    intro f hf f' hf' i h1 h2
    rcases List.mem_append.1 hf with hf | hf <;> rcases List.mem_append.1 hf' with hf' | hf'
    · exact hG.uniq f hf f' hf' i h1 h2
    · exact absurd (hG.subjA f hf i h1).1 (hz i (nS f' hf' i h2))
    · exact absurd (hG.subjA f' hf' i h2).1 (hz i (nS f hf i h1))
    · exact nU f hf f' hf' i h1 h2
  case sealR =>
    intro r o hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h⟩ := hG.sealR r o hm; exact ⟨q, m, s, sub _ h⟩
    · obtain ⟨q, m, s, h⟩ := n2 r o hm; exact ⟨q, m, s, sub _ h⟩
  case userR =>
    intro f hf hu
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨q, m, s, h⟩ := hG.userR f hf hu; exact ⟨q, m, s, sub _ h⟩
    · rw [n3 f hf] at hu; cases hu
  case opM =>
    intro o q code hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hG.opM o q code hm
    · exact (n4 o q code hm).1
  case opR =>
    intro o q code hm h hh
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h⟩ := hG.opR o q code hm h hh; exact ⟨q, m, s, sub _ h⟩
    · obtain ⟨q, m, s, h⟩ := (n4 o q code hm).2.1 h hh; exact ⟨q, m, s, sub _ h⟩
  case opS =>
    intro o q code hm e he
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h, h2⟩ := hG.opS o q code hm e he; exact ⟨q, m, s, sub _ h, h2⟩
    · obtain ⟨q, m, s, h, h2⟩ := (n4 o q code hm).2.2 e he; exact ⟨q, m, s, sub _ h, h2⟩
  case guardM =>
    intro c q g code hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hG.guardM c q g code hm
    · exact (n5 c q g code hm).1
  case consent =>
    intro c q g code hm
    have lift : ((g = SELF ∧ ∀ h ∈ scope L code, ∃ m s, Fact.rel h q m s ∈ F) ∨
        (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ F ∧ ∀ h ∈ scope L code, h ∈ H)) →
        ((g = SELF ∧ ∀ h ∈ scope L code, ∃ m s, Fact.rel h q m s ∈ F ++ new) ∨
        (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ F ++ new ∧
          ∀ h ∈ scope L code, h ∈ H)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩)
      · exact Or.inl ⟨h1, fun h hh => let ⟨m, s, e⟩ := h2 h hh; ⟨m, s, sub _ e⟩⟩
      · exact Or.inr ⟨h1, a, H, k, b0, b1, rev, sub _ h2, h3⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact lift (hG.consent c q g code hm)
    · exact lift (n5 c q g code hm).2
  case liveA =>
    intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    rcases List.mem_append.1 hf with hf | hf
    · exact List.mem_append_left _ (hG.liveA i (mem_live.2 ⟨f, hf, hi⟩))
    · exact n7 f hf i hi
  case ent =>
    intro f hf hu v hv
    rcases List.mem_append.1 hf with hf | hf
    · have hva : v ∈ alloc := hG.liveA v (mem_live.2 ⟨f, hf, vals_sub_idents hv⟩)
      rcases hG.ent f hf hu v hv with ⟨q, m, s, h⟩ | ⟨hg, ho⟩
      · exact Or.inl ⟨q, m, s, sub _ h⟩
      · refine Or.inr ⟨hg, fun f' hf' he => ?_⟩
        rcases List.mem_append.1 hf' with hf' | hf'
        · exact ho f' hf' he
        · exact hz v (nS f' hf' v he) hva
    · rw [n3 f hf] at hu; cases hu

/-! ### Filtering facts -/

theorem good_filter {L : Logic5 Fm Qm} {F : List (Fact Fm Qm)} {alloc : List Nat}
    {keep : Fact Fm Qm → Bool} (hG : Good L F alloc)
    (krel : ∀ r q m s, keep (.rel r q m s) = true)
    (kgrant : ∀ c q g code a b H k b0 b1 rev, keep (.guard c q g code) = true →
      Fact.grant g a b H k b0 b1 rev ∈ F → keep (.grant g a b H k b0 b1 rev) = true) :
    Good L (F.filter keep) alloc := by
  have memF : ∀ f, f ∈ F.filter keep ↔ f ∈ F ∧ keep f = true := fun f => List.mem_filter
  have sub : ∀ f, f ∈ F.filter keep → f ∈ F := fun f h => ((memF f).1 h).1
  have relE : ∀ r q m s, Fact.rel r q m s ∈ F.filter keep ↔ Fact.rel r q m s ∈ F := by
    intro r q m s; rw [memF]; exact ⟨fun h => h.1, fun h => ⟨h, krel r q m s⟩⟩
  refine ⟨hG.gen, ?_, hG.uniq.of_sub sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun c q g κ c' q' κ' h1 h2 hg => hG.gpg c q g κ c' q' κ' (sub _ h1) (sub _ h2) hg⟩
  · intro f hf i hi; exact hG.subjA f (sub _ hf) i hi
  · intro r o hm
    obtain ⟨q, m, s, h⟩ := hG.sealR r o (sub _ hm)
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro f hf hu
    obtain ⟨q, m, s, h⟩ := hG.userR f (sub _ hf) hu
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro o q code hm; exact hG.opM o q code (sub _ hm)
  · intro o q code hm h hh
    obtain ⟨q, m, s, h⟩ := hG.opR o q code (sub _ hm) h hh
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro o q code hm e he
    obtain ⟨q, m, s, h, h2⟩ := hG.opS o q code (sub _ hm) e he
    exact ⟨q, m, s, (relE _ _ _ _).2 h, h2⟩
  · intro c q g code hm; exact hG.guardM c q g code (sub _ hm)
  · intro c q g code hm
    obtain ⟨hm, hk⟩ := (memF _).1 hm
    rcases hG.consent c q g code hm with ⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩
    · exact Or.inl ⟨h1, fun h hh => let ⟨m, s, e⟩ := h2 h hh; ⟨m, s, (relE _ _ _ _).2 e⟩⟩
    · exact Or.inr ⟨h1, a, H, k, b0, b1, rev,
        (memF _).2 ⟨h2, kgrant c q g code a q H k b0 b1 rev hk h2⟩, h3⟩
  · intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    exact hG.liveA i (mem_live.2 ⟨f, sub _ hf, hi⟩)
  · intro f hf hu v hv
    rcases hG.ent f (sub _ hf) hu v hv with ⟨q, m, s, h⟩ | ⟨hg, ho⟩
    · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h⟩
    · exact Or.inr ⟨hg, fun f' hf' => ho f' (sub _ hf')⟩

theorem zip_fst_unique {β : Type} :
    ∀ (l1 : List Nat) (l2 : List β) {a : Nat} {x y : β}, l1.Nodup →
      (a, x) ∈ l1.zip l2 → (a, y) ∈ l1.zip l2 → x = y := by
  intro l1
  induction l1 with
  | nil => intro l2 a x y _ h; simp at h
  | cons b l1 ih =>
    intro l2 a x y hn hx hy
    cases l2 with
    | nil => simp at hx
    | cons c l2 =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hx hy
      have hn' := List.nodup_cons.1 hn
      rcases hx with ⟨rfl, rfl⟩ | hx <;> rcases hy with ⟨h1, rfl⟩ | hy
      · rfl
      · exact absurd (List.of_mem_zip hy).1 hn'.1
      · subst h1; exact absurd (List.of_mem_zip hx).1 hn'.1
      · exact ih l2 hn'.2 hx hy

/-- The live-set step property behind Inv-NORES. -/
def LiveStep (L : Logic5 Fm Qm) (F F' : List (Fact Fm Qm)) (alloc : List Nat) : Prop :=
  ∀ i ∈ live L F', i ∈ live L F ∨ i ∉ alloc ∨ i ∈ genesisIds

theorem liveStep_append {L : Logic5 Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hz : ∀ z ∈ zs, z ∉ alloc)
    (hnew : ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ live L F ∨ i ∈ zs ∨ i ∈ genesisIds) :
    LiveStep L F (F ++ new) alloc := by
  intro i hi
  obtain ⟨f, hf, hi⟩ := mem_live.1 hi
  rcases List.mem_append.1 hf with hf | hf
  · exact Or.inl (mem_live.2 ⟨f, hf, hi⟩)
  · rcases hnew f hf i hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hz i h))
    · exact Or.inr (Or.inr h)

theorem liveStep_filter {L : Logic5 Fm Qm} {F : List (Fact Fm Qm)} {alloc : List Nat}
    {keep : Fact Fm Qm → Bool} : LiveStep L F (F.filter keep) alloc := by
  intro i hi
  obtain ⟨f, hf, hi⟩ := mem_live.1 hi
  exact Or.inl (mem_live.2 ⟨f, (List.mem_filter.1 hf).1, hi⟩)

theorem n7_of {L : Logic5 Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hG : Good L F alloc)
    (hnew : ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ live L F ∨ i ∈ zs ∨ i ∈ genesisIds) :
    ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ alloc ++ zs := by
  intro f hf i hi
  rcases hnew f hf i hi with h | h | h
  · exact List.mem_append_left _ (hG.liveA i h)
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (hG.gen i h)

/-- The per-operation result. -/
def OpPost (L : Logic5 Fm Qm) (ws ws' : WS Fm Qm) : Prop :=
  Good L ws'.F ws'.alloc ∧ (∀ x ∈ ws.alloc, x ∈ ws'.alloc) ∧ LiveStep L ws.F ws'.F ws.alloc

theorem addF_eq (F : List (Fact Fm Qm)) (f : Fact Fm Qm) :
    addF F f = F ∨ addF F f = F ++ [f] := by
  unfold addF; split <;> simp



theorem subj_not_user {f : Fact Fm Qm} {i : Nat} (h : f.subj = some i) : f.isUser = false := by
  cases f <;> simp_all [Fact.subj, Fact.isUser]

/-- Unpacking FS-5.2 (only the parts the invariants use). -/
theorem codeOK_parts {L : Logic5 Fm Qm} {F : List (Fact Fm Qm)} {c : Code Fm Qm}
    (h : codeOK L F c = true) :
    (∀ x ∈ c.W, x ∈ c.Rd) ∧ (∀ x ∈ c.Rd, isMetaHead x = false ∧ registered F x = true) ∧
    refsIn (c.allRefs L) c.Rd = true ∧
    (∀ e ∈ c.Dl ++ c.In, e.1 ∈ c.W ∧ ∃ ss, sortsOf F e.1 = some ss ∧ L.outSorts c.Asig e.2 = some ss) := by
  unfold codeOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h12⟩ := h
  refine ⟨h1, h2, h3, fun e he => ?_⟩
  have := h12 e he
  revert this
  cases hs : sortsOf F e.1 with
  | none => simp
  | some ss => simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun ⟨a, b⟩ => ⟨a, ss, rfl, b⟩

/-- Unpacking MO5's authorisation. -/
theorem guardAuth_spec {L : Logic5 Fm Qm} {p : Nat} {ws : WS Fm Qm} {code : Fm} {g : Nat}
    (h : guardAuth L p ws code g = true) :
    L.cvocab code = true ∧ scope L code ≠ [] ∧ (∀ x ∈ scope L code, isMetaHead x = false) ∧
    ((g = SELF ∧ ∀ x ∈ scope L code, owns ws.F p x = true ∧
        (hasMode ws.F x .owner = true ∨ x ∈ ws.regc)) ∨
     (g ≠ SELF ∧ ∃ e, grantOf ws.F g = some e ∧ e.b = p ∧ (∀ x ∈ scope L code, x ∈ e.H) ∧
        (e.kind = .state → L.stateC code = true) ∧ guardUnder ws.F g = false)) := by
  unfold guardAuth at h
  cases hg : grantOf ws.F g with
  | none =>
    simp only [hg, Bool.and_false, Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
    exact ⟨h1, h2, h3, Or.inl ⟨h4, h5⟩⟩
  | some e =>
    simp only [hg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨h1, h2, h3, ?_⟩
    rcases h4 with ⟨h4, h5⟩ | ⟨⟨h4, ⟨h5, h6⟩, h7⟩, h8⟩
    · exact Or.inl ⟨h4, h5⟩
    · refine Or.inr ⟨h4, e, rfl, h5, h6, fun hk => ?_, h8⟩
      rcases h7 with h7 | h7
      · exact absurd hk (by simpa using h7)
      · exact h7

theorem op_good {L : Logic5 Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hG : Good L ws.F ws.alloc) (h : applyOp L p ws op = some ws') : OpPost L ws ws' := by
  have nsNone : ∀ (l : List (Fact Fm Qm)), (∀ f ∈ l, f.subj = none) →
      (∀ f ∈ l, ∀ i, f.subj = some i → i ∈ ([] : List Nat)) ∧ Uniq l := by
    intro l hl
    constructor
    · intro f hf i hi; rw [hl f hf] at hi; cases hi
    · intro f hf f' _ i hi _; rw [hl f hf] at hi; cases hi
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, fresh_iff] at hc
      obtain ⟨⟨⟨⟨hnd, hfr⟩, _⟩, _⟩, _⟩ := hc
      have hmem : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          ∃ r s, f = Fact.rel r p mode s ∧ (r, s) ∈ rs.zip sorts := by
        intro f hf
        obtain ⟨⟨r', s'⟩, he, rfl⟩ := List.mem_map.1 hf
        exact ⟨r', s', rfl, he⟩
      have hnew : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          ∀ i ∈ Fact.idents L f, i ∈ live L ws.F ∨ i ∈ rs ∨ i ∈ genesisIds := by
        intro f hf i hi
        obtain ⟨r, s, rfl, he⟩ := hmem f hf
        simp only [Fact.idents, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inr (by simp [REL, genesisIds]))
        · exact Or.inr (Or.inl (List.of_mem_zip he).1)
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew) ?_,
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro f hf i hi
        obtain ⟨r, s, rfl, he⟩ := hmem f hf
        simp only [Fact.subj, Option.some.injEq] at hi; subst hi
        exact (List.of_mem_zip he).1
      · intro f hf f' hf' i h1 h2
        obtain ⟨r, s, rfl, he⟩ := hmem f hf
        obtain ⟨r', s', rfl, he'⟩ := hmem f' hf'
        simp only [Fact.subj, Option.some.injEq] at h1 h2; subst h1 h2
        rw [zip_fst_unique rs sorts hnd he he']
      · intro r o hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; rfl
      · intro o q code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro c q g code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro c q g code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
    · cases h
  | installOp o code =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨_, hfr⟩, hcode⟩, _⟩, hids⟩ := hc
      obtain ⟨hWR, hRd, _, hkeys⟩ := codeOK_parts hcode
      have hnew : ∀ f ∈ [Fact.op o p code], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [o] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew) (by intro c q g κ hm; simp at hm),
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        simp only [Fact.subj, Option.some.injEq] at hi; subst hi; simp
      · intro f hf f' hf' i _ _
        simp only [List.mem_singleton] at hf hf'; rw [hf, hf']
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o' q code' hm
        simp only [List.mem_singleton, Fact.op.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact (hRd x (hWR x hx)).1
          · exact (hRd x hx).1
        · intro x hx; exact registered_mem (hRd x hx).2
        · intro e he
          obtain ⟨_, ss, hs, ho⟩ := hkeys e he
          obtain ⟨q, m, hr⟩ := sortsOf_mem hs
          exact ⟨q, m, ss, hr, ho⟩
      · intro c q g code hm; simp at hm
    · cases h
  | «seal» r o =>
    simp only [applyOp] at h
    cases hfo : findOp ws.F o with
    | none => simp [hfo] at h
    | some code0 =>
    simp only [hfo] at h
    split at h
    · rename_i hc
      injection h with h; subst h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hown, _⟩, _⟩, hids⟩ := hc
      obtain ⟨m, s, hrel⟩ := owns_mem hown
      rcases addF_eq ws.F (.seal r o) with he | he
      · refine ⟨?_, fun x hx => hx, ?_⟩
        · show Good L (addF ws.F (.seal r o)) ws.alloc
          rw [he]; exact hG
        · show LiveStep L ws.F (addF ws.F (.seal r o)) ws.alloc
          rw [he]; exact fun i hi => Or.inl hi
      · have hnew : ∀ f ∈ [Fact.seal r o], ∀ i ∈ Fact.idents L f,
            i ∈ live L ws.F ∨ i ∈ ([] : List Nat) ∨ i ∈ genesisIds := by
          intro f hf i hi
          simp only [List.mem_singleton] at hf; subst hf
          exact H1_true hids i hi
        have hn := nsNone [Fact.seal r o] (by simp [Fact.subj])
        have hgood := good_append (zs := []) hG (by simp) hn.1 hn.2 ?_ ?_ ?_ ?_ (n7_of hG hnew)
          (by intro c q g κ hm; simp at hm)
        · simp only [List.append_nil] at hgood
          refine ⟨?_, fun x hx => hx, ?_⟩
          · show Good L (addF ws.F (.seal r o)) ws.alloc
            rw [he]; exact hgood
          · show LiveStep L ws.F (addF ws.F (.seal r o)) ws.alloc
            rw [he]; exact liveStep_append (by simp) hnew
        · intro r' o' hm
          simp only [List.mem_singleton, Fact.seal.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact ⟨p, m, s, hrel⟩
        · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
        · intro o q code hm; simp at hm
        · intro c q g code hm; simp at hm
    · cases h
  | «unseal» r o =>
    simp only [applyOp] at h
    split at h
    · cases h
      exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx, liveStep_filter⟩
    · cases h
  | installGuard c code g =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨_, hfr⟩, hauth⟩, _⟩, hids⟩ := hc
      obtain ⟨_, _, hvoc, hau⟩ := guardAuth_spec hauth
      have hnew : ∀ f ∈ [Fact.guard c p g code], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [c] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      have hn8 : ∀ c0 q0 g0 κ0, (Fact.guard c0 q0 g0 κ0 : Fact Fm Qm) ∈ [Fact.guard c p g code] → g0 ≠ SELF →
          (∀ c' q' κ', (Fact.guard c' q' g0 κ' : Fact Fm Qm) ∉ ws.F) ∧
          ∀ c' q' κ', (Fact.guard c' q' g0 κ' : Fact Fm Qm) ∈ [Fact.guard c p g code] →
            c0 = c' ∧ q0 = q' ∧ κ0 = κ' := by
        intro c0 q0 g0 κ0 hm hg0
        simp only [List.mem_singleton, Fact.guard.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        refine ⟨fun c' q' κ' hin => ?_, fun c' q' κ' hm' => ?_⟩
        · rcases hau with ⟨h1, _⟩ | ⟨_, _, _, _, _, _, hgu⟩
          · exact hg0 h1
          · have : guardUnder ws.F g0 = true := List.any_eq_true.2 ⟨_, hin, by simp⟩
            rw [hgu] at this; cases this
        · simp only [List.mem_singleton, Fact.guard.injEq] at hm'
          obtain ⟨rfl, rfl, _, rfl⟩ := hm'; exact ⟨rfl, rfl, rfl⟩
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew) hn8,
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        simp only [Fact.subj, Option.some.injEq] at hi; subst hi; simp
      · intro f hf f' hf' i _ _
        simp only [List.mem_singleton] at hf hf'; rw [hf, hf']
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c' q g' code' hm
        simp only [List.mem_singleton, Fact.guard.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        refine ⟨hvoc, ?_⟩
        rcases hau with ⟨h1, h2⟩ | ⟨h1, e, he, hb, hH, _, _⟩
        · exact Or.inl ⟨h1, fun x hx => owns_mem (h2 x hx).1⟩
        · subst hb
          exact Or.inr ⟨h1, e.a, e.H, e.kind, e.b0, e.b1, e.rev, grantOf_mem he, hH⟩
    · cases h
  | removeGuard c =>
    simp only [applyOp] at h
    split at h
    · split at h
      · cases h
        exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx, liveStep_filter⟩
      · cases h
    · cases h
  | grant g b H kind b0 b1 rev =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨⟨⟨_, hfr⟩, _⟩, _⟩, _⟩, _⟩, hids⟩ := hc
      have hnew : ∀ f ∈ [Fact.grant g p b H kind b0 b1 rev], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [g] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew) (by intro c q g κ hm; simp at hm),
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        simp only [Fact.subj, Option.some.injEq] at hi; subst hi; simp
      · intro f hf f' hf' i _ _
        simp only [List.mem_singleton] at hf hf'; rw [hf, hf']
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g code hm; simp at hm
    · cases h
  | revoke g =>
    simp only [applyOp] at h
    cases hgo : grantOf ws.F g with
    | none => simp [hgo] at h
    | some e0 =>
    simp only [hgo] at h
    split at h
    · cases h
      refine ⟨good_filter hG (by intros; simp) ?_, fun x hx => hx, liveStep_filter⟩
      intro c q g' code a b H k b0 b1 rev hk _
      simpa using hk
    · cases h
  | name s r =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have hids := hc.2
      have hnew : ∀ f ∈ [Fact.name p s r], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ ([] : List Nat) ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      have hn := nsNone [Fact.name p s r] (by simp [Fact.subj])
      have hgood := good_append (zs := []) hG (by simp) hn.1 hn.2 ?_ ?_ ?_ ?_ (n7_of hG hnew)
        (by intro c q g κ hm; simp at hm)
      · simp only [List.append_nil] at hgood
        exact ⟨hgood, fun x hx => hx, liveStep_append (alloc := ws.alloc) (by simp) hnew⟩
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g code hm; simp at hm
    · cases h
  | unname s =>
    simp only [applyOp] at h
    split at h
    · cases h
      exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx, liveStep_filter⟩
    · cases h

/-- A meta-commit preserves `Good`, grows `Alloc`, and satisfies the live-set
step. -/
theorem meta_good {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) (hG : Good L σ.F σ.alloc) :
    Good L σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L σ.F σ'.F σ.alloc := by
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun ws => Good L ws.F ws.alloc)
    (R := fun a b => (∀ x ∈ a.alloc, x ∈ b.alloc) ∧ LiveStep L a.F b.F a.alloc)
    (fun ws => ⟨fun x hx => hx, fun i hi => Or.inl hi⟩)
    (fun a b c hab hbc => ⟨fun x hx => hbc.1 x (hab.1 x hx), fun i hi => by
      rcases hbc.2 i hi with h1 | h1 | h1
      · rcases hab.2 i h1 with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (fun ha => h1 (hab.1 i ha)))
      · exact Or.inr (Or.inr h1)⟩)
    (fun ws op ws' hP hop => by
      obtain ⟨h1, h2, h3⟩ := op_good hP hop
      exact ⟨h1, h2, h3⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws hG hws
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem nonuser_applyΔ {F del ins : List (Fact Fm Qm)}
    (hd : ∀ f ∈ del, f.isUser = true) (hi : ∀ f ∈ ins, f.isUser = true)
    {g : Fact Fm Qm} (hg : g.isUser = false) : g ∈ applyΔ F del ins ↔ g ∈ F := by
  rw [mem_applyΔ]
  constructor
  · rintro (⟨h, _⟩ | h)
    · exact h
    · have := hi g h; rw [hg] at this; cases this
  · intro h
    refine Or.inl ⟨h, fun hd' => ?_⟩
    have := hd g hd'; rw [hg] at this; cases this

/-- An admitted invocation changes only user facts (Inv-META: "Invocations change
no meta fact"). -/
theorem invoke_nonuser {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) {g : Fact Fm Qm} (hg : g.isUser = false) :
    g ∈ σ'.F ↔ g ∈ σ.F := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  rw [hI.hF]; exact nonuser_applyΔ (fun f hf => (hI.del_user f hf).1) (fun f hf => (hI.ins_user f hf).1) hg

theorem invoke_good {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) (hG : Good L σ.F σ.alloc) :
    Good L σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L σ.F σ'.F σ.alloc := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  obtain ⟨qo, hopf⟩ := findOp_mem hI.hop
  have hz := (fresh_iff.1 hI.hfresh).2
  have E : ∀ g : Fact Fm Qm, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F) := fun g hg =>
    invoke_nonuser h hg
  have relE : ∀ r q m s, (Fact.rel r q m s : Fact Fm Qm) ∈ σ'.F ↔ Fact.rel r q m s ∈ σ.F :=
    fun r q m s => E _ rfl
  have newF : ∀ f ∈ σ'.F, f ∉ σ.F → f ∈ σ'.F.filter (fun f => decide (f ∉ σ.F)) := by
    intro f hf hn; exact List.mem_filter.2 ⟨hf, by simpa using hn⟩
  have newHead : ∀ f ∈ σ'.F, f ∉ σ.F → ∃ q m s, Fact.rel f.head q m s ∈ σ.F := by
    intro f hf hn
    have := hI.hsealed f (List.mem_append_right _ (newF f hf hn))
    simp only [sealedBy, decide_eq_true_eq] at this
    exact hG.sealR _ _ this
  have newUser : ∀ f ∈ σ'.F, f ∉ σ.F → f.isUser = true := by
    intro f hf hn
    cases hu : f.isUser
    · exact absurd ((E f hu).1 hf) hn
    · rfl
  have rdLive : ∀ i ∈ liveRd code.Rd σ.F, i ∈ live L σ.F := by
    intro i hi
    rcases mem_liveRd.1 hi with hi | ⟨f, hf, _, _, hv⟩
    · obtain ⟨q, m, s, hr⟩ := hG.opR _ _ _ hopf i hi
      exact live_of_rel hr
    · exact mem_live.2 ⟨f, hf, vals_sub_idents hv⟩
  have newIdents : ∀ f ∈ σ'.F, f ∉ σ.F → ∀ i ∈ Fact.idents L f,
      i ∈ live L σ.F ∨ i ∈ (Z.map fun e => e.2.2) := by
    intro f hf hn i hi
    have hu := newUser f hf hn
    cases f with
    | user hh vs =>
      simp only [Fact.idents, List.mem_cons] at hi
      rcases hi with rfl | hi
      · obtain ⟨q, m, s, hr⟩ := newHead _ hf hn
        exact Or.inl (live_of_rel hr)
      · rcases hI.hdead _ (newF _ hf hn) i hi with h1 | h1
        · exact Or.inl (rdLive i h1)
        · exact Or.inr h1
    | _ => simp [Fact.isUser] at hu
  have liveS : LiveStep L σ.F σ'.F σ.alloc := by
    intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    by_cases hfo : f ∈ σ.F
    · exact Or.inl (mem_live.2 ⟨f, hfo, hi⟩)
    · rcases newIdents f hf hfo i hi with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hz i h1))
  have subjE : ∀ f ∈ σ'.F, ∀ i, f.subj = some i → f ∈ σ.F := fun f hf i hi =>
    (E f (subj_not_user hi)).1 hf
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c q g κ c' q' κ' h1 h2 hg =>
    hG.gpg c q g κ c' q' κ' ((E _ rfl).1 h1) ((E _ rfl).1 h2) hg⟩, ?_, liveS⟩
  · intro i hi; rw [hI.halloc]; exact List.mem_append_left _ (hG.gen i hi)
  · intro f hf i hi
    obtain ⟨h1, h2⟩ := hG.subjA f (subjE f hf i hi) i hi
    rw [hI.halloc]; exact ⟨List.mem_append_left _ h1, h2⟩
  · intro f hf f' hf' i h1 h2
    exact hG.uniq f (subjE f hf i h1) f' (subjE f' hf' i h2) i h1 h2
  · intro r o' hm
    obtain ⟨q, m, s, h⟩ := hG.sealR r o' ((E _ rfl).1 hm)
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro f hf hu
    by_cases hfo : f ∈ σ.F
    · obtain ⟨q, m, s, h⟩ := hG.userR f hfo hu; exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
    · obtain ⟨q, m, s, h⟩ := newHead f hf hfo; exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro o' q code' hm; exact hG.opM o' q code' ((E _ rfl).1 hm)
  · intro o' q code' hm x hx
    obtain ⟨q, m, s, h⟩ := hG.opR o' q code' ((E _ rfl).1 hm) x hx
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro o' q code' hm e he
    obtain ⟨q, m, s, h, h2⟩ := hG.opS o' q code' ((E _ rfl).1 hm) e he
    exact ⟨q, m, s, (relE _ _ _ _).2 h, h2⟩
  · intro c q g code' hm; exact hG.guardM c q g code' ((E _ rfl).1 hm)
  · intro c q g code' hm
    rcases hG.consent c q g code' ((E _ rfl).1 hm) with ⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩
    · exact Or.inl ⟨h1, fun x hx => let ⟨m, s, e⟩ := h2 x hx; ⟨m, s, (relE _ _ _ _).2 e⟩⟩
    · exact Or.inr ⟨h1, a, H, k, b0, b1, rev, (E _ rfl).2 h2, h3⟩
  · intro i hi
    rw [hI.halloc]
    obtain ⟨f, hf, hi'⟩ := mem_live.1 hi
    by_cases hfo : f ∈ σ.F
    · exact List.mem_append_left _ (hG.liveA i (mem_live.2 ⟨f, hfo, hi'⟩))
    · rcases newIdents f hf hfo i hi' with h2 | h2
      · exact List.mem_append_left _ (hG.liveA i h2)
      · exact List.mem_append_right _ h2
  · have noSubjE : ∀ v, (∀ f' ∈ σ.F, f'.subj ≠ some v) → ∀ f' ∈ σ'.F, f'.subj ≠ some v :=
      fun v hno f' hf' he => hno f' (subjE f' hf' v he) he
    intro f hf hu v hv
    by_cases hfo : f ∈ σ.F
    · rcases hG.ent f hfo hu v hv with ⟨q, m, s, h1⟩ | ⟨hg, hno⟩
      · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h1⟩
      · exact Or.inr ⟨hg, noSubjE v hno⟩
    · rcases hI.hdead f (newF f hf hfo) v hv with h1 | h1
      · rcases mem_liveRd.1 h1 with h1 | ⟨f', hf', hu', _, hv'⟩
        · obtain ⟨q, m, s, hr⟩ := hG.opR _ _ _ hopf v h1
          exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 hr⟩
        · rcases hG.ent f' hf' hu' v hv' with ⟨q, m, s, h2⟩ | ⟨hg, hno⟩
          · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h2⟩
          · exact Or.inr ⟨hg, noSubjE v hno⟩
      · have hva := hz v h1
        refine Or.inr ⟨fun hg => hva (hG.gen v hg), noSubjE v ?_⟩
        intro f' hf' he; exact hva (hG.subjA f' hf' v he).1
  · intro x hx; rw [hI.halloc]; exact List.mem_append_left _ hx

theorem step_good {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (h : Step L σ σ')
    (hG : Good L σ.F σ.alloc) :
    Good L σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L σ.F σ'.F σ.alloc := by
  cases h with
  | inv p o args w zf Z outs h => exact invoke_good h hG
  | mc p ops M h =>
    obtain ⟨_, _, h, _⟩ := metaCommitP_ok h
    exact meta_good h hG

theorem Steps.good {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (h : Steps L σ σ')
    (hG : Good L σ.F σ.alloc) : Good L σ'.F σ'.alloc := by
  induction h with
  | refl => exact hG
  | tail _ hs ih => exact (step_good hs ih).1

theorem good_reachable {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    Good L σ.F σ.alloc :=
  Steps.good h (good_genesis L)

/-- Meta-commits leave every user fact unchanged (Inv-META: "Meta-commits change
no user fact"). -/
theorem meta_user {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F) := by
  intro f hf
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ b.F ↔ f ∈ a.F))
    (fun _ _ _ => Iff.rfl) (fun a b c hab hbc f hf => (hbc f hf).trans (hab f hf))
    (fun ws op ws' _ hop => ⟨trivial, fun f hf => by
      cases op <;> simp only [applyOp] at hop <;>
        (try split at hop) <;> (try split at hop) <;> (try cases hop) <;>
        (try cases f) <;> (try simp only [Fact.isUser] at hf) <;> simp_all [addF] <;>
        (try split) <;> simp_all⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2 f hf

/-- `REL` facts are never deleted ("No operation changes or deletes a `REL` fact"). -/
theorem op_rel_mono {L : Logic5 Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ∀ r q m s, Fact.rel r q m s ∈ ws.F → Fact.rel r q m s ∈ ws'.F := by
  intro r q m s hr
  cases op <;> simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [addF] <;>
    (try split) <;> simp_all

theorem meta_rel_mono {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∀ r q m s, Fact.rel r q m s ∈ σ.F → Fact.rel r q m s ∈ σ'.F := by
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ r q m s, Fact.rel r q m s ∈ a.F → Fact.rel r q m s ∈ b.F)
    (fun _ _ _ _ _ h => h) (fun a b c hab hbc r q m s h => hbc r q m s (hab r q m s h))
    (fun ws op ws' _ hop => ⟨trivial, op_rel_mono hop⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2

/-- **MC-T1, Inv-META on Model-C4.2.** In every reachable state, for every logic and
principal behaviour: no principal owns a meta head; no installed program names
one in `W ∪ Rd`; no installed constraint names one; every registered head is
allocated; no user fact has a meta head. (Meta-commits change no user fact:
`meta_user`; invocations change no meta fact: `invoke_nonuser`.) -/
theorem MetaInv_reachable {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
    (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L code, isMetaHead x = false) ∧
    (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false) := by
  have hG := good_reachable h
  refine ⟨fun r q m s hm => ⟨not_meta_of_not_gen (hG.subjA _ hm r rfl).2, (hG.subjA _ hm r rfl).1⟩,
    hG.opM, hG.guardM, fun f hf hu => ?_⟩
  obtain ⟨q, m, s, hr⟩ := hG.userR f hf hu
  exact not_meta_of_not_gen (hG.subjA _ hr _ rfl).2

/-! ## Inv-TYPE -/

/-- The logic's query answers have their static output sorts, when the
arguments match `Asig` (Δ4: a `Rel` argument tuple by tuple) and the principal is a `Prin`. -/
def QSound (L : Logic5 Fm Qm) : Prop :=
  ∀ asig q ss S P, L.outSorts asig q = some ss →
    (decide (P.args.length = asig.length) && (asig.zip P.args).all (fun e => e.2.matches e.1)) = true →
    (∃ p, P.principal = .prin p) → ∀ t ∈ L.evalQ q S P, sortsMatch ss t = true

/-- **Inv-TYPE**: "Every user fact is well-typed": `REL[h]` is defined, equals
`REL(h, p, m, (s₁, …, s_k))`, and `vᵢ` has sort `sᵢ`. (`REL[h]` is defined by
`relOf_iff` under Inv-UNIQ.) -/
def Typed (F : List (Fact Fm Qm)) : Prop :=
  ∀ h vs, Fact.user h vs ∈ F → ∃ q m s, Fact.rel h q m s ∈ F ∧ sortsMatch s vs = true

theorem typed_step {L : Logic5 Fm Qm} (hQ : QSound L) {σ σ' : State Fm Qm} (h : Step L σ σ')
    (hG : Good L σ.F σ.alloc) (hT : Typed σ.F) : Typed σ'.F := by
  cases h with
  | mc p ops M h =>
    obtain ⟨_, _, h, _⟩ := metaCommitP_ok h
    intro hh vs hm
    obtain ⟨q, m, s, hr, hs⟩ := hT hh vs ((meta_user h _ rfl).1 hm)
    exact ⟨q, m, s, meta_rel_mono h _ _ _ _ hr, hs⟩
  | inv p o args w zf Z outs h =>
    obtain ⟨code, del, ins, hI⟩ := invoke_ok h
    obtain ⟨qo, hopf⟩ := findOp_mem hI.hop
    have relE : ∀ r q m s, (Fact.rel r q m s : Fact Fm Qm) ∈ σ'.F ↔ Fact.rel r q m s ∈ σ.F :=
      fun r q m s => invoke_nonuser h rfl
    intro hh vs hm
    rw [hI.hF, mem_applyΔ] at hm
    rcases hm with ⟨hm, _⟩ | hm
    · obtain ⟨q, m, s, hr, hs⟩ := hT hh vs hm
      exact ⟨q, m, s, (relE _ _ _ _).2 hr, hs⟩
    · rw [hI.hins, mem_deltaFacts] at hm
      obtain ⟨e, he, _, _, vs', hvs, heq⟩ := hm
      simp only [Fact.user.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨q, m, s, hr, ho⟩ := hG.opS _ _ _ hopf e (List.mem_append_right _ he)
      refine ⟨q, m, s, (relE _ _ _ _).2 hr, hQ _ _ _ _ _ ho ?_ ⟨p, rfl⟩ vs hvs⟩
      have := hI.hshape
      simp only [wellShaped, Bool.and_eq_true] at this
      simp only [Bool.and_eq_true]
      exact this.1

/-- **MC-T1, Inv-TYPE**, for every logic whose queries are sort-sound (L₀:
`L0_qsound`). -/
theorem typed_reachable {L : Logic5 Fm Qm} (hQ : QSound L) {σ : State Fm Qm} (h : Reachable L σ) :
    Typed σ.F := by
  have : ∀ σ1 σ2, Steps L σ1 σ2 → Good L σ1.F σ1.alloc → Typed σ1.F → Typed σ2.F := by
    intro σ1 σ2 hs
    induction hs with
    | refl => exact fun _ h => h
    | tail hs1 hs2 ih =>
      intro hG hT
      exact typed_step hQ hs2 (Steps.good hs1 hG) (ih hG hT)
  exact this _ _ h (good_genesis L) (by intro h vs hm; simp [genesis] at hm)


end G
end Quintessence.C5
