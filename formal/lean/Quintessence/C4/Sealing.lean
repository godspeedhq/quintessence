import Quintessence.C4.Identity

/-!
# MC-T3: Inv-SEAL and Inv-FROZEN

Status: **Machine-checked**, for every logic, principal behaviour and allocator,
without the R-ID repair.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C4

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- Meta-operations never change user facts. -/
theorem meta_user {C : Core Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    (h : metaCommit C σ p ops = .ok σ') :
    ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F) := by
  intro f hf
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (C := C) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ b.F ↔ f ∈ a.F))
    (fun _ _ _ => Iff.rfl) (fun a b c hab hbc f hf => (hbc f hf).trans (hab f hf))
    (fun ws op ws' _ hop => ⟨trivial, fun f hf => by
      cases op <;> simp only [applyOp] at hop <;>
        (try split at hop) <;> (try split at hop) <;> (try cases hop) <;>
        (try cases f) <;> (try simp only [Fact.isUser] at hf) <;> simp_all⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2 f hf

/-- **Inv-SEAL (FS-8, MC-T3).** A commit changes `F|{h}` (adds or removes a user
fact with head `h`) only if it is an invocation of some `o` with `SEAL(h, o)` in
its pre-state. Holds in every state, for every commit by every principal. -/
theorem inv_seal {C : Core Fm Qm} {σ σ' : State Fm Qm} (hs : Step C σ σ') {f : Fact Fm Qm}
    (hu : f.isUser = true) (hc : ¬ (f ∈ σ'.F ↔ f ∈ σ.F)) :
    ∃ p o args w zs outs, invoke C σ p o args w zs = .ok σ' outs ∧ Fact.seal f.head o ∈ σ.F := by
  cases hs with
  | mc p ops h => exact absurd (meta_user h f hu) hc
  | inv p o args w zs outs h =>
    refine ⟨p, o, args, w, zs, outs, h, ?_⟩
    obtain ⟨code, del, ins, hI⟩ := invoke_ok h
    have hmem : f ∈ σ.F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ σ.F)) := by
      by_cases h1 : f ∈ σ.F
      · have h2 : f ∉ σ'.F := fun h2 => hc ⟨fun _ => h1, fun _ => h2⟩
        exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
      · have h2 : f ∈ σ'.F := Classical.byContradiction fun h2 =>
          hc ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 h1⟩
        exact List.mem_append_right _ (List.mem_filter.2 ⟨h2, by simpa using h1⟩)
    have := hI.hsealed f hmem
    simpa [sealedBy] using this

/-! ## Inv-FROZEN -/

/-- Grant Idents are never genesis Idents (so never `self`). -/
def GrantIds (F : List (Fact Fm Qm)) : Prop :=
  ∀ g a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ F → g ∉ genesisIds

/-- Working-state hypotheses for a frozen head `h` registered before this commit. -/
structure FrozenP (C : Core Fm Qm) (h : Nat) (ws : WS Fm Qm) : Prop where
  isReg : hasMode ws.F h .frozen = true
  allFrozen : ∀ q m s, Fact.rel h q m s ∈ ws.F → m = .frozen
  inAlloc : h ∈ ws.alloc
  notRegc : h ∉ ws.regc
  good : Good C ws.F ws.alloc
  gids : GrantIds ws.F

/-- What may change about `h`'s configuration between two working states. -/
structure FrozenR (C : Core Fm Qm) (h p : Nat) (A B : WS Fm Qm) : Prop where
  seals : ∀ o, Fact.seal h o ∈ B.F ↔ Fact.seal h o ∈ A.F
  own : ∀ c q code, h ∈ scope C.L code →
    (Fact.guard c q SELF code ∈ B.F ↔ Fact.guard c q SELF code ∈ A.F)
  grants : ∀ g a b H Cs k b0 b1 rev, h ∈ H →
    Fact.grant g a b H Cs k b0 b1 rev ∈ B.F → Fact.grant g a b H Cs k b0 b1 rev ∈ A.F
  newGrants : ∀ g a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ B.F →
    Fact.grant g a b H Cs k b0 b1 rev ∉ A.F → a = p ∧ b ≠ p
  newGuards : ∀ c q g code, Fact.guard c q g code ∈ B.F → Fact.guard c q g code ∉ A.F →
    q = p ∧ (g = SELF ∨ ∃ a H Cs k b0 b1 rev, Fact.grant g a p H Cs k b0 b1 rev ∈ A.F)

theorem frozenR_refl (C : Core Fm Qm) (h p : Nat) (A : WS Fm Qm) : FrozenR C h p A A :=
  ⟨fun _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ _ hm => hm,
   fun _ _ _ _ _ _ _ _ _ hm hn => absurd hm hn, fun _ _ _ _ hm hn => absurd hm hn⟩

theorem frozenR_trans {C : Core Fm Qm} {h p : Nat} {A B D : WS Fm Qm}
    (hab : FrozenR C h p A B) (hbd : FrozenR C h p B D) : FrozenR C h p A D := by
  refine ⟨fun o => (hbd.seals o).trans (hab.seals o),
    fun c q code hh => (hbd.own c q code hh).trans (hab.own c q code hh),
    fun g a b H Cs k b0 b1 rev hh hm => hab.grants _ _ _ _ _ _ _ _ _ hh (hbd.grants _ _ _ _ _ _ _ _ _ hh hm),
    ?_, ?_⟩
  · intro g a b H Cs k b0 b1 rev hm hn
    by_cases hB : Fact.grant g a b H Cs k b0 b1 rev ∈ B.F
    · exact hab.newGrants _ _ _ _ _ _ _ _ _ hB hn
    · exact hbd.newGrants _ _ _ _ _ _ _ _ _ hm hB
  · intro c q g code hm hn
    by_cases hB : Fact.guard c q g code ∈ B.F
    · exact hab.newGuards _ _ _ _ hB hn
    · obtain ⟨hq, hg⟩ := hbd.newGuards _ _ _ _ hm hB
      refine ⟨hq, ?_⟩
      rcases hg with hg | ⟨a, H, Cs, k, b0, b1, rev, hgr⟩
      · exact Or.inl hg
      · by_cases hA : Fact.grant g a p H Cs k b0 b1 rev ∈ A.F
        · exact Or.inr ⟨a, H, Cs, k, b0, b1, rev, hA⟩
        · exact absurd rfl (hab.newGrants _ _ _ _ _ _ _ _ _ hgr hA).2

theorem not_ownerMode {C : Core Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP C h ws) :
    hasMode ws.F h .owner = false := by
  cases hm : hasMode ws.F h .owner
  · rfl
  · obtain ⟨q, s, hr⟩ := hasMode_iff.1 hm
    exact absurd (hP.allFrozen q .owner s hr) (by decide)

theorem hm_app {C : Core Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP C h ws)
    (new : List (Fact Fm Qm)) : hasMode (ws.F ++ new) h .frozen = true := by
  obtain ⟨q, s, hr⟩ := hasMode_iff.1 hP.isReg
  exact hasMode_iff.2 ⟨q, s, List.mem_append_left _ hr⟩

theorem hm_filt {C : Core Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP C h ws)
    (keep : Fact Fm Qm → Bool) (hk : ∀ r q m s, keep (.rel r q m s) = true) :
    hasMode (ws.F.filter keep) h .frozen = true := by
  obtain ⟨q, s, hr⟩ := hasMode_iff.1 hP.isReg
  exact hasMode_iff.2 ⟨q, s, List.mem_filter.2 ⟨hr, hk _ _ _ _⟩⟩

theorem op_frozen {C : Core Fm Qm} {h p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hP : FrozenP C h ws) (hop : applyOp C p ws op = some ws') :
    FrozenP C h ws' ∧ FrozenR C h p ws ws' := by
  have hgood := op_good hP.good hop
  have hnoOwner := not_ownerMode hP
  -- appending facts that are not SEAL/GUARD/GRANT facts
  have app : ∀ (B : WS Fm Qm) (new : List (Fact Fm Qm)),
      (∀ f ∈ new, ∀ r o, f ≠ Fact.seal r o) → (∀ f ∈ new, ∀ c q g code, f ≠ Fact.guard c q g code) →
      (∀ f ∈ new, ∀ g a b H Cs k b0 b1 rev, f ≠ Fact.grant g a b H Cs k b0 b1 rev) →
      B.F = ws.F ++ new → FrozenR C h p ws B := by
    intro B new h1 h2 h3 hF
    obtain ⟨BF, Ba, Br, Bn⟩ := B
    simp only at hF; subst hF
    refine ⟨fun o => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩,
      fun c q code _ => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩,
      fun g a b H Cs k b0 b1 rev _ hm => ?_, fun g a b H Cs k b0 b1 rev hm hn => ?_,
      fun c q g code hm hn => ?_⟩
    · rcases List.mem_append.1 hm with hm | hm; exact hm; exact absurd rfl (h1 _ hm h o)
    · rcases List.mem_append.1 hm with hm | hm; exact hm; exact absurd rfl (h2 _ hm c q SELF code)
    · rcases List.mem_append.1 hm with hm | hm; exact hm
      exact absurd rfl (h3 _ hm g a b H Cs k b0 b1 rev)
    · rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn
      exact absurd rfl (h3 _ hm g a b H Cs k b0 b1 rev)
    · rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn
      exact absurd rfl (h2 _ hm c q g code)
  have filt : ∀ (B : WS Fm Qm) (keep : Fact Fm Qm → Bool), B.F = ws.F.filter keep →
      (∀ o, keep (.seal h o) = true) →
      (∀ c q code, h ∈ scope C.L code → keep (.guard c q SELF code) = true) →
      FrozenR C h p ws B := by
    intro B keep hF hs hg
    obtain ⟨BF, Ba, Br, Bn⟩ := B
    simp only at hF; subst hF
    refine ⟨fun o => ⟨fun hm => (List.mem_filter.1 hm).1, fun hm => List.mem_filter.2 ⟨hm, hs o⟩⟩,
      fun c q code hh => ⟨fun hm => (List.mem_filter.1 hm).1,
        fun hm => List.mem_filter.2 ⟨hm, hg c q code hh⟩⟩,
      fun g a b H Cs k b0 b1 rev _ hm => (List.mem_filter.1 hm).1,
      fun g a b H Cs k b0 b1 rev hm hn => absurd (List.mem_filter.1 hm).1 hn,
      fun c q g code hm hn => absurd (List.mem_filter.1 hm).1 hn⟩
  -- the FrozenP part, given the shape of the update
  have keepP : hasMode ws'.F h .frozen = true → ws'.regc = ws.regc ∨ (∃ rs, ws'.regc = ws.regc ++ rs ∧ ∀ r ∈ rs, r ∉ ws.alloc) →
      (∀ q m s, Fact.rel h q m s ∈ ws'.F → Fact.rel h q m s ∈ ws.F) →
      GrantIds ws'.F → FrozenP C h ws' := by
    intro hmode hreg hrel hgid
    refine ⟨hmode, fun q m s hm => hP.allFrozen q m s (hrel q m s hm), hgood.2.1 h hP.inAlloc, ?_,
      hgood.1, hgid⟩
    rcases hreg with hreg | ⟨rs, hreg, hrs⟩
    · rw [hreg]; exact hP.notRegc
    · rw [hreg]; intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hP.notRegc hm
      · exact hrs h hm hP.inAlloc
  have gidsApp : ∀ new : List (Fact Fm Qm), ws'.F = ws.F ++ new →
      (∀ g a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ new → g ∉ genesisIds) →
      GrantIds ws'.F := by
    intro new hF hn g a b H Cs k b0 b1 rev hm
    rw [hF] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hP.gids _ _ _ _ _ _ _ _ _ hm
    · exact hn _ _ _ _ _ _ _ _ _ hm
  have gidsFilt : ∀ keep : Fact Fm Qm → Bool, ws'.F = ws.F.filter keep → GrantIds ws'.F := by
    intro keep hF g a b H Cs k b0 b1 rev hm
    rw [hF] at hm
    exact hP.gids _ _ _ _ _ _ _ _ _ (List.mem_filter.1 hm).1
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true, fresh_iff] at hc
      have hF : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          ∃ r q m s, f = Fact.rel r q m s ∧ r ∈ rs := by
        intro f hf
        obtain ⟨⟨r, s⟩, he, rfl⟩ := List.mem_map.1 hf
        exact ⟨r, p, mode, s, rfl, (List.of_mem_zip he).1⟩
      refine ⟨keepP (hm_app hP _) (Or.inr ⟨rs, rfl, hc.1.2⟩) ?_ ?_, app _ _ ?_ ?_ ?_ rfl⟩
      · intro q m s hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · obtain ⟨r, q', m', s', he, hr⟩ := hF _ hm
          simp only [Fact.rel.injEq] at he
          obtain ⟨rfl, _⟩ := he
          exact absurd hP.inAlloc (hc.1.2 h hr)
      · exact gidsApp _ rfl (fun g a b H Cs k b0 b1 rev hm => by
          obtain ⟨_, _, _, _, he, _⟩ := hF _ hm; cases he)
      · intro f hf r o he; obtain ⟨_, _, _, _, rfl, _⟩ := hF f hf; cases he
      · intro f hf c q g code he; obtain ⟨_, _, _, _, rfl, _⟩ := hF f hf; cases he
      · intro f hf g a b H Cs k b0 b1 rev he; obtain ⟨_, _, _, _, rfl, _⟩ := hF f hf; cases he
    · cases hop
  | installOp o code =>
    simp only [applyOp] at hop
    split at hop
    · cases hop
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_) (gidsApp _ rfl (by simp)),
        app _ _ (by simp) (by simp) (by simp) rfl⟩
      rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
    · cases hop
  | «seal» r o =>
    simp only [applyOp] at hop
    cases hfo : findOp ws.F o with
    | none => simp [hfo] at hop
    | some code =>
    simp only [hfo] at hop
    split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      have hrh : r ≠ h := by
        rintro rfl
        rcases hc.2 with h1 | h1
        · rw [hnoOwner] at h1; cases h1
        · exact hP.notRegc h1
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_) (gidsApp _ rfl (by simp)), ?_⟩
      · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
      · refine ⟨fun o' => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩, ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm; exact hm
          simp only [List.mem_singleton, Fact.seal.injEq] at hm; exact absurd hm.1.symm hrh
        · intro c q code _
          exact ⟨fun hm => by rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm,
            fun hm => List.mem_append_left _ hm⟩
        · intro g a b H Cs k b0 b1 rev _ hm
          rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
        · intro g a b H Cs k b0 b1 rev hm hn
          rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn; simp at hm
        · intro c q g code hm hn
          rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn; simp at hm
    · cases hop
  | «unseal» r o =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true] at hc
      have hrh : r ≠ h := by rintro rfl; rw [hnoOwner] at hc; exact absurd hc.2 (by simp)
      refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl) (fun q m s hm => (List.mem_filter.1 hm).1)
        (gidsFilt _ rfl), filt _ _ rfl (fun o' => ?_) (fun _ _ _ _ => by simp)⟩
      simp only [ne_eq, Fact.seal.injEq, not_and, decide_eq_true_eq]
      intro he; exact absurd he.symm hrh
    · cases hop
  | installGuard c code g =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨_, _⟩, hauth⟩, _⟩ := hc
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_) (gidsApp _ rfl (by simp)), ?_⟩
      · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
      · refine ⟨fun o' => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩, ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
        · intro c' q code' hh
          refine ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩
          rcases List.mem_append.1 hm with hm | hm
          · exact hm
          · simp only [List.mem_singleton, Fact.guard.injEq] at hm
            obtain ⟨rfl, rfl, hg, rfl⟩ := hm
            rcases hauth with hown | hgr
            · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hown
              rcases (hown.2 h hh).2 with h1 | h1
              · rw [hnoOwner] at h1; cases h1
              · exact absurd h1 hP.notRegc
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hgr
              exact absurd hg.symm hgr.1
        · intro g' a b H Cs k b0 b1 rev _ hm
          rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
        · intro g' a b H Cs k b0 b1 rev hm hn
          rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn; simp at hm
        · intro c' q g' code' hm hn
          rcases List.mem_append.1 hm with hm | hm
          · exact absurd hm hn
          · simp only [List.mem_singleton, Fact.guard.injEq] at hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            refine ⟨rfl, ?_⟩
            rcases hauth with hown | hgr
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hown; exact Or.inl hown.1
            · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hgr
              obtain ⟨_, f, hf, hm⟩ := hgr
              cases f with
              | grant g'' a b H Cs kind b0 b1 rev =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
                obtain ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩ := hm
                exact Or.inr ⟨a, H, Cs, kind, b0, b1, rev, hf⟩
              | _ => simp at hm
    · cases hop
  | removeGuard c =>
    simp only [applyOp] at hop
    split at hop
    · rename_i c0 q g code hfind
      split at hop
      · rename_i hc
        cases hop
        refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl) (fun q m s hm => (List.mem_filter.1 hm).1)
          (gidsFilt _ rfl), filt _ _ rfl (fun o => by simp) (fun c' q' code' hh => ?_)⟩
        simp only [ne_eq, decide_eq_true_eq, Fact.guard.injEq, not_and]
        intro e1 e2 e3 e4
        subst e1 e2 e4
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.not_eq_true', ne_eq, List.any_eq_true] at hc
        rcases hc with ⟨_, h2⟩ | ⟨h2, _⟩
        · rcases h2 with h2 | h2
          · exact absurd e3.symm (by simpa using h2)
          · have := h2 h hh
            rw [hP.isReg] at this; cases this
        · exact absurd e3.symm h2
      · cases hop
    · cases hop
  | grant g b H Cs kind b0 b1 rev =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true, decide_eq_true_eq, fresh_iff, List.all_eq_true,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨_, hfr⟩, hbp⟩, hH⟩, _⟩ := hc
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_) (gidsApp _ rfl ?_), ?_⟩
      · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
      · intro g' a b' H' Cs' k b0' b1' rev' hm
        simp only [List.mem_singleton, Fact.grant.injEq] at hm
        obtain ⟨rfl, _⟩ := hm
        intro hg; exact hfr g' (by simp) (hP.good.gen g' hg)
      · refine ⟨fun o' => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩, ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
        · intro c q code _
          exact ⟨fun hm => by rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm,
            fun hm => List.mem_append_left _ hm⟩
        · intro g' a b' H' Cs' k b0' b1' rev' hh hm
          rcases List.mem_append.1 hm with hm | hm
          · exact hm
          · simp only [List.mem_singleton, Fact.grant.injEq] at hm
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
            rcases (hH h hh).2 with h1 | h1
            · rw [hnoOwner] at h1; cases h1
            · exact absurd h1 hP.notRegc
        · intro g' a b' H' Cs' k b0' b1' rev' hm hn
          rcases List.mem_append.1 hm with hm | hm
          · exact absurd hm hn
          · simp only [List.mem_singleton, Fact.grant.injEq] at hm
            obtain ⟨rfl, rfl, rfl, _⟩ := hm
            exact ⟨rfl, hbp⟩
        · intro c q g' code hm hn
          rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn; simp at hm
    · cases hop
  | revoke g =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      cases hop
      have hgS : g ≠ SELF := by
        simp only [List.any_eq_true] at hc
        obtain ⟨f, hf, hm⟩ := hc
        cases f with
        | grant g' a b H Cs k b0 b1 rev =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          obtain ⟨⟨rfl, _⟩, _⟩ := hm
          intro he; exact hP.gids _ _ _ _ _ _ _ _ _ hf (by rw [he]; simp [SELF, genesisIds])
        | _ => simp at hm
      refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl) (fun q m s hm => (List.mem_filter.1 hm).1)
        (gidsFilt _ rfl), filt _ _ rfl (fun o => by simp) (fun c q code _ => ?_)⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun he => hgS he.symm
    · cases hop
  | name s r =>
    simp only [applyOp] at hop
    split at hop
    · cases hop
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_) (gidsApp _ rfl (by simp)),
        app _ _ (by simp) (by simp) (by simp) rfl⟩
      rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
    · cases hop
  | unname s =>
    simp only [applyOp] at hop
    cases hop
    exact ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl) (fun q m s hm => (List.mem_filter.1 hm).1) (gidsFilt _ rfl),
      filt _ _ rfl (fun o => by simp) (fun _ _ _ _ => by simp)⟩

theorem op_gids {C : Core Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hG : Good C ws.F ws.alloc) (hI : GrantIds ws.F) (hop : applyOp C p ws op = some ws') :
    GrantIds ws'.F := by
  have app : ∀ new : List (Fact Fm Qm), ws'.F = ws.F ++ new →
      (∀ g a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∉ new) → GrantIds ws'.F := by
    intro new hF hn g a b H Cs k b0 b1 rev hm
    rw [hF] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hI _ _ _ _ _ _ _ _ _ hm
    · exact absurd hm (hn _ _ _ _ _ _ _ _ _)
  have filt : ∀ keep : Fact Fm Qm → Bool, ws'.F = ws.F.filter keep → GrantIds ws'.F := by
    intro keep hF g a b H Cs k b0 b1 rev hm
    rw [hF] at hm; exact hI _ _ _ _ _ _ _ _ _ (List.mem_filter.1 hm).1
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at hop; split at hop
    · cases hop; exact app _ rfl (fun g a b H Cs k b0 b1 rev hm => by
        obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he)
    · cases hop
  | installOp o code =>
    simp only [applyOp] at hop; split at hop
    · cases hop; exact app _ rfl (by simp)
    · cases hop
  | «seal» r o =>
    simp only [applyOp] at hop
    cases hfo : findOp ws.F o with
    | none => simp [hfo] at hop
    | some code =>
      simp only [hfo] at hop; split at hop
      · cases hop; exact app _ rfl (by simp)
      · cases hop
  | «unseal» r o =>
    simp only [applyOp] at hop; split at hop
    · cases hop; exact filt _ rfl
    · cases hop
  | installGuard c code g =>
    simp only [applyOp] at hop; split at hop
    · cases hop; exact app _ rfl (by simp)
    · cases hop
  | removeGuard c =>
    simp only [applyOp] at hop; split at hop
    · split at hop
      · cases hop; exact filt _ rfl
      · cases hop
    · cases hop
  | grant g b H Cs kind b0 b1 rev =>
    simp only [applyOp] at hop; split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true, fresh_iff] at hc
      intro g' a b' H' Cs' k b0' b1' rev' hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hI _ _ _ _ _ _ _ _ _ hm
      · simp only [List.mem_singleton, Fact.grant.injEq] at hm
        obtain ⟨rfl, _⟩ := hm
        intro hg; exact hc.1.1.1.2 g' (by simp) (hG.gen g' hg)
    · cases hop
  | revoke g =>
    simp only [applyOp] at hop; split at hop
    · cases hop; exact filt _ rfl
    · cases hop
  | name s r =>
    simp only [applyOp] at hop; split at hop
    · cases hop; exact app _ rfl (by simp)
    · cases hop
  | unname s =>
    simp only [applyOp] at hop; cases hop; exact filt _ rfl

theorem step_gids {C : Core Fm Qm} {σ σ' : State Fm Qm} (hs : Step C σ σ')
    (hG : Good C σ.F σ.alloc) (hI : GrantIds σ.F) : GrantIds σ'.F := by
  cases hs with
  | inv p o args w zs outs h =>
    intro g a b H Cs k b0 b1 rev hm
    exact hI _ _ _ _ _ _ _ _ _ ((invoke_nonuser h rfl).1 hm)
  | mc p ops h =>
    obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
    exact (applyOps_induct (C := C) (p := p)
      (P := fun ws => Good C ws.F ws.alloc ∧ GrantIds ws.F) (R := fun _ _ => True)
      (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun ws op ws' hP hop => ⟨⟨(op_good hP.1 hop).1, op_gids hP.1 hP.2 hop⟩, trivial⟩)
      ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws ⟨hG, hI⟩ hws).1.2

theorem gids_reachable {C : Core Fm Qm} {σ : State Fm Qm} (h : Reachable C σ) : GrantIds σ.F := by
  suffices ∀ σ', Steps C genesis σ' → GrantIds σ'.F from this σ h
  intro σ' hs
  induction hs with
  | refl => intro g a b H Cs k b0 b1 rev hm; simp [genesis] at hm
  | tail hs st ih => exact step_gids st (Steps.good hs (good_genesis C)) ih

/-- **Inv-FROZEN (FS-8, MC-T3).** Let `h` be a frozen head registered in a
reachable state σ (so we are after `regc(h)`). For every admitted commit
`σ → σ'`, by any principal `p` (including `h`'s owner):
1. the writer set `{o : SEAL(h, o)}` is unchanged;
2. the set of own guards (`g = self`) naming `h` is unchanged;
3. grants on `h` only disappear;
4. every new guard installed under a grant was installed by the committing
   principal, under a grant that already existed in σ, issued to that principal
   (so, by 3, guards under grants on `h` are installed only within grants issued
   at `regc(h)`). -/
theorem inv_frozen {C : Core Fm Qm} {σ σ' : State Fm Qm} (hr : Reachable C σ)
    (hs : Step C σ σ') {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q code, h ∈ scope C.L code →
      (Fact.guard c q SELF code ∈ σ'.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
    (∀ g a b H Cs k b0 b1 rev, h ∈ H →
      Fact.grant g a b H Cs k b0 b1 rev ∈ σ'.F → Fact.grant g a b H Cs k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F → g ≠ SELF →
      ∃ a H Cs k b0 b1 rev, Fact.grant g a q H Cs k b0 b1 rev ∈ σ.F) := by
  have hG := good_reachable hr
  cases hs with
  | inv p o args w zs outs h' =>
    have E : ∀ g : Fact Fm Qm, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F) := fun g hg =>
      invoke_nonuser h' hg
    exact ⟨fun o => E _ rfl, fun c q code _ => E _ rfl,
      fun g a b H Cs k b0 b1 rev _ hm => (E _ rfl).1 hm,
      fun c q g code hm hn => absurd ((E _ rfl).1 hm) hn⟩
  | mc p ops h' =>
    obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h'
    have hP0 : FrozenP C h ⟨σ.F, σ.alloc, [], []⟩ :=
      ⟨hasMode_iff.2 ⟨a, s, hrel⟩, fun q m s' hm => (hG.relU _ _ _ _ _ _ _ hrel hm).2.1.symm,
        (hG.relA _ _ _ _ hrel).1, by simp, hG, gids_reachable hr⟩
    obtain ⟨_, hR⟩ := applyOps_induct (C := C) (p := p) (P := FrozenP C h) (R := FrozenR C h p)
      (frozenR_refl C h p) (fun _ _ _ => frozenR_trans) (fun ws op ws' hP hop => op_frozen hP hop)
      ops _ 0 ws hP0 hws
    refine ⟨hR.seals, hR.own, hR.grants, fun c q g code hm hn hg => ?_⟩
    obtain ⟨rfl, hq⟩ := hR.newGuards c q g code hm hn
    rcases hq with hq | hq
    · exact absurd hq hg
    · exact hq

/-- Along any run from a reachable state where `h` is frozen, `h` stays frozen
and its writer set is constant. -/
theorem frozen_seals_steps {C : Core Fm Qm} {σ σ1 : State Fm Qm} (hr : Reachable C σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) (h1 : Steps C σ σ1) :
    Reachable C σ1 ∧ Fact.rel h a .frozen s ∈ σ1.F ∧
      ∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F := by
  induction h1 with
  | refl => exact ⟨hr, hrel, fun _ => Iff.rfl⟩
  | @tail τ1 τ2 _ st ih =>
    obtain ⟨hr1, hrel1, hs1⟩ := ih
    have hG1 := good_reachable hr1
    refine ⟨Steps.tail hr1 st, ?_, fun o => ((inv_frozen hr1 st hrel1).1 o).trans (hs1 o)⟩
    cases st with
    | inv p o args w zs outs h' => exact (invoke_nonuser h' rfl).2 hrel1
    | mc p ops h' =>
      obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h'
      have := applyOps_induct (C := C) (p := p) (P := fun ws => Fact.rel h a .frozen s ∈ ws.F)
        (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun ws op ws' hP hop => ⟨by
          cases op <;> simp only [applyOp] at hop <;> (try split at hop) <;> (try split at hop) <;>
            (try cases hop) <;> simp_all, trivial⟩) ops _ 0 ws hrel1 hws
      exact this.1

/-- **MC-T3 corollary (R2-T1 blocked in frozen mode).** From any reachable state
in which `h` is frozen, along every run by any principals, every commit that
changes `F|{h}` is an invocation of a program in the writer set of `h` *as it was
in that state*. In particular the owner's three-step run (unseal, install a
rogue program, run it) cannot change `h`. -/
theorem frozen_writer_set_fixed {C : Core Fm Qm} {σ σ1 σ2 : State Fm Qm} (hr : Reachable C σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : Steps C σ σ1) (h2 : Step C σ1 σ2) {f : Fact Fm Qm} (hu : f.isUser = true)
    (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zs outs, invoke C σ1 p o args w zs = .ok σ2 outs ∧ Fact.seal h o ∈ σ.F := by
  have key := frozen_seals_steps hr hrel h1
  obtain ⟨_, _, hs1⟩ := key
  obtain ⟨p, o, args, w, zs, outs, hinv, hseal⟩ := inv_seal h2 hu hc
  rw [hh] at hseal
  exact ⟨p, o, args, w, zs, outs, hinv, (hs1 o).1 hseal⟩

end Quintessence.C4
