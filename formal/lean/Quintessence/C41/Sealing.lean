import Quintessence.C41.Identity

/-!
# MC-T3 (Inv-SEAL, Inv-FROZEN) and MC-T8′(c, d) (Inv-COSCOPE) on Model-C4.1

Status: **Machine-checked**, for every logic, principal behaviour and admissible
allocator choice.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C41

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- **Inv-SEAL (FS-8, MC-T3).** "A commit changes `F|{h}` only if it is an
invocation of some `o` with `SEAL(h, o)` in its pre-state." -/
theorem inv_seal {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : Step L σ σ') {f : Fact Fm Qm}
    (hu : f.isUser = true) (hc : ¬ (f ∈ σ'.F ↔ f ∈ σ.F)) :
    ∃ p o args w zf Z outs, invoke L σ p o args w zf = .ok σ' Z outs ∧ Fact.seal f.head o ∈ σ.F := by
  cases hs with
  | mc p ops M h => exact absurd (meta_user h f hu) hc
  | inv p o args w zf Z outs h =>
    refine ⟨p, o, args, w, zf, Z, outs, h, ?_⟩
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

/-- Working-state hypotheses for a frozen head `h` registered before this commit. -/
structure FrozenP (L : Logic Fm Qm) (h : Nat) (ws : WS Fm Qm) : Prop where
  isReg : hasMode ws.F h .frozen = true
  allFrozen : ∀ q m s, Fact.rel h q m s ∈ ws.F → m = .frozen
  inAlloc : h ∈ ws.alloc
  notRegc : h ∉ ws.regc
  good : Good L ws.F ws.alloc

/-- What may change about `h`'s configuration between two working states. -/
structure FrozenR (L : Logic Fm Qm) (h p : Nat) (A B : WS Fm Qm) : Prop where
  seals : ∀ o, Fact.seal h o ∈ B.F ↔ Fact.seal h o ∈ A.F
  own : ∀ c q n code, h ∈ scope L code →
    (Fact.guard c q SELF n code ∈ B.F ↔ Fact.guard c q SELF n code ∈ A.F)
  grants : ∀ g a b H Cs k b0 b1 rev, h ∈ H →
    Fact.grant g a b H Cs k b0 b1 rev ∈ B.F → Fact.grant g a b H Cs k b0 b1 rev ∈ A.F
  newGrants : ∀ g a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ B.F →
    Fact.grant g a b H Cs k b0 b1 rev ∉ A.F → a = p ∧ b ≠ p
  newGuards : ∀ c q g n code, Fact.guard c q g n code ∈ B.F → Fact.guard c q g n code ∉ A.F →
    q = p ∧ (g = SELF ∨ ∃ a H Cs k b0 b1 rev, Fact.grant g a p H Cs k b0 b1 rev ∈ A.F)

theorem frozenR_refl (L : Logic Fm Qm) (h p : Nat) (A : WS Fm Qm) : FrozenR L h p A A :=
  ⟨fun _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ _ hm => hm,
   fun _ _ _ _ _ _ _ _ _ hm hn => absurd hm hn, fun _ _ _ _ _ hm hn => absurd hm hn⟩

theorem frozenR_trans {L : Logic Fm Qm} {h p : Nat} {A B D : WS Fm Qm}
    (hab : FrozenR L h p A B) (hbd : FrozenR L h p B D) : FrozenR L h p A D := by
  refine ⟨fun o => (hbd.seals o).trans (hab.seals o),
    fun c q n code hh => (hbd.own c q n code hh).trans (hab.own c q n code hh),
    fun g a b H Cs k b0 b1 rev hh hm => hab.grants _ _ _ _ _ _ _ _ _ hh (hbd.grants _ _ _ _ _ _ _ _ _ hh hm),
    ?_, ?_⟩
  · intro g a b H Cs k b0 b1 rev hm hn
    by_cases hB : Fact.grant g a b H Cs k b0 b1 rev ∈ B.F
    · exact hab.newGrants _ _ _ _ _ _ _ _ _ hB hn
    · exact hbd.newGrants _ _ _ _ _ _ _ _ _ hm hB
  · intro c q g n code hm hn
    by_cases hB : Fact.guard c q g n code ∈ B.F
    · exact hab.newGuards _ _ _ _ _ hB hn
    · obtain ⟨hq, hg⟩ := hbd.newGuards _ _ _ _ _ hm hB
      refine ⟨hq, ?_⟩
      rcases hg with hg | ⟨a, H, Cs, k, b0, b1, rev, hgr⟩
      · exact Or.inl hg
      · by_cases hA : Fact.grant g a p H Cs k b0 b1 rev ∈ A.F
        · exact Or.inr ⟨a, H, Cs, k, b0, b1, rev, hA⟩
        · exact absurd rfl (hab.newGrants _ _ _ _ _ _ _ _ _ hgr hA).2

theorem not_ownerMode {L : Logic Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP L h ws) :
    hasMode ws.F h .owner = false := by
  cases hm : hasMode ws.F h .owner
  · rfl
  · obtain ⟨q, s, hr⟩ := hasMode_iff.1 hm
    exact absurd (hP.allFrozen q .owner s hr) (by decide)

theorem hm_app {L : Logic Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP L h ws)
    (new : List (Fact Fm Qm)) : hasMode (ws.F ++ new) h .frozen = true := by
  obtain ⟨q, s, hr⟩ := hasMode_iff.1 hP.isReg
  exact hasMode_iff.2 ⟨q, s, List.mem_append_left _ hr⟩

theorem hm_filt {L : Logic Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP L h ws)
    (keep : Fact Fm Qm → Bool) (hk : ∀ r q m s, keep (.rel r q m s) = true) :
    hasMode (ws.F.filter keep) h .frozen = true := by
  obtain ⟨q, s, hr⟩ := hasMode_iff.1 hP.isReg
  exact hasMode_iff.2 ⟨q, s, List.mem_filter.2 ⟨hr, hk _ _ _ _⟩⟩

theorem op_frozen {L : Logic Fm Qm} {h p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hP : FrozenP L h ws) (hop : applyOp L p ws op = some ws') :
    FrozenP L h ws' ∧ FrozenR L h p ws ws' := by
  have hgood := op_good hP.good hop
  have hnoOwner := not_ownerMode hP
  have app : ∀ (B : WS Fm Qm) (new : List (Fact Fm Qm)),
      (∀ f ∈ new, ∀ o, f ≠ Fact.seal h o) → (∀ f ∈ new, ∀ c q g n code, f ≠ Fact.guard c q g n code) →
      (∀ f ∈ new, ∀ g a b H Cs k b0 b1 rev, f ≠ Fact.grant g a b H Cs k b0 b1 rev) →
      B.F = ws.F ++ new → FrozenR L h p ws B := by
    intro B new h1 h2 h3 hF
    obtain ⟨BF, Ba, Br, Bn⟩ := B
    simp only at hF; subst hF
    refine ⟨fun o => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩,
      fun c q n code _ => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩,
      fun g a b H Cs k b0 b1 rev _ hm => ?_, fun g a b H Cs k b0 b1 rev hm hn => ?_,
      fun c q g n code hm hn => ?_⟩
    · rcases List.mem_append.1 hm with hm | hm; exact hm; exact absurd rfl (h1 _ hm o)
    · rcases List.mem_append.1 hm with hm | hm; exact hm; exact absurd rfl (h2 _ hm c q SELF n code)
    · rcases List.mem_append.1 hm with hm | hm; exact hm
      exact absurd rfl (h3 _ hm g a b H Cs k b0 b1 rev)
    · rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn
      exact absurd rfl (h3 _ hm g a b H Cs k b0 b1 rev)
    · rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn
      exact absurd rfl (h2 _ hm c q g n code)
  have filt : ∀ (B : WS Fm Qm) (keep : Fact Fm Qm → Bool), B.F = ws.F.filter keep →
      (∀ o, keep (.seal h o) = true) →
      (∀ c q n code, h ∈ scope L code → keep (.guard c q SELF n code) = true) →
      FrozenR L h p ws B := by
    intro B keep hF hs hg
    obtain ⟨BF, Ba, Br, Bn⟩ := B
    simp only at hF; subst hF
    refine ⟨fun o => ⟨fun hm => (List.mem_filter.1 hm).1, fun hm => List.mem_filter.2 ⟨hm, hs o⟩⟩,
      fun c q n code hh => ⟨fun hm => (List.mem_filter.1 hm).1,
        fun hm => List.mem_filter.2 ⟨hm, hg c q n code hh⟩⟩,
      fun g a b H Cs k b0 b1 rev _ hm => (List.mem_filter.1 hm).1,
      fun g a b H Cs k b0 b1 rev hm hn => absurd (List.mem_filter.1 hm).1 hn,
      fun c q g n code hm hn => absurd (List.mem_filter.1 hm).1 hn⟩
  have keepP : hasMode ws'.F h .frozen = true →
      ws'.regc = ws.regc ∨ (∃ rs, ws'.regc = ws.regc ++ rs ∧ ∀ r ∈ rs, r ∉ ws.alloc) →
      (∀ q m s, Fact.rel h q m s ∈ ws'.F → Fact.rel h q m s ∈ ws.F) → FrozenP L h ws' := by
    intro hmode hreg hrel
    refine ⟨hmode, fun q m s hm => hP.allFrozen q m s (hrel q m s hm), hgood.2.1 h hP.inAlloc, ?_,
      hgood.1⟩
    rcases hreg with hreg | ⟨rs, hreg, hrs⟩
    · rw [hreg]; exact hP.notRegc
    · rw [hreg]; intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hP.notRegc hm
      · exact hrs h hm hP.inAlloc
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true, fresh_iff] at hc
      have hfr := hc.1.1.1.2
      have hF : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          ∃ r q m s, f = Fact.rel r q m s ∧ r ∈ rs := by
        intro f hf
        obtain ⟨⟨r, s⟩, he, rfl⟩ := List.mem_map.1 hf
        exact ⟨r, p, mode, s, rfl, (List.of_mem_zip he).1⟩
      refine ⟨keepP (hm_app hP _) (Or.inr ⟨rs, rfl, hfr⟩) ?_, app _ _ ?_ ?_ ?_ rfl⟩
      · intro q m s hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · obtain ⟨r, q', m', s', he, hr⟩ := hF _ hm
          simp only [Fact.rel.injEq] at he
          obtain ⟨rfl, _⟩ := he
          exact absurd hP.inAlloc (hfr h hr)
      · intro f hf o he; obtain ⟨_, _, _, _, rfl, _⟩ := hF f hf; cases he
      · intro f hf c q g n code he; obtain ⟨_, _, _, _, rfl, _⟩ := hF f hf; cases he
      · intro f hf g a b H Cs k b0 b1 rev he; obtain ⟨_, _, _, _, rfl, _⟩ := hF f hf; cases he
    · cases hop
  | installOp o code =>
    simp only [applyOp] at hop
    split at hop
    · cases hop
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_),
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
      injection hop with hop; subst hop
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      have hrh : r ≠ h := by
        rintro rfl
        rcases hc.1.2 with h1 | h1
        · rw [hnoOwner] at h1; cases h1
        · exact hP.notRegc h1
      rcases addF_eq ws.F (.seal r o) with he | he
      · refine ⟨keepP (by show hasMode (addF ws.F _) h .frozen = true; rw [he]; exact hP.isReg)
          (Or.inl rfl) (fun q m s hm => by
            have : Fact.rel h q m s ∈ addF ws.F (.seal r o) := hm
            rw [he] at this; exact this), ?_⟩
        refine ⟨fun o' => ?_, fun c q n code _ => ?_, fun g a b H Cs k b0 b1 rev _ hm => ?_,
          fun g a b H Cs k b0 b1 rev hm hn => ?_, fun c q g n code hm hn => ?_⟩ <;>
          simp only [he] at * <;> first | exact Iff.rfl | exact hm | exact absurd hm hn
      · refine ⟨keepP (by show hasMode (addF ws.F _) h .frozen = true; rw [he]; exact hm_app hP _)
          (Or.inl rfl) (fun q m s hm => ?_), app _ [.seal r o] ?_ (by simp) (by simp) he⟩
        · have : Fact.rel h q m s ∈ addF ws.F (.seal r o) := hm
          rw [he] at this
          rcases List.mem_append.1 this with hm | hm; exact hm; simp at hm
        · intro f hf o' he
          simp only [List.mem_singleton] at hf; subst hf
          simp only [Fact.seal.injEq] at he
          exact hrh he.1
    · cases hop
  | «unseal» r o =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true] at hc
      have hrh : r ≠ h := by rintro rfl; rw [hnoOwner] at hc; exact absurd hc.2 (by simp)
      refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl) (fun q m s hm => (List.mem_filter.1 hm).1),
        filt _ _ rfl (fun o' => ?_) (fun _ _ _ _ _ => by simp)⟩
      simp only [ne_eq, Fact.seal.injEq, not_and, decide_eq_true_eq]
      intro he; exact absurd he.symm hrh
    · cases hop
  | installGuard c code g =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      injection hop with hop; subst hop
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨_, _⟩, hauth⟩, _⟩, _⟩ := hc
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_), ?_⟩
      · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
      · refine ⟨fun o' => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩, ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
        · intro c' q n code' hh
          refine ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩
          rcases List.mem_append.1 hm with hm | hm
          · exact hm
          · simp only [List.mem_singleton, Fact.guard.injEq] at hm
            obtain ⟨rfl, rfl, hg, rfl, rfl⟩ := hm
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
        · intro c' q g' n code' hm hn
          rcases List.mem_append.1 hm with hm | hm
          · exact absurd hm hn
          · simp only [List.mem_singleton, Fact.guard.injEq] at hm
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
            refine ⟨rfl, ?_⟩
            rcases hauth with hown | hgr
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hown; exact Or.inl hown.1
            · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hgr
              obtain ⟨_, f, hf, hm⟩ := hgr
              cases f with
              | grant g'' a b H Cs kind b0 b1 rev =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
                obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := hm
                exact Or.inr ⟨a, H, Cs, kind, b0, b1, rev, hf⟩
              | _ => simp at hm
    · cases hop
  | removeGuard c =>
    simp only [applyOp] at hop
    split at hop
    · rename_i c0 q g n code hfind
      split at hop
      · rename_i hc
        cases hop
        refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl) (fun q m s hm => (List.mem_filter.1 hm).1),
          filt _ _ rfl (fun o => by simp) (fun c' q' n' code' hh => ?_)⟩
        simp only [ne_eq, decide_eq_true_eq, Fact.guard.injEq, not_and]
        intro e1 e2 e3 e4 e5
        subst e1 e2 e4 e5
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
      obtain ⟨⟨⟨⟨⟨⟨_, hfr⟩, hbp⟩, hH⟩, _⟩, _⟩, _⟩ := hc
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_), ?_⟩
      · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
      · refine ⟨fun o' => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩, ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
        · intro c q n code _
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
        · intro c q g' n code hm hn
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
          intro he
          exact (hP.good.grantA _ _ _ _ _ _ _ _ _ hf).2 (by rw [he]; simp [SELF, genesisIds])
        | _ => simp at hm
      refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl) (fun q m s hm => (List.mem_filter.1 hm).1),
        filt _ _ rfl (fun o => by simp) (fun c q n code _ => ?_)⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun he => hgS he.symm
    · cases hop
  | name s r =>
    simp only [applyOp] at hop
    split at hop
    · cases hop
      refine ⟨keepP (hm_app hP _) (Or.inl rfl) (fun q m s hm => ?_),
        app _ _ (by simp) (by simp) (by simp) rfl⟩
      rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
    · cases hop
  | unname s =>
    simp only [applyOp] at hop
    split at hop
    · cases hop
      exact ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl) (fun q m s hm => (List.mem_filter.1 hm).1),
        filt _ _ rfl (fun o => by simp) (fun _ _ _ _ _ => by simp)⟩
    · cases hop

/-- **Inv-FROZEN (FS-8, MC-T3).** Let `h` be a frozen head registered in a
reachable state σ (so after `regc(h)`). For every admitted commit `σ → σ′`, by any
principal `p`, including `h`'s owner: "`{o : SEAL(h, o)}` is constant; the own
guards whose scope contains `h` are constant; no grant with `h ∈ H` is created;
grants on `h` only disappear"; and every new guard was installed by the
committing principal, own or under a grant to it that already existed. -/
theorem inv_frozen {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hr : Reachable L σ)
    (hs : Step L σ σ') {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q n code, h ∈ scope L code →
      (Fact.guard c q SELF n code ∈ σ'.F ↔ Fact.guard c q SELF n code ∈ σ.F)) ∧
    (∀ g a b H Cs k b0 b1 rev, h ∈ H →
      Fact.grant g a b H Cs k b0 b1 rev ∈ σ'.F → Fact.grant g a b H Cs k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g n code, Fact.guard c q g n code ∈ σ'.F → Fact.guard c q g n code ∉ σ.F → g ≠ SELF →
      ∃ a H Cs k b0 b1 rev, Fact.grant g a q H Cs k b0 b1 rev ∈ σ.F) := by
  have hG := good_reachable hr
  cases hs with
  | inv p o args w zf Z outs h' =>
    have E : ∀ g : Fact Fm Qm, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F) := fun g hg =>
      invoke_nonuser h' hg
    exact ⟨fun o => E _ rfl, fun c q n code _ => E _ rfl,
      fun g a b H Cs k b0 b1 rev _ hm => (E _ rfl).1 hm,
      fun c q g n code hm hn => absurd ((E _ rfl).1 hm) hn⟩
  | mc p ops M h' =>
    obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h'
    have hP0 : FrozenP L h ⟨σ.F, σ.alloc, [], []⟩ :=
      ⟨hasMode_iff.2 ⟨a, s, hrel⟩, fun q m s' hm => (hG.relU _ _ _ _ _ _ _ hrel hm).2.1.symm,
        (hG.relA _ _ _ _ hrel).1, by simp, hG⟩
    obtain ⟨_, hR⟩ := applyOps_induct (L := L) (p := p) (P := FrozenP L h) (R := FrozenR L h p)
      (frozenR_refl L h p) (fun _ _ _ => frozenR_trans) (fun ws op ws' hP hop => op_frozen hP hop)
      ops _ 0 ws hP0 hws
    refine ⟨hR.seals, hR.own, hR.grants, fun c q g n code hm hn hg => ?_⟩
    obtain ⟨rfl, hq⟩ := hR.newGuards c q g n code hm hn
    rcases hq with hq | hq
    · exact absurd hq hg
    · exact hq

/-- Along any run from a reachable state where `h` is frozen, `h` stays frozen
and its writer set is constant. -/
theorem frozen_seals_steps {L : Logic Fm Qm} {σ σ1 : State Fm Qm} (hr : Reachable L σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) (h1 : Steps L σ σ1) :
    Reachable L σ1 ∧ Fact.rel h a .frozen s ∈ σ1.F ∧
      ∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F := by
  induction h1 with
  | refl => exact ⟨hr, hrel, fun _ => Iff.rfl⟩
  | @tail τ1 τ2 _ st ih =>
    obtain ⟨hr1, hrel1, hs1⟩ := ih
    refine ⟨Steps.tail hr1 st, ?_, fun o => ((inv_frozen hr1 st hrel1).1 o).trans (hs1 o)⟩
    have hG1 := good_reachable hr1
    have hG2 := good_reachable (Steps.tail hr1 st)
    cases st with
    | inv p o args w zf Z outs h' => exact (invoke_nonuser h' rfl).2 hrel1
    | mc p ops M h' =>
      obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h'
      have := applyOps_induct (L := L) (p := p) (P := fun ws => Fact.rel h a .frozen s ∈ ws.F)
        (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun ws op ws' hP hop => ⟨by
          cases op <;> simp only [applyOp] at hop <;> (try split at hop) <;> (try split at hop) <;>
            (try cases hop) <;> simp_all [addF] <;> (try split) <;> simp_all, trivial⟩) ops _ 0 ws hrel1 hws
      exact this.1

/-- **MC-T3 corollary (R2-T1 blocked in frozen mode).** From any reachable state
in which `h` is frozen, along every run by any principals, every commit that
changes `F|{h}` is an invocation of a program in the writer set of `h` as it was
in that state. -/
theorem frozen_writer_set_fixed {L : Logic Fm Qm} {σ σ1 σ2 : State Fm Qm} (hr : Reachable L σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : Steps L σ σ1) (h2 : Step L σ1 σ2) {f : Fact Fm Qm} (hu : f.isUser = true)
    (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke L σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal h o ∈ σ.F := by
  obtain ⟨_, _, hs1⟩ := frozen_seals_steps hr hrel h1
  obtain ⟨p, o, args, w, zf, Z, outs, hinv, hseal⟩ := inv_seal h2 hu hc
  rw [hh] at hseal
  exact ⟨p, o, args, w, zf, Z, outs, hinv, (hs1 o).1 hseal⟩

/-- **Inv-COSCOPE (FS-8, MC-T8′(c)).** For every present
`GRANT(g, a, b, H, C, …)` in a reachable state σ and every `h ∈ C`: `h` is frozen,
owned by `b`, and `{o : SEAL(h, o)}` is the same in every state reachable from σ. -/
theorem inv_coscope {L : Logic Fm Qm} {σ σ1 : State Fm Qm} (hr : Reachable L σ)
    {g a b : Nat} {H Cs : List Nat} {k : Kind} {b0 b1 : Nat} {rev : Bool}
    (hg : Fact.grant g a b H Cs k b0 b1 rev ∈ σ.F) {h : Nat} (hh : h ∈ Cs) (h1 : Steps L σ σ1) :
    (∃ s, Fact.rel h b .frozen s ∈ σ.F) ∧ ∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F := by
  obtain ⟨s, hs⟩ := (good_reachable hr).cosc _ _ _ _ _ _ _ _ _ hg h hh
  exact ⟨⟨s, hs⟩, (frozen_seals_steps hr hs h1).2.2⟩

/-- **MC-T8′(d).** From a state where grant `g` is present, `F|C_g` changes only by
invocations of programs that were in `{o : SEAL(h, o), h ∈ C_g}` in that state. -/
theorem coscope_writers_fixed {L : Logic Fm Qm} {σ σ1 σ2 : State Fm Qm} (hr : Reachable L σ)
    {g a b : Nat} {H Cs : List Nat} {k : Kind} {b0 b1 : Nat} {rev : Bool}
    (hg : Fact.grant g a b H Cs k b0 b1 rev ∈ σ.F) (h1 : Steps L σ σ1) (h2 : Step L σ1 σ2)
    {f : Fact Fm Qm} (hu : f.isUser = true) (hh : f.head ∈ Cs) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke L σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal f.head o ∈ σ.F := by
  obtain ⟨s, hs⟩ := (good_reachable hr).cosc _ _ _ _ _ _ _ _ _ hg _ hh
  exact frozen_writer_set_fixed hr hs h1 h2 hu rfl hc

end Quintessence.C41
