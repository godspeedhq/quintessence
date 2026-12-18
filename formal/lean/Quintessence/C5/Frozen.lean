import Quintessence.C5.Good

/-!
# RC-17 (MC-T3 frozen heads), RC-13 (FS-8 reachable invariants), RC-16 (Inv-CONSENT, MC-T8′)
on C-5's machine

Status: **Machine-checked** (phase 6), for **every** C-5 logic. **Port** of C-4.12's
`C43/Identity.lean`, `C43/Sealing.lean`, `C43/Sovereignty.lean` to C-5's machine (namespace `C5.G`),
on top of `C5/Good.lean` (`G.good_reachable`). Spec: `foundations/candidates/C-5.4.md` FS-3, FS-6,
FS-8 (unchanged from C-4.12), FS-7 (Δ4), §3.3 RC-13, RC-16, RC-17.

* Inv-ID / Inv-ENT / Inv-UNIQ / freshness on reachable states: `G.inv_id`, `G.inv_ent`, `G.inv_uniq`,
  `G.defined_of_present`, `G.inv_fresh_invoke`, `G.inv_fresh_meta`, `G.never_reminted`,
  `G.minted_once_invoke`, `G.minted_once_meta`, `G.no_resurrection`;
* Inv-SEAL `G.inv_seal`; **MC-T3** `G.inv_frozen`, `G.frozen_steps`, **`G.frozen_writer_set_fixed`**,
  MC-T8′(f) `G.frozen_noninterference`;
* **Inv-CONSENT** `G.inv_consent`, `G.no_orphaned_veto`, **MC-T8′(b), reachable form**
  `G.foreign_verdict_dependence` (for a `Local` logic), `G.sovereignty_reachable`,
  `G.removal_admitted`, `G.removal_by_grantor`, `G.no_store_wide_brick`, `G.fuel_respected`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C5
namespace G

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq Mode Kind GrantP SELF REL OP SEAL GUARD GRANT
  NAME genesisIds isMetaHead storable mem_dedup nodup_dedup PH dedup_eq_nil uniq?_mem uniq?_of_unique)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem Steps.alloc_mono {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (h : Steps L σ σ')
    (hG : Good L σ.F σ.alloc) : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun x hx => hx
  | tail hs st ih => exact fun x hx => (step_good st (Steps.good hs hG)).2.1 x (ih x hx)

/-- **Inv-ID (MC-T2).** "`live(F) ⊆ Alloc`" in every reachable state. -/
theorem inv_id {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ i ∈ live L σ.F, i ∈ σ.alloc :=
  (good_reachable h).liveA

/-- **Inv-ENT (MC-T2), state form.** "Every Ident at a value position of a user
fact is either a registered head, or a non-genesis Ident that is not the subject
of any `OP`, `GUARD` or `GRANT` fact" (here: of no defining fact at all). -/
theorem inv_ent {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ f ∈ σ.F, f.isUser = true → ∀ v ∈ f.vals,
      (∃ q m s, Fact.rel v q m s ∈ σ.F) ∨ (v ∉ genesisIds ∧ ∀ f' ∈ σ.F, f'.subj ≠ some v) :=
  (good_reachable h).ent

/-- **Inv-UNIQ (MC-T2).** "For every Ident `i`, at most one fact in `F` has the
form `REL(i, …)`, `OP(i, …)`, `GUARD(i, …)` or `GRANT(i, …)` (across all four
forms)." -/
theorem inv_uniq {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) : Uniq σ.F :=
  (good_reachable h).uniq

/-- Inv-UNIQ's consequence: "every defining fact present is defined in the sense
of FS-2.4". -/
theorem defined_of_present {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    (∀ r p m s, Fact.rel r p m s ∈ σ.F → relOf σ.F r = some (p, m, s)) ∧
    (∀ o p c, Fact.op o p c ∈ σ.F → opOf σ.F o = some (p, c)) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ.F → guardOf σ.F c = some (q, g, κ)) ∧
    (∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ.F →
      grantOf σ.F g = some ⟨a, b, H, k, b0, b1, rev⟩) := by
  have hU := inv_uniq h
  exact ⟨fun _ _ _ _ hm => (relOf_iff hU).2 hm, fun _ _ _ hm => (opOf_iff hU).2 hm,
    fun _ _ _ _ hm => (guardOf_iff hU).2 hm, fun _ _ _ _ _ _ _ _ hm => (grantOf_iff hU).2 hm⟩

/-- **Inv-FRESH (MC-T2), invocations, every state** (C-4.3: no reachability
hypothesis). "A commit's minted Idents do not occur in `live(F)` of its
pre-state", and `M ∩ Alloc = ∅`. -/
theorem inv_fresh_invoke {L : Logic5 Fm Qm} {σ σ' : State Fm Qm}
    {p o args w zf Z outs} (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    ∀ z ∈ Z.map (fun e => e.2.2), z ∉ live L σ.F ∧ z ∉ σ.alloc := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  intro z hz
  have := (admissible_iff.1 hI.hadm).2 z hz
  exact ⟨this.2.1, this.1⟩

/-- **Inv-FRESH (MC-T2), meta-commits, every state.** -/
theorem inv_fresh_meta {L : Logic5 Fm Qm} {σ σ' : State Fm Qm}
    {p : Nat} {ops : List (MetaOpP Fm Qm)} {M M' : List Nat} (h : metaCommitP L σ p ops M = .ok σ' M') :
    ∀ z ∈ M', z ∉ live L σ.F ∧ z ∉ σ.alloc := by
  obtain ⟨_, _, _, rfl, hadm⟩ := metaCommitP_ok h
  intro z hz
  have := ((admissibleMP_iff.1 hadm).1.2) z hz
  exact ⟨this.2.1, this.1⟩

/-- Inv-FRESH in the C41 form: any Ident new in `Alloc` was not live. -/
theorem minted_not_in_state {L : Logic5 Fm Qm} {σ σ' : State Fm Qm}
    (hr : Reachable L σ) (_ : Step L σ σ') {z : Nat} (_ : z ∈ σ'.alloc) (hz : z ∉ σ.alloc) :
    z ∉ live L σ.F :=
  fun hl => hz (inv_id hr z hl)

/-- **Inv-NOABA (MC-T2).** "`Alloc` grows monotonically." -/
theorem never_reminted {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (hr : Reachable L σ)
    (h : Steps L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  Steps.alloc_mono h (good_reachable hr)

/-- **Inv-NOABA (MC-T2).** "No Ident is minted twice": a commit's minted Idents
are pairwise distinct and outside its pre-state's `Alloc`, which then contains
them. -/
theorem minted_once_invoke {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o args w zf Z outs}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    (Z.map (fun e => e.2.2)).Nodup ∧ (∀ z ∈ Z.map (fun e => e.2.2), z ∉ σ.alloc ∧ z ∈ σ'.alloc) := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  have := fresh_iff.1 hI.hfresh
  exact ⟨this.1, fun z hz => ⟨this.2 z hz, by rw [hI.halloc]; exact List.mem_append_right _ hz⟩⟩

theorem minted_once_meta {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat}
    {ops : List (MetaOpP Fm Qm)} {M M' : List Nat} (h : metaCommitP L σ p ops M = .ok σ' M') :
    M'.Nodup ∧ ∀ z ∈ M', z ∉ σ.alloc ∧ z ∈ σ'.alloc := by
  obtain ⟨ops', hres, hmc, rfl, hadm⟩ := metaCommitP_ok h
  obtain ⟨ws, hws, rfl, hM, _, _⟩ := metaCommit_ok hmc
  have hA := admissibleMP_iff.1 hadm
  refine ⟨hA.1.1, fun z hz => ⟨(hA.1.2 z hz).1, ?_⟩⟩
  rw [applyOps_alloc hws]
  first | exact List.mem_append_right _ hz | (rw [← hM]; exact List.mem_append_right _ hz)

/-- **Inv-NORES (MC-T2).** "For `i ∈ Alloc_t \ Gen`: `i ∉ live(F_t)` ⇒
`i ∉ live(F_u)` for every `u ≥ t`." -/
theorem no_resurrection {L : Logic5 Fm Qm} {σ σ' : State Fm Qm}
    (hr : Reachable L σ) (h : Steps L σ σ') {i : Nat} (ha : i ∈ σ.alloc)
    (hg : i ∉ genesisIds) (hl : i ∉ live L σ.F) : i ∉ live L σ'.F := by
  have hG := good_reachable hr
  induction h with
  | refl => exact hl
  | @tail σ1 σ2 hs st ih =>
    intro hl2
    have hG1 := Steps.good hs hG
    rcases (step_good st hG1).2.2 i hl2 with h1 | h1 | h1
    · exact ih h1
    · exact h1 (Steps.alloc_mono hs hG i ha)
    · exact hg h1



/-- **Inv-SEAL (FS-8, MC-T3).** "A commit changes `F|{h}` only if it is an
invocation of some `o` with `SEAL(h, o)` in its pre-state." -/
theorem inv_seal {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (hs : Step L σ σ') {f : Fact Fm Qm}
    (hu : f.isUser = true) (hc : ¬ (f ∈ σ'.F ↔ f ∈ σ.F)) :
    ∃ p o args w zf Z outs, invoke L σ p o args w zf = .ok σ' Z outs ∧ Fact.seal f.head o ∈ σ.F := by
  cases hs with
  | mc p ops M h =>
    obtain ⟨_, _, h, _⟩ := metaCommitP_ok h
    exact absurd (meta_user h f hu) hc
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
structure FrozenP (L : Logic5 Fm Qm) (h : Nat) (ws : WS Fm Qm) : Prop where
  isReg : hasMode ws.F h .frozen = true
  inAlloc : h ∈ ws.alloc
  notRegc : h ∉ ws.regc
  good : Good L ws.F ws.alloc

/-- What may change about `h`'s configuration between two working states. -/
structure FrozenR (L : Logic5 Fm Qm) (h p : Nat) (A B : WS Fm Qm) : Prop where
  seals : ∀ o, Fact.seal h o ∈ B.F ↔ Fact.seal h o ∈ A.F
  own : ∀ c q code, h ∈ scope L code → (Fact.guard c q SELF code ∈ B.F ↔ Fact.guard c q SELF code ∈ A.F)
  grants : ∀ g a b H k b0 b1 rev, h ∈ H →
    Fact.grant g a b H k b0 b1 rev ∈ B.F → Fact.grant g a b H k b0 b1 rev ∈ A.F
  newGrants : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ B.F →
    Fact.grant g a b H k b0 b1 rev ∉ A.F → a = p ∧ b ≠ p
  newGuards : ∀ c q g code, Fact.guard c q g code ∈ B.F → Fact.guard c q g code ∉ A.F →
    q = p ∧ (g = SELF ∨
      ∃ a H k b0 b1 rev, Fact.grant g a p H k b0 b1 rev ∈ A.F ∧ ∀ x ∈ scope L code, x ∈ H)

theorem frozenR_refl (L : Logic5 Fm Qm) (h p : Nat) (A : WS Fm Qm) : FrozenR L h p A A :=
  ⟨fun _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ hm => hm,
   fun _ _ _ _ _ _ _ _ hm hn => absurd hm hn, fun _ _ _ _ hm hn => absurd hm hn⟩

theorem frozenR_trans {L : Logic5 Fm Qm} {h p : Nat} {A B D : WS Fm Qm}
    (hab : FrozenR L h p A B) (hbd : FrozenR L h p B D) : FrozenR L h p A D := by
  refine ⟨fun o => (hbd.seals o).trans (hab.seals o),
    fun c q code hh => (hbd.own c q code hh).trans (hab.own c q code hh),
    fun g a b H k b0 b1 rev hh hm => hab.grants _ _ _ _ _ _ _ _ hh (hbd.grants _ _ _ _ _ _ _ _ hh hm),
    ?_, ?_⟩
  · intro g a b H k b0 b1 rev hm hn
    by_cases hB : Fact.grant g a b H k b0 b1 rev ∈ B.F
    · exact hab.newGrants _ _ _ _ _ _ _ _ hB hn
    · exact hbd.newGrants _ _ _ _ _ _ _ _ hm hB
  · intro c q g code hm hn
    by_cases hB : Fact.guard c q g code ∈ B.F
    · exact hab.newGuards _ _ _ _ hB hn
    · obtain ⟨hq, hg⟩ := hbd.newGuards _ _ _ _ hm hB
      refine ⟨hq, ?_⟩
      rcases hg with hg | ⟨a, H, k, b0, b1, rev, hgr, hsc⟩
      · exact Or.inl hg
      · by_cases hA : Fact.grant g a p H k b0 b1 rev ∈ A.F
        · exact Or.inr ⟨a, H, k, b0, b1, rev, hA, hsc⟩
        · exact absurd rfl (hab.newGrants _ _ _ _ _ _ _ _ hgr hA).2

theorem not_ownerMode {L : Logic5 Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP L h ws) :
    hasMode ws.F h .owner = false := by
  cases hm : hasMode ws.F h .owner
  · rfl
  · obtain ⟨q, s, hr⟩ := hasMode_mem hm
    obtain ⟨q', s', hr'⟩ := hasMode_mem hP.isReg
    have := hP.good.uniq _ hr _ hr' h rfl rfl
    cases this

theorem hm_app {L : Logic5 Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP L h ws)
    {new : List (Fact Fm Qm)} (hG : Good L (ws.F ++ new) ws.alloc ∨ Uniq (ws.F ++ new)) :
    hasMode (ws.F ++ new) h .frozen = true := by
  have hU : Uniq (ws.F ++ new) := by rcases hG with hG | hG; exact hG.uniq; exact hG
  obtain ⟨q, s, hr⟩ := hasMode_mem hP.isReg
  exact (hasMode_iff hU).2 ⟨q, s, List.mem_append_left _ hr⟩

theorem hm_filt {L : Logic5 Fm Qm} {h : Nat} {ws : WS Fm Qm} (hP : FrozenP L h ws)
    (keep : Fact Fm Qm → Bool) (hk : ∀ r q m s, keep (.rel r q m s) = true) :
    hasMode (ws.F.filter keep) h .frozen = true := by
  obtain ⟨q, s, hr⟩ := hasMode_mem hP.isReg
  exact (hasMode_iff (hP.good.uniq.of_sub fun f hf => (List.mem_filter.1 hf).1)).2
    ⟨q, s, List.mem_filter.2 ⟨hr, hk _ _ _ _⟩⟩

theorem op_frozen {L : Logic5 Fm Qm} {h p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hP : FrozenP L h ws) (hop : applyOp L p ws op = some ws') :
    FrozenP L h ws' ∧ FrozenR L h p ws ws' := by
  have hgood := op_good hP.good hop
  have hnoOwner := not_ownerMode hP
  have app : ∀ (B : WS Fm Qm) (new : List (Fact Fm Qm)),
      (∀ f ∈ new, ∀ o, f ≠ Fact.seal h o) → (∀ f ∈ new, ∀ c q g code, f ≠ Fact.guard c q g code) →
      (∀ f ∈ new, ∀ g a b H k b0 b1 rev, f ≠ Fact.grant g a b H k b0 b1 rev) →
      B.F = ws.F ++ new → FrozenR L h p ws B := by
    intro B new h1 h2 h3 hF
    obtain ⟨BF, Ba, Br, Bn⟩ := B
    simp only at hF; subst hF
    refine ⟨fun o => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩,
      fun c q code _ => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩,
      fun g a b H k b0 b1 rev _ hm => ?_, fun g a b H k b0 b1 rev hm hn => ?_,
      fun c q g code hm hn => ?_⟩
    · rcases List.mem_append.1 hm with hm | hm; exact hm; exact absurd rfl (h1 _ hm o)
    · rcases List.mem_append.1 hm with hm | hm; exact hm; exact absurd rfl (h2 _ hm c q SELF code)
    · rcases List.mem_append.1 hm with hm | hm; exact hm
      exact absurd rfl (h3 _ hm g a b H k b0 b1 rev)
    · rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn
      exact absurd rfl (h3 _ hm g a b H k b0 b1 rev)
    · rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn
      exact absurd rfl (h2 _ hm c q g code)
  have filt : ∀ (B : WS Fm Qm) (keep : Fact Fm Qm → Bool), B.F = ws.F.filter keep →
      (∀ o, keep (.seal h o) = true) →
      (∀ c q code, h ∈ scope L code → keep (.guard c q SELF code) = true) →
      FrozenR L h p ws B := by
    intro B keep hF hs hg
    obtain ⟨BF, Ba, Br, Bn⟩ := B
    simp only at hF; subst hF
    refine ⟨fun o => ⟨fun hm => (List.mem_filter.1 hm).1, fun hm => List.mem_filter.2 ⟨hm, hs o⟩⟩,
      fun c q code hh => ⟨fun hm => (List.mem_filter.1 hm).1,
        fun hm => List.mem_filter.2 ⟨hm, hg c q code hh⟩⟩,
      fun g a b H k b0 b1 rev _ hm => (List.mem_filter.1 hm).1,
      fun g a b H k b0 b1 rev hm hn => absurd (List.mem_filter.1 hm).1 hn,
      fun c q g code hm hn => absurd (List.mem_filter.1 hm).1 hn⟩
  have keepP : hasMode ws'.F h .frozen = true →
      ws'.regc = ws.regc ∨ (∃ rs, ws'.regc = ws.regc ++ rs ∧ ∀ r ∈ rs, r ∉ ws.alloc) →
      FrozenP L h ws' := by
    intro hmode hreg
    refine ⟨hmode, hgood.2.1 h hP.inAlloc, ?_, hgood.1⟩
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
          ∃ r q m s, f = Fact.rel r q m s := by
        intro f hf
        obtain ⟨⟨r, s⟩, he, rfl⟩ := List.mem_map.1 hf
        exact ⟨r, p, mode, s, rfl⟩
      refine ⟨keepP (hm_app hP (Or.inr hgood.1.uniq)) (Or.inr ⟨rs, rfl, hfr⟩), app _ _ ?_ ?_ ?_ rfl⟩
      · intro f hf o he; obtain ⟨_, _, _, _, rfl⟩ := hF f hf; cases he
      · intro f hf c q g code he; obtain ⟨_, _, _, _, rfl⟩ := hF f hf; cases he
      · intro f hf g a b H k b0 b1 rev he; obtain ⟨_, _, _, _, rfl⟩ := hF f hf; cases he
    · cases hop
  | installOp o code =>
    simp only [applyOp] at hop
    split at hop
    · cases hop
      exact ⟨keepP (hm_app hP (Or.inr hgood.1.uniq)) (Or.inl rfl), app _ _ (by simp) (by simp) (by simp) rfl⟩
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
          (Or.inl rfl), ?_⟩
        refine ⟨fun o' => ?_, fun c q code _ => ?_, fun g a b H k b0 b1 rev _ hm => ?_,
          fun g a b H k b0 b1 rev hm hn => ?_, fun c q g code hm hn => ?_⟩ <;>
          simp only [he] at * <;> first | exact Iff.rfl | exact hm | exact absurd hm hn
      · have hg1 := hgood.1
        simp only at hg1
        rw [he] at hg1
        refine ⟨keepP (by show hasMode (addF ws.F _) h .frozen = true; rw [he]; exact hm_app hP (Or.inl hg1))
          (Or.inl rfl), app _ [.seal r o] ?_ (by simp) (by simp) he⟩
        intro f hf o' he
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
      refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl),
        filt _ _ rfl (fun o' => ?_) (fun _ _ _ _ => by simp)⟩
      simp only [ne_eq, Fact.seal.injEq, not_and, decide_eq_true_eq]
      intro he; exact absurd he.symm hrh
    · cases hop
  | installGuard c code g =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      injection hop with hop; subst hop
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨_, hauth⟩, _⟩, _⟩ := hc
      obtain ⟨_, _, _, hau⟩ := guardAuth_spec hauth
      refine ⟨keepP (hm_app hP (Or.inr hgood.1.uniq)) (Or.inl rfl), ?_⟩
      refine ⟨fun o' => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩, ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
      · intro c' q code' hh
        refine ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩
        rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · simp only [List.mem_singleton, Fact.guard.injEq] at hm
          obtain ⟨rfl, rfl, hg, rfl⟩ := hm
          rcases hau with ⟨_, hown⟩ | ⟨hgr, _⟩
          · rcases (hown h hh).2 with h1 | h1
            · rw [hnoOwner] at h1; cases h1
            · exact absurd h1 hP.notRegc
          · exact absurd hg.symm hgr
      · intro g' a b H k b0 b1 rev _ hm
        rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
      · intro g' a b H k b0 b1 rev hm hn
        rcases List.mem_append.1 hm with hm | hm; exact absurd hm hn; simp at hm
      · intro c' q g' code' hm hn
        rcases List.mem_append.1 hm with hm | hm
        · exact absurd hm hn
        · simp only [List.mem_singleton, Fact.guard.injEq] at hm
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
          refine ⟨rfl, ?_⟩
          rcases hau with ⟨hs, _⟩ | ⟨_, e, he, hb, hH, _, _⟩
          · exact Or.inl hs
          · subst hb
            exact Or.inr ⟨e.a, e.H, e.kind, e.b0, e.b1, e.rev, grantOf_mem he, hH⟩
    · cases hop
  | removeGuard c =>
    simp only [applyOp] at hop
    split at hop
    · rename_i q g code hfind
      split at hop
      · rename_i hc
        cases hop
        refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl),
          filt _ _ rfl (fun o => by simp) (fun c' q' code' hh => ?_)⟩
        simp only [ne_eq, decide_eq_true_eq, Fact.guard.injEq, not_and]
        intro e1 e2 e3 e4
        subst e1 e2 e4
        unfold removeAuth at hc
        cases hgo : grantOf ws.F g with
        | none =>
          simp only [hgo, Bool.and_false, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq,
            Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true] at hc
          rcases hc.2 with h2 | h2
          · exact h2 e3.symm
          · have := h2 h hh
            rw [hP.isReg] at this; cases this
        | some e =>
          simp only [hgo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not, ne_eq] at hc
          rcases hc with ⟨_, h2⟩ | ⟨h2, _⟩
          · rcases h2 with h2 | h2
            · exact h2 e3.symm
            · have := h2 h hh
              rw [hP.isReg] at this; cases this
          · exact h2 e3.symm
      · cases hop
    · cases hop
  | grant g b H kind b0 b1 rev =>
    simp only [applyOp] at hop
    split at hop
    · rename_i hc
      cases hop
      simp only [Bool.and_eq_true, decide_eq_true_eq, fresh_iff, List.all_eq_true,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨_, hfr⟩, hbp⟩, _⟩, hH⟩, _⟩, _⟩ := hc
      refine ⟨keepP (hm_app hP (Or.inr hgood.1.uniq)) (Or.inl rfl), ?_⟩
      refine ⟨fun o' => ⟨fun hm => ?_, fun hm => List.mem_append_left _ hm⟩, ?_, ?_, ?_, ?_⟩
      · rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm
      · intro c q code _
        exact ⟨fun hm => by rcases List.mem_append.1 hm with hm | hm; exact hm; simp at hm,
          fun hm => List.mem_append_left _ hm⟩
      · intro g' a b' H' k b0' b1' rev' hh hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · simp only [List.mem_singleton, Fact.grant.injEq] at hm
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
          rcases (hH h hh).2 with h1 | h1
          · rw [hnoOwner] at h1; cases h1
          · exact absurd h1 hP.notRegc
      · intro g' a b' H' k b0' b1' rev' hm hn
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
    cases hgo : grantOf ws.F g with
    | none => simp [hgo] at hop
    | some e0 =>
    simp only [hgo] at hop
    split at hop
    · cases hop
      have hgS : g ≠ SELF := by
        intro he
        exact (hP.good.subjA _ (grantOf_mem hgo) g rfl).2 (by rw [he]; simp [SELF, genesisIds])
      refine ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl),
        filt _ _ rfl (fun o => by simp) (fun c q code _ => ?_)⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun he => hgS he.symm
    · cases hop
  | name s r =>
    simp only [applyOp] at hop
    split at hop
    · cases hop
      exact ⟨keepP (hm_app hP (Or.inr hgood.1.uniq)) (Or.inl rfl), app _ _ (by simp) (by simp) (by simp) rfl⟩
    · cases hop
  | unname s =>
    simp only [applyOp] at hop
    split at hop
    · cases hop
      exact ⟨keepP (hm_filt hP _ (by intros; simp)) (Or.inl rfl),
        filt _ _ rfl (fun o => by simp) (fun _ _ _ _ => by simp)⟩
    · cases hop

/-- **Inv-FROZEN (FS-8, MC-T3).** Let `h` be a frozen head registered in a
reachable state σ (so after `regc(h)`). For every admitted commit `σ → σ′`, by any
principal `p`, including `h`'s owner: "`{o : SEAL(h, o)}` is constant; the own
guards whose scope contains `h` are constant; no grant with `h ∈ H` is created;
existing grants with `h ∈ H` disappear only through MO8" (only `revoke` deletes
`GRANT` facts); and every new guard was installed by the committing principal,
own or under a grant to it that already existed and whose `H` contains the
guard's scope. -/
theorem inv_frozen {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} (hr : Reachable L σ)
    (hs : Step L σ σ') {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q code, h ∈ scope L code →
      (Fact.guard c q SELF code ∈ σ'.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
    (∀ g a b H k b0 b1 rev, h ∈ H →
      Fact.grant g a b H k b0 b1 rev ∈ σ'.F → Fact.grant g a b H k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F → g ≠ SELF →
      ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σ.F ∧ ∀ x ∈ scope L code, x ∈ H) := by
  have hG := good_reachable hr
  cases hs with
  | inv p o args w zf Z outs h' =>
    have E : ∀ g : Fact Fm Qm, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F) := fun g hg =>
      invoke_nonuser h' hg
    exact ⟨fun o => E _ rfl, fun c q code _ => E _ rfl,
      fun g a b H k b0 b1 rev _ hm => (E _ rfl).1 hm,
      fun c q g code hm hn => absurd ((E _ rfl).1 hm) hn⟩
  | mc p opsP M h' =>
    obtain ⟨ops, _, h', _⟩ := metaCommitP_ok h'
    obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h'
    have hP0 : FrozenP L h ⟨σ.F, σ.alloc, [], []⟩ :=
      ⟨(hasMode_iff hG.uniq).2 ⟨a, s, hrel⟩, (hG.subjA _ hrel h rfl).1, by simp, hG⟩
    obtain ⟨_, hR⟩ := applyOps_induct (L := L) (p := p) (P := FrozenP L h) (R := FrozenR L h p)
      (frozenR_refl L h p) (fun _ _ _ => frozenR_trans) (fun ws op ws' hP hop => op_frozen hP hop)
      ops _ 0 ws hP0 hws
    refine ⟨hR.seals, hR.own, hR.grants, fun c q g code hm hn hg => ?_⟩
    obtain ⟨rfl, hq⟩ := hR.newGuards c q g code hm hn
    rcases hq with hq | hq
    · exact absurd hq hg
    · exact hq

/-- Along any run from a reachable state where `h` is frozen, `h` stays frozen,
its writer set is constant, its own guards are constant, and every grant with
`h ∈ H` was already present. -/
theorem frozen_steps {L : Logic5 Fm Qm} {σ σ1 : State Fm Qm} (hr : Reachable L σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F) (h1 : Steps L σ σ1) :
    Reachable L σ1 ∧ Fact.rel h a .frozen s ∈ σ1.F ∧
      (∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F) ∧
      (∀ c q code, h ∈ scope L code →
        (Fact.guard c q SELF code ∈ σ1.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
      (∀ g a b H k b0 b1 rev, h ∈ H →
        Fact.grant g a b H k b0 b1 rev ∈ σ1.F → Fact.grant g a b H k b0 b1 rev ∈ σ.F) := by
  induction h1 with
  | refl => exact ⟨hr, hrel, fun _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ h => h⟩
  | @tail τ1 τ2 _ st ih =>
    obtain ⟨hr1, hrel1, hs1, ho1, hg1⟩ := ih
    obtain ⟨fs, fo, fg, _⟩ := inv_frozen hr1 st hrel1
    refine ⟨Steps.tail hr1 st, ?_, fun o => (fs o).trans (hs1 o),
      fun c q code hh => (fo c q code hh).trans (ho1 c q code hh),
      fun g a b H k b0 b1 rev hh hm => hg1 _ _ _ _ _ _ _ _ hh (fg _ _ _ _ _ _ _ _ hh hm)⟩
    cases st with
    | inv p o args w zf Z outs h' => exact (invoke_nonuser h' rfl).2 hrel1
    | mc p ops M h' =>
      obtain ⟨_, _, h', _⟩ := metaCommitP_ok h'
      exact meta_rel_mono h' _ _ _ _ hrel1

/-- **MC-T3 corollary (R2-T1 blocked in frozen mode).** From any reachable state
in which `h` is frozen, along every run by any principals, every commit that
changes `F|{h}` is an invocation of a program in the writer set of `h` as it was
in that state. -/
theorem frozen_writer_set_fixed {L : Logic5 Fm Qm} {σ σ1 σ2 : State Fm Qm} (hr : Reachable L σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : Steps L σ σ1) (h2 : Step L σ1 σ2) {f : Fact Fm Qm} (hu : f.isUser = true)
    (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke L σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal h o ∈ σ.F := by
  obtain ⟨_, _, hs1, _⟩ := frozen_steps hr hrel h1
  obtain ⟨p, o, args, w, zf, Z, outs, hinv, hseal⟩ := inv_seal h2 hu hc
  rw [hh] at hseal
  exact ⟨p, o, args, w, zf, Z, outs, hinv, (hs1 o).1 hseal⟩

/-- **MC-T8′(f) (frozen non-interference).** Let `σ_r` be a reachable state in
which `h` is a registered frozen head (for example the state at the end of
`regc(h)`). In every state σ reachable from `σ_r`, every `GUARD(c, q, g, κ)` with
`h ∈ scope(κ)` is either an own guard (`g = self`) that was present in `σ_r`, or a
guard under a grant `g` whose `GRANT(g, a, q, H, …)` with `h ∈ H` was present in
`σ_r`. Taking `σ_r` to be the post-state of `regc(h)`, and since no grant with
`h ∈ H` is created after `regc(h)` (`inv_frozen`), such a grant was created in
`regc(h)` (or the meta-commit minting `h` is `regc(h)` itself, which is the only
commit that can create a grant naming `h`). -/
theorem frozen_noninterference {L : Logic5 Fm Qm} {σr σ : State Fm Qm} (hr : Reachable L σr)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σr.F) (hs : Steps L σr σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → h ∈ scope L κ →
      (g = SELF ∧ Fact.guard c q g κ ∈ σr.F) ∨
      (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σr.F ∧ h ∈ H) := by
  induction hs with
  | refl =>
    intro c q g κ hm hh
    rcases (good_reachable hr).consent c q g κ hm with ⟨hg, _⟩ | ⟨hg, a, H, k, b0, b1, rev, hgr, hsc⟩
    · exact Or.inl ⟨hg, hm⟩
    · exact Or.inr ⟨hg, a, H, k, b0, b1, rev, hgr, hsc h hh⟩
  | @tail τ1 τ2 hs1 st ih =>
    intro c q g κ hm hh
    obtain ⟨hr1, hrel1, _, ho1, hg1⟩ := frozen_steps hr hrel hs1
    obtain ⟨_, fo, _, fnew⟩ := inv_frozen hr1 st hrel1
    by_cases hin : Fact.guard c q g κ ∈ τ1.F
    · exact ih c q g κ hin hh
    · by_cases hg : g = SELF
      · subst hg
        exact absurd ((fo c q κ hh).1 hm) hin
      · obtain ⟨a', H, k, b0, b1, rev, hgr, hsc⟩ := fnew c q g κ hm hin hg
        exact Or.inr ⟨hg, a', H, k, b0, b1, rev, hg1 _ _ _ _ _ _ _ _ (hsc h hh) hgr, hsc h hh⟩



/-! ## MC-T7 -/

/-- **MC-T7 (sovereignty), in every state.** "For every `GRANT[g]` that is defined,
revocable and granted by `p`, `metaCommit(σ, p, [revoke g])` is `ok`, and the
result contains no `GUARD(·, ·, g, ·)` and no `GRANT(g, …)`." It also removes
nothing else and leaves `Alloc` unchanged. -/
theorem sovereignty (L : Logic5 Fm Qm) (σ : State Fm Qm) {g : Nat} {e : GrantP}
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

/-- MC-T7 in membership form for reachable states (where `GRANT[g]` is defined
whenever a `GRANT(g, …)` fact is present). -/
theorem sovereignty_reachable {L : Logic5 Fm Qm} {σ : State Fm Qm} (hr : Reachable L σ)
    {g a b : Nat} {H : List Nat} {k : Kind} {b0 b1 : Nat}
    (hm : Fact.grant g a b H k b0 b1 true ∈ σ.F) :
    ∃ σ', metaCommitP L σ a [.revoke (.lit g)] [] = .ok σ' [] ∧
      (∀ c q κ, Fact.guard c q g κ ∉ σ'.F) ∧
      (∀ a' b' H' k' b0' b1' rev', Fact.grant g a' b' H' k' b0' b1' rev' ∉ σ'.F) :=
  let ⟨σ', h1, h2, h3, _⟩ := sovereignty L σ ((grantOf_iff (inv_uniq hr)).2 hm) rfl
  ⟨σ', h1, h2, h3⟩

/-! ## MC-T8′(a) -/

/-- **Inv-CONSENT (FS-8, MC-T8′(a)), with `scope ⊆ H`.** "For every present
`GUARD(c, q, g, κ)`: if `g = self`, then `q` owns every head in `scope(c)`;
otherwise `GRANT[g] = GRANT(g, a, q, H, …)` is defined and `scope(c) ⊆ H`." -/
theorem inv_consent {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      (g = SELF ∧ ∀ x ∈ scope L κ, owns σ.F q x = true) ∨
      (g ≠ SELF ∧ ∃ e : GrantP, grantOf σ.F g = some e ∧ e.b = q ∧ ∀ x ∈ scope L κ, x ∈ e.H) := by
  have hG := good_reachable h
  intro c q g κ hm
  rcases hG.consent c q g κ hm with ⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩
  · exact Or.inl ⟨h1, fun x hx => (owns_iff hG.uniq).2 (h2 x hx)⟩
  · exact Or.inr ⟨h1, ⟨a, q, H, k, b0, b1, rev⟩, (grantOf_iff hG.uniq).2 h2, rfl, h3⟩

/-- **MC-T7, no orphaned veto.** In every reachable state, every guard under a
grant has its grant defined (MO8 cascades). -/
theorem no_orphaned_veto {L : Logic5 Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → g ≠ SELF → (grantOf σ.F g).isSome := by
  intro c q g κ hm hg
  rcases inv_consent h c q g κ hm with ⟨h1, _⟩ | ⟨_, e, he, _⟩
  · exact absurd h1 hg
  · rw [he]; rfl

/-! ## MC-T8′(b) -/

/-- FS-4.4 locality and set-extensionality of a logic, in the form the core uses. -/
def Local (L : Logic5 Fm Qm) : Prop :=
  ∀ (κ : Fm) (S S' : Struct) (P : Params), (∀ r ∈ L.refs κ, SetEq (S r) (S' r)) →
    L.eval κ S P = L.eval κ S' P ∧ L.cost κ S P = L.cost κ S' P

/-- **MC-T8′(b) (verdict dependence).** "For a guard under grant `g` in a
reachable state, two constraint structures that agree on every reference to a
head in `H_g` give the same verdict and the same `E₀^{64}`" (any logic with
FS-4.4 locality; L₀: `L0_local`). -/
theorem foreign_verdict_dependence {L : Logic5 Fm Qm} (hL : Local L) {σ : State Fm Qm}
    (hr : Reachable L σ) {c q g : Nat} {κ : Fm} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF)
    {e : GrantP} (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    L.eval κ S P = L.eval κ S' P ∧ L.cost κ S P = L.cost κ S' P := by
  apply hL
  intro r hr'
  apply hag
  have hx : r.head ∈ scope L κ := List.mem_map_of_mem hr'
  rcases inv_consent hr c q g κ hm with ⟨h1, _⟩ | ⟨_, e', he', _, h2⟩
  · exact absurd h1 hg
  · rw [hgr] at he'; cases he'; exact h2 _ hx

/-! ## MC-T9′ -/

/-- **`removal_admitted` (MC-T9′).** The installer of any guard (`GUARD[c]`
defined) can remove it in one meta-commit, unless it is an own guard naming a
frozen head. No constraint is evaluated on that commit. Holds in every state. -/
theorem removal_admitted (L : Logic5 Fm Qm) (σ : State Fm Qm) {c q g : Nat} {κ : Fm}
    (hf : guardOf σ.F c = some (q, g, κ))
    (hok : g ≠ SELF ∨ ∀ x ∈ scope L κ, hasMode σ.F x .frozen = false) :
    metaCommitP L σ q [.removeGuard (.lit c)] [] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] := by
  have hc : removeAuth L q σ.F q g κ = true := by
    unfold removeAuth
    rcases hok with hg | hall
    · simp [hg]
    · have : (scope L κ).all (fun h => !hasMode σ.F h .frozen) = true := by
        simp only [List.all_eq_true, Bool.not_eq_true']; exact hall
      simp [this]
  have hadm : admissibleM σ.alloc [(MetaOp.removeGuard c : MetaOp Fm Qm)] = true := by
    simp [admissibleM, fresh, MetaOp.mints]
  have hadmP : admissibleMP L σ [(MetaOpP.removeGuard (.lit c) : MetaOpP Fm Qm)] [] = true := by
    simp [admissibleMP, admissible, fresh, MetaOpP.nMints]
  have hres : resolveP L [(MetaOpP.removeGuard (.lit c) : MetaOpP Fm Qm)] [] = .ok [.removeGuard c] := rfl
  simp only [metaCommitP, hadmP, hres, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [metaCommit, hadm, Bool.not_true, Bool.false_eq_true, ite_false, applyOps, applyOp, hf, hc,
    ite_true]
  rfl

/-- **`removal_admitted`, the grantor's side.** A guard under a revocable grant
can also be removed by the grantor if the grantor owns some head of its scope in
`H` (MO6 second disjunct). -/
theorem removal_by_grantor (L : Logic5 Fm Qm) (σ : State Fm Qm) {c q g p : Nat} {κ : Fm}
    (hf : guardOf σ.F c = some (q, g, κ)) (hg : g ≠ SELF) {e : GrantP} (he : grantOf σ.F g = some e)
    (hrev : e.rev = true) {x : Nat} (hx : x ∈ scope L κ) (hxH : x ∈ e.H) (hown : owns σ.F p x = true) :
    metaCommitP L σ p [.removeGuard (.lit c)] [] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] := by
  have hc : removeAuth L p σ.F q g κ = true := by
    unfold removeAuth
    have : ((scope L κ).any fun h => decide (h ∈ e.H) && owns σ.F p h) = true :=
      List.any_eq_true.2 ⟨x, hx, by simp [hxH, hown]⟩
    simp [he, hrev, hg, this]
  have hadm : admissibleM σ.alloc [(MetaOp.removeGuard c : MetaOp Fm Qm)] = true := by
    simp [admissibleM, fresh, MetaOp.mints]
  have hadmP : admissibleMP L σ [(MetaOpP.removeGuard (.lit c) : MetaOpP Fm Qm)] [] = true := by
    simp [admissibleMP, admissible, fresh, MetaOpP.nMints]
  have hres : resolveP L [(MetaOpP.removeGuard (.lit c) : MetaOpP Fm Qm)] [] = .ok [.removeGuard c] := rfl
  simp only [metaCommitP, hadmP, hres, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [metaCommit, hadm, Bool.not_true, Bool.false_eq_true, ite_false, applyOps, applyOp, hf, hc,
    ite_true]
  rfl

theorem lt_succ_fold (l : List Nat) : ∀ x ∈ l, x < l.foldr max 0 + 1 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih x hx; omega

/-- **`no_store_wide_brick` (MC-T9′).** From every state, some admitted commit
changes the state (a fresh registration of a nullary head; no constraint can
veto it). -/
theorem no_store_wide_brick (L : Logic5 Fm Qm) (σ : State Fm Qm) : ∃ σ', Step L σ σ' ∧ σ' ≠ σ := by
  let z := (σ.alloc ++ live L σ.F).foldr max 0 + 1
  have hz2 : z ∉ σ.alloc ++ live L σ.F := fun hz => Nat.lt_irrefl z (lt_succ_fold _ z hz)
  have hz : z ∉ σ.alloc := fun h => hz2 (List.mem_append_left _ h)
  have hzl : z ∉ live L σ.F := fun h => hz2 (List.mem_append_right _ h)
  refine ⟨⟨σ.F ++ [.rel z 0 .owner []], σ.alloc ++ [z]⟩,
    Step.mc 0 [.register [[]] .owner] [z] ?_, ?_⟩
  · have hadmP : admissibleMP L σ [(MetaOpP.register [[]] .owner : MetaOpP Fm Qm)] [z] = true := by
      simp [admissibleMP, admissible, fresh, MetaOpP.nMints, litsP, MetaOpP.litIdents, hz, hzl]
    have hres : resolveP L [(MetaOpP.register [[]] .owner : MetaOpP Fm Qm)] [z] =
        .ok [.register [z] [[]] .owner] := rfl
    simp only [metaCommitP, hadmP, hres, Bool.not_true, Bool.false_eq_true, ite_false]
    simp [metaCommit, admissibleM, applyOps, applyOp, fresh, hz, MetaOp.mints, installFails, guardIdx]
  · intro he
    have := congrArg (fun s : State Fm Qm => s.alloc.length) he
    simp at this

/-! ## MC-T14′(b, c) -/

theorem mem_vetoB {L : Logic5 Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c : Nat} :
    c ∈ vetoB L F F' dm dp p o ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧
      touches (scope L κ) (dm ++ dp) = true ∧ budgetHit L F F' dm dp p o g κ = true := by
  unfold vetoB
  rw [mem_dedup]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c', g, κ⟩, ⟨hx, hb⟩, rfl⟩
    obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
    exact ⟨q, g, κ, hm, ht, hb⟩
  · rintro ⟨q, g, κ, hm, ht, hb⟩
    exact ⟨⟨c, g, κ⟩, ⟨mem_trig.2 ⟨q, hm, ht⟩, hb⟩, rfl⟩

theorem mem_vetoV {L : Logic5 Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o c : Nat} :
    c ∈ vetoV L F F' dm dp p o ↔ ∃ q g κ, Fact.guard c q g κ ∈ F ∧
      touches (scope L κ) (dm ++ dp) = true ∧ violHit L F F' dm dp p o g κ = true := by
  unfold vetoV
  rw [mem_dedup]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c', g, κ⟩, ⟨hx, hb⟩, rfl⟩
    obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
    exact ⟨q, g, κ, hm, ht, hb⟩
  · rintro ⟨q, g, κ, hm, ht, hb⟩
    exact ⟨⟨c, g, κ⟩, ⟨mem_trig.2 ⟨q, hm, ht⟩, hb⟩, rfl⟩

/-- **MC-T14′(b) (fuel respected; Inv-CON).** In every admitted invocation, every
evaluated granted guard (`g ≠ self`, scope touched by `Δ`) has
`E₀^{64} ≤ fuel_c` and holds; every evaluated own guard holds. Holds in every
state. -/
theorem fuel_respected {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) {c q g : Nat} {κ : Fm}
    (hm : Fact.guard c q g κ ∈ σ.F)
    (ht : touches (scope L κ) (σ.F.filter (fun f => decide (f ∉ σ'.F)) ++
      σ'.F.filter (fun f => decide (f ∉ σ.F))) = true) :
    (g ≠ SELF → L.cost κ (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) ≤
      fuel σ.F g (deltaC (scope L κ) (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F))))) ∧
    L.eval κ (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o) = true := by
  obtain ⟨code0, del, ins, hI⟩ := invoke_ok h
  have hB : c ∉ vetoB L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
      (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o := by rw [hI.hB]; simp
  have hV : c ∉ vetoV L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
      (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o := by rw [hI.hV]; simp
  have nb : budgetHit L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
      (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o g κ = false := by
    cases e : budgetHit L σ.F σ'.F _ _ p o g κ
    · rfl
    · exact absurd (mem_vetoB.2 ⟨q, g, κ, hm, ht, e⟩) hB
  have nv : violHit L σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
      (σ'.F.filter (fun f => decide (f ∉ σ.F))) p o g κ = false := by
    cases e : violHit L σ.F σ'.F _ _ p o g κ
    · rfl
    · exact absurd (mem_vetoV.2 ⟨q, g, κ, hm, ht, e⟩) hV
  simp only [violHit, nb, Bool.not_false, Bool.true_and, Bool.not_eq_false'] at nv
  refine ⟨fun hg => ?_, nv⟩
  simp only [budgetHit, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at nb
  rcases nb with nb | nb
  · exact absurd hg nb
  · exact nb

/-! ## MC-T21(a) -/

/-- **MC-T21(a).** MO5 under a `kind = state` grant rejects every constraint that
is not a state constraint. -/
theorem state_grant_requires_stateC {L : Logic5 Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {c g : Nat}
    {code : Fm} (hop : applyOp L p ws (.installGuard c code g) = some ws') (hg : g ≠ SELF)
    {e : GrantP} (he : grantOf ws.F g = some e) (hk : e.kind = .state) :
    L.stateC code = true := by
  simp only [applyOp] at hop
  split at hop
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, _, _, hau⟩ := guardAuth_spec hc.1.1.2
    rcases hau with ⟨h1, _⟩ | ⟨_, e', he', _, _, hst, _⟩
    · exact absurd h1 hg
    · rw [he] at he'; cases he'; exact hst hk
  · cases hop


end G
end Quintessence.C5
