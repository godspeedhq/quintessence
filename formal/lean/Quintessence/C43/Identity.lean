import Quintessence.C43.Preservation

/-!
# MC-T2 on Model-C4.3: Inv-ID, Inv-ENT, Inv-UNIQ, Inv-FRESH, Inv-NOABA, Inv-NORES

Status: **Machine-checked**, for every logic, every principal behaviour and every
admissible allocator choice. The concrete F-006 runs are rejected in
`C42/Checks.lean`.
-/

set_option linter.unusedSectionVars false

namespace Quintessence.C43

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem Steps.alloc_mono {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : Steps L σ σ')
    (hG : Good L σ.F σ.alloc) : ∀ x ∈ σ.alloc, x ∈ σ'.alloc := by
  induction h with
  | refl => exact fun x hx => hx
  | tail hs st ih => exact fun x hx => (step_good st (hs.good hG)).2.1 x (ih x hx)

/-- **Inv-ID (MC-T2).** "`live(F) ⊆ Alloc`" in every reachable state. -/
theorem inv_id {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ i ∈ live L σ.F, i ∈ σ.alloc :=
  (good_reachable h).liveA

/-- **Inv-ENT (MC-T2), state form.** "Every Ident at a value position of a user
fact is either a registered head, or a non-genesis Ident that is not the subject
of any `OP`, `GUARD` or `GRANT` fact" (here: of no defining fact at all). -/
theorem inv_ent {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ f ∈ σ.F, f.isUser = true → ∀ v ∈ f.vals,
      (∃ q m s, Fact.rel v q m s ∈ σ.F) ∨ (v ∉ genesisIds ∧ ∀ f' ∈ σ.F, f'.subj ≠ some v) :=
  (good_reachable h).ent

/-- **Inv-UNIQ (MC-T2).** "For every Ident `i`, at most one fact in `F` has the
form `REL(i, …)`, `OP(i, …)`, `GUARD(i, …)` or `GRANT(i, …)` (across all four
forms)." -/
theorem inv_uniq {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) : Uniq σ.F :=
  (good_reachable h).uniq

/-- Inv-UNIQ's consequence: "every defining fact present is defined in the sense
of FS-2.4". -/
theorem defined_of_present {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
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
theorem inv_fresh_invoke {L : Logic Fm Qm} {σ σ' : State Fm Qm}
    {p o args w zf Z outs} (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    ∀ z ∈ Z.map (fun e => e.2.2), z ∉ live L σ.F ∧ z ∉ σ.alloc := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  intro z hz
  have := (admissible_iff.1 hI.hadm).2 z hz
  exact ⟨this.2.1, this.1⟩

/-- **Inv-FRESH (MC-T2), meta-commits, every state.** -/
theorem inv_fresh_meta {L : Logic Fm Qm} {σ σ' : State Fm Qm}
    {p : Nat} {ops : List (MetaOpP Fm Qm)} {M M' : List Nat} (h : metaCommitP L σ p ops M = .ok σ' M') :
    ∀ z ∈ M', z ∉ live L σ.F ∧ z ∉ σ.alloc := by
  obtain ⟨_, _, _, rfl, hadm⟩ := metaCommitP_ok h
  intro z hz
  have := ((admissibleMP_iff.1 hadm).1.2) z hz
  exact ⟨this.2.1, this.1⟩

/-- Inv-FRESH in the C41 form: any Ident new in `Alloc` was not live. -/
theorem minted_not_in_state {L : Logic Fm Qm} {σ σ' : State Fm Qm}
    (hr : Reachable L σ) (_ : Step L σ σ') {z : Nat} (_ : z ∈ σ'.alloc) (hz : z ∉ σ.alloc) :
    z ∉ live L σ.F :=
  fun hl => hz (inv_id hr z hl)

/-- **Inv-NOABA (MC-T2).** "`Alloc` grows monotonically." -/
theorem never_reminted {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hr : Reachable L σ)
    (h : Steps L σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  Steps.alloc_mono h (good_reachable hr)

/-- **Inv-NOABA (MC-T2).** "No Ident is minted twice": a commit's minted Idents
are pairwise distinct and outside its pre-state's `Alloc`, which then contains
them. -/
theorem minted_once_invoke {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o args w zf Z outs}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    (Z.map (fun e => e.2.2)).Nodup ∧ (∀ z ∈ Z.map (fun e => e.2.2), z ∉ σ.alloc ∧ z ∈ σ'.alloc) := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  have := fresh_iff.1 hI.hfresh
  exact ⟨this.1, fun z hz => ⟨this.2 z hz, by rw [hI.halloc]; exact List.mem_append_right _ hz⟩⟩

theorem minted_once_meta {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat}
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
theorem no_resurrection {L : Logic Fm Qm} {σ σ' : State Fm Qm}
    (hr : Reachable L σ) (h : Steps L σ σ') {i : Nat} (ha : i ∈ σ.alloc)
    (hg : i ∉ genesisIds) (hl : i ∉ live L σ.F) : i ∉ live L σ'.F := by
  have hG := good_reachable hr
  induction h with
  | refl => exact hl
  | @tail σ1 σ2 hs st ih =>
    intro hl2
    have hG1 := hs.good hG
    rcases (step_good st hG1).2.2 i hl2 with h1 | h1 | h1
    · exact ih h1
    · exact h1 (Steps.alloc_mono hs hG i ha)
    · exact hg h1

end Quintessence.C43
