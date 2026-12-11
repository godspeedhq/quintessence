import Quintessence.C45.Model
import Quintessence.C44.Checks

/-!
# Model-C4.5: Part B core rows re-established (F-014)

Status: **Machine-checked.** Every theorem is stated on Model-C4.5's own objects
(`C45.Step`, `C45.Steps`, `C45.Reachable`, `metaCommitR5`, `respOf`) and proved
by transport from Model-C4.4 (F-012) along `step_iff_c44`, `reachable_iff_c44`
and `metaCommitR5_ok_iff` (admission and post-states are unchanged by C-4.5).

The **RECHECK** rows of C-4.5 part B (statements that inspect the `install`
payload or the meta-commit response) are re-proved here, not transported:
* B-T2b-bm `meta_setextR` and B-T2b-c `same_state_same_result_meta`: through
  `liftIdxR_equiv`; the `install` payloads (operation indices) are in fact
  **equal** (`meta_setextR_install_eq`), which is stronger than `MResEquiv`'s set
  equality.
* B-T7 `sovereignty`: restated with the **response** `respOf r = ok([])` (S2).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Quintessence.C45

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

theorem r44 {σ : St} (h : Reachable σ) : C44.Reachable σ := reachable_iff_c44.1 h
theorem s44 {σ σ' : St} (h : Step σ σ') : C44.Step σ σ' := step_iff_c44.1 h
theorem ss44 {σ σ' : St} (h : Steps σ σ') : C44.Steps σ σ' := steps_iff_c44.1 h

/-! ## MC-T1 (B-T1a, B-T1b) -/

/-- **MC-T1(a) (`inv_meta`) on Model-C4.5.** -/
theorem inv_meta :
    (∀ σ : St, Reachable σ →
      (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
      (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
      (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L0 code, isMetaHead x = false) ∧
      (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false)) ∧
    (∀ (σ σ' : St) (p : Nat) (ops : List MetaOpR) (M M' : List Nat),
      metaCommitR5 σ p ops M = .ok σ' M' → ∀ f : FactL, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F)) ∧
    (∀ (σ σ' : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))),
      invoke L0 σ p o args w zf = .ok σ' Z outs → ∀ g : FactL, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F)) :=
  ⟨fun σ h => C44.inv_meta.1 σ (r44 h),
   fun σ σ' p ops M M' h => C44.inv_meta.2.1 σ σ' p ops M M' (metaCommitR5_ok_iff.1 h),
   C44.inv_meta.2.2⟩

theorem inv_type {σ : St} (h : Reachable σ) : Typed σ.F := C44.inv_type (r44 h)
theorem inv_uniq {σ : St} (h : Reachable σ) : Uniq σ.F := C44.inv_uniq (r44 h)

/-- **MC-T1(b) (`inv_type'`)** on Model-C4.5. -/
theorem inv_type' {σ : St} (h : Reachable σ) :
    ∀ hd vs, Fact.user hd vs ∈ σ.F → ∃ q m s, relOf σ.F hd = some (q, m, s) ∧ sortsMatch s vs = true :=
  C44.inv_type' (r44 h)

theorem inv_typedFact {σ : St} (h : Reachable σ) : ∀ f ∈ σ.F, typedFact σ.F f = true :=
  C44.inv_typedFact (r44 h)

/-! ## MC-T2 (B-T2-id, -ent, -uniq, -fresh, -noaba, -nores) -/

theorem good_of_reach {σ : St} (h : Reachable σ) : Good L0 σ.F σ.alloc := C44.good_of_reach (r44 h)

theorem inv_id {σ : St} (h : Reachable σ) : ∀ i ∈ live L0 σ.F, i ∈ σ.alloc := C44.inv_id (r44 h)

theorem inv_ent {σ : St} (h : Reachable σ) :
    ∀ f ∈ σ.F, f.isUser = true → ∀ v ∈ f.vals,
      (∃ q m s, Fact.rel v q m s ∈ σ.F) ∨ (v ∉ genesisIds ∧ ∀ f' ∈ σ.F, f'.subj ≠ some v) :=
  C44.inv_ent (r44 h)

theorem defined_of_present {σ : St} (h : Reachable σ) :
    (∀ r p m s, Fact.rel r p m s ∈ σ.F → relOf σ.F r = some (p, m, s)) ∧
    (∀ o p c, Fact.op o p c ∈ σ.F → opOf σ.F o = some (p, c)) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ.F → guardOf σ.F c = some (q, g, κ)) ∧
    (∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ.F →
      grantOf σ.F g = some ⟨a, b, H, k, b0, b1, rev⟩) :=
  C44.defined_of_present (r44 h)

/-- **Inv-FRESH (MC-T2)**, Model-C4.5 meta-commits, every state. -/
theorem inv_fresh_meta {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitR5 σ p ops M = .ok σ' M') : ∀ z ∈ M', z ∉ live L0 σ.F ∧ z ∉ σ.alloc :=
  C44.inv_fresh_meta (metaCommitR5_ok_iff.1 h)

theorem never_reminted {σ σ' : St} (hr : Reachable σ) (h : Steps σ σ') : ∀ x ∈ σ.alloc, x ∈ σ'.alloc :=
  C44.never_reminted (r44 hr) (ss44 h)

theorem minted_once_meta {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitR5 σ p ops M = .ok σ' M') : M'.Nodup ∧ ∀ z ∈ M', z ∉ σ.alloc ∧ z ∈ σ'.alloc :=
  C44.minted_once_meta (metaCommitR5_ok_iff.1 h)

theorem no_resurrection {σ σ' : St} (hr : Reachable σ) (h : Steps σ σ') {i : Nat} (ha : i ∈ σ.alloc)
    (hg : i ∉ genesisIds) (hl : i ∉ live L0 σ.F) : i ∉ live L0 σ'.F :=
  C44.no_resurrection (r44 hr) (ss44 h) ha hg hl

/-! ## MC-T2b(b′, c) for Model-C4.5 meta-commits (RECHECK rows B-T2b-bm, B-T2b-c) -/

theorem liftIdxR_equiv (ops : List MetaOpR) (M : List Nat) {r1 r2 : MRes Formula Query}
    (h : MResEquiv r1 r2) : MResEquiv (liftIdxR ops M r1) (liftIdxR ops M r2) := by
  unfold liftIdxR
  cases resolveR ops M with
  | error => exact h
  | ok ops' =>
    cases r1 <;> cases r2 <;> simp only [liftIdx, MResEquiv] at h ⊢ <;> try exact h
    rename_i C1 C2
    rw [guardIdx_congr (fun x => h x) 0 ops']
    exact SetEq.refl _

/-- **MC-T2b(b′), Model-C4.5 meta-commits (`meta_setextR`)**, every pair of states
with set-equal facts and `Alloc`: `MResEquiv`, where `install` payloads (operation
index sets) are compared by set equality (C-4.5 S1). -/
theorem meta_setextR {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    MResEquiv (metaCommitR5 σ1 p ops M) (metaCommitR5 σ2 p ops M) := by
  rw [metaCommitR5_eq, metaCommitR5_eq]
  exact liftIdxR_equiv ops M (C44.meta_setextR hF hA p ops M)

/-- Stronger than `MResEquiv` (YES+): on set-equal states the `install` payloads
are **equal lists** of operation indices. -/
theorem meta_setextR_install_eq {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    {p : Nat} {ops : List MetaOpR} {M : List Nat} {I1 I2 : List Nat}
    (h1 : metaCommitR5 σ1 p ops M = .install I1) (h2 : metaCommitR5 σ2 p ops M = .install I2) : I1 = I2 := by
  obtain ⟨ops1, C1, hr1, hc1, rfl⟩ := metaCommitR5_install_iff.1 h1
  obtain ⟨ops2, C2, hr2, hc2, rfl⟩ := metaCommitR5_install_iff.1 h2
  rw [hr1] at hr2; cases hr2
  have := C44.meta_setextR hF hA p ops M
  rw [hc1, hc2] at this
  exact guardIdx_congr (fun x => this x) 0 ops1

/-- **MC-T2b(c), invocations**, on Model-C4.5 (invocations are unchanged). -/
theorem same_state_same_result {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : Reachable σ1) (_h2 : Reachable σ2) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv (invoke L0 σ1 p o args w zf) (invoke L0 σ2 p o args w zf) :=
  invoke_setext hF hA p o args w zf

/-- **MC-T2b(c), Model-C4.5 meta-commits.** -/
theorem same_state_same_result_meta {σ1 σ2 : St} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : Reachable σ1) (_h2 : Reachable σ2) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    MResEquiv (metaCommitR5 σ1 p ops M) (metaCommitR5 σ2 p ops M) :=
  meta_setextR hF hA p ops M

/-! ## MC-T3 (B-T3-seal, -frz, -perm) -/

theorem inv_seal {σ σ' : St} (hs : Step σ σ') {f : FactL} (hu : f.isUser = true)
    (hc : ¬ (f ∈ σ'.F ↔ f ∈ σ.F)) :
    ∃ p o args w zf Z outs, invoke L0 σ p o args w zf = .ok σ' Z outs ∧ Fact.seal f.head o ∈ σ.F :=
  C44.inv_seal (s44 hs) hu hc

theorem inv_frozen {σ σ' : St} (hr : Reachable σ) (hs : Step σ σ') {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ.F) :
    (∀ o, Fact.seal h o ∈ σ'.F ↔ Fact.seal h o ∈ σ.F) ∧
    (∀ c q code, h ∈ scope L0 code →
      (Fact.guard c q SELF code ∈ σ'.F ↔ Fact.guard c q SELF code ∈ σ.F)) ∧
    (∀ g a b H k b0 b1 rev, h ∈ H →
      Fact.grant g a b H k b0 b1 rev ∈ σ'.F → Fact.grant g a b H k b0 b1 rev ∈ σ.F) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ'.F → Fact.guard c q g code ∉ σ.F → g ≠ SELF →
      ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σ.F ∧ ∀ x ∈ scope L0 code, x ∈ H) :=
  C44.inv_frozen (r44 hr) (s44 hs) hrel

theorem frozen_writer_set_fixed {σ σ1 σ2 : St} (hr : Reachable σ)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σ.F)
    (h1 : Steps σ σ1) (h2 : Step σ1 σ2) {f : FactL} (hu : f.isUser = true)
    (hh : f.head = h) (hc : ¬ (f ∈ σ2.F ↔ f ∈ σ1.F)) :
    ∃ p o args w zf Z outs, invoke L0 σ1 p o args w zf = .ok σ2 Z outs ∧ Fact.seal h o ∈ σ.F :=
  C44.frozen_writer_set_fixed (r44 hr) hrel (ss44 h1) (s44 h2) hu hh hc

theorem frozen_steps {σ σ1 : St} (hr : Reachable σ) {h a : Nat} {s : List Srt}
    (hrel : Fact.rel h a .frozen s ∈ σ.F) (h1 : Steps σ σ1) :
    Fact.rel h a .frozen s ∈ σ1.F ∧ (∀ o, Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ.F) :=
  C44.frozen_steps (r44 hr) hrel (ss44 h1)

theorem perm_op {σ σ' : St} (hs : Step σ σ') : ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F :=
  C44.perm_op (s44 hs)

theorem perm_grant_irrev {σ σ' : St} (hs : Step σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F :=
  C44.perm_grant_irrev (s44 hs)

theorem steps_perm_op {σ σ' : St} (hs : Steps σ σ') : ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F :=
  C44.steps_perm_op (ss44 hs)

theorem steps_perm_grant_irrev {σ σ' : St} (hs : Steps σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F :=
  C44.steps_perm_grant_irrev (ss44 hs)

theorem step_rel_mono {σ σ' : St} (hs : Step σ σ') :
    ∀ r q m s, Fact.rel r q m s ∈ σ.F → Fact.rel r q m s ∈ σ'.F :=
  C44.step_rel_mono (s44 hs)

/-! ## MC-T5(b), MC-T21(c) -/

theorem inv_state {σ : St} (hr : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true → eval κ (idS σ.F) (metaParams q) = true :=
  C44.inv_state (r44 hr)

theorem inv_state_holds {σ : St} (hr : Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : L0.stateC κ = true) :
    L0.eval κ (idS σ.F) (metaParams q) = true :=
  C44.inv_state_holds (r44 hr) hm hst

theorem inv_state_holds' {σ : St} (hr : Reachable σ) {c q g : Nat} {κ : Formula}
    (hm : Fact.guard c q g κ ∈ σ.F) (hst : κ.stateC = true) : C44.holds κ σ.F = true :=
  C44.inv_state_holds' (r44 hr) hm hst

/-! ## MC-T7 (RECHECK B-T7) and MC-T9′ -/

/-- **MC-T7 (sovereignty), every state, C-4.5 form** (S2): the meta-commit
`[revoke g]` by the grantor is admitted with **response `ok([])`** (`respOf`) and
post-state σ′, and σ′ is σ minus exactly the `GRANT(g, …)` and `GUARD(·, ·, g, ·)`
facts, with the same `Alloc`. -/
theorem sovereignty (σ : St) {g : Nat} {e : GrantP}
    (hg : grantOf σ.F g = some e) (hrev : e.rev = true) :
    ∃ σ', metaCommitR5 σ e.a [.base (.revoke (.lit g))] [] = .ok σ' [] ∧
      respOf (metaCommitR5 σ e.a [.base (.revoke (.lit g))] []) = .okM [] ∧
      (∀ c q κ, Fact.guard c q g κ ∉ σ'.F) ∧
      (∀ a' b' H' k' b0' b1' rev', Fact.grant g a' b' H' k' b0' b1' rev' ∉ σ'.F) ∧
      (∀ f ∈ σ.F, f ∉ σ'.F → (∃ a' b' H' k' b0' b1' rev', f = .grant g a' b' H' k' b0' b1' rev') ∨
        ∃ c q κ, f = .guard c q g κ) ∧
      (∀ f ∈ σ'.F, f ∈ σ.F) ∧
      σ'.alloc = σ.alloc := by
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := C44.sovereignty σ hg hrev
  have h1' := metaCommitR5_ok_iff.2 h1
  exact ⟨σ', h1', by rw [h1']; rfl, h2, h3, h4, h5, h6⟩

theorem removal_admitted (σ : St) {c q g : Nat} {κ : Formula}
    (hf : guardOf σ.F c = some (q, g, κ))
    (hok : g ≠ SELF ∨ ∀ x ∈ scope L0 κ, hasMode σ.F x .frozen = false) :
    metaCommitR5 σ q [.base (.removeGuard (.lit c))] [] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] :=
  metaCommitR5_ok_iff.2 (C44.removal_admitted σ hf hok)

theorem removal_by_grantor (σ : St) {c q g p : Nat} {κ : Formula}
    (hf : guardOf σ.F c = some (q, g, κ)) (hg : g ≠ SELF) {e : GrantP} (he : grantOf σ.F g = some e)
    (hrev : e.rev = true) {x : Nat} (hx : x ∈ scope L0 κ) (hxH : x ∈ e.H) (hown : owns σ.F p x = true) :
    metaCommitR5 σ p [.base (.removeGuard (.lit c))] [] =
      .ok ⟨σ.F.filter (fun f => decide (f ≠ .guard c q g κ)), σ.alloc⟩ [] :=
  metaCommitR5_ok_iff.2 (C44.removal_by_grantor σ hf hg he hrev hx hxH hown)

theorem no_store_wide_brick (σ : St) : ∃ σ', Step σ σ' ∧ σ' ≠ σ := by
  obtain ⟨σ', h1, h2⟩ := C44.no_store_wide_brick σ
  exact ⟨σ', step_iff_c44.2 h1, h2⟩

/-! ## MC-T8′ (B-T8a, b, f, g) -/

theorem inv_consent {σ : St} (h : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      (g = SELF ∧ ∀ x ∈ scope L0 κ, owns σ.F q x = true) ∨
      (g ≠ SELF ∧ ∃ e : GrantP, grantOf σ.F g = some e ∧ e.b = q ∧ ∀ x ∈ scope L0 κ, x ∈ e.H) :=
  C44.inv_consent (r44 h)

theorem no_orphaned_veto {σ : St} (h : Reachable σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → g ≠ SELF → (grantOf σ.F g).isSome :=
  C44.no_orphaned_veto (r44 h)

theorem foreign_verdict_dependence_L0 {σ : St} (hr : Reachable σ) {c q g : Nat}
    {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF) {e : GrantP}
    (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    L0.eval κ S P = L0.eval κ S' P ∧ L0.cost κ S P = L0.cost κ S' P :=
  C44.foreign_verdict_dependence_L0 (r44 hr) hm hg hgr P hag

theorem frozen_noninterference {σr σ : St} (hr : Reachable σr)
    {h a : Nat} {s : List Srt} (hrel : Fact.rel h a .frozen s ∈ σr.F) (hs : Steps σr σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → h ∈ scope L0 κ →
      (g = SELF ∧ Fact.guard c q g κ ∈ σr.F) ∨
      (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ σr.F ∧ h ∈ H) :=
  C44.frozen_noninterference (r44 hr) hrel (ss44 hs)

theorem inv_gpg {σ : St} (h : Reachable σ) :
    ∀ c q g κ c' q' κ', Fact.guard c q g κ ∈ σ.F → Fact.guard c' q' g κ' ∈ σ.F → g ≠ SELF →
      c = c' ∧ q = q' ∧ κ = κ' :=
  C44.inv_gpg (r44 h)

theorem exposure_bound {σ σ' : St} (hr : Reachable σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0 σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L0.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) :=
  C44.exposure_bound (r44 hr) h pK VK

/-! ## MC-T25 -/

theorem atom_illsorted_false_reachable {σ : St} (hr : Reachable σ) {D : List Val}
    {N : Nat} {P : Params} {r : Ref} {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)}
    {q : Nat} {m : Mode} {ss : List Srt} (hrel : relOf σ.F r.head = some (q, m, ss))
    (hbad : sortsMatch ss (ts.map (evalT P env)) = false) :
    evalD D N (stS σ.F) P (.rel r ts) env ρ = false :=
  C44.atom_illsorted_false_reachable (r44 hr) hrel hbad

/-! ## Concrete checks re-run on Model-C4.5 (CHECK rows) -/

namespace Cex

open Quintessence.C43.Cex

theorem σK_reachable : Reachable KMapRun.σK := reachable_iff_c44.2 C44.Cex.σK_reachable

/-- B-T3-nv on Model-C4.5. -/
theorem frozen_sealed_reachable :
    ∃ σ, Reachable σ ∧ ∃ h a s o, Fact.rel h a .frozen s ∈ σ.F ∧ Fact.seal h o ∈ σ.F := by
  obtain ⟨σ, h1, h2⟩ := C44.Cex.frozen_sealed_reachable
  exact ⟨σ, reachable_iff_c44.2 h1, h2⟩

theorem Q0_reachable : Reachable Q0 := reachable_iff_c44.2 C44.Cex.Q0_reachable
theorem Q1_reachable : Reachable Q1 := reachable_iff_c44.2 C44.Cex.Q1_reachable

/-- **B-T8e on Model-C4.5** (`q1_blocked_repaired`). -/
theorem q1_blocked_repaired :
    metaCommitR5 genesis 1 C44.Cex.q1SetupR [7, 8, 9] = .ok Q0 [7, 8, 9] ∧
    Reachable Q0 ∧ Fact.rel 7 1 .frozen [.int] ∈ Q0.F ∧ Fact.seal 7 9 ∈ Q0.F ∧
    metaCommitR5 Q0 1 [.base (.grant 2 [] .transition 100 0 true)] [10] = .unauthorized 0 ∧
    metaCommitR5 Q0 1 [.base (.grant 2 [.lit 8] .transition 100 0 true)] [10] = .ok Q1 [10] ∧
    Reachable Q1 ∧
    metaCommitR5 Q1 2 [.base (.installGuard noIns (.lit 10))] [11] = .unauthorized 0 ∧
    invoke L0 Q1 3 9 [.int 5] [] z0 = .ok ⟨Q1.F ++ [.user 7 [.int 5]], Q1.alloc⟩ [] [] :=
  ⟨rfl, Q0_reachable, by decide, by decide, rfl, rfl, Q1_reachable, rfl, rfl⟩

/-- B-PH vectors on Model-C4.5. -/
theorem dep_step1_onebatch :
    metaCommitR5 genesis 1 C44.Cex.setupOne [7, 8, 9, 10, 11] = .ok ρ1 [7, 8, 9, 10, 11] := rfl

theorem placeholder_ill_defined_code :
    metaCommitR5 ρN 1 [.installOpS C44.Cex.codeNS [(C44.Cex.S7, .ph 0 0)]] [8] = .unauthorized 0 ∧
    metaCommitR5 genesis 1 [.base (.register [[.ident]] .owner), .installOpS C44.Cex.codeNS [(C44.Cex.S7, .ph 0 1)]]
      [7, 8] = .unauthorized 1 ∧
    metaCommitR5 genesis 1 [.base (.register [[.ident]] .owner), .installOpS C44.Cex.codeNS [(C44.Cex.S7, .ph 0 0)]]
      [7, 8] = .ok ⟨[.rel 7 1 .owner [.ident], .op 8 1 codeN], genesisIds ++ [7, 8]⟩ [7, 8] := ⟨rfl, rfl, rfl⟩

theorem ρF_reachable : Reachable ρF := reachable_iff_c44.2 C44.Cex.ρF_reachable

/-- B-T3-r2 on Model-C4.5. -/
theorem r2t1_blocked_repaired :
    Reachable ρF ∧
    metaCommitR5 ρF 1 [.installOpS C44.Cex.codeRogueS [(C44.Cex.S7, .lit 7)],
      .base (.seal (.lit 7) (.ph 0 0))] [8] = .unauthorized 1 ∧
    metaCommitR5 ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ 1 [.base (.seal (.lit 7) (.lit 8))] [] =
      .unauthorized 0 ∧
    invoke L0 ⟨ρF.F ++ [.op 8 1 codeRogue], ρF.alloc ++ [8]⟩ 1 8 [.id 7] [] z0 = .sealed [7] :=
  ⟨ρF_reachable, rfl, rfl, rfl⟩

/-- B-T2-chk on Model-C4.5. -/
theorem inv_id_attack_blocked_R :
    metaCommitR5 genesis 1 [.base (.grant 2 [.lit 99] .state 0 0 true)] [7] = .unauthorized 0 := rfl

theorem nores_attack_blocked_R :
    metaCommitR5 τ2 1 [.base (.grant 2 [.lit 8] .state 0 0 true)] [9] = .unauthorized 0 ∧ Reachable τ2 :=
  ⟨rfl, reachable_iff_c44.2 (C44.Cex.nores_attack_blocked_R).2.2.2⟩

theorem nores_code_constant_blocked_R :
    metaCommitR5 τ2 1 [.base (.installOp codeConst)] [9] = .unauthorized 0 := rfl

/-- B-T5c on Model-C4.5. -/
theorem inv_state_attack_blocked_R :
    metaCommitR5 genesis 1 C44.Cex.setupSR [7, 8, 9] = .ok s1 [7, 8, 9] ∧ Reachable s1 ∧
    invoke L0 s1 2 8 [] [] z10 = .veto [] [9] :=
  ⟨rfl, reachable_iff_c44.2 (C44.Cex.inv_state_attack_blocked_R).2.1, rfl⟩

/-- B-T6-chk on Model-C4.5. -/
theorem ρ1_reachable_R : Reachable ρ1 := reachable_iff_c44.2 C44.Cex.ρ1_reachable_R
theorem σA_reachable_R : Reachable σA := reachable_iff_c44.2 C44.Cex.σA_reachable_R
theorem σB_reachable_R : Reachable σB := reachable_iff_c44.2 C44.Cex.σB_reachable_R

/-- B-T8g-i on Model-C4.5. -/
theorem p11_second_guard_R :
    metaCommitR5 ρG 2 [.base (.installGuard noPost7 (.lit 8))] [9] = .ok ρG1 [9] ∧
    metaCommitR5 ρG1 2 [.base (.installGuard noPost7 (.lit 8))] [10] = .unauthorized 0 ∧
    metaCommitR5 ρG 2 [.base (.installGuard noPost7 (.lit 8)), .base (.installGuard noPost7 (.lit 8))]
      [9, 10] = .unauthorized 1 := ⟨rfl, rfl, rfl⟩

theorem ρE2_reachable_R : Reachable ρE2 := reachable_iff_c44.2 C44.Cex.ρE2_reachable_R
theorem ρX2_reachable_R : Reachable ρX2 := reachable_iff_c44.2 C44.Cex.ρX2_reachable_R

/-- B-T8g-neg on Model-C4.5 (the reachable state is Model-C4.5-reachable). -/
theorem exposure_every_invocation_false_R :
    Reachable ρE2 ∧ invoke L0 ρE2 3 8 [] [] z11 = .veto [10] [] ∧ GK ρE2.F 1 [7] = [9] :=
  ⟨ρE2_reachable_R, (C44.Cex.exposure_every_invocation_false_R).2.1, (C44.Cex.exposure_every_invocation_false_R).2.2.1⟩

/-- B-T14c on Model-C4.5. -/
theorem fuel_exhaustion_instance_R :
    Reachable ρE2 ∧ ∃ B V, invoke L0 ρE2 3 8 [] [] z11 = .veto B V ∧ 10 ∈ B :=
  ⟨ρE2_reachable_R, (C44.Cex.fuel_exhaustion_instance_R).2⟩

/-- B-T21b on Model-C4.5. -/
theorem z4_blocked_R :
    L0.stateC z4c = false ∧
    metaCommitR5 genesis 1 [.base (.register [[.ident]] .owner), .base (.grant 2 [.ph 0 0] .state 0 0 true)]
      [7, 8] = .ok z4s [7, 8] ∧
    metaCommitR5 z4s 2 [.base (.installGuard z4c (.lit 8))] [9] = .unauthorized 0 := ⟨rfl, rfl, rfl⟩

end Cex

end Quintessence.C45
