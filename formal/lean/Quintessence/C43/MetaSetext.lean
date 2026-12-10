import Quintessence.C43.Targets

/-!
# MC-T2b(b′, c) for meta-commits (set-extensionality of `metaCommitP`)

Status: **Machine-checked.** For **every** pair of states with `SetEq` facts and
`SetEq` `Alloc`, every meta-commit (as written, with the same mint list) gives
`MResEquiv` results (`meta_setext`); two histories reaching `SetEq` states give
equivalent results (`same_state_same_result_meta`). This closes F-008 open item 2.

The operations' authorisation reads `F_ws` only through `relOf`, `opOf`,
`guardOf`, `grantOf` (unique-or-undefined, hence set-extensional:
`uniq?_congr`), membership tests (`any`, `∈`) and `live`; each is shown
set-extensional below, and the working copies stay related (`WSRel`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C43

section Congr
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {F1 F2 : List (Fact Fm Qm)}

theorem fresh_congr {a1 a2 : List Nat} (h : SetEq a1 a2) : fresh a1 = fresh a2 := by
  funext zs; unfold fresh
  rw [show (fun z => decide (z ∉ a1)) = (fun z => decide (z ∉ a2)) from funext fun z => by simp [h z]]

theorem relOf_congr (h : SetEq F1 F2) : relOf F1 = relOf F2 := funext fun _ => uniq?_congr (h.filterMap _)
theorem opOf_congr' (h : SetEq F1 F2) : opOf F1 = opOf F2 := funext fun _ => uniq?_congr (h.filterMap _)
theorem guardOf_congr (h : SetEq F1 F2) : guardOf F1 = guardOf F2 := funext fun _ => uniq?_congr (h.filterMap _)
theorem grantOf_congr (h : SetEq F1 F2) : grantOf F1 = grantOf F2 := funext fun _ => uniq?_congr (h.filterMap _)

theorem owns_congr (h : SetEq F1 F2) : owns F1 = owns F2 := by
  funext p r; unfold owns; rw [relOf_congr h]
theorem hasMode_congr (h : SetEq F1 F2) : hasMode F1 = hasMode F2 := by
  funext r m; unfold hasMode; rw [relOf_congr h]
theorem registered_congr (h : SetEq F1 F2) : registered F1 = registered F2 := by
  funext r; unfold registered; rw [relOf_congr h]
theorem sortsOf_congr (h : SetEq F1 F2) : sortsOf F1 = sortsOf F2 := by
  funext r; unfold sortsOf; rw [relOf_congr h]
theorem findOp_congr (h : SetEq F1 F2) : findOp F1 = findOp F2 := by
  funext o; unfold findOp; rw [opOf_congr' h]

theorem live_congr {L : Logic Fm Qm} (h : SetEq F1 F2) : SetEq (live L F1) (live L F2) := by
  intro x; simp only [live, List.mem_flatMap]
  exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, (h f).1 hf, hx⟩, fun ⟨f, hf, hx⟩ => ⟨f, (h f).2 hf, hx⟩⟩

theorem H1_congr {L : Logic Fm Qm} (h : SetEq F1 F2) : H1 L F1 = H1 L F2 := by
  funext ids m; unfold H1
  rw [show (fun i => decide (i ∈ live L F1 ∨ i ∈ m ∨ i ∈ genesisIds)) =
      (fun i => decide (i ∈ live L F2 ∨ i ∈ m ∨ i ∈ genesisIds)) from
    funext fun i => by simp [live_congr h i]]
theorem H2_congr (h : SetEq F1 F2) : H2 F1 = H2 F2 := by
  funext hs; unfold H2; rw [registered_congr h]
theorem codeOK_congr {L : Logic Fm Qm} (h : SetEq F1 F2) : codeOK L F1 = codeOK L F2 := by
  funext c; unfold codeOK; rw [registered_congr h, sortsOf_congr h]
theorem any_congr (h : SetEq F1 F2) (q : Fact Fm Qm → Bool) : F1.any q = F2.any q := h.any q
theorem guardUnder_congr (h : SetEq F1 F2) : guardUnder F1 = guardUnder F2 := by
  funext g; unfold guardUnder; exact h.any _

theorem removeAuth_congr {L : Logic Fm Qm} (h : SetEq F1 F2) :
    (fun p q g c => removeAuth L p F1 q g c) = (fun p q g c => removeAuth L p F2 q g c) := by
  funext p q g c; unfold removeAuth; rw [hasMode_congr h, grantOf_congr h, owns_congr h]

theorem mem_addF {F : List (Fact Fm Qm)} {f x : Fact Fm Qm} : x ∈ addF F f ↔ x ∈ F ∨ x = f := by
  unfold addF; split
  · rename_i hf; constructor
    · exact Or.inl
    · rintro (h | rfl); exact h; exact hf
  · simp

/-- Related working copies: same facts and `Alloc` as sets, same `regc` and new guards. -/
def WSRel (a b : WS Fm Qm) : Prop :=
  SetEq a.F b.F ∧ SetEq a.alloc b.alloc ∧ a.regc = b.regc ∧ a.newGuards = b.newGuards

theorem guardAuth_congr {L : Logic Fm Qm} {p : Nat} {ws1 ws2 : WS Fm Qm} (hr : WSRel ws1 ws2) :
    guardAuth L p ws1 = guardAuth L p ws2 := by
  obtain ⟨hF, _, hR, _⟩ := hr
  funext code g; unfold guardAuth
  rw [owns_congr hF, hasMode_congr hF, grantOf_congr hF, guardUnder_congr hF, hR]

theorem applyOp_congr {L : Logic Fm Qm} {p : Nat} {ws1 ws2 : WS Fm Qm} (hr : WSRel ws1 ws2)
    (op : MetaOp Fm Qm) :
    (applyOp L p ws1 op = none ∧ applyOp L p ws2 op = none) ∨
    ∃ a b, applyOp L p ws1 op = some a ∧ applyOp L p ws2 op = some b ∧ WSRel a b := by
  have hGA := guardAuth_congr (L := L) (p := p) hr
  obtain ⟨hF, hA, hR, hN⟩ := hr
  have hRA := removeAuth_congr (L := L) hF
  cases op with
  | register rs sorts mode =>
    simp only [applyOp, fresh_congr hA]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA.append (SetEq.refl _), by rw [hR], hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | installOp o code =>
    simp only [applyOp, fresh_congr hA, codeOK_congr hF, H2_congr hF, H1_congr hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA.append (SetEq.refl _), hR, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | «seal» r o =>
    simp only [applyOp, owns_congr hF, findOp_congr hF, hasMode_congr hF, H1_congr hF, hR]
    cases hfo : findOp ws2.F o <;> simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
    · simp
    · split
      · exact Or.inr ⟨_, _, rfl, rfl, fun x => by simp only [mem_addF, hF x], hA, rfl, hN⟩
      · exact Or.inl ⟨rfl, rfl⟩
  | «unseal» r o =>
    simp only [applyOp, owns_congr hF, hasMode_congr hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.filter _, hA, hR, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | installGuard c code g =>
    simp only [applyOp, fresh_congr hA, hGA, H2_congr hF, H1_congr hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA.append (SetEq.refl _), hR, by rw [hN]⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | removeGuard c =>
    simp only [applyOp, guardOf_congr hF]
    split
    · rename_i q g code _
      have : removeAuth L p ws1.F q g code = removeAuth L p ws2.F q g code :=
        congrFun (congrFun (congrFun (congrFun hRA p) q) g) code
      rw [this]
      split
      · exact Or.inr ⟨_, _, rfl, rfl, hF.filter _, hA, hR, hN⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | grant g b H kind b0 b1 rev =>
    simp only [applyOp, fresh_congr hA, owns_congr hF, hasMode_congr hF, H2_congr hF, H1_congr hF, hR]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA.append (SetEq.refl _), rfl, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | revoke g =>
    simp only [applyOp, grantOf_congr hF]
    cases hgo : grantOf ws2.F g <;> simp only [Bool.false_eq_true, ite_false]
    · simp
    · split
      · exact Or.inr ⟨_, _, rfl, rfl, hF.filter _, hA, hR, hN⟩
      · exact Or.inl ⟨rfl, rfl⟩
  | name s r =>
    simp only [applyOp, owns_congr hF, any_congr hF, H1_congr hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA, hR, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | unname s =>
    simp only [applyOp, any_congr hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.filter _, hA, hR, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩

theorem applyOps_congr {L : Logic Fm Qm} {p : Nat} : ∀ (ops : List (MetaOp Fm Qm)) {ws1 ws2 : WS Fm Qm}
    (i : Nat), WSRel ws1 ws2 →
    (∃ k, applyOps L p ws1 ops i = .error k ∧ applyOps L p ws2 ops i = .error k) ∨
    ∃ a b, applyOps L p ws1 ops i = .ok a ∧ applyOps L p ws2 ops i = .ok b ∧ WSRel a b
  | [], _, _, _, hr => Or.inr ⟨_, _, rfl, rfl, hr⟩
  | op :: ops, ws1, ws2, i, hr => by
    simp only [applyOps]
    rcases applyOp_congr (L := L) (p := p) hr op with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
    · rw [h1, h2]; exact Or.inl ⟨i, rfl, rfl⟩
    · rw [h1, h2]; exact applyOps_congr ops (i + 1) hab

end Congr

theorem rows_congr {F1 F2 : List FactL} (h : SetEq F1 F2) (hd : Nat) : SetEq (rows F1 hd) (rows F2 hd) :=
  h.filterMap _

theorem idS_congr {F1 F2 : List FactL} (h : SetEq F1 F2) : ∀ r, SetEq (idS F2 r) (idS F1 r) := by
  intro r; cases r <;> simp only [idS, conS] <;> first | exact rows_congr h.symm _ | exact SetEq.refl _

theorem installFails_congr {p : Nat} {ws1 ws2 : WS Formula Query} (hr : WSRel ws1 ws2) :
    installFails L0 p ws1 = installFails L0 p ws2 := by
  obtain ⟨hF, _, _, hN⟩ := hr
  unfold installFails
  rw [hN]
  congr 2
  apply List.filter_congr
  intro e _
  rw [show L0.eval e.2.2 (idS ws1.F) (metaParams p) = L0.eval e.2.2 (idS ws2.F) (metaParams p) from
    (set_extensionality e.2.2 (idS_congr hF) (metaParams p) 64).1.symm]
  simp only [hF (Fact.guard e.1 p e.2.1 e.2.2)]

/-- **MC-T2b(b′) for resolved meta-commits.** -/
theorem metaCommit_setext {σ1 σ2 : StL} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p : Nat) (ops : List (MetaOp Formula Query)) :
    MResEquiv (metaCommit L0 σ1 p ops) (metaCommit L0 σ2 p ops) := by
  unfold metaCommit admissibleM
  rw [fresh_congr hA]
  split
  · trivial
  have hr : WSRel (⟨σ1.F, σ1.alloc, [], []⟩ : WS Formula Query) ⟨σ2.F, σ2.alloc, [], []⟩ :=
    ⟨hF, hA, rfl, rfl⟩
  rcases applyOps_congr (L := L0) (p := p) ops 0 hr with ⟨k, h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only
    rw [installFails_congr hab]
    split
    · exact SetEq.refl _
    · exact ⟨hab.1, hab.2.1, rfl⟩

/-- **MC-T2b(b′), meta-commits (`meta_setext`).** For **every** pair of states with
`SetEq` facts and `SetEq` `Alloc`, every meta-commit (as written, same mint list)
gives `MResEquiv` results. -/
theorem meta_setext {σ1 σ2 : StL} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p : Nat) (ops : List (MetaOpP Formula Query)) (M : List Nat) :
    MResEquiv (metaCommitP L0 σ1 p ops M) (metaCommitP L0 σ2 p ops M) := by
  unfold metaCommitP admissibleMP
  rw [admissible_seteq (σ1 := σ1) (σ2 := σ2) hF hA (litsP L0 ops) (zs1 := M) (zs2 := M) (List.Perm.refl _)]
  split
  · trivial
  split
  · rfl
  · exact metaCommit_setext hF hA p _

/-- **MC-T2b(c), meta-commits.** Two histories reaching `SetEq` states give
`MResEquiv` results for every meta-commit. -/
theorem same_state_same_result_meta {σ1 σ2 : StL} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : Reachable L0 σ1) (_h2 : Reachable L0 σ2) (p : Nat) (ops : List (MetaOpP Formula Query))
    (M : List Nat) : MResEquiv (metaCommitP L0 σ1 p ops M) (metaCommitP L0 σ2 p ops M) :=
  meta_setext hF hA p ops M

end Quintessence.C43
