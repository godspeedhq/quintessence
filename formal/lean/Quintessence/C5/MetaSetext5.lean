import Quintessence.C5.Persist5

/-!
# MC-T2b(b′), (c) for C-5 meta-commits; `Setext5` discharged on L₅/E₅ (RC-24 (g), (h′))

Status: **Machine-checked** (phase 11). Port of C-4.12 `C43/MetaSetext.lean` (`applyOp_congr`,
`applyOps_congr`, `installFails_congr`, `metaCommit_setext`, `meta_setext`) to C-5's FS-6 machine
(`applyOp` on C-5 facts; placeholders resolved by `resolveP L`, which reads no state), generic over
any logic whose evaluator is set-extensional (`LSet`, `SetExt.lean`).

* **`meta_setext5`** — for every pair of states with `SetEq` facts and `SetEq` `Alloc`, every
  meta-commit with placeholders (same mint list) gives `MResEquiv5` results (any `LSet` logic);
* `meta_setext5_L5E`, **`setext5_L5E`** (`Setext5 (L5 H (cost5 H))`, every `H`, no hypothesis), hence
  MC-T26 (g), (h′) on L₅/E₅ without hypothesis: `persist_safe_eq5_L5E`, `serial_D2_eq5_L5E`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5.Persist5

open Quintessence.C43 (Val Srt Str SetEq uniq? uniq?_congr genesisIds isMetaHead storable SELF)
open Quintessence.C5
open Quintessence.Persistence
open Quintessence.C45.Persist (RecE)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

section Congr
variable {F1 F2 : List (Fact Fm Qm)}

theorem fresh_congr5 {a1 a2 : List Nat} (h : SetEq a1 a2) : fresh a1 = fresh a2 := by
  funext zs; unfold fresh
  rw [show (fun z => decide (z ∉ a1)) = (fun z => decide (z ∉ a2)) from funext fun z => by simp [h z]]

theorem relOf_congr5 (h : SetEq F1 F2) : relOf F1 = relOf F2 := funext fun _ => uniq?_congr (h.filterMap _)
theorem opOf_congr5' (h : SetEq F1 F2) : opOf F1 = opOf F2 := funext fun _ => uniq?_congr (h.filterMap _)
theorem guardOf_congr5 (h : SetEq F1 F2) : guardOf F1 = guardOf F2 := funext fun _ => uniq?_congr (h.filterMap _)
theorem grantOf_congr5' (h : SetEq F1 F2) : grantOf F1 = grantOf F2 := funext fun _ => uniq?_congr (h.filterMap _)

theorem owns_congr5 (h : SetEq F1 F2) : owns F1 = owns F2 := by
  funext p r; unfold owns; rw [relOf_congr5 h]
theorem hasMode_congr5 (h : SetEq F1 F2) : hasMode F1 = hasMode F2 := by
  funext r m; unfold hasMode; rw [relOf_congr5 h]
theorem registered_congr5 (h : SetEq F1 F2) : registered F1 = registered F2 := by
  funext r; unfold registered; rw [relOf_congr5 h]
theorem sortsOf_congr5 (h : SetEq F1 F2) : sortsOf F1 = sortsOf F2 := by
  funext r; unfold sortsOf; rw [relOf_congr5 h]
theorem findOp_congr5 (h : SetEq F1 F2) : findOp F1 = findOp F2 := by
  funext o; unfold findOp; rw [opOf_congr5' h]

theorem H1_congr5 {L : Logic5 Fm Qm} (h : SetEq F1 F2) : H1 L F1 = H1 L F2 := by
  funext ids m; unfold H1
  rw [show (fun i => decide (i ∈ live L F1 ∨ i ∈ m ∨ i ∈ genesisIds)) =
      (fun i => decide (i ∈ live L F2 ∨ i ∈ m ∨ i ∈ genesisIds)) from
    funext fun i => by simp [live_seteq5 h i]]
theorem H2_congr5 (h : SetEq F1 F2) : H2 F1 = H2 F2 := by
  funext hs; unfold H2; rw [registered_congr5 h]
theorem codeOK_congr5 {L : Logic5 Fm Qm} (h : SetEq F1 F2) : codeOK L F1 = codeOK L F2 := by
  funext c; unfold codeOK; rw [registered_congr5 h, sortsOf_congr5 h]
theorem any_congr5 (h : SetEq F1 F2) (q : Fact Fm Qm → Bool) : F1.any q = F2.any q := h.any q
theorem guardUnder_congr5 (h : SetEq F1 F2) : guardUnder F1 = guardUnder F2 := by
  funext g; unfold guardUnder; exact h.any _

theorem removeAuth_congr5 {L : Logic5 Fm Qm} (h : SetEq F1 F2) :
    (fun p q g c => removeAuth L p F1 q g c) = (fun p q g c => removeAuth L p F2 q g c) := by
  funext p q g c; unfold removeAuth; rw [hasMode_congr5 h, grantOf_congr5' h, owns_congr5 h]

theorem mem_addF5 {F : List (Fact Fm Qm)} {f x : Fact Fm Qm} : x ∈ addF F f ↔ x ∈ F ∨ x = f := by
  unfold addF; split
  · rename_i hf; constructor
    · exact Or.inl
    · rintro (h | rfl); exact h; exact hf
  · simp

/-- Related working copies: same facts and `Alloc` as sets, same `regc` and new guards. -/
def WSRel5 (a b : WS Fm Qm) : Prop :=
  SetEq a.F b.F ∧ SetEq a.alloc b.alloc ∧ a.regc = b.regc ∧ a.newGuards = b.newGuards

theorem guardAuth_congr5 {L : Logic5 Fm Qm} {p : Nat} {ws1 ws2 : WS Fm Qm} (hr : WSRel5 ws1 ws2) :
    guardAuth L p ws1 = guardAuth L p ws2 := by
  obtain ⟨hF, _, hR, _⟩ := hr
  funext code g; unfold guardAuth
  rw [owns_congr5 hF, hasMode_congr5 hF, grantOf_congr5' hF, guardUnder_congr5 hF, hR]

theorem applyOp_congr5 {L : Logic5 Fm Qm} {p : Nat} {ws1 ws2 : WS Fm Qm} (hr : WSRel5 ws1 ws2)
    (op : MetaOp Fm Qm) :
    (applyOp L p ws1 op = none ∧ applyOp L p ws2 op = none) ∨
    ∃ a b, applyOp L p ws1 op = some a ∧ applyOp L p ws2 op = some b ∧ WSRel5 a b := by
  have hGA := guardAuth_congr5 (L := L) (p := p) hr
  obtain ⟨hF, hA, hR, hN⟩ := hr
  have hRA := removeAuth_congr5 (L := L) hF
  cases op with
  | register rs sorts mode =>
    simp only [applyOp, fresh_congr5 hA]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA.append (SetEq.refl _), by rw [hR], hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | installOp o code =>
    simp only [applyOp, fresh_congr5 hA, codeOK_congr5 hF, H2_congr5 hF, H1_congr5 hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA.append (SetEq.refl _), hR, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | «seal» r o =>
    simp only [applyOp, owns_congr5 hF, findOp_congr5 hF, hasMode_congr5 hF, H1_congr5 hF, hR]
    cases hfo : findOp ws2.F o <;> simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
    · simp
    · split
      · exact Or.inr ⟨_, _, rfl, rfl, fun x => by simp only [mem_addF5, hF x], hA, rfl, hN⟩
      · exact Or.inl ⟨rfl, rfl⟩
  | «unseal» r o =>
    simp only [applyOp, owns_congr5 hF, hasMode_congr5 hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.filter _, hA, hR, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | installGuard c code g =>
    simp only [applyOp, fresh_congr5 hA, hGA, H2_congr5 hF, H1_congr5 hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA.append (SetEq.refl _), hR, by rw [hN]⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | removeGuard c =>
    simp only [applyOp, guardOf_congr5 hF]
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
    simp only [applyOp, fresh_congr5 hA, owns_congr5 hF, hasMode_congr5 hF, H2_congr5 hF, H1_congr5 hF, hR]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA.append (SetEq.refl _), rfl, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | revoke g =>
    simp only [applyOp, grantOf_congr5' hF]
    cases hgo : grantOf ws2.F g <;> simp only [Bool.false_eq_true, ite_false]
    · simp
    · split
      · exact Or.inr ⟨_, _, rfl, rfl, hF.filter _, hA, hR, hN⟩
      · exact Or.inl ⟨rfl, rfl⟩
  | name s r =>
    simp only [applyOp, owns_congr5 hF, any_congr5 hF, H1_congr5 hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.append (SetEq.refl _), hA, hR, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | unname s =>
    simp only [applyOp, any_congr5 hF]
    split
    · exact Or.inr ⟨_, _, rfl, rfl, hF.filter _, hA, hR, hN⟩
    · exact Or.inl ⟨rfl, rfl⟩

theorem applyOps_congr5 {L : Logic5 Fm Qm} {p : Nat} : ∀ (ops : List (MetaOp Fm Qm)) {ws1 ws2 : WS Fm Qm}
    (i : Nat), WSRel5 ws1 ws2 →
    (∃ k, applyOps L p ws1 ops i = .error k ∧ applyOps L p ws2 ops i = .error k) ∨
    ∃ a b, applyOps L p ws1 ops i = .ok a ∧ applyOps L p ws2 ops i = .ok b ∧ WSRel5 a b
  | [], _, _, _, hr => Or.inr ⟨_, _, rfl, rfl, hr⟩
  | op :: ops, ws1, ws2, i, hr => by
    simp only [applyOps]
    rcases applyOp_congr5 (L := L) (p := p) hr op with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
    · rw [h1, h2]; exact Or.inl ⟨i, rfl, rfl⟩
    · rw [h1, h2]; exact applyOps_congr5 ops (i + 1) hab

end Congr

theorem rows_congr5 {F1 F2 : List (Fact Fm Qm)} (h : SetEq F1 F2) (hd : Nat) : SetEq (rows F1 hd) (rows F2 hd) :=
  h.filterMap _

theorem idS_congr5 {F1 F2 : List (Fact Fm Qm)} (h : SetEq F1 F2) : ∀ r, SetEq (idS F2 r) (idS F1 r) := by
  intro r; cases r <;> simp only [idS, conS] <;> first | exact rows_congr5 h.symm _ | exact SetEq.refl _

theorem installFails_congr5 {L : Logic5 Fm Qm} (hL : LSet L) {p : Nat} {ws1 ws2 : WS Fm Qm} (hr : WSRel5 ws1 ws2) :
    installFails L p ws1 = installFails L p ws2 := by
  obtain ⟨hF, _, _, hN⟩ := hr
  unfold installFails
  rw [hN]
  congr 2
  apply List.filter_congr
  intro e _
  rw [show L.eval e.2.2 (idS ws1.F) (metaParams p) = L.eval e.2.2 (idS ws2.F) (metaParams p) from
    (hL.eval e.2.2 (fun r _ => idS_congr5 hF r) (PRelS.rfl5 _)).symm]
  simp only [hF (Fact.guard e.1 p e.2.1 e.2.2)]

/-- **MC-T2b(b′) for resolved C-5 meta-commits.** -/
theorem metaCommit_setext5 {L : Logic5 Fm Qm} (hL : LSet L) {σ1 σ2 : State Fm Qm} (hF : SetEq σ1.F σ2.F)
    (hA : SetEq σ1.alloc σ2.alloc) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    MResEquiv5 (metaCommit L σ1 p ops) (metaCommit L σ2 p ops) := by
  unfold metaCommit admissibleM
  rw [fresh_congr5 hA]
  split
  · trivial
  have hr : WSRel5 (⟨σ1.F, σ1.alloc, [], []⟩ : WS Fm Qm) ⟨σ2.F, σ2.alloc, [], []⟩ := ⟨hF, hA, rfl, rfl⟩
  rcases applyOps_congr5 (L := L) (p := p) ops 0 hr with ⟨k, h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only
    rw [installFails_congr5 hL hab]
    split
    · rfl
    · exact ⟨hab.1, hab.2.1, rfl⟩

/-- **MC-T2b(b′), C-5 meta-commits with placeholders** (any `LSet` logic). -/
theorem meta_setext5 {L : Logic5 Fm Qm} (hL : LSet L) {σ1 σ2 : State Fm Qm} (hF : SetEq σ1.F σ2.F)
    (hA : SetEq σ1.alloc σ2.alloc) (p : Nat) (ops : List (MetaOpP Fm Qm)) (M : List Nat) :
    MResEquiv5 (metaCommitP L σ1 p ops M) (metaCommitP L σ2 p ops M) := by
  unfold metaCommitP admissibleMP
  rw [admissible_seteq5 (σ1 := σ1) (σ2 := σ2) hF hA (litsP L ops) (zs1 := M) (zs2 := M) (List.Perm.refl _)]
  split
  · trivial
  split
  · rfl
  · exact metaCommit_setext5 hL hF hA p _

/-- `Setext5` for every `LSet` logic. -/
theorem setext5_of_lset {L : Logic5 Fm Qm} (hL : LSet L) : Setext5 L :=
  ⟨fun hF hA p o args w zf => hL.invoke_setext hF hA p o args w zf,
   fun hF hA p ops M => meta_setext5 hL hF hA p ops M⟩

/-- **`Setext5` on L₅/E₅, every `H`, no hypothesis.** -/
theorem setext5_L5E (H : Str → Str) : Setext5 (L5 H (cost5 H)) := setext5_of_lset (lsetL5E H)

/-- **MC-T26(g)(ii) on L₅/E₅, no set-extensionality hypothesis.** -/
theorem persist_safe_eq5_L5E (H : Str → Str) {V : Type} {fm : FailureModel V}
    {M : Mechanism (State Formula Query) V} {d₀ : Img V} (hC : CorrectEq5 fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis) {d : Img V} {σ : State Formula Query}
    (h : SysReach (tsys5 (L5 H (cost5 H))) fm M d₀ genesis d σ) :
    M.clean d ∧ RecE StEq5 M d σ ∧ ∃ σ₁, StEq5 σ σ₁ ∧ Reachable (L5 H (cost5 H)) σ₁ :=
  persist_safe_eq5 (setext5_L5E H) hC h0c h0r h

/-- **MC-T26(h′) on L₅/E₅, no set-extensionality hypothesis.** -/
theorem serial_D2_eq5_L5E (H : Str → Str) {V : Type} {fm : FailureModel V}
    {M : Mechanism (State Formula Query) V} {d₀ : Img V} (hC : CorrectEq5 fm M) (h0c : M.clean d₀)
    (h0r : M.recover d₀ = some genesis) {d : Img V} {hist : List (State Formula Query)} {a : Nat}
    (h : Quintessence.C47.Block.TraceE (T := tsys5 (L5 H (cost5 H))) StEq5 fm M d₀ genesis d hist a) :
    ∃ σ rest, hist = σ :: rest ∧ SysReach (tsys5 (L5 H (cost5 H))) fm M d₀ genesis d σ ∧ M.clean d ∧
      RecE StEq5 M d σ ∧ (∃ σ₁, StEq5 σ σ₁ ∧ Reachable (L5 H (cost5 H)) σ₁) ∧ a ≤ rest.length :=
  serial_D2_eq5 (setext5_L5E H) hC h0c h0r h

end Quintessence.C5.Persist5
