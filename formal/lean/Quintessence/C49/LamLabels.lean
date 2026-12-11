import Quintessence.C48.AllocFree

/-!
# `lam_labels`: `λ_o` and `Λ_w` typed on core failure labels (M8-3 remainder; C-4.9 obligation 3)

Status: **Machine-checked.**

FS-14: "`λ_o : Fail_o → 𝒫(CoreLabels)`" and "a set `Λ_w` of core labels". In Model-C4.5,
`Tmpl.lam : S.Op → Nat → Res Formula Query → Prop` and `Tmpl.LamW : Res … → Prop` read a
whole core result, whose `ok` payload carries the post-state **with `Alloc`** (F-021 §4,
C-4.8 M8-3: "`Tmpl.lam` still reads a core result"). Here:

* `CoreLabel` — the core failure labels of FS-7 (`unknown`, `malformed`, `tooLarge`,
  `forged`, `fail(ℓ)`, `sealed(H)`, `dead(I)`, `veto(B, V)`); `Res.label` reads one off a
  result (`ok` and the non-label `inadmissible` (M13) have none). `label_toRes` and
  `toRes_label` make labels and labelled results the same thing.
* `TmplVL S` — `TmplV` (F-021's alloc-free view for `α`, `rz`, `W_K`) with
  `lamL : S.Op → Nat → CoreLabel → Prop` and `LamWL : CoreLabel → Prop`;
  `TmplVL.toTmplV` embeds it (`lam o ℓ r := ∃ l, r.label = some l ∧ lamL o ℓ l`).
* `lam_labels` — **for every `TmplVL`, `λ` and `Λ_w` read the result only through its
  core label**: never true on an `ok` result (so no post-state and no `Alloc` is read),
  and equal on results with the same label. With `tmplV_forb`, all of C-11.2-FORB now
  holds by typing for `TmplVL` (`tmplVL_forb`).
* `LabelTyped K`, `labelTyped_iff_view` — a `TmplV` is an image of a `TmplVL` iff its
  `λ`, `Λ_w` hold only on labelled results (`LabelTyped`); `Cex.lam_reads_alloc_not_view`:
  a `λ` reading `Alloc` through `ok` is not an image (non-vacuity).
* transfer: `K_map`, `K_tb`, `K_gr`, `K_tr` are `LabelTyped` (all four `λ_o` match `fail`
  labels, all four `Λ_w = {malformed}`); `AccRVL` (∃ K : TmplVL) holds for `S_KV`, `S_TB`,
  `S_GR`, `S_TR` with the same (τ, κ, ν) as `acc_kv_kmap5`, `acc_tb5`, `acc_gr5`, `acc_tr5`
  (`acc_lam_corrected`), and `AccRVL → AccRV → AccR`, so MC-T10c transfers
  (`not_acc_clVL`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C49

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48
open Quintessence.C45 (AccR mrun5)
open Quintessence.C45.Acc (AccRK)

/-- FS-7's core failure labels (no `ok`, and not `inadmissible`, which is not a core
label, M13). -/
inductive CoreLabel where
  | unknown
  | malformed
  | tooLarge
  | forged
  | fail (l : Str)
  | sealed (H : List Nat)
  | dead (I : List Nat)
  | veto (B V : List Nat)
  deriving DecidableEq, Repr

/-- The core label of a result (`none` for `ok` and `inadmissible`). -/
def _root_.Quintessence.C43.Res.label : Res Formula Query → Option CoreLabel
  | .ok .. => none
  | .unknown => some .unknown
  | .malformed => some .malformed
  | .tooLarge => some .tooLarge
  | .forged => some .forged
  | .fail l => some (.fail l)
  | .inadmissible => none
  | .sealed H => some (.sealed H)
  | .dead I => some (.dead I)
  | .veto B V => some (.veto B V)

def CoreLabel.toRes : CoreLabel → Res Formula Query
  | .unknown => .unknown
  | .malformed => .malformed
  | .tooLarge => .tooLarge
  | .forged => .forged
  | .fail l => .fail l
  | .sealed H => .sealed H
  | .dead I => .dead I
  | .veto B V => .veto B V

theorem toRes_label (l : CoreLabel) : l.toRes.label = some l := by cases l <;> rfl

theorem label_toRes {r : Res Formula Query} {l : CoreLabel} (h : r.label = some l) : l.toRes = r := by
  cases r <;> simp [Res.label] at h <;> subst h <;> rfl

/-- **FS-14 template with `λ_o`, `Λ_w` typed on core labels**, over F-021's alloc-free view. -/
structure TmplVL (S : P2.Spec) where
  pK : Nat
  script : List SCommit
  slots : List (Nat × Nat × Nat)
  VK : List Nat
  tau : S.Op → Nat
  inp : S.Op → List Val → List Val
  inpQ : S.Ob → List Val → List Val
  rz : Theta → View → Commit → Option (S.Op × List Val)
  WK : Theta → View → S.Op → List Val → List (Nat × List Val)
  Q : S.Ob → Query
  decQ : S.Ob → Dec
  decO : S.Op → Dec
  alpha : Theta → View → SSt
  lamL : S.Op → Nat → CoreLabel → Prop
  LamWL : CoreLabel → Prop
  eta : Nat → Nat
  entCol : Option (Nat × Nat)

/-- The embedding: `λ_o(ℓ)` and `Λ_w` hold of a result iff they hold of its core label. -/
def TmplVL.toTmplV {S : P2.Spec} (K : TmplVL S) : TmplV S where
  pK := K.pK
  script := K.script
  slots := K.slots
  VK := K.VK
  tau := K.tau
  inp := K.inp
  inpQ := K.inpQ
  rz := K.rz
  WK := K.WK
  Q := K.Q
  decQ := K.decQ
  decO := K.decO
  alpha := K.alpha
  lam := fun o ℓ r => ∃ l, r.label = some l ∧ K.lamL o ℓ l
  LamW := fun r => ∃ l, r.label = some l ∧ K.LamWL l
  eta := K.eta
  entCol := K.entCol

/-- `λ`, `Λ_w` read a core result only through its core label. -/
def LabelOnly {S : P2.Spec} (lam : S.Op → Nat → Res Formula Query → Prop) (LamW : Res Formula Query → Prop) : Prop :=
  (∀ o ℓ r, lam o ℓ r → r.label ≠ none) ∧ (∀ r, LamW r → r.label ≠ none) ∧
  (∀ r r', r.label = r'.label → (∀ o ℓ, lam o ℓ r ↔ lam o ℓ r') ∧ (LamW r ↔ LamW r'))

/-- **`lam_labels`** (M8-3, remainder): for a template over core labels, `λ_o(ℓ)` and
`Λ_w` are false on every `ok` result (whatever its post-state and `Alloc`) and agree on
results with the same core label. -/
theorem lam_labels {S : P2.Spec} (K : TmplVL S) :
    LabelOnly K.toTmplV.toTmpl.lam K.toTmplV.toTmpl.LamW ∧
    (∀ o ℓ σ Z outs, ¬ K.toTmplV.toTmpl.lam o ℓ (.ok σ Z outs)) ∧
    (∀ σ Z outs, ¬ K.toTmplV.toTmpl.LamW (.ok σ Z outs)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro o ℓ r ⟨l, h, _⟩; rw [h]; simp
  · rintro r ⟨l, h, _⟩; rw [h]; simp
  · intro r r' h
    refine ⟨fun o ℓ => ?_, ?_⟩
    · show (∃ l, r.label = some l ∧ _) ↔ (∃ l, r'.label = some l ∧ _); rw [h]
    · show (∃ l, r.label = some l ∧ _) ↔ (∃ l, r'.label = some l ∧ _); rw [h]
  · rintro o ℓ σ Z outs ⟨l, h, _⟩; simp [Res.label] at h
  · rintro σ Z outs ⟨l, h, _⟩; simp [Res.label] at h

/-- **C-11.2-FORB by typing, complete** for `TmplVL`: `α`, `rz`, `W_K` take no `alloc`
(F-021's `tmplV_forb`), and `λ_o`, `Λ_w` take no core result payload. -/
theorem tmplVL_forb {S : P2.Spec} (K : TmplVL S) :
    AllocFree K.toTmplV.toTmpl ∧ LabelOnly K.toTmplV.toTmpl.lam K.toTmplV.toTmpl.LamW :=
  ⟨tmplV_forb _, (lam_labels K).1⟩

/-- `λ`, `Λ_w` hold only on labelled results. -/
def LabelTyped {S : P2.Spec} (K : TmplV S) : Prop :=
  (∀ o ℓ r, K.lam o ℓ r → r.label ≠ none) ∧ (∀ r, K.LamW r → r.label ≠ none)

/-- The label view of a `TmplV`. -/
def ofTmplV {S : P2.Spec} (K : TmplV S) : TmplVL S where
  pK := K.pK
  script := K.script
  slots := K.slots
  VK := K.VK
  tau := K.tau
  inp := K.inp
  inpQ := K.inpQ
  rz := K.rz
  WK := K.WK
  Q := K.Q
  decQ := K.decQ
  decO := K.decO
  alpha := K.alpha
  lamL := fun o ℓ l => K.lam o ℓ l.toRes
  LamWL := fun l => K.LamW l.toRes
  eta := K.eta
  entCol := K.entCol

theorem ofTmplV_toTmplV {S : P2.Spec} {K : TmplV S} (h : LabelTyped K) : (ofTmplV K).toTmplV = K := by
  cases K with
  | mk pK script slots VK tau inp inpQ rz WK Q decQ decO alpha lam LamW eta entCol =>
    simp only [ofTmplV, TmplVL.toTmplV, TmplV.mk.injEq, true_and, and_true]
    constructor
    · funext o ℓ r
      apply propext
      constructor
      · rintro ⟨l, hl, hk⟩; rwa [label_toRes hl] at hk
      · intro hk
        cases e : r.label with
        | none => exact absurd e (h.1 o ℓ r hk)
        | some l => exact ⟨l, rfl, by rwa [label_toRes e]⟩
    · funext r
      apply propext
      constructor
      · rintro ⟨l, hl, hk⟩; rwa [label_toRes hl] at hk
      · intro hk
        cases e : r.label with
        | none => exact absurd e (h.2 r hk)
        | some l => exact ⟨l, rfl, by rwa [label_toRes e]⟩

/-- A `TmplV` is a template over core labels iff it is `LabelTyped`. -/
theorem labelTyped_iff_view {S : P2.Spec} (K : TmplV S) : LabelTyped K ↔ ∃ KL : TmplVL S, KL.toTmplV = K := by
  refine ⟨fun h => ⟨ofTmplV K, ofTmplV_toTmplV h⟩, ?_⟩
  rintro ⟨KL, rfl⟩
  exact ⟨(lam_labels KL).1.1, (lam_labels KL).1.2.1⟩

/-- **Corrected accommodation relation** (M8-3 complete): the witness is a template over
the alloc-free view with label-typed `λ_o`, `Λ_w`. -/
def AccRVL (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ KL : TmplVL S, AccRK mr τ κ ν Γ S KL.toTmplV.toTmpl

theorem accRV_of_accRVL {mr : MRun} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec}
    (h : AccRVL mr τ κ ν Γ S) : AccRV mr τ κ ν Γ S :=
  let ⟨KL, hK⟩ := h; ⟨KL.toTmplV, hK⟩

theorem accR_of_accRVL {mr : MRun} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec}
    (h : AccRVL mr τ κ ν Γ S) : AccR mr τ κ ν Γ S := accR_of_accRV (accRV_of_accRVL h)

/-- **Transfer**: an `AccRK` witness that is `AllocFree` and whose label view is
`LabelTyped` gives `AccRVL`. -/
theorem accRVL_of_accRK {mr : MRun} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} {K : Tmpl S}
    (hF : AllocFree K) (hL : LabelTyped (ofTmpl K)) (h : AccRK mr τ κ ν Γ S K) : AccRVL mr τ κ ν Γ S :=
  ⟨ofTmplV (ofTmpl K), by rw [ofTmplV_toTmplV hL, ofTmpl_toTmpl hF]; exact h⟩

/-! ## The four templates' `λ_o`, `Λ_w` are label-typed -/

theorem kmap_labelTyped : LabelTyped (ofTmpl C44.Acc.KMap) := by
  refine ⟨fun o ℓ r h => ?_, fun r h => ?_⟩
  · change C44.Acc.kLam o ℓ r at h
    cases o <;> rcases ℓ with _ | _ | _ | _ | _ | ℓ <;> simp [C44.Acc.kLam] at h <;> subst h <;> simp [Res.label]
  · change r = .malformed at h; subst h; simp [Res.label]

theorem ktb_labelTyped : LabelTyped (ofTmpl C44.Acc2.KTB) := by
  refine ⟨fun o ℓ r h => ?_, fun r h => ?_⟩
  · change C44.Acc2.tLam o ℓ r at h
    cases o <;> rcases ℓ with _ | _ | _ | _ | _ | ℓ <;> simp [C44.Acc2.tLam] at h <;> subst h <;> simp [Res.label]
  · change r = .malformed at h; subst h; simp [Res.label]

theorem kgr_labelTyped : LabelTyped (ofTmpl C44.AccGR.KGr) := by
  refine ⟨fun o ℓ r h => ?_, fun r h => ?_⟩
  · change C44.AccGR.gLam o ℓ r at h
    cases o <;> rcases ℓ with _ | _ | _ | _ | _ | ℓ <;> simp [C44.AccGR.gLam] at h <;> subst h <;> simp [Res.label]
  · change r = .malformed at h; subst h; simp [Res.label]

theorem ktr_labelTyped : LabelTyped (ofTmpl C44.AccTR.KTR) := by
  refine ⟨fun o ℓ r h => ?_, fun r h => ?_⟩
  · change C44.AccTR.trLam o ℓ r at h
    cases o <;> rcases ℓ with _ | _ | _ | _ | _ | ℓ <;> simp [C44.AccTR.trLam] at h <;> subst h <;> simp [Res.label]
  · change r = .malformed at h; subst h; simp [Res.label]

/-- **MC-T12′, MC-T23, MC-T20, MC-T24 with alloc-free, label-typed templates** (Model-C4.5):
M8-3 complete for the four accommodations. -/
theorem acc_lam_corrected :
    AccRVL mrun5 .frozen .strict .strict genesis SKV ∧
    AccRVL mrun5 .frozen .transparent .strict genesis C44.Acc2.STB ∧
    AccRVL mrun5 .frozen .strict .strict genesis C44.AccGR.SGR ∧
    AccRVL mrun5 .frozen .strict .strict genesis C44.AccTR.STR :=
  ⟨accRVL_of_accRK kmap_allocFree kmap_labelTyped C45.Acc.accRK_kmap5,
   accRVL_of_accRK ktb_allocFree ktb_labelTyped C45.Acc.accRK_tb5,
   accRVL_of_accRK kgr_allocFree kgr_labelTyped C45.Acc.accRK_gr5,
   accRVL_of_accRK ktr_allocFree ktr_labelTyped accRK_tr5⟩

/-- **MC-T10c with label-typed templates**: `S_cl` is not accommodated (a fortiori). -/
theorem not_acc_clVL {srt : List Nat → List Nat} (hs : C44.ThG.ListFn srt) (κ : Kap) :
    ¬ AccRVL mrun5 .frozen κ .strict genesis (C44.ThG.SCl srt) :=
  fun h => not_acc_clV hs κ (accRV_of_accRVL h)

namespace Cex

/-- `K_map` (alloc-free view) with a `λ` that reads `Alloc` through the `ok` payload. -/
def kmapLamReadsAlloc : TmplV SKV :=
  { ofTmpl C44.Acc.KMap with lam := fun _ _ r => ∃ σ Z outs, r = .ok σ Z outs ∧ σ.alloc = [] }

/-- **Non-vacuity**: a `λ` reading the post-state's `Alloc` is not label-typed, hence not the
image of any `TmplVL`. -/
theorem lam_reads_alloc_not_view :
    ¬ LabelTyped kmapLamReadsAlloc ∧ ¬ ∃ KL : TmplVL SKV, KL.toTmplV = kmapLamReadsAlloc := by
  have h : ¬ LabelTyped kmapLamReadsAlloc := by
    intro h
    exact h.1 .put 0 (.ok ⟨[], []⟩ [] []) ⟨⟨[], []⟩, [], [], rfl, rfl⟩ rfl
  exact ⟨h, fun hv => h ((labelTyped_iff_view _).2 hv)⟩

end Cex

end Quintessence.C49
