import Quintessence.C47.Faith.Tmpl
import Quintessence.C48.VectorsTR

/-!
# C-11.2-FORB corrected: template functions typed on the alloc-free view (F-021, divergence 3 of F-018)

Status: **Machine-checked.**

F-018 (`C47.Faith.tmpl_reads_alloc`) showed that "by typing, `Tmpl.α`, `Tmpl.rz` … take
no `alloc` argument" is false: `α`, `rz` (and `W_K`) take `St`, which carries `alloc`.
Here:

* `TmplV S` — templates whose `α`, `rz`, `W_K` take the **alloc-free view** `List FactL`
  (the fact set `F`) instead of `St`; `TmplV.toTmpl` embeds them into `Tmpl S`
  (`σ ↦ σ.F`). `Q` and the decoders take no state at all (unchanged).
* `tmplV_forb` — **C-11.2-FORB holds by typing** for `TmplV`: the embedded `α`, `rz`,
  `W_K` agree on any two states with the same `F` (whatever their `alloc`).
* `AllocFree K` and `allocFree_iff_view` — a `Tmpl` is the image of a `TmplV` iff its
  `α`, `rz`, `W_K` ignore `alloc`; `Cex.reads_alloc_not_view`: F-018's alloc-reading
  `rz` is not in the image (non-vacuity).
* transfer: `K_map`, `K_tb`, `K_gr`, `K_tr` are images (`kmap_view`, …); the corrected
  relation `AccRV` (∃ K : TmplV) holds for `S_KV`, `S_TB`, `S_GR`, `S_TR` with the same
  (κ, ν) as `acc_kv_kmap5`, `acc_tb5`, `acc_gr5`, `acc_tr5`; `AccRV → AccR`, so MC-T10c
  (`not_acc_cl5`) transfers to `AccRV` as well.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C48

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C45 (AccR mrun5)
open Quintessence.C45.Acc (AccRK)

/-- The alloc-free view of a state: its fact set. -/
abbrev View := List FactL

/-- **FS-14 template over the alloc-free view**: `α`, `rz`, `W_K` read `F` only. -/
structure TmplV (S : P2.Spec) where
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
  lam : S.Op → Nat → Res Formula Query → Prop
  LamW : Res Formula Query → Prop
  eta : Nat → Nat
  entCol : Option (Nat × Nat)

/-- The embedding `σ ↦ σ.F`. -/
def TmplV.toTmpl {S : P2.Spec} (K : TmplV S) : Tmpl S where
  pK := K.pK
  script := K.script
  slots := K.slots
  VK := K.VK
  tau := K.tau
  inp := K.inp
  inpQ := K.inpQ
  rz := fun θ σ => K.rz θ σ.F
  WK := fun θ σ => K.WK θ σ.F
  Q := K.Q
  decQ := K.decQ
  decO := K.decO
  alpha := fun θ σ => K.alpha θ σ.F
  lam := K.lam
  LamW := K.LamW
  eta := K.eta
  entCol := K.entCol

/-- `α`, `rz`, `W_K` of a `Tmpl` ignore `alloc`. -/
def AllocFree {S : P2.Spec} (K : Tmpl S) : Prop :=
  ∀ θ (σ σ' : St), σ.F = σ'.F →
    K.alpha θ σ = K.alpha θ σ' ∧ K.rz θ σ = K.rz θ σ' ∧ K.WK θ σ = K.WK θ σ'

/-- **C-11.2-FORB, corrected**: for a template over the alloc-free view, `α`, `rz`, `W_K`
take no `alloc` (they agree on states with the same `F`), and `Q`, `Dec` take no state. -/
theorem tmplV_forb {S : P2.Spec} (K : TmplV S) : AllocFree K.toTmpl := by
  intro θ σ σ' h
  simp only [TmplV.toTmpl, h]
  exact ⟨trivial, trivial, trivial⟩

/-- The view of a `Tmpl` (reads its functions at `alloc = []`). -/
def ofTmpl {S : P2.Spec} (K : Tmpl S) : TmplV S where
  pK := K.pK
  script := K.script
  slots := K.slots
  VK := K.VK
  tau := K.tau
  inp := K.inp
  inpQ := K.inpQ
  rz := fun θ F => K.rz θ ⟨F, []⟩
  WK := fun θ F => K.WK θ ⟨F, []⟩
  Q := K.Q
  decQ := K.decQ
  decO := K.decO
  alpha := fun θ F => K.alpha θ ⟨F, []⟩
  lam := K.lam
  LamW := K.LamW
  eta := K.eta
  entCol := K.entCol

theorem ofTmpl_toTmpl {S : P2.Spec} {K : Tmpl S} (h : AllocFree K) : (ofTmpl K).toTmpl = K := by
  cases K with
  | mk pK script slots VK tau inp inpQ rz WK Q decQ decO alpha lam LamW eta entCol =>
    simp only [ofTmpl, TmplV.toTmpl, Tmpl.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩
    · funext θ σ; exact ((h θ ⟨σ.F, []⟩ σ rfl).2.1)
    · funext θ σ; exact ((h θ ⟨σ.F, []⟩ σ rfl).2.2)
    · funext θ σ; exact ((h θ ⟨σ.F, []⟩ σ rfl).1)

/-- A `Tmpl` is a template over the alloc-free view iff it is `AllocFree`. -/
theorem allocFree_iff_view {S : P2.Spec} (K : Tmpl S) : AllocFree K ↔ ∃ KV : TmplV S, KV.toTmpl = K :=
  ⟨fun h => ⟨ofTmpl K, ofTmpl_toTmpl h⟩, fun ⟨KV, e⟩ => e ▸ tmplV_forb KV⟩

/-- **Corrected accommodation relation**: the witness is a template over the alloc-free view. -/
def AccRV (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ KV : TmplV S, AccRK mr τ κ ν Γ S KV.toTmpl

theorem accR_of_accRV {mr : MRun} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec}
    (h : AccRV mr τ κ ν Γ S) : AccR mr τ κ ν Γ S :=
  let ⟨KV, hK⟩ := h; ⟨KV.toTmpl, hK⟩

/-- **Transfer**: an `AccRK` witness that is `AllocFree` gives `AccRV`. -/
theorem accRV_of_accRK {mr : MRun} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} {K : Tmpl S}
    (hF : AllocFree K) (h : AccRK mr τ κ ν Γ S K) : AccRV mr τ κ ν Γ S :=
  ⟨ofTmpl K, by rw [ofTmpl_toTmpl hF]; exact h⟩

/-! ## The four templates read no `alloc` -/

theorem kmap_allocFree : AllocFree C44.Acc.KMap := by
  intro θ σ σ' h; simp only [C44.Acc.KMap, h]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl

theorem ktb_allocFree : AllocFree C44.Acc2.KTB := by
  intro θ σ σ' h; simp only [C44.Acc2.KTB, h]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl

theorem kgr_allocFree : AllocFree C44.AccGR.KGr := by
  intro θ σ σ' h; simp only [C44.AccGR.KGr, h]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl

theorem ktr_allocFree : AllocFree C44.AccTR.KTR := by
  intro θ σ σ' h; simp only [C44.AccTR.KTR, h]; refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl

theorem kmap_view : ∃ KV : TmplV SKV, KV.toTmpl = C44.Acc.KMap := (allocFree_iff_view _).1 kmap_allocFree
theorem ktb_view : ∃ KV : TmplV C44.Acc2.STB, KV.toTmpl = C44.Acc2.KTB := (allocFree_iff_view _).1 ktb_allocFree
theorem kgr_view : ∃ KV : TmplV C44.AccGR.SGR, KV.toTmpl = C44.AccGR.KGr := (allocFree_iff_view _).1 kgr_allocFree
theorem ktr_view : ∃ KV : TmplV C44.AccTR.STR, KV.toTmpl = C44.AccTR.KTR := (allocFree_iff_view _).1 ktr_allocFree

/-- **MC-T12′, MC-T23, MC-T20, MC-T24 with alloc-free templates** (Model-C4.5). -/
theorem acc_view_corrected :
    AccRV mrun5 .frozen .strict .strict genesis SKV ∧
    AccRV mrun5 .frozen .transparent .strict genesis C44.Acc2.STB ∧
    AccRV mrun5 .frozen .strict .strict genesis C44.AccGR.SGR ∧
    AccRV mrun5 .frozen .strict .strict genesis C44.AccTR.STR :=
  ⟨accRV_of_accRK kmap_allocFree C45.Acc.accRK_kmap5, accRV_of_accRK ktb_allocFree C45.Acc.accRK_tb5,
   accRV_of_accRK kgr_allocFree C45.Acc.accRK_gr5, accRV_of_accRK ktr_allocFree accRK_tr5⟩

/-- **MC-T10c with alloc-free templates**: `S_cl` is not accommodated (a fortiori). -/
theorem not_acc_clV {srt : List Nat → List Nat} (hs : C44.ThG.ListFn srt) (κ : Kap) :
    ¬ AccRV mrun5 .frozen κ .strict genesis (C44.ThG.SCl srt) :=
  fun h => C45.Acc.not_acc_cl5 hs κ (accR_of_accRV h)

namespace Cex

/-- `K_map` with F-018's alloc-reading `rz`. -/
def kmapReadsAlloc : Tmpl SKV :=
  { C44.Acc.KMap with rz := fun _ σ _ => if σ.alloc = [] then none else some (.put, []) }

/-- **Non-vacuity**: an alloc-reading `rz` is not `AllocFree`, hence not the image of
any `TmplV`. -/
theorem reads_alloc_not_view : ¬ AllocFree kmapReadsAlloc ∧ ¬ ∃ KV : TmplV SKV, KV.toTmpl = kmapReadsAlloc := by
  have h : ¬ AllocFree kmapReadsAlloc := by
    intro h
    have := congrFun (h [] ⟨[], [7]⟩ ⟨[], []⟩ rfl).2.1 (.mc 0 [])
    simp [kmapReadsAlloc] at this
  exact ⟨h, fun hv => h ((allocFree_iff_view _).2 hv)⟩

end Cex

end Quintessence.C48
