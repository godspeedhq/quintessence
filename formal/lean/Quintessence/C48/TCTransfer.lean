import Quintessence.C48.TC
import Quintessence.C48.PortTR
import Quintessence.C44.Accommodation2.TBMain
import Quintessence.C44.Accommodation2.GRHist

/-!
# C-4.3-TC correction: template-level transfer for `K_map`, `K_tb`, `K_gr`, `K_tr` (F-021)

Status: **Machine-checked** (template level; see the scope note).

For each of the four accommodation templates, every formula the template's script
installs (code guards, code queries, installed constraints, in the resolved batch, for
every allocator choice), every renamed observer query `Q_q[θ]` (A4), every invariant of
`S` and every `η`-renamed invariant (T2, `Σ_S`) has the **same verdict / answer** under
the corrected logic `L0C` (`evalC`, `evalQC`) as under `L0` (`eval`, `evalQ`), on every
structure and every parameter tuple, with one proviso: a code guard is compared on
arguments matching the code's `Asig` (FS-7 step 2, which `invoke` checks before any
guard, C-7-2). `K_map`, `K_tb`, `K_gr` contain no TC at all; `K_tr` has TC in `Inv_TR(8)`
(start: a variable bound at sort `Ident`) and in `move`'s `cycle` guard `gCyc`
(start: `$1`, sort `Ident` by `Asig = [Ident, Ident, Int]`); both are `safe`.

**Scope.** Model-C4.5's machine (`invoke L0`, `Step`, `KReachR`, `runScript`, A3, A4, T2)
is hard-wired to `L0`; a machine over `L0C` is not instantiated here. What is proved is
that no formula a template installs or reads changes verdict; the run class also
contains other principals' code, whose TC verdicts may change (that is the point of the
correction) — see F-021 for the residual obligation.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Quintessence.C48

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

/-! ## Agreement predicates and a checker -/

/-- `φ` (a code guard of a code with signature `Asig`) has the same verdict under `L0C`
and `L0` on every structure and every `Asig`-matching argument list. -/
def AgreeF (Asig : List Srt) (φ : Formula) : Prop :=
  ∀ S P, sortsMatch Asig P.args = true → L0C.eval φ S P = L0.eval φ S P

/-- `φ` has the same verdict on every structure and every parameter tuple. -/
def AgreeF0 (φ : Formula) : Prop := ∀ S P, L0C.eval φ S P = L0.eval φ S P

/-- `q` has the same answer on every structure and every parameter tuple. -/
def AgreeQ (q : Query) : Prop := ∀ S P, L0C.evalQ q S P = L0.evalQ q S P

def codeQueries (c : Code Formula Query) : List Query := c.N ++ c.Dl.map Prod.snd ++ c.In.map Prod.snd ++ c.Out

/-- Every formula a meta-operation installs agrees. -/
def OpAgree : MetaOp Formula Query → Prop
  | .installOp _ c => (∀ e ∈ c.G, AgreeF c.Asig e.2) ∧ ∀ q ∈ codeQueries c, AgreeQ q
  | .installGuard _ φ _ => AgreeF0 φ
  | _ => True

/-- Boolean checker for `OpAgree`. -/
def opOK : MetaOp Formula Query → Bool
  | .installOp _ c => !decide (Srt.num ∈ c.Asig) && c.G.all (fun e => safe (argSortsIn c.Asig e.2) Γ0 e.2) &&
      (codeQueries c).all (fun q => tcFree q.φ)
  | .installGuard _ φ _ => safe (fun _ => none) Γ0 φ
  | _ => true

theorem evalC_eq_of_safe0 {φ : Formula} (h : safe (fun _ => none) Γ0 φ = true) (S : Struct) (P : Params) :
    evalC φ S P = eval φ S P := by
  unfold evalC eval
  exact evalDC_eq_of_safe (fun j s hj => by cases hj) φ Γ0 h env0 ρ0 (fun x s hx => by simp [Γ0] at hx)

theorem agreeF0_of_safe {φ : Formula} (h : safe (fun _ => none) Γ0 φ = true) : AgreeF0 φ :=
  fun S P => evalC_eq_of_safe0 h S P

theorem agreeQ_of_tcFree {q : Query} (h : tcFree q.φ = true) : AgreeQ q :=
  fun S P => evalQC_eq_of_tcFree h S P

theorem opAgree_of_opOK : ∀ op : MetaOp Formula Query, opOK op = true → OpAgree op
  | .installOp _ c, h => by
    simp only [opOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨⟨hn, hg⟩, hq⟩ := h
    exact ⟨fun e he S P hP => evalC_eq_of_safe hn (hg e he) S hP, fun q hq' => agreeQ_of_tcFree (hq q hq')⟩
  | .installGuard _ φ _, h => agreeF0_of_safe h
  | .register .., _ | .seal .., _ | .unseal .., _ | .removeGuard _, _ | .grant .., _ | .revoke _, _
  | .name .., _ | .unname _, _ => trivial

theorem opsAgree_of_all {ops : List (MetaOp Formula Query)} (h : ops.all opOK = true) : ∀ op ∈ ops, OpAgree op :=
  fun op hop => opAgree_of_opOK op (List.all_eq_true.1 h op hop)

/-- **Template-level TC transfer**: the resolved batch `ops`, the renamed observer
queries, the invariants and the `η`-renamed invariants all agree. -/
def TmplTCAgree {S : P2.Spec} (K : Tmpl S) (ops : List (MetaOp Formula Query)) : Prop :=
  (∀ op ∈ ops, OpAgree op) ∧
  (∀ θ q, AgreeQ (Query.ren (K.inst θ) (K.Q q))) ∧
  (∀ I ∈ S.inv, AgreeF0 I) ∧
  (∀ θ, ∀ I ∈ S.inv, AgreeF0 (Formula.ren (K.etaF θ) I))

/-! ## `K_map` -/

theorem kmap_tcAgree (m o1 o2 c : Nat) : TmplTCAgree C44.Acc.KMap (C44.Acc.opsK m o1 o2 c) := by
  refine ⟨opsAgree_of_all rfl, fun θ q => agreeQ_of_tcFree (by cases q <;> rfl), ?_, ?_⟩
  · intro I hI; simp only [SKV, List.mem_cons, List.not_mem_nil, or_false] at hI
    subst hI; exact agreeF0_of_safe rfl
  · intro θ I hI; simp only [SKV, List.mem_cons, List.not_mem_nil, or_false] at hI
    subst hI; exact agreeF0_of_safe rfl

/-! ## `K_tb` -/

theorem ktb_tcAgree (R T oI oU oD g1 g2 g3 : Nat) :
    TmplTCAgree C44.Acc2.KTB (C44.Acc2.opsTB R T oI oU oD g1 g2 g3) := by
  refine ⟨opsAgree_of_all rfl, fun θ q => agreeQ_of_tcFree (by cases q <;> rfl), ?_, ?_⟩
  · intro I hI; simp only [C44.Acc2.STB, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl <;> exact agreeF0_of_safe rfl
  · intro θ I hI; simp only [C44.Acc2.STB, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl <;> exact agreeF0_of_safe rfl

/-! ## `K_gr` -/

theorem kgr_tcAgree (v e aV rV aE rE c1 c2 : Nat) :
    TmplTCAgree C44.AccGR.KGr (C44.AccGR.opsG v e aV rV aE rE c1 c2) := by
  refine ⟨opsAgree_of_all rfl, fun θ q => agreeQ_of_tcFree (by cases q <;> rfl), ?_, ?_⟩
  · intro I hI; simp only [C44.AccGR.SGR, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl <;> exact agreeF0_of_safe rfl
  · intro θ I hI; simp only [C44.AccGR.SGR, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl <;> exact agreeF0_of_safe rfl

/-! ## `K_tr` -/

theorem ktr_tcAgree (n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8 : Nat) :
    TmplTCAgree C44.AccTR.KTR (C44.AccTR.opsTR n r c oI oS oD oM g1 gR g3 g4 g5 g6 g7 g8) := by
  refine ⟨opsAgree_of_all rfl, fun θ q => agreeQ_of_tcFree (by cases q <;> rfl), ?_, ?_⟩
  · intro I hI
    simp only [C44.AccTR.STR, C44.AccTR.invTR, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact agreeF0_of_safe rfl
  · intro θ I hI
    simp only [C44.AccTR.STR, C44.AccTR.invTR, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact agreeF0_of_safe rfl

/-- `K_tr` genuinely uses TC (so its agreement is not the TC-free case): `gCyc` and
`Inv_TR(8)` are not TC-free, yet `safe`. -/
theorem ktr_uses_tc (c n r : Nat) :
    tcFree (C44.AccTR.gCyc c) = false ∧ tcFree (C44.AccTR.I8 .post n r c) = false ∧
    safe (argSortsIn [.ident, .ident, .int] (C44.AccTR.gCyc c)) Γ0 (C44.AccTR.gCyc c) = true ∧
    safe (fun _ => none) Γ0 (C44.AccTR.I8 .post n r c) = true := ⟨rfl, rfl, rfl, rfl⟩

/-- **`gCyc` needs its `Asig` proviso**: with `$1 = 2` (an `Int`, against `Asig`'s
`Ident`) and a `Child` row `(7, 0, 2)` (ill-typed), the model's `gCyc` is `false`
(`7` is reached from `2`) but the corrected one is `true`. On `Asig`-matching
arguments they agree (`ktr_tcAgree`). -/
theorem gCyc_proviso :
    eval (C44.AccTR.gCyc 9) (fun r => if r = .pre 9 then [[.id 7, .int 0, .int 2]] else [])
      ⟨[.id 7, .int 2], [], [], .prin 0, none⟩ = false ∧
    evalC (C44.AccTR.gCyc 9) (fun r => if r = .pre 9 then [[.id 7, .int 0, .int 2]] else [])
      ⟨[.id 7, .int 2], [], [], .prin 0, none⟩ = true := by
  decide

end Quintessence.C48
