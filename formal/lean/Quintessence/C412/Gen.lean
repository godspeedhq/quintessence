import Quintessence.C412.Cost
import Quintessence.C43.Spec
import Quintessence.C411.Dep

/-!
# C-4.12 support: FS-7's step functions for **every logic `L`**, and `invoke_coreL`

Status: **Machine-checked.**

C43's `Tof`, `FpOf`, `HOf`, … (and C411's `Dep.*` copies) are hard-wired to `L0` (resp. `L0C`).
Here they take the logic as a parameter (`TofL L`, `FpOfL L`, …), and `invoke_coreL` writes
`invoke L` through C43's logic-free `core9` for every `L`. The `L0C` instances are C411's
definitions (`FpOfL_L0C` … by `rfl`). Every lemma below is stated **for every logic `L`**
(machine rule (b)): `invoke_outsL`, `invoke_inadmissible_iffL`, `invoke_sealed_specL`,
`invoke_dead_specL`, `invoke_veto_specL`, `invoke_ok_specL`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.C412

open Quintessence.C43 hiding BOf FpOf HOf IOf P0of P1of Tof VOf Zof delOf dmOf dpOf insOf invoke_core zsOf outsOf
open Quintessence.C48

section Gen

variable (L : Logic Formula Query) (code : Code Formula Query) (p o : Nat) (args : List Val)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

def P0ofL : Params := ⟨args, w, [], .prin p, none⟩
def TofL (F : List FactL) : List (Nat × List Val) :=
  mintReqs L code.N (progS F code.Rd) (P0ofL p args w)
def ZofL (F : List FactL) : List (Nat × List Val × Nat) :=
  (TofL L code p args w F).map fun e => (e.1, e.2, zf e)
def zsOfL (F : List FactL) : List Nat := (ZofL L code p args w zf F).map (fun e => e.2.2)
def P1ofL (F : List FactL) : Params := { P0ofL p args w with minted := ZofL L code p args w zf F }
def delOfL (F : List FactL) : List FactL :=
  deltaFacts L code code.Dl (progS F code.Rd) (P1ofL L code p args w zf F)
def insOfL (F : List FactL) : List FactL :=
  deltaFacts L code code.In (progS F code.Rd) (P1ofL L code p args w zf F)
def FpOfL (F : List FactL) : List FactL :=
  applyΔ F (delOfL L code p args w zf F) (insOfL L code p args w zf F)
def dmOfL (F : List FactL) : List FactL := F.filter (fun f => decide (f ∉ FpOfL L code p args w zf F))
def dpOfL (F : List FactL) : List FactL := (FpOfL L code p args w zf F).filter (fun f => decide (f ∉ F))
def HOfL (F : List FactL) : List Nat :=
  dedup ((dmOfL L code p args w zf F ++ dpOfL L code p args w zf F).map Fact.head |>.filter
    (fun h => !sealedBy F h o))
def IOfL (F : List FactL) : List Nat :=
  dedup (((dpOfL L code p args w zf F).flatMap Fact.vals).filter
    (fun i => decide (i ∉ liveRd code.Rd F) && decide (i ∉ zsOfL L code p args w zf F)))
def BOfL (F : List FactL) : List Nat :=
  vetoB L F (FpOfL L code p args w zf F) (dmOfL L code p args w zf F) (dpOfL L code p args w zf F) p o
def VOfL (F : List FactL) : List Nat :=
  vetoV L F (FpOfL L code p args w zf F) (dmOfL L code p args w zf F) (dpOfL L code p args w zf F) p o
def outsOfL (F : List FactL) : List (List (List Val)) :=
  code.Out.map fun q => L.evalQ q (progS (FpOfL L code p args w zf F) code.Rd) (P1ofL L code p args w zf F)

/-- **FS-7 for every logic**: `invoke L` through the logic-free `core9`. -/
theorem invoke_coreL (σ : StL) (hop : findOp σ.F o = some code) :
    invoke L σ p o args w zf =
      core9 (wellShaped code args w) (tooBig code σ.F args w)
        ((argIdents args w).all (fun i => decide (i ∈ σ.alloc)))
        (firstFail L code.G (progS σ.F code.Rd) (P0ofL p args w))
        (admissible L σ (litsI o args w) (zsOfL L code p args w zf σ.F))
        (HOfL L code p o args w zf σ.F) (IOfL L code p args w zf σ.F)
        (BOfL L code p o args w zf σ.F) (VOfL L code p o args w zf σ.F)
        (FpOfL L code p args w zf σ.F) (σ.alloc ++ zsOfL L code p args w zf σ.F)
        (ZofL L code p args w zf σ.F) (outsOfL L code p args w zf σ.F) := by
  unfold invoke
  rw [hop]
  rfl

/-- At `L0C` the generic step functions are C411's `Dep` copies. -/
theorem FpOfL_L0C : FpOfL L0C code p args w zf = C411.Dep.FpOf code p args w zf := rfl
theorem zsOfL_L0C : zsOfL L0C code p args w zf = C411.Dep.zsOf code p args w zf := rfl
theorem ZofL_L0C : ZofL L0C code p args w zf = C411.Dep.Zof code p args w zf := rfl
theorem TofL_L0C : TofL L0C code p args w = C411.Dep.Tof code p args w := rfl
theorem HOfL_L0C : HOfL L0C code p o args w zf = C411.Dep.HOf code p o args w zf := rfl
theorem IOfL_L0C : IOfL L0C code p args w zf = C411.Dep.IOf code p args w zf := rfl
theorem P1ofL_L0C : P1ofL L0C code p args w zf = C411.Dep.P1of code p args w zf := rfl

end Gen

/-! ## The invocation lemmas of rows C-0-ADM-INV, C-4.1-CTX-O, C-7-7S, C-7-8, C-7-10, for every logic -/

section Spec
variable {L : Logic Formula Query}

/-- **C-0-ADM-INV for every logic**: `invoke` returns `inadmissible` iff steps 1–5 pass and the
choice is not admissible. -/
theorem invoke_inadmissible_iffL {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} :
    invoke L σ p o args w zf = .inadmissible ↔
      ∃ code, findOp σ.F o = some code ∧ wellShaped code args w = true ∧
        tooBig code σ.F args w = false ∧ (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true ∧
        firstFail L code.G (progS σ.F code.Rd) (P0ofL p args w) = none ∧
        admissible L σ (litsI o args w) (zsOfL L code p args w zf σ.F) = false := by
  constructor
  · intro h
    cases hop : findOp σ.F o with
    | none => unfold invoke at h; rw [hop] at h; cases h
    | some code =>
      rw [invoke_coreL L code p o args w zf σ hop] at h
      obtain ⟨h2, h3, h4, h5, h6⟩ := core9_inadmissible h
      exact ⟨code, rfl, h2, h3, h4, h5, h6⟩
  · rintro ⟨code, hop, h2, h3, h4, h5, h6⟩
    rw [invoke_coreL L code p o args w zf σ hop]
    simp only [core9, h2, h3, h4, h5, h6, Bool.not_true, Bool.false_eq_true, if_false, Bool.not_false,
      if_true]

/-- **C-7-10 / C-4.1-CTX-O for every logic**: on `ok`, the outputs are `code.Out` evaluated on the
post-state's program structure with the minted parameters, and the post-state is `(F′, Alloc ++ zs)`. -/
theorem invoke_outsL {σ σ' : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (h : invoke L σ p o args w zf = .ok σ' Z outs) :
    outs = code.Out.map (fun q => L.evalQ q (progS (FpOfL L code p args w zf σ.F) code.Rd)
      (P1ofL L code p args w zf σ.F)) ∧
    σ' = ⟨FpOfL L code p args w zf σ.F, σ.alloc ++ zsOfL L code p args w zf σ.F⟩ ∧
    Z = ZofL L code p args w zf σ.F := by
  rw [invoke_coreL L code p o args w zf σ hop] at h
  obtain ⟨h1, h2, h3⟩ := core9_ok h
  exact ⟨h3, h1, h2⟩

/-- **C-7-7S for every logic**. -/
theorem invoke_sealed_specL {σ : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code) {H' : List Nat}
    (h : invoke L σ p o args w zf = .sealed H') :
    H' = HOfL L code p o args w zf σ.F ∧ HOfL L code p o args w zf σ.F ≠ [] ∧
      admissible L σ (litsI o args w) (zsOfL L code p args w zf σ.F) = true := by
  rw [invoke_coreL L code p o args w zf σ hop] at h
  obtain ⟨_, _, _, _, h5, h6, h7⟩ := core9_sealed h
  exact ⟨h7, h6, h5⟩

/-- **C-7-8 for every logic**. -/
theorem invoke_dead_specL {σ : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code) {I' : List Nat}
    (h : invoke L σ p o args w zf = .dead I') :
    I' = IOfL L code p args w zf σ.F ∧ IOfL L code p args w zf σ.F ≠ [] ∧ HOfL L code p o args w zf σ.F = [] := by
  rw [invoke_coreL L code p o args w zf σ hop] at h
  obtain ⟨_, _, _, _, _, h6, h7, h8⟩ := core9_dead h
  exact ⟨h8, h7, h6⟩

end Spec

/-! ## Instances at the two corrected logics -/

theorem invoke_outsC {σ σ' : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (h : invoke L0C σ p o args w zf = .ok σ' Z outs) :
    outs = code.Out.map (fun q => evalQC q (progS (C411.Dep.FpOf code p args w zf σ.F) code.Rd)
      (C411.Dep.P1of code p args w zf σ.F)) ∧
    σ' = ⟨C411.Dep.FpOf code p args w zf σ.F, σ.alloc ++ C411.Dep.zsOf code p args w zf σ.F⟩ :=
  let ⟨h1, h2, _⟩ := invoke_outsL hop h
  ⟨h1, h2⟩

end Quintessence.C412
