import Quintessence.C6.Cost6
import Quintessence.C5.Anti5

/-!
# C-6.2 M6-2 / MC-T14′: E₆ is non-increasing in the word size `u`

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.2.md` (draft 2) Δ-A1 "Cost",
§3.3 RC-6 (E-properties carried to E₆). Port of `C5/Anti5.lean` to `costE6`.

The one new row, `t div t′` / `t mod t′` = `1 + tc(t) + tc(t′) + cells_u(t)·cells_u(t′)`, is a
product of cell counts, antitone like `·`'s row. For `1 ≤ u ≤ u′`:

* `cellsV_anti`, `cellsT_anti`, `cmpC_anti`, `catCharge_anti`, `sumL_mono`, … — reused from C5;
* `tcost6_anti`, `atomCost6_anti`, **`costE6_anti`** (every row, every formula, bound set,
  context, binding, `ρ`, `H`), `costU6_anti`, `costQU6_anti`, `cost6_le`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct cellsV cellsT cmpC sumL stageSum fwdAll fwdUntil SCtx)
open Quintessence.C5 (Params dropB catCharge hc_antitone sumL_mono stageSum_mono fwdAll_mono
  fwdUntil_mono cellsV_anti cellsT_anti cmpC_anti catCharge_anti)

section Anti
variable {u u' : Nat} (hu : 1 ≤ u) (h : u ≤ u')
include hu h

theorem tcost6_anti (H : Str → Str) (P : Params) (env : Nat → Val) :
    ∀ t : Term6, tcost6 u' H P env t ≤ tcost6 u H P env t := by
  intro t
  induction t with
  | mint j xs => exact Nat.add_le_add_left (cellsT_anti hu h _) 1
  | add a b iha ihb =>
    simp only [tcost6]
    have := cellsV_anti hu h (evalT6 H P env a); have := cellsV_anti hu h (evalT6 H P env b); omega
  | sub a b iha ihb =>
    simp only [tcost6]
    have := cellsV_anti hu h (evalT6 H P env a); have := cellsV_anti hu h (evalT6 H P env b); omega
  | len a ih => simp only [tcost6]; omega
  | mul a b iha ihb =>
    simp only [tcost6]
    have := Nat.mul_le_mul (cellsV_anti hu h (evalT6 H P env a)) (cellsV_anti hu h (evalT6 H P env b)); omega
  | cat a b iha ihb =>
    simp only [tcost6]
    have := cellsV_anti hu h (evalT6 H P env a); have := cellsV_anti hu h (evalT6 H P env b); omega
  | ser a ih => simp only [tcost6]; have := cellsV_anti hu h (evalT6 H P env a); omega
  | div a b iha ihb =>
    simp only [tcost6]
    have := Nat.mul_le_mul (cellsV_anti hu h (evalT6 H P env a)) (cellsV_anti hu h (evalT6 H P env b)); omega
  | mod a b iha ihb =>
    simp only [tcost6]
    have := Nat.mul_le_mul (cellsV_anti hu h (evalT6 H P env a)) (cellsV_anti hu h (evalT6 H P env b)); omega
  | hash a ih =>
    simp only [tcost6]
    split
    · rename_i s _; have := hc_antitone s hu h; omega
    · omega
  | _ => exact Nat.le_refl _

theorem atomCost6_anti (H : Str → Str) (D : List Val) (N : Nat) (P : Params) (Bl : List Nat) (Γ : SCtx)
    (env : Nat → Val) (ts : List Term6) (R : List (List Val)) :
    atomCost6 u' H D N P Bl Γ env ts R ≤ atomCost6 u H D N P Bl Γ env ts R := by
  unfold atomCost6
  apply sumL_mono; intro e _
  have := sumL_mono (l := ts.zipIdx.filter (fun ti => ground6 Bl e ti.1))
    (F := fun ti => tcost6 u' H P e ti.1 + cellsV u' (evalT6 H P e ti.1))
    (G := fun ti => tcost6 u H P e ti.1 + cellsV u (evalT6 H P e ti.1))
    (fun ti _ => Nat.add_le_add (tcost6_anti hu h H P e ti.1) (cellsV_anti hu h _))
  simp only
  omega

/-- **RC-6: E₆ is non-increasing in `u`**, row by row, for `1 ≤ u ≤ u′`. -/
theorem costE6_anti (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    ∀ φ : Formula6, ∀ Bl Γ env ρ,
      costE6 u' H D N S P φ Bl Γ env ρ ≤ costE6 u H D N S P φ Bl Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro Bl Γ env ρ; exact atomCost6_anti hu h H D N P Bl Γ env ts _
  | wit j ts => intro Bl Γ env ρ; exact atomCost6_anti hu h H D N P Bl Γ env ts _
  | xrel X ts => intro Bl Γ env ρ; exact atomCost6_anti hu h H D N P Bl Γ env ts _
  | argRel i ts => intro Bl Γ env ρ; exact atomCost6_anti hu h H D N P Bl Γ env ts _
  | invk o => intro Bl Γ env ρ; exact Nat.le_refl _
  | invkBot => intro Bl Γ env ρ; exact Nat.le_refl _
  | eq a b =>
    intro Bl Γ env ρ
    simp only [costE6]
    have ta := tcost6_anti hu h H P env a
    have tb := tcost6_anti hu h H P env b
    have cm := cmpC_anti hu h (evalT6 H P env a) (evalT6 H P env b)
    split
    · omega
    · split
      · omega
      · split
        · omega
        · exact sumL_mono fun e _ => by
            have := tcost6_anti hu h H P e a; have := tcost6_anti hu h H P e b
            have := cmpC_anti hu h (evalT6 H P e a) (evalT6 H P e b); omega
  | lt a b =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact sumL_mono fun e _ => by
      have := tcost6_anti hu h H P e a; have := tcost6_anti hu h H P e b
      have := cmpC_anti hu h (evalT6 H P e a) (evalT6 H P e b); omega
  | neg φ ih =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact sumL_mono fun e _ => Nat.add_le_add_left (ih _ _ _ _) 1
  | conj φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact Nat.add_le_add (ih1 _ _ _ _) (sumL_mono fun e _ => by split; exact ih2 _ _ _ _; exact Nat.le_refl _)
  | disj φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp only [costE6]
    split
    · exact Nat.add_le_add (Nat.add_le_add_left (ih1 _ _ _ _) 1) (ih2 _ _ _ _)
    · exact sumL_mono fun e _ => Nat.add_le_add (Nat.add_le_add_left (ih1 _ _ _ _) 1) (ih2 _ _ _ _)
  | ex x s φ ih => intro Bl Γ env ρ; exact Nat.add_le_add_left (ih _ _ _ _) 1
  | all x s φ ih =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact sumL_mono fun e _ => Nat.add_le_add_left (sumL_mono fun e' _ => Nat.add_le_add_left (ih _ _ _ _) 1) 2
  | ifp X xs φ ts ih =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add_left (stageSum_mono (fun R => ih _ _ _ _) _ _) 1)
      (atomCost6_anti hu h H D N P Bl Γ e ts _)
  | tc xs ys φ ss ts ih =>
    intro Bl Γ env ρ
    simp only [costE6]
    refine sumL_mono fun e1 _ => sumL_mono fun e2 _ => ?_
    split
    · have h1 := fwdUntil_mono (cands := C43.tuples D N (xs.map Prod.snd))
        (fun a => Nat.add_le_add_left (ih _ _ _ _) 1) (ss.map (evalT6 H P e2)) (ts.map (evalT6 H P e2))
        (edge := fun a b => evalD6 H D N S P φ (C43.bindL (C43.bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (fx := fun a => 1 + costE6 u' H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst))
          (C43.setGL (C43.setGL Γ xs) ys)
          (C43.bindL (C43.unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ)
      have h2 := fwdUntil_mono (cands := C43.tuples D N (xs.map Prod.snd))
        (fun a => Nat.add_le_add_left (ih _ _ _ _) 1) (ts.map (evalT6 H P e2)) (ss.map (evalT6 H P e2))
        (edge := fun a b => evalD6 H D N S P φ (C43.bindL (C43.bindL e2 (xs.map Prod.fst) b) (ys.map Prod.fst) a) ρ)
        (fx := fun a => 1 + costE6 u' H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst))
          (C43.setGL (C43.setGL Γ xs) ys)
          (C43.bindL (C43.unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ)
      omega
    · split
      · exact Nat.add_le_add_left (fwdAll_mono (fun a => Nat.add_le_add_left (ih _ _ _ _) 1) _) 1
      · split
        · exact Nat.add_le_add_left (fwdAll_mono (fun a => Nat.add_le_add_left (ih _ _ _ _) 1) _) 1
        · exact sumL_mono fun a _ =>
            Nat.add_le_add_left (fwdAll_mono (fun a => Nat.add_le_add_left (ih _ _ _ _) 1) _) 1
  | count t xs φ ih =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left (tcost6_anti hu h H P e t) 2) (ih _ _ _ _)) (Nat.le_refl _)
  | sum t xs w φ ih =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (tcost6_anti hu h H P e t) 2) (ih _ _ _ _))
        (Nat.le_refl _))
      (sumL_mono fun e' _ => by
        split
        · exact Nat.add_le_add (Nat.add_le_add_left (tcost6_anti hu h H P e' w) 1) (cellsV_anti hu h _)
        · exact Nat.le_refl _)
  | letSum y xs w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left (ih1 _ _ _ _) 2)
        (sumL_mono fun e' _ => by
          split
          · exact Nat.add_le_add (Nat.add_le_add_left (tcost6_anti hu h H P e' w) 1) (cellsV_anti hu h _)
          · exact Nat.le_refl _))
      (ih2 _ _ _ _)
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp only [costE6]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left (ih1 _ _ _ _) 2)
          (sumL_mono fun e' _ => by
            split
            · have := tcost6_anti hu h H P e' w; have := tcost6_anti hu h H P e' k
              have := cellsV_anti hu h (evalT6 H P e' w); have := cellsV_anti hu h (evalT6 H P e' k)
              omega
            · exact Nat.le_refl _))
        (catCharge_anti hu h _ _))
      (ih2 _ _ _ _)

/-- **E₆ sentence cost is non-increasing in `u`.** -/
theorem costU6_anti (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) :
    costU6 u' H φ S P ≤ costU6 u H φ S P :=
  costE6_anti hu h H _ _ S P φ _ _ _ _

/-- **E₆ query cost is non-increasing in `u`.** -/
theorem costQU6_anti (H : Str → Str) (q : Query6) (S : Struct) (P : Params) :
    costQU6 u' H q S P ≤ costQU6 u H q S P := by
  unfold costQU6
  simp only
  refine Nat.add_le_add (Nat.add_le_add_left (costE6_anti hu h H _ _ S P q.φ _ _ _ _) 1)
    (sumL_mono fun b _ => ?_)
  split
  · exact sumL_mono fun a _ => Nat.add_le_add_left (sumL_mono fun t _ => tcost6_anti hu h H P _ t) 1
  · exact Nat.le_refl _

end Anti

/-- The fuel cost `E₆^{64}` is at most `E₆^{u}` for every `1 ≤ u ≤ 64`. -/
theorem cost6_le {u : Nat} (hu : 1 ≤ u) (h : u ≤ 64) (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) :
    cost6 H φ S P ≤ costU6 u H φ S P :=
  costU6_anti hu h H φ S P

end Quintessence.C6
