import Quintessence.C44.Accommodation2.TREvalI

/-!
# Re-pointing head references (F-015, MC-T24, for T2)

Status: **Machine-checked.** `Formula.mapRef f` replaces every head reference `ρ` by
`f ρ`. `eval_mapRef`: `eval (φ.mapRef f) S P = eval φ (S ∘ f) P` on **every**
structure. With `swapPost` (`h ↔ h^post`) this gives
`eval (η(I)^post) (postS F) p₀ = holdsPlain (η(I)) F` for every fact list `F`
(`eval_post_plain`), which is T2's state-constraint clause.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

def Formula.mapRef (f : Ref → Ref) : Formula → Formula
  | .rel r ts => .rel (f r) ts
  | .wit j ts => .wit j ts
  | .xrel X ts => .xrel X ts
  | .eq a b => .eq a b
  | .lt a b => .lt a b
  | .invk o => .invk o
  | .invkBot => .invkBot
  | .neg φ => .neg (Formula.mapRef f φ)
  | .conj φ ψ => .conj (Formula.mapRef f φ) (Formula.mapRef f ψ)
  | .disj φ ψ => .disj (Formula.mapRef f φ) (Formula.mapRef f ψ)
  | .ex x s φ => .ex x s (Formula.mapRef f φ)
  | .all x s φ => .all x s (Formula.mapRef f φ)
  | .ifp X xs φ ts => .ifp X xs (Formula.mapRef f φ) ts
  | .tc xs ys φ ss ts => .tc xs ys (Formula.mapRef f φ) ss ts
  | .count t xs φ => .count t xs (Formula.mapRef f φ)
  | .sum t xs u φ => .sum t xs u (Formula.mapRef f φ)

section
variable (f : Ref → Ref)

theorem mapRef_refs (φ : Formula) : (Formula.mapRef f φ).refs = φ.refs.map f := by
  induction φ <;> simp_all [Formula.mapRef, Formula.refs]
theorem mapRef_consts (φ : Formula) : (Formula.mapRef f φ).consts = φ.consts := by
  induction φ <;> simp_all [Formula.mapRef, Formula.consts]
theorem mapRef_args (φ : Formula) : (Formula.mapRef f φ).args = φ.args := by
  induction φ <;> simp_all [Formula.mapRef, Formula.args]
theorem mapRef_mints (φ : Formula) : (Formula.mapRef f φ).mints = φ.mints := by
  induction φ <;> simp_all [Formula.mapRef, Formula.mints]
theorem mapRef_wits (φ : Formula) : (Formula.mapRef f φ).wits = φ.wits := by
  induction φ <;> simp_all [Formula.mapRef, Formula.wits]
theorem mapRef_usesPrin (φ : Formula) : (Formula.mapRef f φ).usesPrin = φ.usesPrin := by
  induction φ <;> simp_all [Formula.mapRef, Formula.usesPrin]
theorem mapRef_usesInvk (φ : Formula) : (Formula.mapRef f φ).usesInvk = φ.usesInvk := by
  induction φ <;> simp_all [Formula.mapRef, Formula.usesInvk]
theorem mapRef_cntAr (φ : Formula) : (Formula.mapRef f φ).cntAr = φ.cntAr := by
  induction φ <;> simp_all [Formula.mapRef, Formula.cntAr]

theorem evalD_mapRef (D : List Val) (N : Nat) (S : Struct) (P : Params) (φ : Formula) :
    ∀ env ρ, evalD D N S P (Formula.mapRef f φ) env ρ = evalD D N (fun r => S (f r)) P φ env ρ := by
  induction φ with
  | rel r ts => intro env ρ; rfl
  | wit => intro env ρ; rfl
  | xrel => intro env ρ; rfl
  | eq => intro env ρ; rfl
  | lt => intro env ρ; rfl
  | invk => intro env ρ; rfl
  | invkBot => intro env ρ; rfl
  | neg φ ih => intro env ρ; simp only [Formula.mapRef, evalD, ih]
  | conj φ ψ ih1 ih2 => intro env ρ; simp only [Formula.mapRef, evalD, ih1, ih2]
  | disj φ ψ ih1 ih2 => intro env ρ; simp only [Formula.mapRef, evalD, ih1, ih2]
  | ex x s φ ih => intro env ρ; simp only [Formula.mapRef, evalD, ih]
  | all x s φ ih => intro env ρ; simp only [Formula.mapRef, evalD, ih]
  | ifp X xs φ ts ih => intro env ρ; simp only [Formula.mapRef, evalD, ih]
  | tc xs ys φ ss ts ih => intro env ρ; simp only [Formula.mapRef, evalD, ih]
  | count t xs φ ih => intro env ρ; simp only [Formula.mapRef, evalD, ih]
  | sum t xs u φ ih => intro env ρ; simp only [Formula.mapRef, evalD, ih]

theorem dom_mapRef (φ : Formula) (S : Struct) (P : Params) :
    dom (Formula.mapRef f φ) [] S P = dom φ [] (fun r => S (f r)) P := by
  unfold dom headVals
  rw [mapRef_refs, mapRef_consts, mapRef_args, mapRef_mints, mapRef_wits, mapRef_usesPrin, mapRef_usesInvk,
    List.flatMap_map]

theorem eval_mapRef (φ : Formula) (S : Struct) (P : Params) :
    eval (Formula.mapRef f φ) S P = eval φ (fun r => S (f r)) P := by
  unfold eval numBound
  rw [dom_mapRef, mapRef_cntAr, evalD_mapRef]

end

def swapPost : Ref → Ref
  | .pre h => .post h
  | .post h => .pre h
  | .ins h => .ins h
  | .del h => .del h

theorem postS_swap (F : List FactL) : (fun r => postS F (swapPost r)) = plainS F := by
  funext r; cases r <;> rfl

theorem eval_post_plain {φ : Formula} {F : List FactL} :
    eval (Formula.mapRef swapPost φ) (postS F) p0 = holdsPlain φ F := by
  rw [eval_mapRef, postS_swap]; rfl

end Quintessence.C44.AccTR
