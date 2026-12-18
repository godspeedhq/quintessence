import Quintessence.C5.Cost5

/-!
# RC-7: FS-12.7 row lemmas for E₅'s new rows (MC-T14′(e)) (phase 10)

Spec: `foundations/candidates/C-5.4.md` §3.3 RC-7 ("new lemmas for new rows"), Δ10, Fix 54,
Fix 55. C-4.12 original: `C412/CostSpec.lean` (`costEC_A1` … `costEC_TC_i`, one `rfl` lemma per
row). Old rows: `costE5_up` (Cost5) shows E₅ is C-4.12's `costEC` on every C-4.12 formula, so the
C-4.12 row lemmas transfer verbatim. New rows (each stated as the charge it makes):

* terms: `tcost5_mul` (`·`: operands plus the product of their cells), `tcost5_cat` (`++`: operands
  plus the sum of their cells), `tcost5_ser` (`ser`: operand plus `2·cells + 1`), `tcost5_hash`,
  `tcost5_hash_str` (`H`: operand plus `hc_u(s)` per Fix 54 on a string, 0 otherwise);
* atoms: `costE5_argRel` (`ARG_i(t̄)`: row (A1) over the `Rel` argument `argRel P i`);
* lets: `costE5_letSum` (LET-Σ), `costE5_letCat` (LET-CAT with Fix 55's `catCharge`);
* `hcU_pos`, `catCharge_ge_out` (the `H` charge is positive; LET-CAT pays at least the output's
  cells), `sumL_ge` (an enumerated summand is at most the row's total).
-/

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR atomIn noBot dedup cellsV cellsT SCtx
  setG setGL enumE sumL unbind)

section Rows
variable {u : Nat} {H : Str → Str} {D : List Val} {N : Nat} {S : Struct} {P : Params} {Bl : List Nat}
  {Γ : SCtx} {env : Nat → Val} {ρ : Nat → List (List Val)}

theorem tcost5_mul (a b : Term) : tcost5 u H P env (.mul a b) =
    1 + tcost5 u H P env a + tcost5 u H P env b + cellsV u (evalT H P env a) * cellsV u (evalT H P env b) := rfl

theorem tcost5_cat (a b : Term) : tcost5 u H P env (.cat a b) =
    1 + tcost5 u H P env a + tcost5 u H P env b + cellsV u (evalT H P env a) + cellsV u (evalT H P env b) := rfl

theorem tcost5_ser (a : Term) : tcost5 u H P env (.ser a) =
    1 + tcost5 u H P env a + 2 * cellsV u (evalT H P env a) + 1 := rfl

theorem tcost5_hash (a : Term) : tcost5 u H P env (.hash a) =
    1 + tcost5 u H P env a + (match evalT H P env a with | .str s => hcU u s | _ => 0) := rfl

theorem tcost5_hash_str (a : Term) {s : Str} (h : evalT H P env a = .str s) :
    tcost5 u H P env (.hash a) = 1 + tcost5 u H P env a + hcU u s := by
  rw [tcost5_hash, h]

theorem hcU_pos (s : Str) : 1 ≤ hcU u s := by unfold hcU; omega

theorem costE5_argRel (i : Nat) (ts : List Term) :
    costE5 u H D N S P (.argRel i ts) Bl Γ env ρ = atomCost5 u H D N P Bl Γ env ts (argRel P i) := rfl

theorem costE5_letSum (y : Nat) (xs : List (Nat × Srt)) (w : Term) (φ ψ : Formula) :
    costE5 u H D N S P (.letSum y xs w φ ψ) Bl Γ env ρ =
    sumL (enumE D N Γ (unb5 Bl Γ env ((φ.fv ++ w.vars).filter (fun z => !decide (z ∈ xs.map Prod.fst)))) env)
      (fun e =>
        2 + costE5 u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ +
          sumL (enumE D N (setGL Γ xs) (Uf5 (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) φ)
              (unbind e (xs.map Prod.fst))) (fun e' =>
            if evalD H D N S P φ e' ρ then 1 + tcost5 u H P e' w + cellsV u (evalT H P e' w) else 0) +
          costE5 u H D N S P ψ (y :: Bl) Γ
            (setE e y (sumOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e w
              (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ))) ρ) := rfl

theorem costE5_letCat (y : Nat) (xs : List (Nat × Srt)) (k w : Term) (φ ψ : Formula) :
    costE5 u H D N S P (.letCat y xs k w φ ψ) Bl Γ env ρ =
    sumL (enumE D N Γ (unb5 Bl Γ env ((φ.fv ++ k.vars ++ w.vars).filter
        (fun z => !decide (z ∈ xs.map Prod.fst)))) env)
      (fun e =>
        2 + costE5 u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ +
          sumL (enumE D N (setGL Γ xs) (Uf5 (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) φ)
              (unbind e (xs.map Prod.fst))) (fun e' =>
            if evalD H D N S P φ e' ρ then
              1 + tcost5 u H P e' w + tcost5 u H P e' k + cellsV u (evalT H P e' w) + cellsV u (evalT H P e' k)
            else 0) +
          catCharge u (dedup (((tuples D N (xs.map Prod.snd)).filter
              (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ)).map (fun a =>
              (evalT H P (bindL e (xs.map Prod.fst) a) k, evalT H P (bindL e (xs.map Prod.fst) a) w))))
            (catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w
              (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ)) +
          costE5 u H D N S P ψ (y :: Bl) Γ
            (setE e y (catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w
              (fun a => evalD H D N S P φ (bindL e (xs.map Prod.fst) a) ρ))) ρ) := rfl

theorem catCharge_ge_out (Pa : List (Val × Val)) (v : Val) : cellsV u v ≤ catCharge u Pa v := by
  unfold catCharge; omega

theorem sumL_ge {α : Type} (l : List α) (f : α → Nat) (a : α) (ha : a ∈ l) : f a ≤ sumL l f := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    simp only [sumL, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.1 ha with rfl | h
    · omega
    · have := ih h; omega

end Rows

end Quintessence.C5
