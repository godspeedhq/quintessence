import Quintessence.C5.Cost5

/-!
# RC-6 residue: E₅ is non-increasing in the word size `u`

Status: **Machine-checked** (phase 4). Spec: `foundations/candidates/C-5.4.md` Δ10 (E₅ rows),
Δ8 (`hc_u`, Fix 54), §3.3 RC-6 ("E₀ properties": E₀/E₅ antitone in `u`).

Every `u`-dependent charge of E₅ is a cell count `cells_u(v) = 1 + ⌊bits(v)/u⌋`, the hash
charge `hc_u` (Fix 54, `hc_antitone`), a comparison `min(cells_u, cells_u)`, or Fix 55's per-key-
cell sort charge, combined by `+`, `·`, `min` and sums over `u`-independent index sets (the
enumerations, IFP stages and TC expansions read `evalD`, which does not see `u`). Hence, for
`1 ≤ u ≤ u′`:

* `cellsV_anti`, `cellsT_anti`, `cmpC_anti`, `tcost5_anti`, `atomCost5_anti`, `catCharge_anti`;
* `costE5_anti` — **every row of E₅**, every formula, bound set, context, binding, `ρ`, `H`;
* `costU5_anti`, `cost5_le` (`E₅^{64} ≤ E₅^{u}` for `1 ≤ u ≤ 64`), `costQU5_anti`.

The hypothesis `1 ≤ u` is needed: Lean's `a / 0 = 0` makes `u = 0` the cheapest width.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct cellsV cellsT cmpC sumL stageSum fwdAll fwdUntil SCtx)

theorem sumL_mono {α : Type} {l : List α} {F G : α → Nat} (h : ∀ x ∈ l, F x ≤ G x) : sumL l F ≤ sumL l G := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [sumL, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem stageSum_mono {F G : List (List Val) → Nat} (h : ∀ X, F X ≤ G X) (c : Nat) :
    ∀ st, stageSum F c st ≤ stageSum G c st
  | [] => Nat.le_refl _
  | [X] => h X
  | X :: Y :: Xs => by
    simp only [stageSum]
    exact Nat.add_le_add (Nat.add_le_add_right (h X) _) (stageSum_mono h c (Y :: Xs))

theorem fwdAll_mono {cands : List (List Val)} {edge : List Val → List Val → Bool} {fx gx : List Val → Nat}
    (h : ∀ a, fx a ≤ gx a) (a : List Val) : fwdAll cands edge fx a ≤ fwdAll cands edge gx a :=
  sumL_mono fun x _ => h x

theorem fwdUntil_mono {cands : List (List Val)} {edge : List Val → List Val → Bool} {fx gx : List Val → Nat}
    (h : ∀ a, fx a ≤ gx a) (a c : List Val) : fwdUntil cands edge fx a c ≤ fwdUntil cands edge gx a c :=
  sumL_mono fun x _ => by split; exact h x; exact Nat.le_refl _

section Anti
variable {u u' : Nat} (hu : 1 ≤ u) (h : u ≤ u')
include hu h

theorem cellsV_anti (v : Val) : cellsV u' v ≤ cellsV u v := by
  cases v <;> simp only [cellsV] <;> try exact Nat.le_refl _
  all_goals exact Nat.add_le_add_left (Nat.div_le_div_left h (by omega)) 1

theorem cellsT_anti (vs : List Val) : cellsT u' vs ≤ cellsT u vs := by
  unfold cellsT
  exact Nat.add_le_add_left (sumL_mono (F := cellsV u') (G := cellsV u) fun v _ => cellsV_anti hu h v) 1

theorem cmpC_anti (v w : Val) : cmpC u' v w ≤ cmpC u v w := by
  unfold cmpC
  have h1 := cellsV_anti hu h v
  have h2 := cellsV_anti hu h w
  split <;> omega

theorem tcost5_anti (H : Str → Str) (P : Params) (env : Nat → Val) :
    ∀ t : Term, tcost5 u' H P env t ≤ tcost5 u H P env t := by
  intro t
  induction t with
  | mint j xs => exact Nat.add_le_add_left (cellsT_anti hu h _) 1
  | add a b iha ihb =>
    simp only [tcost5]
    have := cellsV_anti hu h (evalT H P env a); have := cellsV_anti hu h (evalT H P env b); omega
  | sub a b iha ihb =>
    simp only [tcost5]
    have := cellsV_anti hu h (evalT H P env a); have := cellsV_anti hu h (evalT H P env b); omega
  | len a ih => simp only [tcost5]; omega
  | mul a b iha ihb =>
    simp only [tcost5]
    have := Nat.mul_le_mul (cellsV_anti hu h (evalT H P env a)) (cellsV_anti hu h (evalT H P env b)); omega
  | cat a b iha ihb =>
    simp only [tcost5]
    have := cellsV_anti hu h (evalT H P env a); have := cellsV_anti hu h (evalT H P env b); omega
  | ser a ih => simp only [tcost5]; have := cellsV_anti hu h (evalT H P env a); omega
  | hash a ih =>
    simp only [tcost5]
    split
    · rename_i s _; have := hc_antitone s hu h; omega
    · omega
  | _ => exact Nat.le_refl _

theorem atomCost5_anti (H : Str → Str) (D : List Val) (N : Nat) (P : Params) (Bl : List Nat) (Γ : SCtx)
    (env : Nat → Val) (ts : List Term) (R : List (List Val)) :
    atomCost5 u' H D N P Bl Γ env ts R ≤ atomCost5 u H D N P Bl Γ env ts R := by
  unfold atomCost5
  apply sumL_mono; intro e _
  have := sumL_mono (l := ts.zipIdx.filter (fun ti => ground5 Bl e ti.1))
    (F := fun ti => tcost5 u' H P e ti.1 + cellsV u' (evalT H P e ti.1))
    (G := fun ti => tcost5 u H P e ti.1 + cellsV u (evalT H P e ti.1))
    (fun ti _ => Nat.add_le_add (tcost5_anti hu h H P e ti.1) (cellsV_anti hu h _))
  simp only
  omega

theorem catCharge_anti (Pa : List (Val × Val)) (v : Val) : catCharge u' Pa v ≤ catCharge u Pa v := by
  unfold catCharge
  have h1 := sumL_mono (l := Pa) (F := fun p => cellsV u' p.1) (G := fun p => cellsV u p.1)
    (fun p _ => cellsV_anti hu h p.1)
  have h2 := Nat.mul_le_mul_right (clog2 (Pa.length + 1)) (Nat.add_le_add_left h1 Pa.length)
  have h3 := cellsV_anti hu h v
  omega

/-- **RC-6: E₅ is non-increasing in `u`**, row by row, for `1 ≤ u ≤ u′`. -/
theorem costE5_anti (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    ∀ φ : Formula, ∀ Bl Γ env ρ,
      costE5 u' H D N S P φ Bl Γ env ρ ≤ costE5 u H D N S P φ Bl Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro Bl Γ env ρ; exact atomCost5_anti hu h H D N P Bl Γ env ts _
  | wit j ts => intro Bl Γ env ρ; exact atomCost5_anti hu h H D N P Bl Γ env ts _
  | xrel X ts => intro Bl Γ env ρ; exact atomCost5_anti hu h H D N P Bl Γ env ts _
  | argRel i ts => intro Bl Γ env ρ; exact atomCost5_anti hu h H D N P Bl Γ env ts _
  | invk o => intro Bl Γ env ρ; exact Nat.le_refl _
  | invkBot => intro Bl Γ env ρ; exact Nat.le_refl _
  | eq a b =>
    intro Bl Γ env ρ
    simp only [costE5]
    have ta := tcost5_anti hu h H P env a
    have tb := tcost5_anti hu h H P env b
    have cm := cmpC_anti hu h (evalT H P env a) (evalT H P env b)
    split
    · omega
    · split
      · omega
      · split
        · omega
        · exact sumL_mono fun e _ => by
            have := tcost5_anti hu h H P e a; have := tcost5_anti hu h H P e b
            have := cmpC_anti hu h (evalT H P e a) (evalT H P e b); omega
  | lt a b =>
    intro Bl Γ env ρ
    simp only [costE5]
    exact sumL_mono fun e _ => by
      have := tcost5_anti hu h H P e a; have := tcost5_anti hu h H P e b
      have := cmpC_anti hu h (evalT H P e a) (evalT H P e b); omega
  | neg φ ih =>
    intro Bl Γ env ρ
    simp only [costE5]
    exact sumL_mono fun e _ => Nat.add_le_add_left (ih _ _ _ _) 1
  | conj φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp only [costE5]
    exact Nat.add_le_add (ih1 _ _ _ _) (sumL_mono fun e _ => by split; exact ih2 _ _ _ _; exact Nat.le_refl _)
  | disj φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp only [costE5]
    split
    · exact Nat.add_le_add (Nat.add_le_add_left (ih1 _ _ _ _) 1) (ih2 _ _ _ _)
    · exact sumL_mono fun e _ => Nat.add_le_add (Nat.add_le_add_left (ih1 _ _ _ _) 1) (ih2 _ _ _ _)
  | ex x s φ ih => intro Bl Γ env ρ; exact Nat.add_le_add_left (ih _ _ _ _) 1
  | all x s φ ih =>
    intro Bl Γ env ρ
    simp only [costE5]
    exact sumL_mono fun e _ => Nat.add_le_add_left (sumL_mono fun e' _ => Nat.add_le_add_left (ih _ _ _ _) 1) 2
  | ifp X xs φ ts ih =>
    intro Bl Γ env ρ
    simp only [costE5]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add_left (stageSum_mono (fun R => ih _ _ _ _) _ _) 1)
      (atomCost5_anti hu h H D N P Bl Γ e ts _)
  | tc xs ys φ ss ts ih =>
    intro Bl Γ env ρ
    simp only [costE5]
    refine sumL_mono fun e1 _ => sumL_mono fun e2 _ => ?_
    split
    · have h1 := fwdUntil_mono (cands := C43.tuples D N (xs.map Prod.snd))
        (fun a => Nat.add_le_add_left (ih _ _ _ _) 1) (ss.map (evalT H P e2)) (ts.map (evalT H P e2))
        (edge := fun a b => evalD H D N S P φ (C43.bindL (C43.bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (fx := fun a => 1 + costE5 u' H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst))
          (C43.setGL (C43.setGL Γ xs) ys)
          (C43.bindL (C43.unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ)
      have h2 := fwdUntil_mono (cands := C43.tuples D N (xs.map Prod.snd))
        (fun a => Nat.add_le_add_left (ih _ _ _ _) 1) (ts.map (evalT H P e2)) (ss.map (evalT H P e2))
        (edge := fun a b => evalD H D N S P φ (C43.bindL (C43.bindL e2 (xs.map Prod.fst) b) (ys.map Prod.fst) a) ρ)
        (fx := fun a => 1 + costE5 u' H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst))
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
    simp only [costE5]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left (tcost5_anti hu h H P e t) 2) (ih _ _ _ _)) (Nat.le_refl _)
  | sum t xs w φ ih =>
    intro Bl Γ env ρ
    simp only [costE5]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (tcost5_anti hu h H P e t) 2) (ih _ _ _ _))
        (Nat.le_refl _))
      (sumL_mono fun e' _ => by
        split
        · exact Nat.add_le_add (Nat.add_le_add_left (tcost5_anti hu h H P e' w) 1) (cellsV_anti hu h _)
        · exact Nat.le_refl _)
  | letSum y xs w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp only [costE5]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_left (ih1 _ _ _ _) 2)
        (sumL_mono fun e' _ => by
          split
          · exact Nat.add_le_add (Nat.add_le_add_left (tcost5_anti hu h H P e' w) 1) (cellsV_anti hu h _)
          · exact Nat.le_refl _))
      (ih2 _ _ _ _)
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ
    simp only [costE5]
    exact sumL_mono fun e _ => Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left (ih1 _ _ _ _) 2)
          (sumL_mono fun e' _ => by
            split
            · have := tcost5_anti hu h H P e' w; have := tcost5_anti hu h H P e' k
              have := cellsV_anti hu h (evalT H P e' w); have := cellsV_anti hu h (evalT H P e' k)
              omega
            · exact Nat.le_refl _))
        (catCharge_anti hu h _ _))
      (ih2 _ _ _ _)

/-- **E₅ sentence cost is non-increasing in `u`.** -/
theorem costU5_anti (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) :
    costU5 u' H φ S P ≤ costU5 u H φ S P :=
  costE5_anti hu h H _ _ S P φ _ _ _ _

/-- **E₅ query cost is non-increasing in `u`.** -/
theorem costQU5_anti (H : Str → Str) (q : Query) (S : Struct) (P : Params) :
    costQU5 u' H q S P ≤ costQU5 u H q S P := by
  unfold costQU5
  simp only
  refine Nat.add_le_add (Nat.add_le_add_left (costE5_anti hu h H _ _ S P q.φ _ _ _ _) 1)
    (sumL_mono fun b _ => ?_)
  split
  · exact sumL_mono fun a _ => Nat.add_le_add_left (sumL_mono fun t _ => tcost5_anti hu h H P a t) 1
  · exact Nat.le_refl _

end Anti

/-- The fuel cost `E₅^{64}` is at most `E₅^{u}` for every `1 ≤ u ≤ 64`. -/
theorem cost5_le {u : Nat} (hu : 1 ≤ u) (h : u ≤ 64) (H : Str → Str) (φ : Formula) (S : Struct) (P : Params) :
    cost5 H φ S P ≤ costU5 u H φ S P :=
  costU5_anti hu h H φ S P

end Quintessence.C5
