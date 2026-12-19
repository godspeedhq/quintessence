import Quintessence.C6.Cost6Gen

/-!
# F-74 (Δ-K8, Fix 108): `probe_𝔅`, the device-head probe count

Status: **Definitions + machine-checked basic facts.** Spec: C-6.7 Δ-K8 (Fix 108; Fix 81's (TC)(i)
clause, C-6.3 Δ-K8, kept inside it).

`probe6 B` follows `costE6`'s recursion row by row (E₆; on F₆'s formulas, the image of `up`, this is
E₅'s, `costE6_up`), with Fix 108's replacements:

* every constant summand, term cost `tc`, comparison `cmp`, `cells_u` charge and index charge is 0
  (so `eq`, `lt`, `invk` rows are 0, hash terms are 0, LET-CAT's `catCharge` is 0, IFP's stage
  charge `c·|X_{i+1} \ X_i|` is 0);
* row (A1) on a **device reference** (`devRef B`: `h` or `h^post` with `h ∈ B`; `h^ins`, `h^del` are
  ΔX and never device heads) charges, **for each probe** (each binding `Enum(V₀)` enumerates),
  `max(1, |M|)`, where `M` is the set of tuples the probe matches (`matchCnt6`, the `|M|` term of
  `atomCost6`);
* every other (A1) probe charges 0: undeclared heads, `WIT_j`, `ARG_i`, relation variables (also the
  final IFP membership test, whose relation is the fixpoint);
* **row (TC)(i)** charges `P_F + P_B` (Fix 81): with `m = min(Fwd_until, Bwd_until)` (E₆'s step
  sums), `P_F` is the maximum, over all orders of the nodes of `Exp(s̄)` with `lev < d⁺(s̄, t̄)` in
  non-decreasing `lev`, of the probe sum of the shortest prefix whose `fx`-sum is `≥ m` (the whole
  set if its `fx`-sum is below `m`); `P_B` likewise backward (`tcProbe6`, `lvlWalk6`, `best6`);
* every other row keeps its enumeration structure (`Enum`, `gen`, IFP stages, TC reachable sets) and
  charges the `probe6` values of its subformulas.

Device heads are a **parameter** `B : List Nat` (FS-12.6 `𝔅_K`).

Machine-checked:
* **`probe6_nil`**: `𝔅 = ∅` gives 0;
* **`probe6_mono`**: monotone in `𝔅`;
* **`probe6_rel`**, **`probeU6_rel`**, **`probeQU6_rel`**: invariant under injective renaming with
  `S′(π·r) =_set π·S(r)` and `𝔅′ = π·𝔅` (𝓛1, set form); hence **`probe_setext6`**,
  **`probeQ_setext6`** (set-extensional: invariant under presentation, like `cost_setext6`) and
  **`probeU6_generic`**;
* **`probe6_le_costE6`**, `probeU6_le_costU6`: `probe6 ≤ costE6` on formulas without TC. With TC it
  can fail: (TC)(i)'s `P_F + P_B` can exceed `1 + 2·m` by the probes of the level that crosses `m`
  (C-6.3 Δ-K8 "loose by at most one level's probes per direction"), so `probe_𝔅 ≤ E` is not a
  theorem of Fix 108.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop ifpStages atomIn noBot
  sumI dedup env0 ρ0 cellsV cellsT SCtx setG setGL Γ0 unboundV enumE sumL stageSum fwdUntil fwdAll
  cmpC unbind renLL renE SetEq RRel expS lev dplus ltO)
open Quintessence.C5 (Params PRelS unb5 unb5_ren dropB catCharge catCharge_perm witRel_relS hcU witRel argRel
  renLL_filter setE_fix)

/-! ## Device references and per-probe charges -/

/-- A reference reads a **device head** iff it is `h` or `h^post` with `h ∈ 𝔅`. `h^ins`, `h^del`
(ΔX) are never device heads (Fix 108). -/
def devRef (B : List Nat) : Ref → Bool
  | .pre h | .post h => decide (h ∈ B)
  | .ins _ | .del _ => false

/-- `|M|`: the tuples of `R` a probe at binding `e` matches (as in `atomCost6`; 0 if a ground
position is `⊥`). -/
def matchCnt6 (H : Str → Str) (P : Params) (Bl : List Nat) (e : Nat → Val) (ts : List Term6)
    (R : List (List Val)) : Nat :=
  let gp := ts.zipIdx.filter (fun ti => ground6 Bl e ti.1)
  if gp.any (fun ti => (evalT6 H P e ti.1).isBot) then 0
  else ((dedup R).filter (fun r => gp.all (fun ti => decide (r[ti.2]? = some (evalT6 H P e ti.1))))).length

/-- Row (A1) on a device head: `max(1, |M|)` per probe, one probe per binding of `Enum(V₀)`. -/
def atomProbe6 (H : Str → Str) (D : List Val) (N : Nat) (P : Params) (Bl : List Nat)
    (Γ : SCtx) (env : Nat → Val) (ts : List Term6) (R : List (List Val)) : Nat :=
  sumL (enumE D N Γ (unb5 Bl Γ env (Terms6.vars (ts.filter (fun t => !isBare6 t)))) env)
    (fun e => max 1 (matchCnt6 H P Bl e ts R))

/-! ## (TC)(i): Fix 81's maximum over orders -/

/-- Maximum of a list of naturals (0 for the empty list). -/
def maxL0 (l : List Nat) : Nat := l.foldr max 0

/-- `best6 r L fx p`: the maximum, over all orders of `L`, of the `p`-sum of the shortest prefix
whose `fx`-sum is `≥ r` (the whole list if its `fx`-sum is below `r`). -/
def best6 {α : Type} [DecidableEq α] (r : Nat) (L : List α) (fx p : α → Nat) : Nat :=
  if r = 0 then 0 else maxL0 (L.map (fun a => p a + best6 (r - fx a) (L.erase a) fx p))
termination_by L.length
decreasing_by
  have h1 := List.length_erase_of_mem (by assumption : a ∈ L)
  have h2 := List.length_pos_of_mem (by assumption : a ∈ L)
  omega

/-- Levels in non-decreasing `lev` order: a whole level is taken while its `fx`-sum is below what
remains of `r`; the level that reaches `r` contributes its best order (`best6`). -/
def lvlWalk6 {α : Type} [DecidableEq α] (fx p : α → Nat) : Nat → List (List α) → Nat
  | _, [] => 0
  | r, L :: Ls => if sumL L fx < r then sumL L p + lvlWalk6 fx p (r - sumL L fx) Ls else best6 r L fx p

/-- The nodes of `Exp(a)` with `lev(a, ·) < d⁺(a, c)`, grouped by `lev` (level `k` at index `k`). -/
def levNodes6 (cands : List (List Val)) (edge : List Val → List Val → Bool) (a c : List Val) :
    List (List (List Val)) :=
  (List.range (cands.length + 2)).map (fun k =>
    (expS cands edge a).filter (fun a' => (lev cands edge a a' == some k) && ltO (some k) (dplus cands edge a c)))

/-- Fix 81's one-direction charge `P_F` (or `P_B` with the reversed edge). -/
def tcProbe6 (cands : List (List Val)) (edge : List Val → List Val → Bool) (fx p : List Val → Nat)
    (m : Nat) (a c : List Val) : Nat :=
  lvlWalk6 fx p m (levNodes6 cands edge a c)

/-! ## `probe_𝔅` -/

/-- **FS-12.6 `probe_𝔅(φ, b)`** (C-6.7 Δ-K8, Fix 108) over the device heads `B`. -/
def probe6 (B : List Nat) (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula6 → List Nat → SCtx → (Nat → Val) → (Nat → List (List Val)) → Nat
  | .rel r ts, Bl, Γ, env, _ => if devRef B r then atomProbe6 H D N P Bl Γ env ts (S r) else 0
  | .wit _ _, _, _, _, _ => 0
  | .xrel _ _, _, _, _, _ => 0
  | .argRel _ _, _, _, _, _ => 0
  | .eq _ _, _, _, _, _ => 0
  | .lt _ _, _, _, _, _ => 0
  | .invk _, _, _, _, _ => 0
  | .invkBot, _, _, _, _ => 0
  | .neg φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (Uf6 Bl Γ env φ) env) (fun e => probe6 B u H D N S P φ Bl Γ e ρ)
  | .conj φ ψ, Bl, Γ, env, ρ =>
    probe6 B u H D N S P φ Bl Γ env ρ +
      sumL (enumE D N Γ (Uf6 Bl Γ env φ) env)
        (fun e => if evalD6 H D N S P φ e ρ then probe6 B u H D N S P ψ Bl Γ e ρ else 0)
  | .disj φ ψ, Bl, Γ, env, ρ =>
    if (Uf6 Bl Γ env φ).all (· ∈ Uf6 Bl Γ env ψ) && (Uf6 Bl Γ env ψ).all (· ∈ Uf6 Bl Γ env φ) then
      probe6 B u H D N S P φ Bl Γ env ρ + probe6 B u H D N S P ψ Bl Γ env ρ
    else sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv ++ ψ.fv)) env)
      (fun e => probe6 B u H D N S P φ Bl Γ e ρ + probe6 B u H D N S P ψ Bl Γ e ρ)
  | .ex x s φ, Bl, Γ, env, ρ => probe6 B u H D N S P φ (dropB Bl [x]) (setG Γ x s) (unbind env [x]) ρ
  | .all x s φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y = x)))) env)
      (fun e => sumL (enumE D N (setG Γ x s) (Uf6 (dropB Bl [x]) (setG Γ x s) (unbind e [x]) φ)
        (unbind e [x])) (fun e' => probe6 B u H D N S P φ (dropB Bl [x]) (setG Γ x s) e' ρ))
  | .ifp X xs φ ts, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let st := ifpStages (tuples D N (xs.map Prod.snd))
          (fun R a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
        stageSum (fun R => probe6 B u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs)
              (unbind e (xs.map Prod.fst)) (setR ρ X R)) 0 st)
  | .tc xs ys φ ss ts, Bl, Γ, env, ρ =>
    let Γ' := setGL (setGL Γ xs) ys
    let xv := xs.map Prod.fst
    let yv := ys.map Prod.fst
    let Bl' := dropB Bl (xv ++ yv)
    let cands := tuples D N (xs.map Prod.snd)
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xv ∨ y ∈ yv)))) env)
      (fun e1 =>
        let sBare := ss.all (fun t => isBare6 t && !ground6 Bl e1 t) &&
          decide (Terms6.vars ss).Nodup && (Terms6.vars ss).all (fun y => !decide (y ∈ Terms6.vars ts))
        let tBare := ts.all (fun t => isBare6 t && !ground6 Bl e1 t) &&
          decide (Terms6.vars ts).Nodup && (Terms6.vars ts).all (fun y => !decide (y ∈ Terms6.vars ss))
        let Us := if ss.all (ground6 Bl e1) || sBare then [] else Terms6.vars ss
        let Ut := if ts.all (ground6 Bl e1) || tBare then [] else Terms6.vars ts
        sumL (enumE D N Γ (unb5 Bl Γ e1 (Us ++ Ut)) e1) (fun e2 =>
          let edge := fun a b => evalD6 H D N S P φ (bindL (bindL e2 xv a) yv b) ρ
          let redge := fun a b => edge b a
          let fx := fun a => 1 + costE6 u H D N S P φ Bl' Γ' (bindL (unbind e2 yv) xv a) ρ
          let bx := fun a => 1 + costE6 u H D N S P φ Bl' Γ' (bindL (unbind e2 xv) yv a) ρ
          let pf := fun a => probe6 B u H D N S P φ Bl' Γ' (bindL (unbind e2 yv) xv a) ρ
          let pb := fun a => probe6 B u H D N S P φ Bl' Γ' (bindL (unbind e2 xv) yv a) ρ
          let sv := ss.map (evalT6 H P e2)
          let tv := ts.map (evalT6 H P e2)
          if ss.all (ground6 Bl e2) && ts.all (ground6 Bl e2) then
            let m := min (fwdUntil cands edge fx sv tv) (fwdUntil cands redge bx tv sv)
            tcProbe6 cands edge fx pf m sv tv + tcProbe6 cands redge bx pb m tv sv
          else if ss.all (ground6 Bl e2) then fwdAll cands edge pf sv
          else if ts.all (ground6 Bl e2) then fwdAll cands redge pb tv
          else sumL cands (fun a => fwdAll cands edge pf a)))
  | .count t xs φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare6 t then [] else t.vars))) env)
      (fun e => probe6 B u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ)
  | .sum t xs w φ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env (φ.fv.filter (fun y => !decide (y ∈ xs.map Prod.fst)) ++
        (if isBare6 t then [] else t.vars))) env)
      (fun e => probe6 B u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ)
  | .letSum y xs w φ ψ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env ((φ.fv ++ w.vars).filter (fun z => !decide (z ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let v := sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e w
          (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ)
        probe6 B u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ +
          probe6 B u H D N S P ψ (y :: Bl) Γ (setE e y v) ρ)
  | .letCat y xs k w φ ψ, Bl, Γ, env, ρ =>
    sumL (enumE D N Γ (unb5 Bl Γ env ((φ.fv ++ k.vars ++ w.vars).filter
        (fun z => !decide (z ∈ xs.map Prod.fst)))) env)
      (fun e =>
        let sat := fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ
        let v := catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w sat
        probe6 B u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ +
          probe6 B u H D N S P ψ (y :: Bl) Γ (setE e y v) ρ)

/-- `probe_𝔅` of a sentence (over the domains `costU6` uses). -/
def probeU6 (B : List Nat) (u : Nat) (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) : Nat :=
  let D := dom6 φ [] S P
  probe6 B u H D (numBound6 D φ) S P φ [] Γ0 env0 ρ0

/-- `probe_𝔅({ū : φ}) := probe_𝔅(φ, ∅)` (over the domains `costQU6` uses). -/
def probeQU6 (B : List Nat) (u : Nat) (H : Str → Str) (q : Query6) (S : Struct) (P : Params) : Nat :=
  let D := dom6 q.φ q.out S P
  probe6 B u H D (numBound6 D q.φ) S P q.φ [] (setGL Γ0 q.xs) env0 ρ0

/-! ## Helper lemmas -/

theorem maxL0_le {l : List Nat} {c : Nat} (h : ∀ x ∈ l, x ≤ c) : maxL0 l ≤ c := by
  induction l with
  | nil => simp [maxL0]
  | cons a l ih =>
    simp only [maxL0, List.foldr_cons] at *
    exact Nat.max_le.2 ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

theorem le_maxL0 {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ maxL0 l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [maxL0, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxL0_perm {l l' : List Nat} (h : l.Perm l') : maxL0 l = maxL0 l' :=
  Nat.le_antisymm (maxL0_le (fun x hx => le_maxL0 (h.mem_iff.1 hx)))
    (maxL0_le (fun x hx => le_maxL0 (h.mem_iff.2 hx)))

theorem maxL0_mono {α : Type} {l : List α} {F G : α → Nat} (h : ∀ a ∈ l, F a ≤ G a) :
    maxL0 (l.map F) ≤ maxL0 (l.map G) := by
  apply maxL0_le
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact Nat.le_trans (h a ha) (le_maxL0 (List.mem_map_of_mem ha))

theorem maxL0_zero {α : Type} {l : List α} {F : α → Nat} (h : ∀ a ∈ l, F a = 0) : maxL0 (l.map F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply maxL0_le
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  rw [h a ha]; exact Nat.le_refl 0

theorem sumL_mono6 {α : Type} {F G : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, F a ≤ G a) → sumL l F ≤ sumL l G
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    simp only [C43.sumL_cons]
    exact Nat.add_le_add (h a (by simp)) (sumL_mono6 (fun x hx => h x (by simp [hx])))

theorem sumL_zero6 {α : Type} {F : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, F a = 0) → sumL l F = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [C43.sumL_cons]
    rw [h a (by simp), sumL_zero6 (fun x hx => h x (by simp [hx]))]

theorem erase_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : ∀ a b, g a = g b → a = b) (a : α) : ∀ l : List α, (l.map g).erase (g a) = (l.erase a).map g
  | [] => rfl
  | b :: l => by
    by_cases h : b = a
    · subst h; simp
    · have : g b ≠ g a := fun e => h (hg _ _ e)
      simp only [List.map_cons, List.erase_cons, beq_iff_eq, this, h, if_false, List.map_cons,
        erase_map_inj hg a l]

theorem stageSum_mono {F G : List (List Val) → Nat} (hFG : ∀ R, F R ≤ G R) {c c' : Nat} (hc : c ≤ c') :
    ∀ st : List (List (List Val)), stageSum F c st ≤ stageSum G c' st
  | [] => Nat.le_refl _
  | [X] => by simp only [stageSum]; exact hFG X
  | X :: Y :: Xs => by
    simp only [stageSum]
    have := stageSum_mono hFG hc (Y :: Xs)
    have := hFG X
    have := Nat.mul_le_mul_right (C43.cardDiff Y X) hc
    omega

theorem stageSum_zero {F : List (List Val) → Nat} (hF : ∀ R, F R = 0) :
    ∀ st : List (List (List Val)), stageSum F 0 st = 0
  | [] => rfl
  | [X] => by simp only [stageSum]; exact hF X
  | X :: Y :: Xs => by
    simp only [stageSum]; rw [hF X, stageSum_zero hF (Y :: Xs)]; simp

/-! ## `best6` and `lvlWalk6`: monotone, zero, invariant -/

section Best
variable {α : Type} [DecidableEq α]

theorem best6_mono (fx : α → Nat) {p q : α → Nat} (hpq : ∀ a, p a ≤ q a) :
    ∀ (n : Nat) (r : Nat) (L : List α), L.length ≤ n → best6 r L fx p ≤ best6 r L fx q := by
  intro n
  induction n with
  | zero =>
    intro r L hL
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [best6, best6]; simp [maxL0]
  | succ n ih =>
    intro r L hL
    rw [best6, best6]
    split
    · exact Nat.le_refl _
    · apply maxL0_mono
      intro a ha
      have h1 := List.length_erase_of_mem ha
      have h2 := List.length_pos_of_mem ha
      exact Nat.add_le_add (hpq a) (ih _ _ (by omega))

theorem best6_zero (fx : α → Nat) {p : α → Nat} (hp : ∀ a, p a = 0) :
    ∀ (n : Nat) (r : Nat) (L : List α), L.length ≤ n → best6 r L fx p = 0 := by
  intro n
  induction n with
  | zero =>
    intro r L hL
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [best6]; simp [maxL0]
  | succ n ih =>
    intro r L hL
    rw [best6]
    split
    · rfl
    · apply maxL0_zero
      intro a ha
      have h1 := List.length_erase_of_mem ha
      have h2 := List.length_pos_of_mem ha
      rw [hp a, ih _ _ (by omega)]

theorem best6_inv {β : Type} [DecidableEq β] {g : α → β} (hg : ∀ a b, g a = g b → a = b)
    {fx p : α → Nat} {fx' p' : β → Nat} (hfx : ∀ a, fx' (g a) = fx a) (hp : ∀ a, p' (g a) = p a) :
    ∀ (n : Nat) (r : Nat) (L : List α) (L' : List β), L.length ≤ n → L'.Perm (L.map g) →
      best6 r L' fx' p' = best6 r L fx p := by
  intro n
  induction n with
  | zero =>
    intro r L L' hL hP
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have : L' = [] := List.Perm.nil_eq hP.symm |>.symm
    subst this; rw [best6, best6]; simp [maxL0]
  | succ n ih =>
    intro r L L' hL hP
    rw [best6, best6]
    split
    · rfl
    · rw [maxL0_perm (hP.map _), List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      simp only [Function.comp, hp, hfx]
      congr 1
      have h1 := List.length_erase_of_mem ha
      have h2 := List.length_pos_of_mem ha
      apply ih _ _ _ (by omega)
      rw [← erase_map_inj hg a L]
      exact hP.erase (g a)

theorem lvlWalk6_mono (fx : α → Nat) {p q : α → Nat} (hpq : ∀ a, p a ≤ q a) :
    ∀ (Ls : List (List α)) (r : Nat), lvlWalk6 fx p r Ls ≤ lvlWalk6 fx q r Ls
  | [], _ => Nat.le_refl _
  | L :: Ls, r => by
    simp only [lvlWalk6]
    split
    · exact Nat.add_le_add (sumL_mono6 (fun a _ => hpq a)) (lvlWalk6_mono fx hpq Ls _)
    · exact best6_mono fx hpq _ r L (Nat.le_refl _)

theorem lvlWalk6_zero (fx : α → Nat) {p : α → Nat} (hp : ∀ a, p a = 0) :
    ∀ (Ls : List (List α)) (r : Nat), lvlWalk6 fx p r Ls = 0
  | [], _ => rfl
  | L :: Ls, r => by
    simp only [lvlWalk6]
    split
    · rw [sumL_zero6 (fun a _ => hp a), lvlWalk6_zero fx hp Ls]
    · exact best6_zero fx hp _ r L (Nat.le_refl _)

theorem lvlWalk6_inv {β : Type} [DecidableEq β] {g : α → β} (hg : ∀ a b, g a = g b → a = b)
    {fx p : α → Nat} {fx' p' : β → Nat} (hfx : ∀ a, fx' (g a) = fx a) (hp : ∀ a, p' (g a) = p a) :
    ∀ {Ls' : List (List β)} {Ls : List (List α)}, C43.LRel (fun L' L => L'.Perm (L.map g)) Ls' Ls →
      ∀ r, lvlWalk6 fx' p' r Ls' = lvlWalk6 fx p r Ls := by
  intro Ls' Ls h
  induction h with
  | nil => intro r; rfl
  | @cons L' L Ls' Ls hL _ ih =>
    intro r
    simp only [lvlWalk6]
    have hs : sumL L' fx' = sumL L fx := C43.sumL_perm_map hL _ _ (fun a _ => hfx a)
    have hq : sumL L' p' = sumL L p := C43.sumL_perm_map hL _ _ (fun a _ => hp a)
    rw [hs, hq, ih]
    split
    · rfl
    · exact best6_inv hg hfx hp _ r L L' (Nat.le_refl _) hL

end Best

theorem tcProbe6_mono (cands : List (List Val)) (edge : List Val → List Val → Bool) (fx : List Val → Nat)
    {p q : List Val → Nat} (hpq : ∀ a, p a ≤ q a) (m : Nat) (a c : List Val) :
    tcProbe6 cands edge fx p m a c ≤ tcProbe6 cands edge fx q m a c :=
  lvlWalk6_mono fx hpq _ m

theorem tcProbe6_zero (cands : List (List Val)) (edge : List Val → List Val → Bool) (fx : List Val → Nat)
    {p : List Val → Nat} (hp : ∀ a, p a = 0) (m : Nat) (a c : List Val) :
    tcProbe6 cands edge fx p m a c = 0 :=
  lvlWalk6_zero fx hp _ m

/-! ## `𝔅 = ∅` and monotonicity in `𝔅` -/

theorem devRef_nil (r : Ref) : devRef [] r = false := by cases r <;> rfl

theorem devRef_mono {B B' : List Nat} (hB : ∀ h ∈ B, h ∈ B') (r : Ref) (h : devRef B r = true) :
    devRef B' r = true := by
  cases r <;> simp_all [devRef]

/-- **`𝔅 = ∅` gives 0.** -/
theorem probe6_nil (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    ∀ (φ : Formula6) Bl Γ env ρ, probe6 [] u H D N S P φ Bl Γ env ρ = 0 := by
  intro φ
  induction φ with
  | rel r ts => intro Bl Γ env ρ; simp [probe6, devRef_nil]
  | neg φ ih => intro Bl Γ env ρ; simp only [probe6]; exact sumL_zero6 (fun e _ => ih _ _ _ _)
  | conj φ ψ ih1 ih2 =>
    intro Bl Γ env ρ; simp only [probe6, ih1, Nat.zero_add]
    exact sumL_zero6 (fun e _ => by split <;> simp [ih2])
  | disj φ ψ ih1 ih2 =>
    intro Bl Γ env ρ; simp only [probe6]
    split
    · simp [ih1, ih2]
    · exact sumL_zero6 (fun e _ => by simp [ih1, ih2])
  | ex x s φ ih => intro Bl Γ env ρ; simp only [probe6, ih]
  | all x s φ ih =>
    intro Bl Γ env ρ; simp only [probe6]
    exact sumL_zero6 (fun e _ => sumL_zero6 (fun e' _ => ih _ _ _ _))
  | ifp X xs φ ts ih =>
    intro Bl Γ env ρ; simp only [probe6]
    exact sumL_zero6 (fun e _ => stageSum_zero (fun R => ih _ _ _ _) _)
  | tc xs ys φ ss ts ih =>
    intro Bl Γ env ρ; simp only [probe6]
    apply sumL_zero6; intro e1 _
    apply sumL_zero6; intro e2 _
    split
    · rw [tcProbe6_zero _ _ _ (fun a => ih _ _ _ _), tcProbe6_zero _ _ _ (fun a => ih _ _ _ _)]
    · split
      · exact sumL_zero6 (fun a _ => ih _ _ _ _)
      · split
        · exact sumL_zero6 (fun a _ => ih _ _ _ _)
        · exact sumL_zero6 (fun a _ => sumL_zero6 (fun b _ => ih _ _ _ _))
  | count t xs φ ih => intro Bl Γ env ρ; simp only [probe6]; exact sumL_zero6 (fun e _ => ih _ _ _ _)
  | sum t xs w φ ih => intro Bl Γ env ρ; simp only [probe6]; exact sumL_zero6 (fun e _ => ih _ _ _ _)
  | letSum y xs w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ; simp only [probe6]; exact sumL_zero6 (fun e _ => by simp [ih1, ih2])
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ; simp only [probe6]; exact sumL_zero6 (fun e _ => by simp [ih1, ih2])
  | _ => intro Bl Γ env ρ; rfl

/-- **Monotone in `𝔅`.** -/
theorem probe6_mono {B B' : List Nat} (hB : ∀ h ∈ B, h ∈ B') (u : Nat) (H : Str → Str) (D : List Val)
    (N : Nat) (S : Struct) (P : Params) :
    ∀ (φ : Formula6) Bl Γ env ρ, probe6 B u H D N S P φ Bl Γ env ρ ≤ probe6 B' u H D N S P φ Bl Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro Bl Γ env ρ; simp only [probe6]
    cases h : devRef B r
    · simp
    · simp [devRef_mono hB r h]
  | neg φ ih => intro Bl Γ env ρ; simp only [probe6]; exact sumL_mono6 (fun e _ => ih _ _ _ _)
  | conj φ ψ ih1 ih2 =>
    intro Bl Γ env ρ; simp only [probe6]
    exact Nat.add_le_add (ih1 _ _ _ _) (sumL_mono6 (fun e _ => by split <;> simp [ih2]))
  | disj φ ψ ih1 ih2 =>
    intro Bl Γ env ρ; simp only [probe6]
    split
    · exact Nat.add_le_add (ih1 _ _ _ _) (ih2 _ _ _ _)
    · exact sumL_mono6 (fun e _ => Nat.add_le_add (ih1 _ _ _ _) (ih2 _ _ _ _))
  | ex x s φ ih => intro Bl Γ env ρ; simp only [probe6]; exact ih _ _ _ _
  | all x s φ ih =>
    intro Bl Γ env ρ; simp only [probe6]
    exact sumL_mono6 (fun e _ => sumL_mono6 (fun e' _ => ih _ _ _ _))
  | ifp X xs φ ts ih =>
    intro Bl Γ env ρ; simp only [probe6]
    exact sumL_mono6 (fun e _ => stageSum_mono (fun R => ih _ _ _ _) (Nat.le_refl 0) _)
  | tc xs ys φ ss ts ih =>
    intro Bl Γ env ρ; simp only [probe6]
    apply sumL_mono6; intro e1 _
    apply sumL_mono6; intro e2 _
    split
    · exact Nat.add_le_add (tcProbe6_mono _ _ _ (fun a => ih _ _ _ _) _ _ _)
        (tcProbe6_mono _ _ _ (fun a => ih _ _ _ _) _ _ _)
    · split
      · exact sumL_mono6 (fun a _ => ih _ _ _ _)
      · split
        · exact sumL_mono6 (fun a _ => ih _ _ _ _)
        · exact sumL_mono6 (fun a _ => sumL_mono6 (fun b _ => ih _ _ _ _))
  | count t xs φ ih => intro Bl Γ env ρ; simp only [probe6]; exact sumL_mono6 (fun e _ => ih _ _ _ _)
  | sum t xs w φ ih => intro Bl Γ env ρ; simp only [probe6]; exact sumL_mono6 (fun e _ => ih _ _ _ _)
  | letSum y xs w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ; simp only [probe6]
    exact sumL_mono6 (fun e _ => Nat.add_le_add (ih1 _ _ _ _) (ih2 _ _ _ _))
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro Bl Γ env ρ; simp only [probe6]
    exact sumL_mono6 (fun e _ => Nat.add_le_add (ih1 _ _ _ _) (ih2 _ _ _ _))
  | _ => intro Bl Γ env ρ; exact Nat.le_refl _

theorem probeU6_nil (u : Nat) (H : Str → Str) (φ : Formula6) (S : Struct) (P : Params) :
    probeU6 [] u H φ S P = 0 := probe6_nil u H _ _ S P φ _ _ _ _

theorem probeQU6_nil (u : Nat) (H : Str → Str) (q : Query6) (S : Struct) (P : Params) :
    probeQU6 [] u H q S P = 0 := probe6_nil u H _ _ S P q.φ _ _ _ _

theorem probeU6_mono {B B' : List Nat} (hB : ∀ h ∈ B, h ∈ B') (u : Nat) (H : Str → Str) (φ : Formula6)
    (S : Struct) (P : Params) : probeU6 B u H φ S P ≤ probeU6 B' u H φ S P :=
  probe6_mono hB u H _ _ S P φ _ _ _ _

theorem probeQU6_mono {B B' : List Nat} (hB : ∀ h ∈ B, h ∈ B') (u : Nat) (H : Str → Str) (q : Query6)
    (S : Struct) (P : Params) : probeQU6 B u H q S P ≤ probeQU6 B' u H q S P :=
  probe6_mono hB u H _ _ S P q.φ _ _ _ _

/-! ## `probe6 ≤ costE6` without TC -/

/-- No `tc` subformula. -/
def Formula6.tcFree : Formula6 → Bool
  | .neg φ | .ex _ _ φ | .all _ _ φ | .ifp _ _ φ _ | .count _ _ φ | .sum _ _ _ φ => φ.tcFree
  | .conj φ ψ | .disj φ ψ | .letSum _ _ _ φ ψ | .letCat _ _ _ _ φ ψ => φ.tcFree && ψ.tcFree
  | .tc .. => false
  | _ => true

theorem atomProbe6_le (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (P : Params) (Bl : List Nat)
    (Γ : SCtx) (env : Nat → Val) (ts : List Term6) (R : List (List Val)) :
    atomProbe6 H D N P Bl Γ env ts R ≤ atomCost6 u H D N P Bl Γ env ts R := by
  unfold atomProbe6 atomCost6
  apply sumL_mono6
  intro e _
  simp only [matchCnt6]
  split <;> omega

/-- **`probe_𝔅 ≤ E` on TC-free formulas**, for every `𝔅` and `u`. -/
theorem probe6_le_costE6 (B : List Nat) (u : Nat) (H : Str → Str) (D : List Val) (N : Nat) (S : Struct)
    (P : Params) : ∀ (φ : Formula6), φ.tcFree = true → ∀ Bl Γ env ρ,
      probe6 B u H D N S P φ Bl Γ env ρ ≤ costE6 u H D N S P φ Bl Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro _ Bl Γ env ρ; simp only [probe6, costE6]
    split
    · exact atomProbe6_le u H D N P Bl Γ env ts _
    · exact Nat.zero_le _
  | neg φ ih =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree] at h; simp only [probe6, costE6]
    exact sumL_mono6 (fun e _ => Nat.le_trans (ih h _ _ _ _) (Nat.le_add_left _ _))
  | conj φ ψ ih1 ih2 =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree, Bool.and_eq_true] at h; simp only [probe6, costE6]
    exact Nat.add_le_add (ih1 h.1 _ _ _ _) (sumL_mono6 (fun e _ => by split <;> simp [ih2 h.2]))
  | disj φ ψ ih1 ih2 =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree, Bool.and_eq_true] at h; simp only [probe6, costE6]
    split
    · have := ih1 h.1 Bl Γ env ρ; have := ih2 h.2 Bl Γ env ρ; omega
    · exact sumL_mono6 (fun e _ => by have := ih1 h.1 Bl Γ e ρ; have := ih2 h.2 Bl Γ e ρ; omega)
  | ex x s φ ih =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree] at h; simp only [probe6, costE6]
    exact Nat.le_trans (ih h _ _ _ _) (Nat.le_add_left _ _)
  | all x s φ ih =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree] at h; simp only [probe6, costE6]
    exact sumL_mono6 (fun e _ => Nat.le_trans
      (sumL_mono6 (fun e' _ => Nat.le_trans (ih h _ _ _ _) (Nat.le_add_left _ 1))) (Nat.le_add_left _ 2))
  | ifp X xs φ ts ih =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree] at h; simp only [probe6, costE6]
    apply sumL_mono6; intro e _
    have := stageSum_mono (c := 0) (c' := 2 ^ xs.length) (fun R => ih h (dropB Bl (xs.map Prod.fst)) (setGL Γ xs)
      (unbind e (xs.map Prod.fst)) (setR ρ X R)) (Nat.zero_le _)
      (ifpStages (tuples D N (xs.map Prod.snd))
          (fun R a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R)))
    omega
  | tc => intro h; simp [Formula6.tcFree] at h
  | count t xs φ ih =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree] at h; simp only [probe6, costE6]
    exact sumL_mono6 (fun e _ => by have := ih h (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ; omega)
  | sum t xs w φ ih =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree] at h; simp only [probe6, costE6]
    exact sumL_mono6 (fun e _ => by have := ih h (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ; omega)
  | letSum y xs w φ ψ ih1 ih2 =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree, Bool.and_eq_true] at h; simp only [probe6, costE6]
    exact sumL_mono6 (fun e _ => by
      have := ih1 h.1 (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ
      have := ih2 h.2 (y :: Bl) Γ (setE e y (sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e w
          (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ))) ρ
      omega)
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro h Bl Γ env ρ; simp only [Formula6.tcFree, Bool.and_eq_true] at h; simp only [probe6, costE6]
    exact sumL_mono6 (fun e _ => by
      have := ih1 h.1 (dropB Bl (xs.map Prod.fst)) (setGL Γ xs) (unbind e (xs.map Prod.fst)) ρ
      have := ih2 h.2 (y :: Bl) Γ (setE e y (catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w
          (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ))) ρ
      omega)
  | _ => intro _ Bl Γ env ρ; exact Nat.zero_le _

theorem probeU6_le_costU6 (B : List Nat) (u : Nat) (H : Str → Str) (φ : Formula6) (hφ : φ.tcFree = true)
    (S : Struct) (P : Params) : probeU6 B u H φ S P ≤ costU6 u H φ S P :=
  probe6_le_costE6 B u H _ _ S P φ hφ _ _ _ _


/-! ## Invariance under renaming and presentation (𝓛1, set form) -/

theorem lrel_map_range {α β : Type} {R : α → β → Prop} {f' : Nat → α} {f : Nat → β} :
    ∀ l : List Nat, (∀ k ∈ l, R (f' k) (f k)) → C43.LRel R (l.map f') (l.map f)
  | [], _ => C43.LRel.nil
  | k :: l, h => C43.LRel.cons (h k (by simp)) (lrel_map_range l (fun j hj => h j (by simp [hj])))

section Inv
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem levNodes6_rel {cands' cands : List (List Val)} (hc : cands'.Perm (renLL π cands))
    {edge' edge : List Val → List Val → Bool}
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) (a c : List Val) :
    C43.LRel (fun L' L => L'.Perm (L.map (List.map (Val.ren π))))
      (levNodes6 cands' edge' (a.map (Val.ren π)) (c.map (Val.ren π))) (levNodes6 cands edge a c) := by
  unfold levNodes6
  have hl : cands'.length = cands.length := by rw [hc.length_eq]; simp [renLL]
  rw [hl]
  apply lrel_map_range
  intro k _
  refine ((C43.expS_perm hπ hc he a).filter _).trans (List.Perm.of_eq ?_)
  rw [List.filter_map]
  congr 2
  funext a'
  simp only [Function.comp, C43.lev_inv hπ hc he, C43.dplus_inv hπ hc he]

theorem tcProbe6_inv {cands' cands : List (List Val)} (hc : cands'.Perm (renLL π cands))
    {edge' edge : List Val → List Val → Bool}
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b)
    {fx' fx p' p : List Val → Nat} (hfx : ∀ a, fx' (a.map (Val.ren π)) = fx a)
    (hp : ∀ a, p' (a.map (Val.ren π)) = p a) (m : Nat) (a c : List Val) :
    tcProbe6 cands' edge' fx' p' m (a.map (Val.ren π)) (c.map (Val.ren π)) = tcProbe6 cands edge fx p m a c := by
  unfold tcProbe6
  exact lvlWalk6_inv (C43.renL_inj hπ) hfx hp (levNodes6_rel hπ hc he a c) m

end Inv

section Main
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
  {D D' : List Val} (hD : D'.Perm (D.map (Val.ren π))) (N : Nat)
  {S S' : Struct} {P P' : Params} (hP : PRelS π P P')
include hπ hD hP

theorem matchCnt6_rel (Bl : List Nat) (e : Nat → Val) (ts : List Term6)
    {R' R : List (List Val)} (hR : SetEq R' (renLL π R)) :
    matchCnt6 H P' Bl (renE π e) (ts.map (Term6.ren π)) R' = matchCnt6 H P Bl e ts R := by
  unfold matchCnt6
  have hz : (ts.map (Term6.ren π)).zipIdx = ts.zipIdx.map (fun ti : Term6 × Nat => (Term6.ren π ti.1, ti.2)) := by
    simp [List.zipIdx_map]
  rw [hz, List.filter_map]
  have hg : ((fun ti : Term6 × Nat => ground6 Bl (renE π e) ti.1) ∘ (fun ti : Term6 × Nat => (Term6.ren π ti.1, ti.2))) =
      (fun ti => ground6 Bl e ti.1) := by funext ti; simp
  rw [hg]
  generalize ts.zipIdx.filter (fun ti => ground6 Bl e ti.1) = gp
  simp only [List.any_map, List.all_map]
  have h2 : (gp.any ((fun ti : Term6 × Nat => (evalT6 H P' (renE π e) ti.1).isBot) ∘
      (fun ti : Term6 × Nat => (Term6.ren π ti.1, ti.2)))) = gp.any (fun ti => (evalT6 H P e ti.1).isBot) := by
    congr 1; funext ti; simp [evalT6_rel hP]
  rw [h2]
  congr 1
  apply C43.card_filter_seteq_map (C43.renL_inj hπ) hR
  intro r
  congr 1; funext ti
  simp only [Function.comp, evalT6_rel hP, List.getElem?_map]
  apply decide_eq_decide.2
  constructor
  · intro h
    cases hr : r[ti.2]? with
    | none => rw [hr] at h; cases h
    | some v => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; rw [C43.ren_inj hπ _ _ h]
  · intro h; rw [h]; rfl

theorem atomProbe6_rel (Bl : List Nat) (Γ : SCtx) (env : Nat → Val) (ts : List Term6)
    {R' R : List (List Val)} (hR : SetEq R' (renLL π R)) :
    atomProbe6 H D' N P' Bl Γ (renE π env) (ts.map (Term6.ren π)) R' = atomProbe6 H D N P Bl Γ env ts R := by
  unfold atomProbe6
  have hv : Terms6.vars ((ts.map (Term6.ren π)).filter (fun t => !isBare6 t)) =
      Terms6.vars (ts.filter (fun t => !isBare6 t)) := by
    rw [List.filter_map]
    have : ((fun t => !isBare6 t) ∘ Term6.ren π) = (fun t => !isBare6 t) := by funext t; simp
    rw [this, Terms6.vars_ren6]
  rw [hv, unb5_ren]
  apply C43.sumL_enumE hπ hD N Γ
  intro e
  rw [matchCnt6_rel hπ H hD hP Bl e ts hR]

/-- **`probe_𝔅` is invariant under injective renaming (set form)**, with the device heads renamed. -/
theorem probe6_rel (B B' : List Nat) (u : Nat) : ∀ φ : Formula6,
    (∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) →
    (∀ r ∈ φ.refs, devRef B' (r.ren π) = devRef B r) →
    ∀ Bl Γ env ρ ρ', RRel π ρ ρ' →
      probe6 B' u H D' N S' P' (Formula6.ren π φ) Bl Γ (renE π env) ρ' = probe6 B u H D N S P φ Bl Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS hB Bl Γ env ρ ρ' _
    simp only [probe6, Formula6.ren]
    rw [hB r (by simp [Formula6.refs])]
    split
    · exact atomProbe6_rel hπ H hD N hP Bl Γ env ts (hS r (by simp [Formula6.refs]))
    · rfl
  | wit j ts => intro _ _ Bl Γ env ρ ρ' _; rfl
  | xrel X ts => intro _ _ Bl Γ env ρ ρ' _; rfl
  | argRel i ts => intro _ _ Bl Γ env ρ ρ' _; rfl
  | eq a b => intro _ _ Bl Γ env ρ ρ' _; rfl
  | lt a b => intro _ _ Bl Γ env ρ ρ' _; rfl
  | invk o => intro _ _ Bl Γ env ρ ρ' _; rfl
  | invkBot => intro _ _ Bl Γ env ρ ρ' _; rfl
  | neg φ ih =>
    intro hS hB Bl Γ env ρ ρ' hρ
    simp only [probe6, Formula6.ren, Uf6_ren]
    exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by rw [ih hS hB Bl Γ e ρ ρ' hρ])
  | conj φ ψ ih1 ih2 =>
    intro hS hB Bl Γ env ρ ρ' hρ
    have h1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have h2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have b1 : ∀ r ∈ φ.refs, devRef B' (r.ren π) = devRef B r := fun r hr => hB r (by simp [Formula6.refs, hr])
    have b2 : ∀ r ∈ ψ.refs, devRef B' (r.ren π) = devRef B r := fun r hr => hB r (by simp [Formula6.refs, hr])
    simp only [probe6, Formula6.ren, Uf6_ren, ih1 h1 b1 Bl Γ env ρ ρ' hρ]
    congr 1
    exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
      rw [evalD6_rel hπ H hD N hP φ h1 e ρ ρ' hρ, ih2 h2 b2 Bl Γ e ρ ρ' hρ])
  | disj φ ψ ih1 ih2 =>
    intro hS hB Bl Γ env ρ ρ' hρ
    have h1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have h2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have b1 : ∀ r ∈ φ.refs, devRef B' (r.ren π) = devRef B r := fun r hr => hB r (by simp [Formula6.refs, hr])
    have b2 : ∀ r ∈ ψ.refs, devRef B' (r.ren π) = devRef B r := fun r hr => hB r (by simp [Formula6.refs, hr])
    simp only [probe6, Formula6.ren, Uf6_ren, Formula6.fv_ren6, unb5_ren]
    split
    · rw [ih1 h1 b1 Bl Γ env ρ ρ' hρ, ih2 h2 b2 Bl Γ env ρ ρ' hρ]
    · exact C43.sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
        rw [ih1 h1 b1 Bl Γ e ρ ρ' hρ, ih2 h2 b2 Bl Γ e ρ ρ' hρ])
  | ex x s φ ih =>
    intro hS hB Bl Γ env ρ ρ' hρ
    simp only [probe6, Formula6.ren, C43.unbind_ren, ih hS hB _ _ _ ρ ρ' hρ]
  | all x s φ ih =>
    intro hS hB Bl Γ env ρ ρ' hρ
    simp only [probe6, Formula6.ren, Formula6.fv_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [C43.unbind_ren, Uf6_ren]
    exact C43.sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [ih hS hB _ _ e' ρ ρ' hρ])
  | ifp X xs φ ts ih =>
    intro hS hB Bl Γ env ρ ρ' hρ
    simp only [probe6, Formula6.ren, Formula6.fv_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hst := C43.ifpStages_rel hπ (C43.tuples_perm hπ hD N (xs.map Prod.snd))
      (step' := fun R a => evalD6 H D' N S' P' (Formula6.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) (setR ρ' X R))
      (step := fun R a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
      (fun R' R hR a => by
        rw [C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS _ _ _ (C43.RRel.setR hπ hρ X hR))
    try dsimp only
    rw [C43.stageSum_rel hπ hst (F := fun R => probe6 B u H D N S P φ (dropB Bl (xs.map Prod.fst)) (setGL Γ xs)
        (unbind e (xs.map Prod.fst)) (setR ρ X R))
      (fun R' R hR => by rw [C43.unbind_ren]; exact ih hS hB _ _ _ _ _ (C43.RRel.setR hπ hρ X hR))]
  | tc xs ys φ ss ts ih =>
    intro hS hB Bl Γ env ρ ρ' hρ
    simp only [probe6, Formula6.ren, Formula6.fv_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e1
    simp only [unb5_ren, List.all_map, Function.comp_def, ground6_ren, isBare6_ren, Terms6.vars_ren6]
    apply C43.sumL_enumE hπ hD N Γ
    intro e2
    try simp only [ground6_ren]
    have hc := C43.tuples_perm hπ hD N (xs.map Prod.snd)
    have he : ∀ a b, evalD6 H D' N S' P' (Formula6.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (a.map (Val.ren π))) (ys.map Prod.fst)
          (b.map (Val.ren π))) ρ' =
        evalD6 H D N S P φ (bindL (bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ := by
      intro a b; rw [C43.bindL_ren, C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS _ ρ ρ' hρ
    have hre : ∀ a b, evalD6 H D' N S' P' (Formula6.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (b.map (Val.ren π))) (ys.map Prod.fst)
          (a.map (Val.ren π))) ρ' =
        evalD6 H D N S P φ (bindL (bindL e2 (xs.map Prod.fst) b) (ys.map Prod.fst) a) ρ := fun a b => he b a
    have hfx : ∀ a, 1 + costE6 u H D' N S' P' (Formula6.ren π φ)
        (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (ys.map Prod.fst)) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costE6 u H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
          (bindL (unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ := by
      intro a; rw [C43.unbind_ren, C43.bindL_ren, costE6_rel hπ H hD N hP u φ hS _ _ _ ρ ρ' hρ]
    have hbx : ∀ a, 1 + costE6 u H D' N S' P' (Formula6.ren π φ)
        (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (xs.map Prod.fst)) (ys.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costE6 u H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
          (bindL (unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ := by
      intro a; rw [C43.unbind_ren, C43.bindL_ren, costE6_rel hπ H hD N hP u φ hS _ _ _ ρ ρ' hρ]
    have hpf : ∀ a, probe6 B' u H D' N S' P' (Formula6.ren π φ)
        (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (ys.map Prod.fst)) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        probe6 B u H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
          (bindL (unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ := by
      intro a; rw [C43.unbind_ren, C43.bindL_ren, ih hS hB _ _ _ ρ ρ' hρ]
    have hpb : ∀ a, probe6 B' u H D' N S' P' (Formula6.ren π φ)
        (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (xs.map Prod.fst)) (ys.map Prod.fst) (a.map (Val.ren π))) ρ' =
        probe6 B u H D N S P φ (dropB Bl (xs.map Prod.fst ++ ys.map Prod.fst)) (setGL (setGL Γ xs) ys)
          (bindL (unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ := by
      intro a; rw [C43.unbind_ren, C43.bindL_ren, ih hS hB _ _ _ ρ ρ' hρ]
    have hsv : (ss.map (Term6.ren π)).map (evalT6 H P' (renE π e2)) = (ss.map (evalT6 H P e2)).map (Val.ren π) :=
      evalTs6_rel hP H e2 ss
    have htv : (ts.map (Term6.ren π)).map (evalT6 H P' (renE π e2)) = (ts.map (evalT6 H P e2)).map (Val.ren π) :=
      evalTs6_rel hP H e2 ts
    simp only [hsv, htv]
    rw [C43.fwdUntil_inv hπ hc he hfx, C43.fwdUntil_inv hπ hc hre hbx, C43.fwdAll_inv hπ hc he hpf,
      C43.fwdAll_inv hπ hc hre hpb, tcProbe6_inv hπ hc he hfx hpf, tcProbe6_inv hπ hc hre hbx hpb]
    repeat' split
    all_goals first
      | rfl
      | exact C43.sumL_perm_map hc _ _ (fun a _ => by rw [C43.fwdAll_inv hπ hc he hpf])
  | count t xs φ ih =>
    intro hS hB Bl Γ env ρ ρ' hρ
    simp only [probe6, Formula6.ren, Formula6.fv_ren6, unb5_ren, isBare6_ren, Term6.vars_ren6]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [C43.unbind_ren, ih hS hB _ _ _ ρ ρ' hρ]
  | sum t xs w φ ih =>
    intro hS hB Bl Γ env ρ ρ' hρ
    simp only [probe6, Formula6.ren, Formula6.fv_ren6, unb5_ren, isBare6_ren, Term6.vars_ren6]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    rw [C43.unbind_ren, ih hS hB _ _ _ ρ ρ' hρ]
  | letSum y xs w φ ψ ih1 ih2 =>
    intro hS hB Bl Γ env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have b1 : ∀ r ∈ φ.refs, devRef B' (r.ren π) = devRef B r := fun r hr => hB r (by simp [Formula6.refs, hr])
    have b2 : ∀ r ∈ ψ.refs, devRef B' (r.ren π) = devRef B r := fun r hr => hB r (by simp [Formula6.refs, hr])
    simp only [probe6, Formula6.ren, Formula6.fv_ren6, Term6.vars_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hv : sumOf6 H P' (tuples D' N (xs.map Prod.snd)) (xs.map Prod.fst) (renE π e) (Term6.ren π w)
        (fun a => evalD6 H D' N S' P' (Formula6.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) ρ') =
        sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e w
          (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) := by
      rw [sumOf6_perm H P' (C43.tuples_perm hπ hD N _),
        sumOf6_rel hP H _ _ e w _ (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ)
          (fun a => by rw [C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ)]
    rw [hv, setE_fix sumOf6_fix, ih2 hS2 b2 _ _ _ ρ ρ' hρ, C43.unbind_ren, ih1 hS1 b1 _ _ _ ρ ρ' hρ]
  | letCat y xs k w φ ψ ih1 ih2 =>
    intro hS hB Bl Γ env ρ ρ' hρ
    have hS1 : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have hS2 : ∀ r ∈ ψ.refs, SetEq (S' (r.ren π)) (renLL π (S r)) := fun r hr => hS r (by simp [Formula6.refs, hr])
    have b1 : ∀ r ∈ φ.refs, devRef B' (r.ren π) = devRef B r := fun r hr => hB r (by simp [Formula6.refs, hr])
    have b2 : ∀ r ∈ ψ.refs, devRef B' (r.ren π) = devRef B r := fun r hr => hB r (by simp [Formula6.refs, hr])
    simp only [probe6, Formula6.ren, Formula6.fv_ren6, Term6.vars_ren6, unb5_ren]
    apply C43.sumL_enumE hπ hD N Γ
    intro e
    have hsat : ∀ a, evalD6 H D' N S' P' (Formula6.ren π φ) (bindL (renE π e) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ := fun a => by
      rw [C43.bindL_ren]; exact evalD6_rel hπ H hD N hP φ hS1 _ ρ ρ' hρ
    have hv : catOf6 H P' (tuples D' N (xs.map Prod.snd)) (xs.map Prod.fst) (renE π e) (Term6.ren π k) (Term6.ren π w)
        (fun a => evalD6 H D' N S' P' (Formula6.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) ρ') =
        catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) e k w
          (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) := by
      rw [catOf6_setEq H P' (C43.SetEq.of_perm (C43.tuples_perm hπ hD N _)),
        catOf6_rel hπ hP H _ e k w _ (fun a => evalD6 H D N S P φ (bindL e (xs.map Prod.fst) a) ρ) hsat]
    rw [hv, setE_fix catOf6_fix, ih2 hS2 b2 _ _ _ ρ ρ' hρ, C43.unbind_ren, ih1 hS1 b1 _ _ _ ρ ρ' hρ]

end Main

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} {P P' : Params}
  (hP : PRelS π P P')
include hπ hP

/-- **𝓛1 for `probe_𝔅`, sentences (set form).** -/
theorem probeU6_rel (B B' : List Nat) (u : Nat) (H : Str → Str) (φ : Formula6)
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)))
    (hB : ∀ r ∈ φ.refs, devRef B' (r.ren π) = devRef B r) :
    probeU6 B' u H (Formula6.ren π φ) S' P' = probeU6 B u H φ S P := by
  have hd := dom6_relS hπ hP φ [] hS
  simp only [List.map_nil] at hd
  have hn : numBound6 (dom6 (Formula6.ren π φ) [] S' P') (Formula6.ren π φ) = numBound6 (dom6 φ [] S P) φ := by
    simp only [numBound6, hd.length_eq, List.length_map, Formula6.cntAr_ren]
  unfold probeU6
  simp only [hn]
  rw [← C43.env0_ren (π := π)]
  exact probe6_rel hπ H hd _ hP B B' u φ hS hB [] Γ0 env0 ρ0 ρ0 (C43.RRel.ρ0 hπ)

/-- **𝓛1 for `probe_𝔅`, queries (set form).** -/
theorem probeQU6_rel (B B' : List Nat) (u : Nat) (H : Str → Str) (q : Query6)
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' (r.ren π)) (renLL π (S r)))
    (hB : ∀ r ∈ q.φ.refs, devRef B' (r.ren π) = devRef B r) :
    probeQU6 B' u H (Query6.ren π q) S' P' = probeQU6 B u H q S P := by
  have hd := dom6_relS hπ hP q.φ q.out hS
  have hn : numBound6 (dom6 (Formula6.ren π q.φ) (q.out.map (Term6.ren π)) S' P') (Formula6.ren π q.φ) =
      numBound6 (dom6 q.φ q.out S P) q.φ := by
    simp only [numBound6, hd.length_eq, List.length_map, Formula6.cntAr_ren]
  unfold probeQU6
  simp only [Query6.ren, hn]
  rw [← C43.env0_ren (π := π)]
  exact probe6_rel hπ H hd _ hP B B' u q.φ hS hB [] _ env0 ρ0 ρ0 (C43.RRel.ρ0 hπ)

end Top

theorem devRef_ren_id (B : List Nat) (r : Ref) : devRef B (r.ren (@_root_.id Nat)) = devRef B r := by
  rw [C43.Ref.ren_id]

/-- **Set-extensional (invariant under presentation)**: `probe_𝔅` of a sentence depends on each
head's tuples as a set, like `cost_setext6`. -/
theorem probe_setext6 (B : List Nat) (u : Nat) (H : Str → Str) (φ : Formula6) {S S' : Struct}
    (hS : ∀ r, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    probeU6 B u H φ S' P' = probeU6 B u H φ S P := by
  have h := probeU6_rel (π := @_root_.id Nat) (fun a b e => e) hP B B u H φ
    (fun r _ => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r) (fun r _ => devRef_ren_id B r)
  rwa [Formula6.ren_id6] at h

/-- **Set-extensional, queries.** -/
theorem probeQ_setext6 (B : List Nat) (u : Nat) (H : Str → Str) (q : Query6) {S S' : Struct}
    (hS : ∀ r, SetEq (S' r) (S r)) {P P' : Params} (hP : PRelS (@_root_.id Nat) P P') :
    probeQU6 B u H q S' P' = probeQU6 B u H q S P := by
  have h := probeQU6_rel (π := @_root_.id Nat) (fun a b e => e) hP B B u H q
    (fun r _ => by rw [C43.Ref.ren_id, C43.renLL_id]; exact hS r) (fun r _ => devRef_ren_id B r)
  rwa [Query6.ren_id6] at h

theorem devRef_map {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (B : List Nat) (r : Ref) :
    devRef (B.map π) (r.ren π) = devRef B r := by
  have : ∀ h, (π h ∈ B.map π) ↔ h ∈ B := fun h =>
    ⟨fun hm => by obtain ⟨a, ha, e⟩ := List.mem_map.1 hm; rw [← hπ _ _ e]; exact ha,
     fun hm => List.mem_map_of_mem hm⟩
  cases r <;> simp [devRef, C43.Ref.ren, this]

/-- **𝓛1 (renaming of Idents and heads)**: `probe_{π·𝔅}(π·φ, S′, π·π̄) = probe_𝔅(φ, S, π̄)`. -/
theorem probeU6_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (B : List Nat) (u : Nat)
    (H : Str → Str) (φ : Formula6) {S S' : Struct} (P : Params)
    (hS : ∀ r ∈ φ.refs, SetEq (S' (r.ren π)) (renLL π (S r))) :
    probeU6 (B.map π) u H (Formula6.ren π φ) S' (P.ren π) = probeU6 B u H φ S P :=
  probeU6_rel hπ (C5.PRelS.ofRen hπ P) B (B.map π) u H φ hS (fun r _ => devRef_map hπ B r)

end Quintessence.C6
