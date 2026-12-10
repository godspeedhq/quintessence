import Quintessence.C41.Frame

/-!
# MC-T6′: FS-9.2 outcome dependence on Model-C4.1

FS-9.2 (C-4.1): "Let `σ₁` and `σ₂` be any states (not necessarily reachable) such
that (a)–(g). Then `invoke(p, o, args, w)` with choice `Z` returns the same label at
σ₁ and σ₂. On success it returns the same `Δ⁻`, `Δ⁺`, `Z` and `outs`. Every E₀
charge of every formula it evaluates is the same."

Status: **Machine-checked, with three explicit extra hypotheses** (each holds in
every reachable state, and each is *necessary* for "any states"; see F-007 U-a,
U-b, U-f) and with (e) in row-list form (F-007 U-d):
* (a⁺) `OP(o, ·, ·)` is unique in each state (`findOp` returns `code` in both);
* (c⁺) at most one `GRANT(g, …)` fact per `g` in each state (fuel is well defined);
* (o)  Inv-ORDER on `𝒢_W(σ₁)`: two guards meeting `W` with the same `n` are equal;
* (wf) `code` is well formed per FS-5.2: `W ⊆ Rd`, `Dl`/`In` keys in `W`;
* (e)  `F₁|h = F₂|h` *as row lists* for `h ∈ dep` (C-4.1 says as sets).
The logic is any logic satisfying FS-4.4 locality (`Local L`); `L₀` satisfies it
(`local_L0`). Labels that carry a set (`sealed(H)`, `dead(I)`) and `Δ⁻`, `Δ⁺` are
compared as sets (`ResEquiv`); every other component is compared literally.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C41

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## The invocation, factored -/

section Factor

variable (L : Logic Fm Qm) (code : Code Fm Qm) (p o : Nat) (args : List Val)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

def P0of : Params := ⟨args, w, [], .prin p, none⟩

def Zof (S : Struct) : List (Nat × List Val × Nat) :=
  (mintReqs L code.N S (P0of p args w)).map fun e => (e.1, e.2, zf e)

def zsOf (S : Struct) : List Nat := (Zof L code p args w zf S).map (fun e => e.2.2)

def P1of (S : Struct) : Params := { P0of p args w with minted := Zof L code p args w zf S }

def delOf (S : Struct) : List (Fact Fm Qm) :=
  code.Dl.flatMap fun e => (L.evalQ e.2 S (P1of L code p args w zf S)).map (Fact.user e.1)

def insOf (S : Struct) : List (Fact Fm Qm) :=
  code.In.flatMap fun e => (L.evalQ e.2 S (P1of L code p args w zf S)).map (Fact.user e.1)

def Fpof (F : List (Fact Fm Qm)) (S : Struct) : List (Fact Fm Qm) :=
  applyΔ F (delOf L code p args w zf S) (insOf L code p args w zf S)

def dmOf (F : List (Fact Fm Qm)) (S : Struct) : List (Fact Fm Qm) :=
  F.filter (fun f => decide (f ∉ Fpof L code p args w zf F S))

def dpOf (F : List (Fact Fm Qm)) (S : Struct) : List (Fact Fm Qm) :=
  (Fpof L code p args w zf F S).filter (fun f => decide (f ∉ F))

def HOf (F : List (Fact Fm Qm)) (S : Struct) : List Nat :=
  dedup ((dmOf L code p args w zf F S ++ dpOf L code p args w zf F S).map Fact.head
    |>.filter (fun h => !sealedBy F h o))

def IOf (F : List (Fact Fm Qm)) (S : Struct) : List Nat :=
  dedup (((dpOf L code p args w zf F S).flatMap Fact.vals).filter
    (fun i => decide (i ∉ liveRd code.Rd F) && decide (i ∉ zsOf L code p args w zf S)))

end Factor

/-- Steps 2–10 of FS-7 as a function of their inputs. -/
def invokeCore (wsh tb allA : Bool) (ff : Option String) (fr : Bool) (H I : List Nat)
    (cg : Option (Res Fm Qm)) (okr : Res Fm Qm) : Res Fm Qm :=
  if !wsh then .malformed
  else if tb then .tooLarge
  else if !allA then .forged
  else match ff with
  | some l => .fail l
  | none =>
    if !fr then .inadmissible
    else if H ≠ [] then .sealed H
    else if I ≠ [] then .dead I
    else match cg with
      | some r => r
      | none => okr

theorem invoke_core (L : Logic Fm Qm) (σ : State Fm Qm) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) {code : Code Fm Qm}
    (hfo : findOp σ.F o = some code) :
    invoke L σ p o args w zf =
      invokeCore (wellShaped code args w) (tooBig code σ.F args w)
        ((argIdents args w).all (fun i => decide (i ∈ σ.alloc)))
        (firstFail L code.G (progS σ.F code.Rd) (P0of p args w))
        (fresh σ.alloc (zsOf L code p args w zf (progS σ.F code.Rd)))
        (HOf L code p o args w zf σ.F (progS σ.F code.Rd))
        (IOf L code p args w zf σ.F (progS σ.F code.Rd))
        (checkGuards L σ.F (Fpof L code p args w zf σ.F (progS σ.F code.Rd))
          (dmOf L code p args w zf σ.F (progS σ.F code.Rd))
          (dpOf L code p args w zf σ.F (progS σ.F code.Rd)) p o)
        (.ok ⟨Fpof L code p args w zf σ.F (progS σ.F code.Rd),
            σ.alloc ++ zsOf L code p args w zf (progS σ.F code.Rd)⟩
          (Zof L code p args w zf (progS σ.F code.Rd))
          (code.Out.map fun q => L.evalQ q
            (progS (Fpof L code p args w zf σ.F (progS σ.F code.Rd)) code.Rd)
            (P1of L code p args w zf (progS σ.F code.Rd)))) := by
  simp only [invoke, hfo]
  rfl

/-! ## List lemmas -/

theorem rows_filter_gen (F : List (Fact Fm Qm)) (h : Nat) (keep : Fact Fm Qm → Bool) :
    rows (F.filter keep) h = (rows F h).filter (fun vs => keep (.user h vs)) := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    by_cases hk : keep f = true
    · rw [List.filter_cons_of_pos hk]
      cases f with
      | user h' vs =>
        by_cases e : h' = h
        · subst e
          simp only [rows, List.filterMap_cons, ite_true, List.filter_cons, hk] at ih ⊢
          rw [ih]
        · simp only [rows, List.filterMap_cons, e, ite_false] at ih ⊢; exact ih
      | _ => simp only [rows, List.filterMap_cons] at ih ⊢; exact ih
    · rw [List.filter_cons_of_neg hk]
      cases f with
      | user h' vs =>
        by_cases e : h' = h
        · subst e
          simp only [rows, List.filterMap_cons, ite_true, List.filter_cons, hk] at ih ⊢
          exact ih
        · simp only [rows, List.filterMap_cons, e, ite_false] at ih ⊢; exact ih
      | _ => simp only [rows, List.filterMap_cons] at ih ⊢; exact ih

theorem mem_of_rows_eq {F1 F2 : List (Fact Fm Qm)} {h : Nat} (hr : rows F1 h = rows F2 h)
    (vs : List Val) : Fact.user h vs ∈ F1 ↔ Fact.user h vs ∈ F2 := by
  rw [← mem_rows, hr, mem_rows]

theorem dedup_perm {α : Type} [DecidableEq α] {l1 l2 : List α} (h : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    (dedup l1).Perm (dedup l2) := by
  apply (List.perm_ext_iff_of_nodup (nodup_dedup _) (nodup_dedup _)).2
  intro x; rw [mem_dedup, mem_dedup]; exact h x

theorem any_congr_mem {α : Type} {l1 l2 : List α} (h : ∀ x, x ∈ l1 ↔ x ∈ l2) (q : α → Bool) :
    l1.any q = l2.any q := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hq⟩ => ⟨x, (h x).1 hx, hq⟩, fun ⟨x, hx, hq⟩ => ⟨x, (h x).2 hx, hq⟩⟩

theorem pickMin_congr {α : Type} {l1 l2 : List (Nat × α)} (h : ∀ x, x ∈ l1 ↔ x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, x.1 = y.1 → x = y) : pickMin l1 = pickMin l2 := by
  cases h1 : pickMin l1 with
  | none =>
    have e1 := pickMin_none.1 h1
    have e2 : l2 = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      have := (h x).2 hx; rw [e1] at this; simp at this
    rw [e2]; rfl
  | some x =>
    cases h2 : pickMin l2 with
    | none =>
      have e2 := pickMin_none.1 h2
      have := (h x).1 (pickMin_mem h1); rw [e2] at this; simp at this
    | some y =>
      have hx := pickMin_mem h1
      have hy := (h y).2 (pickMin_mem h2)
      have le1 := pickMin_le h1 y hy
      have le2 := pickMin_le h2 x ((h x).1 hx)
      rw [hinj x hx y hy (Nat.le_antisymm le1 le2)]

/-! ## Deltas on agreeing states -/

section Delta

variable {F1 F2 del ins : List (Fact Fm Qm)}

theorem dm_mem {F del ins : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ F.filter (fun f => decide (f ∉ applyΔ F del ins)) ↔ f ∈ F ∧ f ∈ del ∧ f ∉ ins := by
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  rw [mem_applyΔ]
  simp only [not_or, not_and, Classical.not_not]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2 h1, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun _ => h2, h3⟩

theorem dp_mem {F del ins : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ (applyΔ F del ins).filter (fun f => decide (f ∉ F)) ↔ f ∈ ins ∧ f ∉ F := by
  rw [List.mem_filter, mem_applyΔ]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1.1 h2
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩

theorem fp_mem_congr (f : Fact Fm Qm)
    (hf : f ∈ F1 ↔ f ∈ F2) : f ∈ applyΔ F1 del ins ↔ f ∈ applyΔ F2 del ins := by
  rw [mem_applyΔ, mem_applyΔ, hf]

theorem dm_congr (hag : ∀ f ∈ del ++ ins, f ∈ F1 ↔ f ∈ F2) (f : Fact Fm Qm) :
    f ∈ F1.filter (fun f => decide (f ∉ applyΔ F1 del ins)) ↔
      f ∈ F2.filter (fun f => decide (f ∉ applyΔ F2 del ins)) := by
  rw [dm_mem, dm_mem]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(hag f (List.mem_append_left _ h2)).1 h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(hag f (List.mem_append_left _ h2)).2 h1, h2, h3⟩

theorem dp_congr (hag : ∀ f ∈ del ++ ins, f ∈ F1 ↔ f ∈ F2) (f : Fact Fm Qm) :
    f ∈ (applyΔ F1 del ins).filter (fun f => decide (f ∉ F1)) ↔
      f ∈ (applyΔ F2 del ins).filter (fun f => decide (f ∉ F2)) := by
  rw [dp_mem, dp_mem]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ((hag f (List.mem_append_right _ h1)).2 h3)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ((hag f (List.mem_append_right _ h1)).1 h3)⟩

/-- Rows of the post-state, the inserted and the deleted part at a head on which
the pre-states agree. -/
theorem rows_post_congr (hag : ∀ f ∈ del ++ ins, f ∈ F1 ↔ f ∈ F2) {h : Nat}
    (hr : rows F1 h = rows F2 h) :
    rows (applyΔ F1 del ins) h = rows (applyΔ F2 del ins) h ∧
    rows (F1.filter (fun f => decide (f ∉ applyΔ F1 del ins))) h =
      rows (F2.filter (fun f => decide (f ∉ applyΔ F2 del ins))) h ∧
    rows ((applyΔ F1 del ins).filter (fun f => decide (f ∉ F1))) h =
      rows ((applyΔ F2 del ins).filter (fun f => decide (f ∉ F2))) h := by
  have hm := mem_of_rows_eq hr
  have hfp : ∀ vs, Fact.user h vs ∈ applyΔ F1 del ins ↔ Fact.user h vs ∈ applyΔ F2 del ins :=
    fun vs => fp_mem_congr _ (hm vs)
  have e1 : rows (applyΔ F1 del ins) h = rows (applyΔ F2 del ins) h := by
    unfold applyΔ
    rw [rows_append, rows_append, rows_filter_gen, rows_filter_gen, hr]
    congr 2
    congr 1
    apply List.filter_congr
    intro f hf
    simp only [decide_eq_decide]
    exact not_congr (hag f (List.mem_append_right _ hf))
  refine ⟨e1, ?_, ?_⟩
  · rw [rows_filter_gen, rows_filter_gen, hr]
    apply List.filter_congr
    intro vs _
    simp only [decide_eq_decide]
    exact not_congr (hfp vs)
  · rw [rows_filter_gen, rows_filter_gen, e1]
    apply List.filter_congr
    intro vs _
    simp only [decide_eq_decide]
    exact not_congr (hm vs)

end Delta

/-! ## Fuel -/

theorem fuel_of_mem {F : List (Fact Fm Qm)} {g a b : Nat} {H Cs : List Nat} {k : Kind}
    {b0 b1 : Nat} {rev : Bool} (hm : Fact.grant g a b H Cs k b0 b1 rev ∈ F)
    (hu : ∀ a' b' H' Cs' k' b0' b1' rev', Fact.grant g a' b' H' Cs' k' b0' b1' rev' ∈ F →
      b0' = b0 ∧ b1' = b1) (δ : Nat) : fuel F g δ = b0 + b1 * δ := by
  unfold fuel
  split
  · rename_i v hv
    obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some hv
    cases f with
    | grant g' a' b' H' Cs' k' b0' b1' rev' =>
      simp only at he; split at he
      · rename_i e; subst e; cases he
        obtain ⟨rfl, rfl⟩ := hu _ _ _ _ _ _ _ _ hf; rfl
      · cases he
    | _ => simp at he
  · rename_i hn
    have := List.findSome?_eq_none_iff.1 hn _ hm
    simp at this

theorem fuel_of_none {F : List (Fact Fm Qm)} {g : Nat}
    (hn : ∀ a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∉ F) (δ : Nat) :
    fuel F g δ = 0 := by
  unfold fuel
  split
  · rename_i v hv
    obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some hv
    cases f with
    | grant g' a' b' H' Cs' k' b0' b1' rev' =>
      simp only at he; split at he
      · rename_i e; subst e; exact absurd hf (hn _ _ _ _ _ _ _ _)
      · cases he
    | _ => simp at he
  · rfl

/-! ## The statement -/

/-- FS-4.4 locality, as the core needs it. -/
def Local (L : Logic Fm Qm) : Prop :=
  ∀ φ S S' P, (∀ r ∈ L.refs φ, S r = S' r) → L.eval φ S P = L.eval φ S' P ∧ L.cost φ S P = L.cost φ S' P

theorem local_L0 : Local L0 := fun _ _ _ _ h => ⟨eval_congr h, cost_congr h⟩

/-- `𝒢_W(σ)`: "`{GUARD(c, q, g, n, κ) ∈ F : scope(c) ∩ W ≠ ∅}`". -/
def MeetsW (L : Logic Fm Qm) (W : List Nat) (κ : Fm) : Prop := ∃ x ∈ W, x ∈ scope L κ

/-- `dep(o, σ) := Rd ∪ ⋃{scope(c) : GUARD(c, …) ∈ 𝒢_W(σ)}`. -/
def InDep (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (code : Code Fm Qm) (h : Nat) : Prop :=
  h ∈ code.Rd ∨ ∃ c q g n κ, Fact.guard c q g n κ ∈ F ∧ MeetsW L code.W κ ∧ h ∈ scope L κ

/-- Outcomes compared as C-4.1 compares them: set-valued labels and `Δ⁻`, `Δ⁺` as
sets; `Z`, `outs` and every other label literally. -/
def ResEquiv (F1 F2 : List (Fact Fm Qm)) : Res Fm Qm → Res Fm Qm → Prop
  | .sealed H1, .sealed H2 => ∀ x, x ∈ H1 ↔ x ∈ H2
  | .dead I1, .dead I2 => ∀ x, x ∈ I1 ↔ x ∈ I2
  | .ok s1 Z1 o1, .ok s2 Z2 o2 => Z1 = Z2 ∧ o1 = o2 ∧
      ∀ f, (f ∈ F1 ∧ f ∉ s1.F ↔ f ∈ F2 ∧ f ∉ s2.F) ∧ (f ∈ s1.F ∧ f ∉ F1 ↔ f ∈ s2.F ∧ f ∉ F2)
  | r1, r2 => r1 = r2

/-- FS-9.2 hypotheses (a)–(g), plus (a⁺), (c⁺), (o), (wf) (see the module doc). -/
structure DepHyp (L : Logic Fm Qm) (σ1 σ2 : State Fm Qm) (o : Nat) (code : Code Fm Qm)
    (args : List Val) (w : List (Nat × List Val)) (zs1 zs2 : List Nat) : Prop where
  /-- (a) + (a⁺) -/
  a1 : findOp σ1.F o = some code
  a2 : findOp σ2.F o = some code
  /-- (wf) FS-5.2: `W ⊆ Rd`, deletion and insertion heads in `W` -/
  wWR : ∀ h ∈ code.W, h ∈ code.Rd
  wDl : ∀ e ∈ code.Dl, e.1 ∈ code.W
  wIn : ∀ e ∈ code.In, e.1 ∈ code.W
  /-- (b) `𝒢_W(σ₁) = 𝒢_W(σ₂)` -/
  b : ∀ c q g n κ, MeetsW L code.W κ → (Fact.guard c q g n κ ∈ σ1.F ↔ Fact.guard c q g n κ ∈ σ2.F)
  /-- (c) the GRANT facts named by `𝒢_W` coincide -/
  c : ∀ c q g n κ, Fact.guard c q g n κ ∈ σ1.F → MeetsW L code.W κ → g ≠ SELF →
    ∀ a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ σ1.F ↔
      Fact.grant g a b H Cs k b0 b1 rev ∈ σ2.F
  /-- (c⁺) at most one GRANT per Ident (fuel well defined) -/
  cu1 : ∀ g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev',
    Fact.grant g a b H Cs k b0 b1 rev ∈ σ1.F → Fact.grant g a' b' H' Cs' k' b0' b1' rev' ∈ σ1.F →
    b0' = b0 ∧ b1' = b1
  cu2 : ∀ g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev',
    Fact.grant g a b H Cs k b0 b1 rev ∈ σ2.F → Fact.grant g a' b' H' Cs' k' b0' b1' rev' ∈ σ2.F →
    b0' = b0 ∧ b1' = b1
  /-- (d) -/
  d : ∀ h ∈ code.W, (Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ2.F)
  /-- (e), row-list form -/
  e : ∀ h, InDep L σ1.F code h → rows σ1.F h = rows σ2.F h
  /-- (f) -/
  f : ∀ i ∈ argIdents args w, (i ∈ σ1.alloc ↔ i ∈ σ2.alloc)
  /-- (g) -/
  g1 : fresh σ1.alloc zs1 = true
  g2 : fresh σ2.alloc zs2 = true
  /-- (o) Inv-ORDER on `𝒢_W(σ₁)` -/
  ord : ∀ c q g n κ c' q' g' κ', Fact.guard c q g n κ ∈ σ1.F → MeetsW L code.W κ →
    Fact.guard c' q' g' n κ' ∈ σ1.F → MeetsW L code.W κ' →
    (Fact.guard c q g n κ : Fact Fm Qm) = Fact.guard c' q' g' n κ'

/-! ## Guards -/

theorem guardStep_congr {L : Logic Fm Qm} (hL : Local L) {F1 F1' dm1 dp1 F2 F2' dm2 dp2 : List (Fact Fm Qm)}
    {p o c q g n : Nat} {κ : Fm}
    (hΔ : ∀ f, f ∈ dm1 ++ dp1 ↔ f ∈ dm2 ++ dp2)
    (hrows : ∀ h ∈ scope L κ, rows F1 h = rows F2 h ∧ rows F1' h = rows F2' h ∧
      rows dm1 h = rows dm2 h ∧ rows dp1 h = rows dp2 h)
    (hfuel : g ≠ SELF → ∀ δ, fuel F1 g δ = fuel F2 g δ) :
    guardStep L F1 F1' dm1 dp1 p o (.guard c q g n κ) = guardStep L F2 F2' dm2 dp2 p o (.guard c q g n κ) := by
  have hc : ∀ r ∈ L.refs κ, conS F1 F1' dm1 dp1 r = conS F2 F2' dm2 dp2 r := by
    intro r hr
    have hh : r.head ∈ scope L κ := List.mem_map_of_mem hr
    obtain ⟨e1, e2, e3, e4⟩ := hrows _ hh
    cases r with
    | pre h => exact e1
    | post h => exact e2
    | ins h => exact e4
    | del h => exact e3
  obtain ⟨he, hco⟩ := hL κ _ _ (conParams p o) hc
  have ht : touches (scope L κ) (dm1 ++ dp1) = touches (scope L κ) (dm2 ++ dp2) :=
    any_congr_mem hΔ _
  have hδ : (dedup ((dm1 ++ dp1).filter (fun f => decide (f.head ∈ scope L κ)))).length =
      (dedup ((dm2 ++ dp2).filter (fun f => decide (f.head ∈ scope L κ)))).length :=
    (dedup_perm (fun x => by rw [List.mem_filter, List.mem_filter, hΔ x])).length_eq
  simp only [guardStep]
  rw [ht, hδ, he, hco]
  by_cases hg : g = SELF
  · subst hg; simp
  · rw [hfuel hg]

theorem guardStep_some {L : Logic Fm Qm} {F F' dm dp : List (Fact Fm Qm)} {p o : Nat}
    {f : Fact Fm Qm} {x : Nat × Res Fm Qm} (h : guardStep L F F' dm dp p o f = some x) :
    ∃ c q g n κ, f = .guard c q g n κ ∧ x.1 = n ∧ touches (scope L κ) (dm ++ dp) = true := by
  cases f with
  | guard c q g n κ =>
    simp only [guardStep] at h
    split at h
    · rename_i ht
      split at h
      · cases h; exact ⟨c, q, g, n, κ, rfl, rfl, ht⟩
      · split at h
        · cases h
        · cases h; exact ⟨c, q, g, n, κ, rfl, rfl, ht⟩
    · cases h
  | _ => simp [guardStep] at h

theorem checkGuards_congr {L : Logic Fm Qm} (hL : Local L) {F1 F2 del ins : List (Fact Fm Qm)}
    {W : List Nat} {p o : Nat}
    (hdi : ∀ f ∈ del ++ ins, f.head ∈ W)
    (hag : ∀ f ∈ del ++ ins, f ∈ F1 ↔ f ∈ F2)
    (hb : ∀ c q g n κ, MeetsW L W κ → (Fact.guard c q g n κ ∈ F1 ↔ Fact.guard c q g n κ ∈ F2))
    (hD : ∀ c q g n κ, Fact.guard c q g n κ ∈ F1 → MeetsW L W κ → ∀ h ∈ scope L κ,
      rows F1 h = rows F2 h)
    (hfuel : ∀ c q g n κ, Fact.guard c q g n κ ∈ F1 → MeetsW L W κ → g ≠ SELF →
      ∀ δ, fuel F1 g δ = fuel F2 g δ)
    (hord : ∀ c q g n κ c' q' g' κ', Fact.guard c q g n κ ∈ F1 → MeetsW L W κ →
      Fact.guard c' q' g' n κ' ∈ F1 → MeetsW L W κ' →
      (Fact.guard c q g n κ : Fact Fm Qm) = Fact.guard c' q' g' n κ') :
    checkGuards L F1 (applyΔ F1 del ins) (F1.filter (fun f => decide (f ∉ applyΔ F1 del ins)))
      ((applyΔ F1 del ins).filter (fun f => decide (f ∉ F1))) p o =
    checkGuards L F2 (applyΔ F2 del ins) (F2.filter (fun f => decide (f ∉ applyΔ F2 del ins)))
      ((applyΔ F2 del ins).filter (fun f => decide (f ∉ F2))) p o := by
  have hΔ : ∀ f, f ∈ F1.filter (fun f => decide (f ∉ applyΔ F1 del ins)) ++
      (applyΔ F1 del ins).filter (fun f => decide (f ∉ F1)) ↔
      f ∈ F2.filter (fun f => decide (f ∉ applyΔ F2 del ins)) ++
      (applyΔ F2 del ins).filter (fun f => decide (f ∉ F2)) := by
    intro f; rw [List.mem_append, List.mem_append, dm_congr hag, dp_congr hag]
  have hW : ∀ (F : List (Fact Fm Qm)), ∀ f ∈ F.filter (fun f => decide (f ∉ applyΔ F del ins)) ++
      (applyΔ F del ins).filter (fun f => decide (f ∉ F)), f.head ∈ W := by
    intro F f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hdi f (List.mem_append_left _ (dm_mem.1 hf).2.1)
    · exact hdi f (List.mem_append_right _ (dp_mem.1 hf).1)
  have meets : ∀ (F : List (Fact Fm Qm)) (κ : Fm),
      touches (scope L κ) (F.filter (fun f => decide (f ∉ applyΔ F del ins)) ++
        (applyΔ F del ins).filter (fun f => decide (f ∉ F))) = true → MeetsW L W κ := by
    intro F κ ht
    simp only [touches, List.any_eq_true, decide_eq_true_eq] at ht
    obtain ⟨f, hf, hs⟩ := ht
    exact ⟨f.head, hW F f hf, hs⟩
  have geq : ∀ c q g n κ, Fact.guard c q g n κ ∈ F1 → MeetsW L W κ →
      guardStep L F1 (applyΔ F1 del ins) (F1.filter (fun f => decide (f ∉ applyΔ F1 del ins)))
        ((applyΔ F1 del ins).filter (fun f => decide (f ∉ F1))) p o (.guard c q g n κ) =
      guardStep L F2 (applyΔ F2 del ins) (F2.filter (fun f => decide (f ∉ applyΔ F2 del ins)))
        ((applyΔ F2 del ins).filter (fun f => decide (f ∉ F2))) p o (.guard c q g n κ) := by
    intro c q g n κ hm hmw
    apply guardStep_congr hL hΔ _ (hfuel c q g n κ hm hmw)
    intro h hh
    have hr := hD c q g n κ hm hmw h hh
    exact ⟨hr, rows_post_congr hag hr⟩
  unfold checkGuards
  congr 1
  apply pickMin_congr
  · intro x
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨f, hf, hx⟩
      obtain ⟨c, q, g, n, κ, rfl, _, ht⟩ := guardStep_some hx
      have hmw := meets F1 κ ht
      exact ⟨_, (hb c q g n κ hmw).1 hf, by rw [← geq c q g n κ hf hmw]; exact hx⟩
    · rintro ⟨f, hf, hx⟩
      obtain ⟨c, q, g, n, κ, rfl, _, ht⟩ := guardStep_some hx
      have hmw := meets F2 κ ht
      have hf1 := (hb c q g n κ hmw).2 hf
      exact ⟨_, hf1, by rw [geq c q g n κ hf1 hmw]; exact hx⟩
  · intro x hx y hy hxy
    simp only [List.mem_filterMap] at hx hy
    obtain ⟨f1, hf1, hx⟩ := hx
    obtain ⟨f2, hf2, hy⟩ := hy
    obtain ⟨c, q, g, n, κ, rfl, hn1, ht1⟩ := guardStep_some hx
    obtain ⟨c', q', g', n', κ', rfl, hn2, ht2⟩ := guardStep_some hy
    have e : n' = n := by rw [← hn1, ← hn2, hxy]
    subst e
    have := hord c q g n' κ c' q' g' κ' hf1 (meets F1 κ ht1) hf2 (meets F1 κ' ht2)
    rw [this] at hx
    rw [hx] at hy
    exact Option.some.inj hy

/-! ## Steps 2–10 -/

theorem resEquiv_refl {F1 F2 : List (Fact Fm Qm)} (r : Res Fm Qm)
    (h : ∀ s Z o, r ≠ .ok s Z o) : ResEquiv F1 F2 r r := by
  cases r with
  | ok s Z o => exact absurd rfl (h s Z o)
  | sealed H => exact fun _ => Iff.rfl
  | dead I => exact fun _ => Iff.rfl
  | _ => rfl

theorem invokeCore_equiv {F1 F2 : List (Fact Fm Qm)} (wsh tb allA : Bool) (ff : Option String)
    (fr : Bool) {H1 H2 I1 I2 : List Nat} {cg : Option (Res Fm Qm)} {okr1 okr2 : Res Fm Qm}
    (hH : ∀ x, x ∈ H1 ↔ x ∈ H2) (hI : ∀ x, x ∈ I1 ↔ x ∈ I2)
    (hcg : ∀ r, cg = some r → ∀ s Z o, r ≠ .ok s Z o) (hok : ResEquiv F1 F2 okr1 okr2) :
    ResEquiv F1 F2 (invokeCore wsh tb allA ff fr H1 I1 cg okr1)
      (invokeCore wsh tb allA ff fr H2 I2 cg okr2) := by
  have nil_iff : ∀ {A B : List Nat}, (∀ x, x ∈ A ↔ x ∈ B) → (A = [] ↔ B = []) := by
    intro A B h
    constructor
    · intro hA; subst hA; exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (h x).2 hx
    · intro hB; subst hB; exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (h x).1 hx
  unfold invokeCore
  cases wsh with
  | false => exact rfl
  | true =>
  cases tb with
  | true => exact rfl
  | false =>
  cases allA with
  | false => exact rfl
  | true =>
  cases ff with
  | some l => exact rfl
  | none =>
  cases fr with
  | false => exact rfl
  | true =>
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : H1 = []
  · have h2 := (nil_iff hH).1 h1
    simp only [ne_eq, h1, h2, not_true_eq_false, ↓reduceIte]
    by_cases i1 : I1 = []
    · have i2 := (nil_iff hI).1 i1
      simp only [ne_eq, i1, i2, not_true_eq_false, ↓reduceIte]
      cases cg with
      | none => exact hok
      | some r => exact resEquiv_refl r (hcg r rfl)
    · have i2 : I2 ≠ [] := fun e => i1 ((nil_iff hI).2 e)
      simp only [ne_eq, i1, i2, not_false_eq_true, ↓reduceIte]
      exact hI
  · have h2 : H2 ≠ [] := fun e => h1 ((nil_iff hH).2 e)
    simp only [ne_eq, h1, h2, not_false_eq_true, ↓reduceIte]
    exact hH

theorem progS_eq {F1 F2 : List (Fact Fm Qm)} {Rd : List Nat}
    (hr : ∀ h ∈ Rd, rows F1 h = rows F2 h) : progS F1 Rd = progS F2 Rd := by
  funext r
  cases r with
  | pre h =>
    simp only [progS]
    split
    · rename_i hh; exact hr h hh
    · rfl
  | _ => rfl

theorem mem_delOf {L : Logic Fm Qm} {code : Code Fm Qm} {p : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {S : Struct} {f : Fact Fm Qm}
    (hf : f ∈ delOf L code p args w zf S ++ insOf L code p args w zf S) :
    ∃ e, (e ∈ code.Dl ∨ e ∈ code.In) ∧ ∃ vs, f = Fact.user e.1 vs := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hf
    obtain ⟨vs, _, rfl⟩ := List.mem_map.1 hm
    exact ⟨e, Or.inl he, vs, rfl⟩
  · obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hf
    obtain ⟨vs, _, rfl⟩ := List.mem_map.1 hm
    exact ⟨e, Or.inr he, vs, rfl⟩

/-- **MC-T6′ (FS-9.2), Model-C4.1.** Under (a)–(g) and the extra hypotheses of
`DepHyp` (module doc), `invoke(p, o, args, w)` with allocator choice `zf` returns
equivalent outcomes at σ₁ and σ₂: the same label (set-valued payloads as sets); on
success the same `Δ⁻`, `Δ⁺` (as sets), the same `Z` and the same `outs`. The
program structure `S_pre = F|Rd` is the same at σ₁ and σ₂, so every program-side
evaluation and E₀ charge (guards `G`, mint queries `N`, `Dl`, `In`, `Out` reads its
own structure from `F′|Rd`, also equal) is literally the same; every constraint's
E₀ charge is the same by `guardStep_congr` (used inside the proof). -/
theorem outcome_dependence {L : Logic Fm Qm} (hL : Local L) {σ1 σ2 : State Fm Qm}
    {p o : Nat} {code : Code Fm Qm} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat}
    (H : DepHyp L σ1 σ2 o code args w (zsOf L code p args w zf (progS σ1.F code.Rd))
      (zsOf L code p args w zf (progS σ2.F code.Rd))) :
    ResEquiv σ1.F σ2.F (invoke L σ1 p o args w zf) (invoke L σ2 p o args w zf) ∧
    progS σ1.F code.Rd = progS σ2.F code.Rd := by
  have hRd : ∀ h ∈ code.Rd, rows σ1.F h = rows σ2.F h := fun h hh => H.e h (Or.inl hh)
  have hS : progS σ1.F code.Rd = progS σ2.F code.Rd := progS_eq hRd
  refine ⟨?_, hS⟩
  have g1 := H.g1
  have g2 := H.g2
  rw [invoke_core L σ1 p o args w zf H.a1, invoke_core L σ2 p o args w zf H.a2]
  rw [← hS] at g2 ⊢
  generalize progS σ1.F code.Rd = S at g1 g2 ⊢
  -- deletion and insertion facts: user facts at heads in W ⊆ Rd
  have hdi : ∀ f ∈ delOf L code p args w zf S ++ insOf L code p args w zf S, f.head ∈ code.W := by
    intro f hf
    obtain ⟨e, he, vs, rfl⟩ := mem_delOf hf
    rcases he with he | he
    · exact H.wDl e he
    · exact H.wIn e he
  have hag : ∀ f ∈ delOf L code p args w zf S ++ insOf L code p args w zf S,
      f ∈ σ1.F ↔ f ∈ σ2.F := by
    intro f hf
    have hw := hdi f hf
    obtain ⟨e, _, vs, rfl⟩ := mem_delOf hf
    exact mem_of_rows_eq (hRd _ (H.wWR _ hw)) vs
  -- step 3
  have htb : tooBig code σ1.F args w = tooBig code σ2.F args w := by
    unfold tooBig rdCells
    congr 4
    apply List.Perm.sum_nat
    apply List.Perm.map
    apply dedup_perm
    intro f
    rw [List.mem_filter, List.mem_filter]
    cases f with
    | user h vs =>
      by_cases hh : h ∈ code.Rd
      · simp only [Fact.isUser, Fact.head, hh, decide_true, Bool.and_true]
        rw [mem_of_rows_eq (hRd h hh) vs]
      · simp [Fact.isUser, Fact.head, hh]
    | _ => simp [Fact.isUser]
  -- step 4
  have hall : (argIdents args w).all (fun i => decide (i ∈ σ1.alloc)) =
      (argIdents args w).all (fun i => decide (i ∈ σ2.alloc)) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h i hi => (H.f i hi).1 (h i hi), fun h i hi => (H.f i hi).2 (h i hi)⟩
  rw [htb, hall, g1, g2]
  -- membership of the deltas
  have hΔ : ∀ f, f ∈ dmOf L code p args w zf σ1.F S ++ dpOf L code p args w zf σ1.F S ↔
      f ∈ dmOf L code p args w zf σ2.F S ++ dpOf L code p args w zf σ2.F S := by
    intro f
    exact (List.mem_append.trans (or_congr (dm_congr hag f) (dp_congr hag f))).trans
      List.mem_append.symm
  have hΔW : ∀ (F : List (Fact Fm Qm)) f,
      f ∈ dmOf L code p args w zf F S ++ dpOf L code p args w zf F S → f.head ∈ code.W := by
    intro F f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hdi f (List.mem_append_left _ (dm_mem.1 hf).2.1)
    · exact hdi f (List.mem_append_right _ (dp_mem.1 hf).1)
  have hcg : checkGuards L σ1.F (Fpof L code p args w zf σ1.F S) (dmOf L code p args w zf σ1.F S)
      (dpOf L code p args w zf σ1.F S) p o =
      checkGuards L σ2.F (Fpof L code p args w zf σ2.F S) (dmOf L code p args w zf σ2.F S)
      (dpOf L code p args w zf σ2.F S) p o := by
    refine checkGuards_congr hL hdi hag H.b ?_ ?_ H.ord
    · intro c q g n κ hm hmw h hh
      exact H.e h (Or.inr ⟨c, q, g, n, κ, hm, hmw, hh⟩)
    · intro c q g n κ hm hmw hg δ
      have hc := H.c c q g n κ hm hmw hg
      by_cases hex : ∃ a b H' Cs k b0 b1 rev, Fact.grant g a b H' Cs k b0 b1 rev ∈ σ1.F
      · obtain ⟨a, b, H', Cs, k, b0, b1, rev, hgr⟩ := hex
        rw [fuel_of_mem hgr (fun _ _ _ _ _ _ _ _ h2 => H.cu1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgr h2) δ,
          fuel_of_mem ((hc _ _ _ _ _ _ _ _).1 hgr)
            (fun _ _ _ _ _ _ _ _ h2 => H.cu2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((hc _ _ _ _ _ _ _ _).1 hgr) h2) δ]
      · have hn1 : ∀ a b H' Cs k b0 b1 rev, Fact.grant g a b H' Cs k b0 b1 rev ∉ σ1.F :=
          fun a b H' Cs k b0 b1 rev hm' => hex ⟨a, b, H', Cs, k, b0, b1, rev, hm'⟩
        have hn2 : ∀ a b H' Cs k b0 b1 rev, Fact.grant g a b H' Cs k b0 b1 rev ∉ σ2.F :=
          fun a b H' Cs k b0 b1 rev hm' => hn1 a b H' Cs k b0 b1 rev ((hc _ _ _ _ _ _ _ _).2 hm')
        rw [fuel_of_none hn1, fuel_of_none hn2]
  rw [hcg]
  apply invokeCore_equiv
  · -- sealed
    intro x
    simp only [HOf, mem_dedup, List.mem_filter, List.mem_map, Bool.not_eq_true', sealedBy,
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hs⟩
      have hw := hΔW _ f hf
      exact ⟨⟨f, (hΔ f).1 hf, rfl⟩, fun h => hs ((H.d _ hw).2 h)⟩
    · rintro ⟨⟨f, hf, rfl⟩, hs⟩
      have hw := hΔW _ f hf
      exact ⟨⟨f, (hΔ f).2 hf, rfl⟩, fun h => hs ((H.d _ hw).1 h)⟩
  · -- dead
    have hlive : ∀ x, x ∈ liveRd code.Rd σ1.F ↔ x ∈ liveRd code.Rd σ2.F := by
      intro x
      rw [mem_liveRd, mem_liveRd]
      constructor
      · rintro (h | ⟨f, hf, hu, hh, hv⟩)
        · exact Or.inl h
        · cases f with
          | user h vs => exact Or.inr ⟨_, (mem_of_rows_eq (hRd h hh) vs).1 hf, hu, hh, hv⟩
          | _ => simp [Fact.isUser] at hu
      · rintro (h | ⟨f, hf, hu, hh, hv⟩)
        · exact Or.inl h
        · cases f with
          | user h vs => exact Or.inr ⟨_, (mem_of_rows_eq (hRd h hh) vs).2 hf, hu, hh, hv⟩
          | _ => simp [Fact.isUser] at hu
    have hdp : ∀ f, f ∈ dpOf L code p args w zf σ1.F S ↔ f ∈ dpOf L code p args w zf σ2.F S := by
      intro f; exact dp_congr hag f
    intro x
    simp only [IOf, mem_dedup, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [hlive x]
    constructor
    · rintro ⟨⟨f, hf, hv⟩, h2⟩; exact ⟨⟨f, (hdp f).1 hf, hv⟩, h2⟩
    · rintro ⟨⟨f, hf, hv⟩, h2⟩; exact ⟨⟨f, (hdp f).2 hf, hv⟩, h2⟩
  · -- guards: the outcome is `budget` or `violation`, never `ok`
    intro r hr s Z outs he
    obtain ⟨c, q, g, n, κ, _, h⟩ := checkGuards_some hr
    rcases h with h | h <;> rw [h] at he <;> cases he
  · -- success
    refine ⟨rfl, ?_, ?_⟩
    · congr 1
      funext q
      congr 1
      apply progS_eq
      intro h hh
      exact (rows_post_congr hag (hRd h hh)).1
    · intro f
      constructor
      · have := dm_congr hag f
        simp only [List.mem_filter, decide_eq_true_eq] at this
        exact this
      · have := dp_congr hag f
        simp only [List.mem_filter, decide_eq_true_eq] at this
        exact this

end Quintessence.C41
