import Quintessence.C43.EquivMeta
import Quintessence.C43.Targets

/-!
# MC-T2b(a) (mint renaming, every state) and MC-T14′(d) (fuel verdicts under mint renaming)

Status: **Machine-checked.**

* `mintRenaming : MintRenaming` and `mintRenamingMeta : MintRenamingMeta`: the two
  statements of `Equivariance.lean`, proved with no added hypothesis. Route
  (C-4.3 §4.1): MC-T2c (`invoke_ren`, `metaCommitP_ren`) with π := ζ, since ζ
  fixes `Alloc ∪ live(F) ∪ lits(κ)` pointwise, so ζ·σ = σ and ζ·κ = κ
  (`state_fix`, `code_fix_of_findOp`, `MetaOpP.ren_fix`). For invocations the
  step-6 mint requests are fixed pointwise by ζ (`Tof_ren` + `map_eq_self_of`), so
  `zf′ = ζ ∘ zf` agrees with the renamed choice on every request.
* `FuelMintInvariant` (MC-T14′(d), new statement) and its proof
  `fuelMintInvariant`: for every guard of `F`, triggering, `δ`/fuel, the `E₀^{64}`
  charge and the budget verdict are equal under the two choices, and so are the
  step-9 sets `B` and `V`.
* Non-vacuity instances (`Cex.*_instance`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

/-! ## Fixed points: ζ·σ = σ and ζ·κ = κ -/

section Fix
variable {ζ : Nat → Nat}

theorem nat_fix {l : List Nat} (h : ∀ i ∈ l, ζ i = i) : l.map ζ = l :=
  (List.map_congr_left h).trans (List.map_id l)

theorem facts_fix {F : List FactL} (h : ∀ i ∈ live L0 F, ζ i = i) : F.map (Fact.ren ζ) = F :=
  (List.map_congr_left (fun f hf => Fact.ren_fix (fun i hi => h i (List.mem_flatMap.2 ⟨f, hf, hi⟩)))).trans
    (List.map_id F)

theorem state_fix {σ : StL} (h : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i) : State.ren ζ σ = σ := by
  cases σ with
  | mk F alloc =>
    simp only [State.ren, State.mk.injEq]
    exact ⟨facts_fix (fun i hi => h i (List.mem_append_right _ hi)),
      nat_fix (fun i hi => h i (List.mem_append_left _ hi))⟩

theorem code_fix_of_findOp {F : List FactL} {o : Nat} {code : Code Formula Query} (hc : findOp F o = some code)
    (h : ∀ i ∈ live L0 F, ζ i = i) : Code.ren ζ code = code := by
  obtain ⟨q, hq⟩ := findOp_mem hc
  exact Code.ren_fix (fun i hi => h i (List.mem_flatMap.2 ⟨_, hq,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)⟩))

theorem args_fix {args : List Val} {w : List (Nat × List Val)} (h : ∀ i ∈ argIdents args w, ζ i = i) :
    args.map (Val.ren ζ) = args := by
  refine (List.map_congr_left (fun v hv => ?_)).trans (List.map_id args)
  cases v with
  | id i =>
    show Val.id (ζ i) = Val.id i
    rw [h i (List.mem_filterMap.2 ⟨.id i, List.mem_append_left _ hv, rfl⟩)]
  | _ => rfl

theorem wren_fix {args : List Val} {w : List (Nat × List Val)} (h : ∀ i ∈ argIdents args w, ζ i = i) :
    wren ζ w = w := by
  unfold wren
  refine (List.map_congr_left (fun e he => ?_)).trans (List.map_id w)
  obtain ⟨j, vs⟩ := e
  show (j, vs.map (Val.ren ζ)) = (j, vs)
  congr 1
  refine (List.map_congr_left (fun v hv => ?_)).trans (List.map_id vs)
  cases v with
  | id i =>
    show Val.id (ζ i) = Val.id i
    rw [h i (List.mem_filterMap.2 ⟨.id i, List.mem_append_right _ (List.mem_flatMap.2 ⟨(j, vs), he, hv⟩), rfl⟩)]
  | _ => rfl

theorem PH.ren_fix {x : PH} (h : ∀ i ∈ x.lits, ζ i = i) : x.ren ζ = x := by
  cases x with
  | lit a => show PH.lit (ζ a) = PH.lit a; rw [h a (by simp [PH.lits])]
  | ph i j => rfl

theorem MetaOpP.ren_fix {op : MetaOpP Formula Query} (h : ∀ i ∈ op.litIdents L0, ζ i = i) :
    MetaOpP.ren ζ op = op := by
  cases op with
  | register sorts mode => rfl
  | installOp code => show MetaOpP.installOp (Code.ren ζ code) = _; rw [Code.ren_fix h]
  | «seal» r o =>
    show MetaOpP.seal (r.ren ζ) (o.ren ζ) = _
    rw [PH.ren_fix (fun i hi => h i (List.mem_append_left _ hi)),
      PH.ren_fix (x := o) (fun i hi => h i (List.mem_append_right _ hi))]
  | «unseal» r o =>
    show MetaOpP.unseal (r.ren ζ) (o.ren ζ) = _
    rw [PH.ren_fix (fun i hi => h i (List.mem_append_left _ hi)),
      PH.ren_fix (x := o) (fun i hi => h i (List.mem_append_right _ hi))]
  | installGuard κ g =>
    show MetaOpP.installGuard (Formula.ren ζ κ) (g.ren ζ) = _
    rw [Formula.ren_fix (fun i hi => h i (List.mem_append_left _ hi)),
      PH.ren_fix (fun i hi => h i (List.mem_append_right _ hi))]
  | removeGuard c => show MetaOpP.removeGuard (c.ren ζ) = _; rw [PH.ren_fix h]
  | grant b H kind b0 b1 rev =>
    show MetaOpP.grant b (H.map (PH.ren ζ)) kind b0 b1 rev = _
    rw [(List.map_congr_left (fun x hx => PH.ren_fix (fun i hi => h i (List.mem_flatMap.2 ⟨x, hx, hi⟩)))).trans
      (List.map_id H)]
  | revoke g => show MetaOpP.revoke (g.ren ζ) = _; rw [PH.ren_fix h]
  | name s r => show MetaOpP.name s (r.ren ζ) = _; rw [PH.ren_fix h]
  | unname s => rfl

end Fix

/-! ## MC-T2b(a) -/

/-- The step-6 mint requests are fixed pointwise by ζ, so `zf′ := ζ ∘ zf` satisfies
the hypothesis of `invoke_ren` at π := ζ. -/
theorem mint_requests_fixed {ζ : Nat → Nat} (hζ : PermFixGen ζ) {σ : StL} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} (hL : ∀ i ∈ live L0 σ.F, ζ i = i) (hai : ∀ i ∈ argIdents args w, ζ i = i)
    {code : Code Formula Query} (hc : findOp σ.F o = some code) :
    ∀ e ∈ Tof code p args w σ.F, Tg ζ e = e := by
  have hT := Tof_ren hζ.1 code p args w σ.F
  rw [code_fix_of_findOp hc hL, args_fix hai, wren_fix hai, facts_fix hL] at hT
  exact map_eq_self_of hT.symm

/-- **MC-T2b(a), invocations: proved** (the statement `MintRenaming` of
`Equivariance.lean`, unchanged). In fact the two results are **equal**:
`invoke σ … zf′ = ζ·(invoke σ … zf)`. -/
theorem mintRenaming : MintRenaming := by
  intro ζ hP σ p o args w zf zf' hfix hzf
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hL : ∀ i ∈ live L0 σ.F, ζ i = i := fun i hi => hA i (List.mem_append_right _ hi)
  have hl : ∀ i ∈ litsI o args w, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have ho : ζ o = o := hl o (List.mem_cons_self ..)
  have hai : ∀ i ∈ argIdents args w, ζ i = i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
  have hz : ∀ code, findOp σ.F o = some code → ∀ e ∈ Tof code p args w σ.F, zf' (Tg ζ e) = ζ (zf e) := by
    intro code hc e he
    rw [mint_requests_fixed hP hL hai hc e he, hzf]
  have h := invoke_ren hP.1 hP.2.2 σ p o args w zf zf' hz
  rw [state_fix hA, ho, args_fix hai, wren_fix hai] at h
  rw [h]
  exact ResEquiv.refl _

/-- **MC-T2b(a), meta-commits: proved** (the statement `MintRenamingMeta` of
`Equivariance.lean`, unchanged). The results are equal. -/
theorem mintRenamingMeta : MintRenamingMeta := by
  intro ζ hP σ p ops M hfix
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hops : ops.map (MetaOpP.ren ζ) = ops :=
    (List.map_congr_left (fun op hop => MetaOpP.ren_fix (fun i hi => hfix i
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨op, hop, hi⟩))))).trans (List.map_id ops)
  have h := metaCommitP_ren hP.1 hP.2.2 σ p ops M
  rw [state_fix hA, hops] at h
  rw [h]
  exact MResEquiv.refl _

/-! ## MC-T14′(d) -/

/-- **MC-T14′(d) statement (new).** "Fuel verdicts are invariant under mint
renaming": for every state σ, invocation with `OP[o] = code`, admissible-or-not
choices `zf` and `zf′ = ζ ∘ zf` with ζ a permutation fixing
`Gen ∪ Alloc ∪ live(F) ∪ lits(κ)`, and every guard `GUARD(c, q, g, κ) ∈ F`:
triggering, `fuel_c(δ_c)`, the charge `E₀^{64}(κ, S_c, π̄_c)` and the budget
verdict are the same under both choices (with `F′`, `Δ` of step 7 for each
choice), and so are the step-9 sets `B` and `V`. -/
def FuelMintInvariant : Prop :=
  ∀ (ζ : Nat → Nat), PermFixGen ζ → ∀ (σ : StL) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf zf' : Nat × List Val → Nat) (code : Code Formula Query),
    findOp σ.F o = some code →
    (∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) → (∀ e, zf' e = ζ (zf e)) →
    (∀ c q g κ, Fact.guard c q g κ ∈ σ.F →
      touches (scope L0 κ) (dmOf code p args w zf' σ.F ++ dpOf code p args w zf' σ.F) =
        touches (scope L0 κ) (dmOf code p args w zf σ.F ++ dpOf code p args w zf σ.F) ∧
      fuel σ.F g (deltaC (scope L0 κ) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F)) =
        fuel σ.F g (deltaC (scope L0 κ) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)) ∧
      L0.cost κ (conS σ.F (FpOf code p args w zf' σ.F) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F))
          (conParams p o) =
        L0.cost κ (conS σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F))
          (conParams p o) ∧
      budgetHit L0 σ.F (FpOf code p args w zf' σ.F) (dmOf code p args w zf' σ.F) (dpOf code p args w zf' σ.F)
          p o g κ =
        budgetHit L0 σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)
          p o g κ) ∧
    BOf code p o args w zf' σ.F = BOf code p o args w zf σ.F ∧
    VOf code p o args w zf' σ.F = VOf code p o args w zf σ.F

theorem vetoB_sub {F F' dm dp : List FactL} {p o c : Nat} (h : c ∈ vetoB L0 F F' dm dp p o) :
    ∃ q g κ, Fact.guard c q g κ ∈ F := by
  unfold vetoB at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_dedup.1 h)
  obtain ⟨q, hq, _⟩ := mem_trig.1 (List.mem_filter.1 he).1
  exact ⟨q, _, _, hq⟩

theorem vetoV_sub {F F' dm dp : List FactL} {p o c : Nat} (h : c ∈ vetoV L0 F F' dm dp p o) :
    ∃ q g κ, Fact.guard c q g κ ∈ F := by
  unfold vetoV at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_dedup.1 h)
  obtain ⟨q, hq, _⟩ := mem_trig.1 (List.mem_filter.1 he).1
  exact ⟨q, _, _, hq⟩

/-- **MC-T14′(d): proved.** -/
theorem fuelMintInvariant : FuelMintInvariant := by
  intro ζ hP σ p o args w zf zf' code hc hfix hzf
  have hπ := hP.1
  have hG := hP.2.2
  have hA : ∀ i ∈ σ.alloc ++ live L0 σ.F, ζ i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hL : ∀ i ∈ live L0 σ.F, ζ i = i := fun i hi => hA i (List.mem_append_right _ hi)
  have hl : ∀ i ∈ litsI o args w, ζ i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have ho : ζ o = o := hl o (List.mem_cons_self ..)
  have hai : ∀ i ∈ argIdents args w, ζ i = i := fun i hi => hl i (List.mem_cons_of_mem _ hi)
  have hz : ∀ e ∈ Tof code p args w σ.F, zf' (Tg ζ e) = ζ (zf e) := by
    intro e he; rw [mint_requests_fixed hP hL hai hc e he, hzf]
  have hcode := code_fix_of_findOp hc hL
  have hF := facts_fix hL
  have hargs := args_fix hai
  have hw := wren_fix hai
  have hFp := FpOf_ren hπ code p args w zf zf' σ.F hz
  have hdm := dmOf_ren hπ code p args w zf zf' σ.F hz
  have hdp := dpOf_ren hπ code p args w zf zf' σ.F hz
  rw [hcode, hargs, hw, hF] at hFp hdm hdp
  have hcp : renP ζ (conParams p o) = conParams p o := by
    show (⟨[], [], [], .prin p, some (ζ o)⟩ : Params) = _; rw [ho]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro c q g κ hm
    have hid : ∀ i ∈ Fact.idents L0 (Fact.guard c q g κ), ζ i = i :=
      fun i hi => hL i (List.mem_flatMap.2 ⟨_, hm, hi⟩)
    have hκ : Formula.ren ζ κ = κ := Formula.ren_fix (fun i hi => hid i (by simp [Fact.idents, hi]))
    have hg : ζ g = g := hid g (by simp [Fact.idents])
    have hsc : (scope L0 κ).map ζ = scope L0 κ := by
      rw [← scope_ren hπ hG, hκ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := touches_ren hπ hG (scope L0 κ) (dmOf code p args w zf σ.F ++ dpOf code p args w zf σ.F)
      rw [hsc, List.map_append] at this
      rw [hdm, hdp]; exact this
    · have := deltaC_ren hπ hG (scope L0 κ) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)
      rw [hsc] at this
      rw [hdm, hdp, this]
    · have := (eval_ren hπ (conS_ren hπ σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F)
        (dpOf code p args w zf σ.F)) κ (conParams p o)).2
      rw [hκ, hF, hcp] at this
      rw [hFp, hdm, hdp]; exact this
    · have := budgetHit_ren hπ hG σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F)
        (dpOf code p args w zf σ.F) p o g κ
      rw [hF, ho, hg, hκ] at this
      rw [hFp, hdm, hdp]; exact this
  · have hB := BOf_ren hπ hG code p o args w zf zf' σ.F hz
    rw [hcode, hargs, hw, hF, ho] at hB
    rw [hB]
    apply nat_fix
    intro c hcB
    obtain ⟨q, g, κ, hm⟩ := vetoB_sub hcB
    exact hL c (List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩)
  · have hV := VOf_ren hπ hG code p o args w zf zf' σ.F hz
    rw [hcode, hargs, hw, hF, ho] at hV
    rw [hV]
    apply nat_fix
    intro c hcV
    obtain ⟨q, g, κ, hm⟩ := vetoV_sub hcV
    exact hL c (List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩)

/-! ## Non-vacuity instances -/

/-- A transposition of two Idents. -/
def swapF (a b : Nat) (i : Nat) : Nat := if i = a then b else if i = b then a else i

theorem swapF_perm {a b : Nat} (ha : a ∉ genesisIds) (hb : b ∉ genesisIds) : PermFixGen (swapF a b) := by
  refine ⟨fun x y h => ?_, fun y => ⟨swapF a b y, ?_⟩, fun i hi => ?_⟩
  · simp only [swapF] at h
    repeat' split at h
    all_goals omega
  · simp only [swapF]
    repeat' split
    all_goals omega
  · have h1 : i ≠ a := fun e => ha (e ▸ hi)
    have h2 : i ≠ b := fun e => hb (e ▸ hi)
    simp [swapF, h1, h2]

namespace Cex

/-- **Non-vacuity of MC-T2c (invocations).** π = (12 20) moves an Ident of `σC`'s
facts (`8(12)`); the theorem applies, and the result is an `ok` with a mint. -/
theorem core_equivariant_instance :
    State.ren (swapF 12 20) σC ≠ σC ∧
    invoke L0 σC 2 10 [] [] z13 = .ok ⟨σC.F ++ [.user 8 [.id 13]], σC.alloc ++ [13]⟩ [(0, [], 13)] [] ∧
    ResEquiv (invoke L0 (State.ren (swapF 12 20) σC) 2 (swapF 12 20 10) [] [] z13)
      (Res.ren (swapF 12 20) (invoke L0 σC 2 10 [] [] z13)) :=
  ⟨by decide, rfl, coreEquivariant (swapF 12 20) (swapF_perm (by decide) (by decide)) σC 2 10 [] [] z13 z13
    (fun e => rfl)⟩

/-- **Non-vacuity of MC-T2c (meta-commits).** π = (7 30) moves the owner-mode
head 7 of `ρN`; the commit (install + seal through a placeholder) succeeds. -/
theorem core_equivariant_meta_instance :
    State.ren (swapF 7 30) ρN ≠ ρN ∧
    metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.ph 0 0)] [8] =
      .ok ⟨ρN.F ++ [.op 8 1 codeN, .seal 7 8], ρN.alloc ++ [8]⟩ [8] ∧
    MResEquiv (metaCommitP L0 (State.ren (swapF 7 30) ρN) 1
        ([.installOp codeN, .seal (.lit 7) (.ph 0 0)].map (MetaOpP.ren (swapF 7 30))) ([8].map (swapF 7 30)))
      (MRes.ren (swapF 7 30) (metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.ph 0 0)] [8])) :=
  ⟨by decide, rfl, coreEquivariantMeta (swapF 7 30) (swapF_perm (by decide) (by decide)) ρN 1 _ [8]⟩

/-- **Non-vacuity of MC-T2b(a) (invocations).** On `σC`, ζ = (13 14) fixes
`Alloc ∪ live(F) ∪ lits`, and the admitted invocation mints `13`; the theorem
relates it to the run minting `14`. -/
theorem mint_renaming_instance :
    invoke L0 σC 2 10 [] [] z13 = .ok ⟨σC.F ++ [.user 8 [.id 13]], σC.alloc ++ [13]⟩ [(0, [], 13)] [] ∧
    ResEquiv (invoke L0 σC 2 10 [] [] (fun _ => 14)) (Res.ren (swapF 13 14) (invoke L0 σC 2 10 [] [] z13)) :=
  ⟨rfl, mintRenaming (swapF 13 14) (swapF_perm (by decide) (by decide)) σC 2 10 [] [] z13 (fun _ => 14)
    (by decide) (fun _ => rfl)⟩

/-- **Non-vacuity of MC-T2b(a) (meta-commits).** §1.6 N1's batch, written with a
placeholder: ζ = (8 9) fixes `Alloc ∪ live(F) ∪ lits(κ)`; both mint lists are
admitted and the results correspond. -/
theorem mint_renaming_meta_instance :
    metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.ph 0 0)] [8] =
      .ok ⟨ρN.F ++ [.op 8 1 codeN, .seal 7 8], ρN.alloc ++ [8]⟩ [8] ∧
    MResEquiv (metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.ph 0 0)] ([8].map (swapF 8 9)))
      (MRes.ren (swapF 8 9) (metaCommitP L0 ρN 1 [.installOp codeN, .seal (.lit 7) (.ph 0 0)] [8])) :=
  ⟨rfl, mintRenamingMeta (swapF 8 9) (swapF_perm (by decide) (by decide)) ρN 1 _ [8] (by decide)⟩

/-- **Non-vacuity of MC-T14′(d).** On the reachable `ρE2`, the invocation of the
minting writer triggers the granted guard `10` (fuel 0) and the budget verdict is
"exceeded" (`B = [10]`); under ζ = (11 12) and the choice `12` the verdict and `B`
are the same. -/
theorem fuel_mint_instance :
    Reachable L0 ρE2 ∧
    budgetHit L0 ρE2.F (FpOf code20 3 [] [] z11 ρE2.F) (dmOf code20 3 [] [] z11 ρE2.F)
      (dpOf code20 3 [] [] z11 ρE2.F) 3 8 9 noPost7 = true ∧
    BOf code20 3 8 [] [] z11 ρE2.F = [10] ∧
    budgetHit L0 ρE2.F (FpOf code20 3 [] [] (fun _ => 12) ρE2.F) (dmOf code20 3 [] [] (fun _ => 12) ρE2.F)
      (dpOf code20 3 [] [] (fun _ => 12) ρE2.F) 3 8 9 noPost7 =
    budgetHit L0 ρE2.F (FpOf code20 3 [] [] z11 ρE2.F) (dmOf code20 3 [] [] z11 ρE2.F)
      (dpOf code20 3 [] [] z11 ρE2.F) 3 8 9 noPost7 ∧
    BOf code20 3 8 [] [] (fun _ => 12) ρE2.F = BOf code20 3 8 [] [] z11 ρE2.F := by
  have h := fuelMintInvariant (swapF 11 12) (swapF_perm (by decide) (by decide)) ρE2 3 8 [] [] z11 (fun _ => 12)
    code20 rfl (by decide) (fun _ => rfl)
  exact ⟨ρE2_reachable, by decide, by decide, (h.1 10 2 9 noPost7 (by decide)).2.2.2, h.2.1⟩

end Cex

end Quintessence.C43
