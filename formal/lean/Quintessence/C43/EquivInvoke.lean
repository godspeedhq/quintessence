import Quintessence.C43.EquivFacts

/-!
# MC-T2c for invocations: `invoke` commutes with Ident renamings (exactly)

Status: **Machine-checked.** For every injective π fixing `Gen` (in particular
every `PermFixGen π`), every state σ and every invocation:

`invoke L0 (π·σ) p (π o) (π·args) (π·w) zf′ = π·(invoke L0 σ p o args w zf)`

as an **equality** of results (`invoke_ren`), whenever `zf′(π·e) = π(zf e)` for
each mint request `e` of step 6 (`Tof`). `CoreEquivariant` (MC-T2c, as stated in
`Equivariance.lean`) follows (`coreEquivariant`).

Each step 1–10 is shown separately (`*_ren` lemmas on the `Dependence.lean`
step functions `Tof`, `Zof`, `FpOf`, `HOf`, `IOf`, `BOf`, `VOf`, `outsOf`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

/-- `π·w`. -/
def wren (π : Nat → Nat) : List (Nat × List Val) → List (Nat × List Val) :=
  List.map (fun e => (e.1, e.2.map (Val.ren π)))
/-- `π` on a mint request `(j, t̄)`. -/
def Tg (π : Nat → Nat) : Nat × List Val → Nat × List Val := fun e => (e.1, e.2.map (Val.ren π))
/-- `π` on a mint triple `(j, t̄, z)`. -/
def Zg (π : Nat → Nat) : Nat × List Val × Nat → Nat × List Val × Nat :=
  fun e => (e.1, e.2.1.map (Val.ren π), π e.2.2)
/-- `π` on a triggered guard `(c, g, κ)`. -/
def Gg (π : Nat → Nat) : Nat × Nat × Formula → Nat × Nat × Formula :=
  fun e => (π e.1, π e.2.1, Formula.ren π e.2.2)

@[simp] theorem L0_eval_eq : L0.eval = eval := rfl
@[simp] theorem L0_cost_eq : L0.cost = cost := rfl
@[simp] theorem L0_evalQ_eq : L0.evalQ = evalQ := rfl

theorem LRel.seteq_refl {α : Type} : ∀ l : List (List α), LRel SetEq l l
  | [] => .nil
  | a :: l => .cons (SetEq.refl a) (LRel.seteq_refl l)

theorem ResEquiv.refl : ∀ r : Res Formula Query, ResEquiv r r
  | .ok σ Z o => ⟨SetEq.refl _, SetEq.refl _, SetEq.refl _, LRel.seteq_refl o⟩
  | .unknown | .malformed | .tooLarge | .forged | .inadmissible => trivial
  | .fail _ => rfl
  | .sealed _ | .dead _ => SetEq.refl _
  | .veto _ _ => ⟨SetEq.refl _, SetEq.refl _⟩

section Steps
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)

theorem Tg_inj (hπ : ∀ a b, π a = π b → a = b) : ∀ a b, Tg π a = Tg π b → a = b := by
  intro a b h
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [Tg, Prod.mk.injEq] at h
  rw [h.1, renL_inj hπ _ _ h.2]

theorem sortsMatch_ren (ss : List Srt) (vs : List Val) : sortsMatch ss (vs.map (Val.ren π)) = sortsMatch ss vs := by
  simp [sortsMatch, List.map_map, Function.comp_def]

theorem wellShaped_ren (code : Code Formula Query) (args : List Val) (w : List (Nat × List Val)) :
    wellShaped (Code.ren π code) (args.map (Val.ren π)) (wren π w) = wellShaped code args w := by
  simp only [wellShaped, Code.ren, wren, sortsMatch_ren, List.all_map, Function.comp_def]

include hπ

theorem wCells_ren (w : List (Nat × List Val)) : wCells (wren π w) = wCells w := by
  unfold wCells wren
  rw [show (fun e : Nat × List Val => (e.1, e.2.map (Val.ren π))) = Tg π from rfl, dedup_map (Tg_inj hπ)]
  simp [List.map_map, Function.comp_def, Tg, cellsT_ren]

include hG

theorem rdCells_ren (F : List FactL) (Rd : List Nat) : rdCells (F.map (Fact.ren π)) (Rd.map π) = rdCells F Rd := by
  unfold rdCells
  rw [filter_map_comm (p := fun f => f.isUser && decide (f.head ∈ Rd)) (fun f => by
    simp only [Fact.head_ren hG, mem_mapπ_iff hπ]; cases f <;> rfl)]
  rw [dedup_map (Fact.ren_inj hπ), List.map_map]
  congr 1; apply List.map_congr_left; intro f _; cases f <;> simp [Fact.ren, cellsT_ren]

theorem tooBig_ren (code : Code Formula Query) (F : List FactL) (args : List Val) (w : List (Nat × List Val)) :
    tooBig (Code.ren π code) (F.map (Fact.ren π)) (args.map (Val.ren π)) (wren π w) = tooBig code F args w := by
  simp only [tooBig, Code.ren, cellsT_ren, rdCells_ren hπ hG, wCells_ren hπ]

omit hG in
theorem argIdents_ren (args : List Val) (w : List (Nat × List Val)) :
    argIdents (args.map (Val.ren π)) (wren π w) = (argIdents args w).map π := by
  unfold argIdents
  have : args.map (Val.ren π) ++ (wren π w).flatMap Prod.snd = (args ++ w.flatMap Prod.snd).map (Val.ren π) := by
    simp [wren, List.flatMap_map, List.map_flatMap]
  rw [this, filterMap_ident_ren]

omit hG in
theorem allA_ren (args : List Val) (w : List (Nat × List Val)) (alloc : List Nat) :
    (argIdents (args.map (Val.ren π)) (wren π w)).all (fun i => decide (i ∈ alloc.map π)) =
      (argIdents args w).all (fun i => decide (i ∈ alloc)) := by
  rw [argIdents_ren hπ, List.all_map]; congr 1; funext i; simp only [Function.comp_apply, mem_mapπ_iff hπ]

omit hG in
theorem litsI_ren (o : Nat) (args : List Val) (w : List (Nat × List Val)) :
    litsI (π o) (args.map (Val.ren π)) (wren π w) = (litsI o args w).map π := by
  simp [litsI, argIdents_ren hπ]

omit hπ hG in
theorem P0_ren (p : Nat) (args : List Val) (w : List (Nat × List Val)) :
    P0of p (args.map (Val.ren π)) (wren π w) = renP π (P0of p args w) := rfl

omit hG in
theorem firstFail_ren (G : List (Str × Formula)) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r))
    (P : Params) :
    firstFail L0 (G.map (fun e => (e.1, Formula.ren π e.2))) S' (renP π P) = firstFail L0 G S P := by
  unfold firstFail
  rw [List.findSome?_map]
  congr 1; funext e
  show (if L0.eval (Formula.ren π e.2) S' (renP π P) then none else some e.1) =
    (if L0.eval e.2 S P then none else some e.1)
  rw [L0_eval_eq, (eval_ren hπ hS e.2 P).1]

omit hG in
theorem mintReqs_ren (N : List Query) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (P : Params) :
    mintReqs L0 (N.map (Query.ren π)) S' (renP π P) = (mintReqs L0 N S P).map (Tg π) := by
  unfold mintReqs
  have : ((N.map (Query.ren π)).zipIdx.map fun e => (L0.evalQ e.1 S' (renP π P)).map fun t => (e.2, t)) =
      (N.zipIdx.map fun e => (L0.evalQ e.1 S P).map fun t => (e.2, t)).map (List.map (Tg π)) := by
    rw [List.zipIdx_map, List.map_map, List.map_map]
    apply List.map_congr_left; intro e _
    simp [evalQ_ren hπ hS, renLL, Tg, List.map_map, Function.comp_def]
  rw [this, ← List.map_flatten, dedup_map (Tg_inj hπ)]

omit hG in
theorem Tof_ren (code : Code Formula Query) (p : Nat) (args : List Val) (w : List (Nat × List Val))
    (F : List FactL) :
    Tof (Code.ren π code) p (args.map (Val.ren π)) (wren π w) (F.map (Fact.ren π)) =
      (Tof code p args w F).map (Tg π) := by
  unfold Tof
  rw [P0_ren]
  exact mintReqs_ren hπ code.N (progS_ren hπ F code.Rd) _

end Steps

section Steps2
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
  (code : Code Formula Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf zf' : Nat × List Val → Nat) (F : List FactL)
  (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e))
include hπ

theorem Zof_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    Zof (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (Zof code p args w zf F).map (Zg π) := by
  unfold Zof
  rw [Tof_ren hπ, List.map_map, List.map_map]
  apply List.map_congr_left; intro e he
  have := hz e he
  simp only [Tg] at this
  simp only [Function.comp, Zg, Tg, this]

theorem zsOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    zsOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (zsOf code p args w zf F).map π := by
  unfold zsOf; rw [Zof_ren hπ code p args w zf zf' F hz]; simp [List.map_map, Zg, Function.comp_def]

theorem P1of_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    P1of (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      renP π (P1of code p args w zf F) := by
  unfold P1of; rw [Zof_ren hπ code p args w zf zf' F hz]; rfl

omit code p o args w zf zf' F in
include hG in
theorem admissible_ren (σ : StL) (ls zs : List Nat) :
    admissible L0 (State.ren π σ) (ls.map π) (zs.map π) = admissible L0 σ ls zs := by
  unfold admissible fresh State.ren
  simp only
  rw [live_ren hG, ← List.map_append, ← List.map_append]
  simp only [nodup_map_inj hπ, List.all_map, Function.comp_def, mem_mapπ_iff hπ]

omit p o args w zf zf' F in
theorem deltaFacts_ren (E : List (Nat × Query)) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r))
    (P : Params) :
    deltaFacts L0 (Code.ren π code) (E.map (fun e => (π e.1, Query.ren π e.2))) S' (renP π P) =
      (deltaFacts L0 code E S P).map (Fact.ren π) := by
  unfold deltaFacts
  rw [filter_map_comm (p := fun e => decide (e.1 ∈ code.W) && decide (e.1 ∈ code.Rd)) (fun e => by
    simp only [Code.ren, mem_mapπ_iff hπ])]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext e
  simp [evalQ_ren hπ hS, renLL, Fact.ren, List.map_map, Function.comp_def]

theorem delOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    delOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (delOf code p args w zf F).map (Fact.ren π) := by
  unfold delOf
  rw [P1of_ren hπ code p args w zf zf' F hz]
  exact deltaFacts_ren hπ code code.Dl (progS_ren hπ F code.Rd) _

theorem insOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    insOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (insOf code p args w zf F).map (Fact.ren π) := by
  unfold insOf
  rw [P1of_ren hπ code p args w zf zf' F hz]
  exact deltaFacts_ren hπ code code.In (progS_ren hπ F code.Rd) _

omit code p o args w zf zf' F in
theorem applyΔ_ren (F del ins : List FactL) :
    applyΔ (F.map (Fact.ren π)) (del.map (Fact.ren π)) (ins.map (Fact.ren π)) = (applyΔ F del ins).map (Fact.ren π) := by
  unfold applyΔ
  rw [List.map_append]
  congr 1
  · exact filter_map_comm (p := fun f => decide (f ∉ del) || decide (f ∈ ins))
      (fun f => by simp only [mem_ren_iff hπ]) F
  · rw [filter_map_comm (p := fun f => decide (f ∉ F)) (fun f => by simp only [mem_ren_iff hπ]),
      dedup_map (Fact.ren_inj hπ)]

theorem FpOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    FpOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (FpOf code p args w zf F).map (Fact.ren π) := by
  unfold FpOf
  rw [delOf_ren hπ code p args w zf zf' F hz, insOf_ren hπ code p args w zf zf' F hz, applyΔ_ren hπ]

theorem dmOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    dmOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (dmOf code p args w zf F).map (Fact.ren π) := by
  unfold dmOf
  rw [FpOf_ren hπ code p args w zf zf' F hz]
  exact filter_map_comm (p := fun f => decide (f ∉ FpOf code p args w zf F)) (fun f => by simp only [mem_ren_iff hπ]) F

theorem dpOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    dpOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (dpOf code p args w zf F).map (Fact.ren π) := by
  unfold dpOf
  rw [FpOf_ren hπ code p args w zf zf' F hz]
  exact filter_map_comm (p := fun f => decide (f ∉ F)) (fun f => by simp only [mem_ren_iff hπ]) _

include hG

theorem HOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    HOf (Code.ren π code) p (π o) (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (HOf code p o args w zf F).map π := by
  unfold HOf
  rw [dmOf_ren hπ code p args w zf zf' F hz, dpOf_ren hπ code p args w zf zf' F hz, ← List.map_append,
    List.map_map]
  have : (Fact.head ∘ Fact.ren π) = π ∘ Fact.head := by funext f; exact Fact.head_ren hG f
  rw [this, ← List.map_map, filter_map_comm (p := fun h => !sealedBy F h o) (fun h => by
    simp only [sealedBy_ren hπ]), dedup_map hπ]

theorem IOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    IOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (IOf code p args w zf F).map π := by
  unfold IOf
  rw [dpOf_ren hπ code p args w zf zf' F hz, zsOf_ren hπ code p args w zf zf' F hz, List.flatMap_map]
  simp only [vals_ren hπ]
  rw [← List.map_flatMap, show (Code.ren π code).Rd = code.Rd.map π from rfl, liveRd_ren hπ hG,
    filter_map_comm (p := fun i => decide (i ∉ liveRd code.Rd F) && decide (i ∉ zsOf code p args w zf F))
      (fun i => by simp only [mem_mapπ_iff hπ]), dedup_map hπ]

omit code p o args w zf zf' F in
theorem scope_ren (κ : Formula) : scope L0 (Formula.ren π κ) = (scope L0 κ).map π := by
  simp [scope, List.map_map, Function.comp_def]

omit code p o args w zf zf' F in
theorem touches_ren (sc : List Nat) (Δ : List FactL) :
    touches (sc.map π) (Δ.map (Fact.ren π)) = touches sc Δ := by
  unfold touches; rw [List.any_map]; congr 1; funext f
  simp only [Function.comp_apply, Fact.head_ren hG, mem_mapπ_iff hπ]

omit code p o args w zf zf' F in
theorem trig_ren (F dm dp : List FactL) :
    trig L0 (F.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) = (trig L0 F dm dp).map (Gg π) := by
  unfold trig
  rw [List.filterMap_map, List.map_filterMap]
  congr 1; funext f
  cases f with
  | guard c q g κ =>
    simp only [Function.comp_apply, Fact.ren]
    rw [scope_ren hπ hG, ← List.map_append, touches_ren hπ hG]
    cases touches (scope L0 κ) (dm ++ dp) <;> rfl
  | _ => rfl

omit code p o args w zf zf' F in
theorem deltaC_ren (sc : List Nat) (dm dp : List FactL) :
    deltaC (sc.map π) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) = deltaC sc dm dp := by
  unfold deltaC
  rw [← List.map_append, filter_map_comm (p := fun f => decide (f.head ∈ sc)) (fun f => by
    simp only [Fact.head_ren hG, mem_mapπ_iff hπ]), dedup_map (Fact.ren_inj hπ), List.length_map]

omit code p o args w zf zf' F in
theorem budgetHit_ren (F F' dm dp : List FactL) (p o g : Nat) (κ : Formula) :
    budgetHit L0 (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o)
      (π g) (Formula.ren π κ) = budgetHit L0 F F' dm dp p o g κ := by
  unfold budgetHit
  rw [scope_ren hπ hG, deltaC_ren hπ hG, fuel_ren hπ,
    show conParams p (π o) = renP π (conParams p o) from rfl, L0_cost_eq,
    (eval_ren hπ (conS_ren hπ F F' dm dp) κ _).2]
  congr 1
  exact decide_eq_decide.2 (not_congr (self_ren hG hπ g))

omit code p o args w zf zf' F in
theorem violHit_ren (F F' dm dp : List FactL) (p o g : Nat) (κ : Formula) :
    violHit L0 (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o)
      (π g) (Formula.ren π κ) = violHit L0 F F' dm dp p o g κ := by
  unfold violHit
  rw [budgetHit_ren hπ hG, show conParams p (π o) = renP π (conParams p o) from rfl, L0_eval_eq,
    (eval_ren hπ (conS_ren hπ F F' dm dp) κ _).1]

omit code p o args w zf zf' F in
theorem vetoB_ren (F F' dm dp : List FactL) (p o : Nat) :
    vetoB L0 (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o) =
      (vetoB L0 F F' dm dp p o).map π := by
  unfold vetoB
  rw [trig_ren hπ hG, filter_map_comm (p := fun e => budgetHit L0 F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact budgetHit_ren hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

omit code p o args w zf zf' F in
theorem vetoV_ren (F F' dm dp : List FactL) (p o : Nat) :
    vetoV L0 (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o) =
      (vetoV L0 F F' dm dp p o).map π := by
  unfold vetoV
  rw [trig_ren hπ hG, filter_map_comm (p := fun e => violHit L0 F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact violHit_ren hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

theorem BOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    BOf (Code.ren π code) p (π o) (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (BOf code p o args w zf F).map π := by
  unfold BOf
  rw [FpOf_ren hπ code p args w zf zf' F hz, dmOf_ren hπ code p args w zf zf' F hz,
    dpOf_ren hπ code p args w zf zf' F hz, vetoB_ren hπ hG]

theorem VOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    VOf (Code.ren π code) p (π o) (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (VOf code p o args w zf F).map π := by
  unfold VOf
  rw [FpOf_ren hπ code p args w zf zf' F hz, dmOf_ren hπ code p args w zf zf' F hz,
    dpOf_ren hπ code p args w zf zf' F hz, vetoV_ren hπ hG]

omit hG in
theorem outsOf_ren (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    outsOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (outsOf code p args w zf F).map (renLL π) := by
  unfold outsOf
  rw [FpOf_ren hπ code p args w zf zf' F hz, P1of_ren hπ code p args w zf zf' F hz]
  simp only [Code.ren, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro q _
  exact evalQ_ren hπ (progS_ren hπ _ code.Rd) q _

end Steps2

theorem core9_ren {π : Nat → Nat} (wsh tb allA : Bool) (ff : Option Str) (fr : Bool) (H I B V : List Nat)
    (F' : List FactL) (alloc : List Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))) :
    core9 wsh tb allA ff fr (H.map π) (I.map π) (B.map π) (V.map π) (F'.map (Fact.ren π)) (alloc.map π)
        (Z.map (Zg π)) (outs.map (renLL π)) =
      Res.ren π (core9 wsh tb allA ff fr H I B V F' alloc Z outs) := by
  unfold core9
  cases wsh <;> cases tb <;> cases allA <;> cases ff <;> cases fr <;> simp [Res.ren] <;>
    by_cases hH : H = [] <;> by_cases hI : I = [] <;> by_cases hB : B = [] <;> by_cases hV : V = [] <;>
    simp [hH, hI, hB, hV, Res.ren, State.ren, Zg]

/-- **MC-T2c for invocations, exact form.** For an injective π fixing `Gen`, the
invocation renamed by π at π·σ, with a choice `zf′` that agrees with `π ∘ zf`
on the renamed mint requests, returns exactly π applied to the original result. -/
theorem invoke_ren {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (σ : StL) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hz : ∀ code, findOp σ.F o = some code → ∀ e ∈ Tof code p args w σ.F, zf' (Tg π e) = π (zf e)) :
    invoke L0 (State.ren π σ) p (π o) (args.map (Val.ren π)) (wren π w) zf' =
      Res.ren π (invoke L0 σ p o args w zf) := by
  cases hop : findOp σ.F o with
  | none =>
    have h' : findOp (State.ren π σ).F (π o) = none := by
      simp only [State.ren]; rw [findOp_ren hπ, hop]; rfl
    unfold invoke; rw [h', hop]; rfl
  | some code =>
    have hz' := hz code hop
    have h' : findOp (State.ren π σ).F (π o) = some (Code.ren π code) := by
      simp only [State.ren]; rw [findOp_ren hπ, hop]; rfl
    rw [invoke_core code p o args w zf σ hop, invoke_core _ p _ _ _ zf' _ h']
    have hA : (argIdents (args.map (Val.ren π)) (wren π w)).all (fun i => decide (i ∈ (State.ren π σ).alloc)) =
        (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) := allA_ren hπ args w σ.alloc
    rw [hA, show (State.ren π σ).F = σ.F.map (Fact.ren π) from rfl]
    rw [wellShaped_ren, tooBig_ren hπ hG, P0_ren,
      show (Code.ren π code).G = code.G.map (fun e => (e.1, Formula.ren π e.2)) from rfl,
      show (Code.ren π code).Rd = code.Rd.map π from rfl,
      firstFail_ren hπ code.G (progS_ren hπ σ.F code.Rd), litsI_ren hπ,
      zsOf_ren hπ code p args w zf zf' σ.F hz', admissible_ren hπ hG,
      HOf_ren hπ hG code p o args w zf zf' σ.F hz', IOf_ren hπ hG code p args w zf zf' σ.F hz',
      BOf_ren hπ hG code p o args w zf zf' σ.F hz', VOf_ren hπ hG code p o args w zf zf' σ.F hz',
      FpOf_ren hπ code p args w zf zf' σ.F hz', Zof_ren hπ code p args w zf zf' σ.F hz',
      outsOf_ren hπ code p args w zf zf' σ.F hz',
      show (State.ren π σ).alloc ++ (zsOf code p args w zf σ.F).map π =
        (σ.alloc ++ zsOf code p args w zf σ.F).map π by simp [State.ren], core9_ren]

/-- **MC-T2c (invocations), as stated in `Equivariance.lean`: proved.** -/
theorem coreEquivariant : CoreEquivariant := by
  intro π hP σ p o args w zf zf' hzf
  have h := invoke_ren hP.1 hP.2.2 σ p o args w zf zf' (fun _ _ e _ => hzf e)
  unfold wren at h
  rw [h]
  exact ResEquiv.refl _

end Quintessence.C43
