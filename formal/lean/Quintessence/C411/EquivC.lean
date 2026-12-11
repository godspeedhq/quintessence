import Quintessence.C411.Dep
import Quintessence.C43.EquivMint
import Quintessence.C410.Congr

/-!
# F-024: MC-T2c for invocations over the corrected logic `L0C` (exact renaming equivariance)

Status: **Machine-checked.** Mechanical copy of `C43/EquivInvoke.lean` over `Dep`'s `L0C` step
functions (`Dep.Tof`, `Dep.FpOf`, …), with `evalC_ren`/`evalQC_ren` (exact list forms, from
`EvalC.lean`'s `evalDC_inv`) for `eval_ren`/`evalQ_ren`. Main result: `Dep.invoke_renC`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C411.Dep

open Quintessence.C43 hiding BOf DepHyp DepHyp0 FpOf HOf IOf P0of P1of Rd_sub_dep Tof VOf Zof admissible_seteq
  delOf delta_head delta_user depOf dmOf dpOf insOf invoke_core invoke_setext live_seteq meetsW meetsW_of_touch
  mem_dmOf mem_dpOf mintLookup_Z opOf_congr outcome_dependence outcome_dependence0 outsOf progS_seteq
  rows_seteq_of scope_sub_dep zsOf
open Quintessence.C48

@[simp] theorem L0C_eval_eq : L0C.eval = evalC := rfl
@[simp] theorem L0C_cost_eq : L0C.cost = cost := rfl
@[simp] theorem L0C_evalQ_eq : L0C.evalQ = evalQC := rfl

section Exact
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

/-- **Exact `L0C` query equivariance** (list equality). -/
theorem evalQC_ren {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (q : Query) (P : Params) :
    evalQC (Query.ren π q) S' (renP π P) = renLL π (evalQC q S P) := by
  have hd := dom_ren hπ hS q.φ q.out P
  have hSR : SRel π q.φ.refs S S' := fun r _ => by rw [hS r]; exact SetEq.refl _
  have hn : numBound ((dom q.φ q.out S P).map (Val.ren π)) (Formula.ren π q.φ) =
      numBound (dom q.φ q.out S P) q.φ := by
    simp [numBound]
  unfold evalQC
  simp only [Query.ren, hd, hn, tuples_ren]
  apply evalQ_shape hπ (PRel.renP hπ P)
  · intro a
    have := Quintessence.C411.evalDC_inv hπ (List.Perm.refl ((dom q.φ q.out S P).map (Val.ren π)))
      (numBound (dom q.φ q.out S P) q.φ) (PRel.renP hπ P) q.φ hSR
      (bindL env0 (q.xs.map Prod.fst) a) ρ0 ρ0 (RRel.ρ0 hπ)
    rw [← bindL_ren, env0_ren] at this; exact this
  · intro a
    have := evalTs_inv hπ (PRel.renP hπ P) (bindL env0 (q.xs.map Prod.fst) a) q.out
    rw [← bindL_ren, env0_ren] at this; exact this

theorem evalC_ren {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (φ : Formula) (P : Params) :
    evalC (Formula.ren π φ) S' (renP π P) = evalC φ S P ∧ cost (Formula.ren π φ) S' (renP π P) = cost φ S P :=
  ⟨Quintessence.C411.evalC_generic hπ φ (fun r _ => hS r) P, (eval_ren hπ hS φ P).2⟩

end Exact

section Steps
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ
include hG
omit hπ hG in
theorem P0_renC (p : Nat) (args : List Val) (w : List (Nat × List Val)) :
    P0of p (args.map (Val.ren π)) (wren π w) = renP π (P0of p args w) := rfl

omit hG in
theorem firstFail_renC (G : List (Str × Formula)) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r))
    (P : Params) :
    firstFail L0C (G.map (fun e => (e.1, Formula.ren π e.2))) S' (renP π P) = firstFail L0C G S P := by
  unfold firstFail
  rw [List.findSome?_map]
  congr 1; funext e
  show (if L0C.eval (Formula.ren π e.2) S' (renP π P) then none else some e.1) =
    (if L0C.eval e.2 S P then none else some e.1)
  rw [L0C_eval_eq, (evalC_ren hπ hS e.2 P).1]

omit hG in
theorem mintReqs_renC (N : List Query) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (P : Params) :
    mintReqs L0C (N.map (Query.ren π)) S' (renP π P) = (mintReqs L0C N S P).map (Tg π) := by
  unfold mintReqs
  have : ((N.map (Query.ren π)).zipIdx.map fun e => (L0C.evalQ e.1 S' (renP π P)).map fun t => (e.2, t)) =
      (N.zipIdx.map fun e => (L0C.evalQ e.1 S P).map fun t => (e.2, t)).map (List.map (Tg π)) := by
    rw [List.zipIdx_map, List.map_map, List.map_map]
    apply List.map_congr_left; intro e _
    simp [evalQC_ren hπ hS, renLL, Tg, List.map_map, Function.comp_def]
  rw [this, ← List.map_flatten, dedup_map (Tg_inj hπ)]

omit hG in
theorem Tof_renC (code : Code Formula Query) (p : Nat) (args : List Val) (w : List (Nat × List Val))
    (F : List FactL) :
    Tof (Code.ren π code) p (args.map (Val.ren π)) (wren π w) (F.map (Fact.ren π)) =
      (Tof code p args w F).map (Tg π) := by
  unfold Tof
  rw [P0_renC]
  exact mintReqs_renC hπ code.N (progS_ren hπ F code.Rd) _

end Steps

section Steps2
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
  (code : Code Formula Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf zf' : Nat × List Val → Nat) (F : List FactL)
  (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e))
include hπ

theorem Zof_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    Zof (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (Zof code p args w zf F).map (Zg π) := by
  unfold Zof
  rw [Tof_renC hπ, List.map_map, List.map_map]
  apply List.map_congr_left; intro e he
  have := hz e he
  simp only [Tg] at this
  simp only [Function.comp, Zg, Tg, this]

theorem zsOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    zsOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (zsOf code p args w zf F).map π := by
  unfold zsOf; rw [Zof_renC hπ code p args w zf zf' F hz]; simp [List.map_map, Zg, Function.comp_def]

theorem P1of_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    P1of (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      renP π (P1of code p args w zf F) := by
  unfold P1of; rw [Zof_renC hπ code p args w zf zf' F hz]; rfl

omit code p o args w zf zf' F in
include hG in
theorem admissible_renC (σ : StL) (ls zs : List Nat) :
    admissible L0C (State.ren π σ) (ls.map π) (zs.map π) = admissible L0C σ ls zs := by
  rw [Quintessence.C410.admissible_shape Quintessence.C410.sameShape_L0C]
  exact admissible_ren hπ hG σ ls zs

omit p o args w zf zf' F in
theorem deltaFacts_renC (E : List (Nat × Query)) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r))
    (P : Params) :
    deltaFacts L0C (Code.ren π code) (E.map (fun e => (π e.1, Query.ren π e.2))) S' (renP π P) =
      (deltaFacts L0C code E S P).map (Fact.ren π) := by
  unfold deltaFacts
  rw [filter_map_comm (p := fun e => decide (e.1 ∈ code.W) && decide (e.1 ∈ code.Rd)) (fun e => by
    simp only [Code.ren, mem_mapπ_iff hπ])]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext e
  simp [evalQC_ren hπ hS, renLL, Fact.ren, List.map_map, Function.comp_def]

theorem delOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    delOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (delOf code p args w zf F).map (Fact.ren π) := by
  unfold delOf
  rw [P1of_renC hπ code p args w zf zf' F hz]
  exact deltaFacts_renC hπ code code.Dl (progS_ren hπ F code.Rd) _

theorem insOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    insOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (insOf code p args w zf F).map (Fact.ren π) := by
  unfold insOf
  rw [P1of_renC hπ code p args w zf zf' F hz]
  exact deltaFacts_renC hπ code code.In (progS_ren hπ F code.Rd) _

omit code p o args w zf zf' F in
theorem applyΔ_renC (F del ins : List FactL) :
    applyΔ (F.map (Fact.ren π)) (del.map (Fact.ren π)) (ins.map (Fact.ren π)) = (applyΔ F del ins).map (Fact.ren π) := by
  unfold applyΔ
  rw [List.map_append]
  congr 1
  · exact filter_map_comm (p := fun f => decide (f ∉ del) || decide (f ∈ ins))
      (fun f => by simp only [mem_ren_iff hπ]) F
  · rw [filter_map_comm (p := fun f => decide (f ∉ F)) (fun f => by simp only [mem_ren_iff hπ]),
      dedup_map (Fact.ren_inj hπ)]

theorem FpOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    FpOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (FpOf code p args w zf F).map (Fact.ren π) := by
  unfold FpOf
  rw [delOf_renC hπ code p args w zf zf' F hz, insOf_renC hπ code p args w zf zf' F hz, applyΔ_renC hπ]

theorem dmOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    dmOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (dmOf code p args w zf F).map (Fact.ren π) := by
  unfold dmOf
  rw [FpOf_renC hπ code p args w zf zf' F hz]
  exact filter_map_comm (p := fun f => decide (f ∉ FpOf code p args w zf F)) (fun f => by simp only [mem_ren_iff hπ]) F

theorem dpOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    dpOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (dpOf code p args w zf F).map (Fact.ren π) := by
  unfold dpOf
  rw [FpOf_renC hπ code p args w zf zf' F hz]
  exact filter_map_comm (p := fun f => decide (f ∉ F)) (fun f => by simp only [mem_ren_iff hπ]) _

include hG

theorem HOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    HOf (Code.ren π code) p (π o) (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (HOf code p o args w zf F).map π := by
  unfold HOf
  rw [dmOf_renC hπ code p args w zf zf' F hz, dpOf_renC hπ code p args w zf zf' F hz, ← List.map_append,
    List.map_map]
  have : (Fact.head ∘ Fact.ren π) = π ∘ Fact.head := by funext f; exact Fact.head_ren hG f
  rw [this, ← List.map_map, filter_map_comm (p := fun h => !sealedBy F h o) (fun h => by
    simp only [sealedBy_ren hπ]), dedup_map hπ]

theorem IOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    IOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (IOf code p args w zf F).map π := by
  unfold IOf
  rw [dpOf_renC hπ code p args w zf zf' F hz, zsOf_renC hπ code p args w zf zf' F hz, List.flatMap_map]
  simp only [vals_ren hπ]
  rw [← List.map_flatMap, show (Code.ren π code).Rd = code.Rd.map π from rfl, liveRd_ren hπ hG,
    filter_map_comm (p := fun i => decide (i ∉ liveRd code.Rd F) && decide (i ∉ zsOf code p args w zf F))
      (fun i => by simp only [mem_mapπ_iff hπ]), dedup_map hπ]

omit code p o args w zf zf' F in
theorem scope_renC (κ : Formula) : scope L0C (Formula.ren π κ) = (scope L0C κ).map π := by
  rw [Quintessence.C410.scope_L0C]
  exact scope_ren hπ hG κ

omit code p o args w zf zf' F in
theorem touches_renC (sc : List Nat) (Δ : List FactL) :
    touches (sc.map π) (Δ.map (Fact.ren π)) = touches sc Δ := by
  unfold touches; rw [List.any_map]; congr 1; funext f
  simp only [Function.comp_apply, Fact.head_ren hG, mem_mapπ_iff hπ]

omit code p o args w zf zf' F in
theorem trig_renC (F dm dp : List FactL) :
    trig L0C (F.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) = (trig L0C F dm dp).map (Gg π) := by
  unfold trig
  rw [List.filterMap_map, List.map_filterMap]
  congr 1; funext f
  cases f with
  | guard c q g κ =>
    simp only [Function.comp_apply, Fact.ren]
    rw [scope_renC hπ hG, ← List.map_append, touches_renC hπ hG]
    cases touches (scope L0C κ) (dm ++ dp) <;> rfl
  | _ => rfl

omit code p o args w zf zf' F in
theorem deltaC_renC (sc : List Nat) (dm dp : List FactL) :
    deltaC (sc.map π) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) = deltaC sc dm dp := by
  unfold deltaC
  rw [← List.map_append, filter_map_comm (p := fun f => decide (f.head ∈ sc)) (fun f => by
    simp only [Fact.head_ren hG, mem_mapπ_iff hπ]), dedup_map (Fact.ren_inj hπ), List.length_map]

omit code p o args w zf zf' F in
theorem budgetHit_renC (F F' dm dp : List FactL) (p o g : Nat) (κ : Formula) :
    budgetHit L0C (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o)
      (π g) (Formula.ren π κ) = budgetHit L0C F F' dm dp p o g κ := by
  unfold budgetHit
  rw [scope_renC hπ hG, deltaC_renC hπ hG, fuel_ren hπ,
    show conParams p (π o) = renP π (conParams p o) from rfl, L0C_cost_eq,
    (evalC_ren hπ (conS_ren hπ F F' dm dp) κ _).2]
  congr 1
  exact decide_eq_decide.2 (not_congr (self_ren hG hπ g))

omit code p o args w zf zf' F in
theorem violHit_renC (F F' dm dp : List FactL) (p o g : Nat) (κ : Formula) :
    violHit L0C (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o)
      (π g) (Formula.ren π κ) = violHit L0C F F' dm dp p o g κ := by
  unfold violHit
  rw [budgetHit_renC hπ hG, show conParams p (π o) = renP π (conParams p o) from rfl, L0C_eval_eq,
    (evalC_ren hπ (conS_ren hπ F F' dm dp) κ _).1]

omit code p o args w zf zf' F in
theorem vetoB_renC (F F' dm dp : List FactL) (p o : Nat) :
    vetoB L0C (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o) =
      (vetoB L0C F F' dm dp p o).map π := by
  unfold vetoB
  rw [trig_renC hπ hG, filter_map_comm (p := fun e => budgetHit L0C F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact budgetHit_renC hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

omit code p o args w zf zf' F in
theorem vetoV_renC (F F' dm dp : List FactL) (p o : Nat) :
    vetoV L0C (F.map (Fact.ren π)) (F'.map (Fact.ren π)) (dm.map (Fact.ren π)) (dp.map (Fact.ren π)) p (π o) =
      (vetoV L0C F F' dm dp p o).map π := by
  unfold vetoV
  rw [trig_renC hπ hG, filter_map_comm (p := fun e => violHit L0C F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact violHit_renC hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

theorem BOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    BOf (Code.ren π code) p (π o) (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (BOf code p o args w zf F).map π := by
  unfold BOf
  rw [FpOf_renC hπ code p args w zf zf' F hz, dmOf_renC hπ code p args w zf zf' F hz,
    dpOf_renC hπ code p args w zf zf' F hz, vetoB_renC hπ hG]

theorem VOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    VOf (Code.ren π code) p (π o) (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (VOf code p o args w zf F).map π := by
  unfold VOf
  rw [FpOf_renC hπ code p args w zf zf' F hz, dmOf_renC hπ code p args w zf zf' F hz,
    dpOf_renC hπ code p args w zf zf' F hz, vetoV_renC hπ hG]

omit hG in
theorem outsOf_renC (hz : ∀ e ∈ Tof code p args w F, zf' (Tg π e) = π (zf e)) :
    outsOf (Code.ren π code) p (args.map (Val.ren π)) (wren π w) zf' (F.map (Fact.ren π)) =
      (outsOf code p args w zf F).map (renLL π) := by
  unfold outsOf
  rw [FpOf_renC hπ code p args w zf zf' F hz, P1of_renC hπ code p args w zf zf' F hz]
  simp only [Code.ren, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro q _
  exact evalQC_ren hπ (progS_ren hπ _ code.Rd) q _

end Steps2


/-- **MC-T2c for invocations, exact form.** For an injective π fixing `Gen`, the
invocation renamed by π at π·σ, with a choice `zf′` that agrees with `π ∘ zf`
on the renamed mint requests, returns exactly π applied to the original result. -/
theorem invoke_renC {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (σ : StL) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hz : ∀ code, findOp σ.F o = some code → ∀ e ∈ Tof code p args w σ.F, zf' (Tg π e) = π (zf e)) :
    invoke L0C (State.ren π σ) p (π o) (args.map (Val.ren π)) (wren π w) zf' =
      Res.ren π (invoke L0C σ p o args w zf) := by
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
    rw [wellShaped_ren, tooBig_ren hπ hG, P0_renC,
      show (Code.ren π code).G = code.G.map (fun e => (e.1, Formula.ren π e.2)) from rfl,
      show (Code.ren π code).Rd = code.Rd.map π from rfl,
      firstFail_renC hπ code.G (progS_ren hπ σ.F code.Rd), litsI_ren hπ,
      zsOf_renC hπ code p args w zf zf' σ.F hz', admissible_renC hπ hG,
      HOf_renC hπ hG code p o args w zf zf' σ.F hz', IOf_renC hπ hG code p args w zf zf' σ.F hz',
      BOf_renC hπ hG code p o args w zf zf' σ.F hz', VOf_renC hπ hG code p o args w zf zf' σ.F hz',
      FpOf_renC hπ code p args w zf zf' σ.F hz', Zof_renC hπ code p args w zf zf' σ.F hz',
      outsOf_renC hπ code p args w zf zf' σ.F hz',
      show (State.ren π σ).alloc ++ (zsOf code p args w zf σ.F).map π =
        (σ.alloc ++ zsOf code p args w zf σ.F).map π by simp [State.ren], core9_ren]


end Quintessence.C411.Dep
