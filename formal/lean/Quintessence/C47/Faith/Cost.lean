import Quintessence.C45Cost.Defs
import Quintessence.C43.Costs

/-!
# C-4.7 faithfulness lemmas, FS-12 (F-018)

Status: **Machine-checked.** One lemma per part-A row of
`foundations/candidates/C-4.7.md` §4.0 that carries `MATCH-PENDING-LEMMA` and names a
check on the cost model (rows C-12.3-BITS, C-12.6-*, C-12.7-TCR). The cost model is
`Quintessence.C45Cost` (F-016) over Model-C4.4's `invoke L0`, which Model-C4.5 does
not change. Each case lemma states the clause's charge for one stopping point of
FS-7 ("FS-7 runs its steps in order and stops at the first failing step").
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C47.Faith

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C45Cost

/-! ## FS-12.3 `|ρ|_bits` -/

/-- C-12.3-BITS: "`|ρ|_bits := 64·Σ_t (2 + Σ_{a ∈ ā_t} c(a))`, where `c(v) :=
cells₆₄(v)` for a value; `c(ret(t′, path)) := 2 + |path|`; `c(init(e)) := 1`;
`c(fresh(k)) := 1`". -/
theorem bitsRun_spec (ρ : SRun) :
    bitsRun ρ = 64 * (ρ.map (fun s => 2 + (s.args.map cArg).sum)).sum ∧
    (∀ v, cArg (.val v) = cellsV 64 v) ∧ (∀ t path, cArg (.ent (.ret t path)) = 2 + path.length) ∧
    (∀ e, cArg (.ent (.init e)) = 1) ∧ (∀ k, cArg (.ent (.fresh k)) = 1) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## FS-12.6 executed steps and host charges -/

/-- C-12.6-EXEC: "Step 5 evaluates guards in order, up to and including the first
false one": the guards evaluated are the leading true ones and then the first false
one, if any. -/
theorem execSteps_spec (S : Struct) (P : Params) : ∀ G : List (Str × Formula),
    guardsRun G S P =
      (G.takeWhile (fun e => eval e.2 S P)).map Prod.snd ++
        ((G.dropWhile (fun e => eval e.2 S P)).head?.map Prod.snd).toList
  | [] => rfl
  | (l, g) :: G => by
    simp only [guardsRun, List.takeWhile_cons, List.dropWhile_cons]
    by_cases h : eval g S P = true
    · simp only [h, ite_true, List.map_cons, List.cons_append]
      rw [execSteps_spec S P G]
    · simp [h]

/-- `cells_u` of a fact `h(v̄)` is `cells_u(v̄)` (FS-1.4); `arity(h(v̄)) = |v̄|`. -/
theorem cellsF_user (u h : Nat) (vs : List Val) : cellsF u (.user h vs) = cellsT u vs ∧
    arityF (.user h vs) = vs.length := ⟨rfl, rfl⟩

section Work
variable (u : Nat) (utv : Bool) (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf : Nat × List Val → Nat)

/-- C-12.6-WORK, step 1 fails (`unknown`): no step charge. -/
theorem workH_s1 (h : findOp σ.F o = none) : workH u utv σ p o args w zf = 0 := by
  unfold workH; rw [h]

/-- C-12.6-WORK, a step among 2–4 fails: "steps 2–4: `‖args‖_{w_H} + ‖w‖_{w_H} + |Rd|`
… made in full whenever step 2 is executed, whichever of steps 2–4 fails". -/
theorem workH_s24 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = true) :
    workH u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length := by
  unfold workH; rw [hc]; simp only []; rw [if_pos hf]

/-- C-12.6-WORK, step 5 fails: steps 2–4, plus "`E₀^{w_H}` of each guard evaluated". -/
theorem workH_s5 {code : Code Formula Query} {l : Str} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = some l) :
    workH u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((guardsRun code.G (progS σ.F code.Rd) (P0of p args w)).map
        (fun g => costU u g (progS σ.F code.Rd) (P0of p args w))).sum := by
  unfold workH; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]

/-- C-12.6-WORK, the step-6 stopping point (an inadmissible choice, not a core
result): steps 2–5 plus "`costQ^{w_H}` of each invention query, plus `|Z|`". -/
theorem workH_s6 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (h6 : (!admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F)) = true) :
    workH u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((guardsRun code.G (progS σ.F code.Rd) (P0of p args w)).map
        (fun g => costU u g (progS σ.F code.Rd) (P0of p args w))).sum +
      ((code.N.map (fun q => costQU u q (progS σ.F code.Rd) (P0of p args w))).sum +
        (Zof code p args w zf σ.F).length) := by
  unfold workH; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]; simp only []
  rw [if_pos h6]

/-- C-12.6-WORK, step 7 (`sealed`) or step 8 (`dead`) fails: steps 2–6 plus
"`costQ^{w_H}` of each delta query used, plus `Σ_{f ∈ Δ} cells_{w_H}(f)`". -/
theorem workH_s7 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (h6 : (!admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F)) = false)
    (h78 : HOf code p o args w zf σ.F ≠ [] ∨ IOf code p args w zf σ.F ≠ []) :
    workH u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((guardsRun code.G (progS σ.F code.Rd) (P0of p args w)).map
        (fun g => costU u g (progS σ.F code.Rd) (P0of p args w))).sum +
      ((code.N.map (fun q => costQU u q (progS σ.F code.Rd) (P0of p args w))).sum +
        (Zof code p args w zf σ.F).length) +
      (((usedE code code.Dl ++ usedE code code.In).map
          (fun e => costQU u e.2 (progS σ.F code.Rd) (P1of code p args w zf σ.F))).sum +
        ((deltaOf σ p args w zf code).map (cellsF u)).sum) := by
  unfold workH; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]; simp only []
  rw [if_neg (by simp [h6])]
  rcases h78 with hH | hI
  · rw [if_pos hH]
  · by_cases hH : HOf code p o args w zf σ.F ≠ []
    · rw [if_pos hH]
    · rw [if_neg hH, if_pos hI]

/-- C-12.6-WORK, step 9 fails (`veto`): steps 2–7 plus "`E₀^{w_H}` of each member of
`𝒢`, except members under grants when `ν = up-to-veto`". -/
theorem workH_s9 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (h6 : (!admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F)) = false)
    (hH : HOf code p o args w zf σ.F = []) (hI : IOf code p args w zf σ.F = [])
    (h9 : BOf code p o args w zf σ.F ≠ [] ∨ VOf code p o args w zf σ.F ≠ []) :
    workH u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((guardsRun code.G (progS σ.F code.Rd) (P0of p args w)).map
        (fun g => costU u g (progS σ.F code.Rd) (P0of p args w))).sum +
      ((code.N.map (fun q => costQU u q (progS σ.F code.Rd) (P0of p args w))).sum +
        (Zof code p args w zf σ.F).length) +
      (((usedE code code.Dl ++ usedE code code.In).map
          (fun e => costQU u e.2 (progS σ.F code.Rd) (P1of code p args w zf σ.F))).sum +
        ((deltaOf σ p args w zf code).map (cellsF u)).sum) +
      (((trig L0 σ.F (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)).filter
          (fun e => !utv || decide (e.2.1 = SELF))).map
        (fun e => costU u e.2.2 (conS σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F)
          (dpOf code p args w zf σ.F)) (conParams p o))).sum := by
  unfold workH; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]; simp only []
  rw [if_neg (by simp [h6]), if_neg (by simp [hH]), if_neg (by simp [hI]), if_pos h9]

/-- C-12.6-WORK, success: steps 2–9 plus, "on success only: `costQ^{w_H}` of each
output query, plus `Σ_{f ∈ Δ} 2^{arity(f)}`". -/
theorem workH_s10 {code : Code Formula Query} (hc : findOp σ.F o = some code)
    (hf : (!wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc))) = false)
    (h5 : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (h6 : (!admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F)) = false)
    (hH : HOf code p o args w zf σ.F = []) (hI : IOf code p args w zf σ.F = [])
    (hB : BOf code p o args w zf σ.F = []) (hV : VOf code p o args w zf σ.F = []) :
    workH u utv σ p o args w zf = cellsT u args + wCellsU u w + (dedup code.Rd).length +
      ((guardsRun code.G (progS σ.F code.Rd) (P0of p args w)).map
        (fun g => costU u g (progS σ.F code.Rd) (P0of p args w))).sum +
      ((code.N.map (fun q => costQU u q (progS σ.F code.Rd) (P0of p args w))).sum +
        (Zof code p args w zf σ.F).length) +
      (((usedE code code.Dl ++ usedE code code.In).map
          (fun e => costQU u e.2 (progS σ.F code.Rd) (P1of code p args w zf σ.F))).sum +
        ((deltaOf σ p args w zf code).map (cellsF u)).sum) +
      (((trig L0 σ.F (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)).filter
          (fun e => !utv || decide (e.2.1 = SELF))).map
        (fun e => costU u e.2.2 (conS σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F)
          (dpOf code p args w zf σ.F)) (conParams p o))).sum +
      ((code.Out.map (fun q => costQU u q (progS (FpOf code p args w zf σ.F) code.Rd)
          (P1of code p args w zf σ.F))).sum +
        ((deltaOf σ p args w zf code).map (fun f => 2 ^ arityF f)).sum) := by
  unfold workH; rw [hc]; simp only [hf, Bool.false_eq_true, ite_false]; rw [h5]; simp only []
  rw [if_neg (by simp [h6]), if_neg (by simp [hH]), if_neg (by simp [hI]),
    if_neg (by simp [hB, hV])]

/-- C-12.6-WBITS: "`wbits_H(t) := Σ_{f ∈ Δ⁺} cells_{w_H}(f) + Σ_{f ∈ Δ} 2^{arity(f)} + |Z|`
on success, and `0` on failure" (`Δ⁺`, `Δ` as sets). -/
theorem wbitsH_spec :
    (∀ code σ' Z outs, findOp σ.F o = some code → invoke L0 σ p o args w zf = .ok σ' Z outs →
      wbitsH u σ p o args w zf =
        ((dedup (dpOf code p args w zf σ.F)).map (cellsF u)).sum +
          ((deltaOf σ p args w zf code).map (fun f => 2 ^ arityF f)).sum + Z.length) ∧
    ((∀ σ' Z outs, invoke L0 σ p o args w zf ≠ .ok σ' Z outs) → wbitsH u σ p o args w zf = 0) := by
  refine ⟨fun code σ' Z outs hc hok => ?_, fun hfail => ?_⟩
  · unfold wbitsH; rw [hc]; simp only []; rw [hok]
  · unfold wbitsH
    split
    · rfl
    · split
      · rename_i hr; exact absurd hr (hfail _ _ _)
      · rfl

/-- C-12.6-WIT: "`wit_H(t) := Σ_{(j, t̄) ∈ w} cells_{w_H}(t̄)`" (the witness a set). -/
theorem witH_spec : witH u w = ((dedup w).map (fun e => cellsT u e.2)).sum := rfl

end Work

/-- C-12.6-SPACE: "`space_H(t) := Σ_{f ∈ F_t|V_K} (cells_{w_H}(f) + 2^{arity(f)})`",
`F_t|V_K` the user facts of `F_t` with head in `V_K`, as a set. `F_t` is the fact set
after the event (the caller passes the post-state on success and the unchanged state
otherwise, C45Cost `KMap.lean`). -/
theorem spaceH_spec (u : Nat) (VK : List Nat) (F : List FactL) :
    spaceH u VK F = ((dedup (F.filter (fun f => f.isUser && decide (f.head ∈ VK)))).map
      (fun f => cellsF u f + 2 ^ arityF f)).sum := rfl

/-- C-12.6-OBS: "`obs_H(q, t) := costQ^{w_H}(Q_q) +` the charge of `dec_q`" (by `rfl`). -/
theorem obsH_spec (u : Nat) (q : Query) (d : Dec) (S : Struct) (P : Params) :
    obsH u q d S P = costQU u q S P + d.charge u (.rel (evalQ q S P)) := rfl

/-! ## FS-12.7 row (TC), steps 1 and 2 -/

/-- C-12.7-TCR, step 1: "enumerate `U₁ := U_φ(b) \ (x̄ ∪ ȳ)`, giving
`Σ_{a₁ ∈ Enum(U₁)} (…)`"; step 2 is the inner sum over `Enum(U_s ∪ U_t)`. -/
theorem costE_TC_step1 (u : Nat) (D : List Val) (N : Nat) (S : Struct) (P : Params)
    (xs ys : List (Nat × Srt)) (φ : Formula) (ss ts : List Term) (Γ : SCtx)
    (ρ : Nat → List (List Val)) (env : Nat → Val) :
    costE u D N S P (.tc xs ys φ ss ts) Γ env ρ =
      sumL (enumE D N Γ (unboundV Γ env (φ.fv.filter
          (fun y => !decide (y ∈ xs.map Prod.fst ∨ y ∈ ys.map Prod.fst)))) env)
        (fun e1 => sumL (enumE D N Γ (unboundV Γ e1 (tcU e1 ss ts)) e1)
          (fun e2 => tcStep3 u D N S P xs ys φ ss ts Γ ρ e2)) := rfl

/-- C-12.7-TCR, step 2: "let `U_s := ∅` if `s̄` is ground or free under `b₁`, and
otherwise the unbound variables of `s̄`. Define `U_t` the same way for `t̄`"; "free"
is FS-12.7's: every component a variable, pairwise distinct, none in `B`, none in `t̄`. -/
theorem costE_TC_step2 (e1 : Nat → Val) (ss ts : List Term) :
    tcU e1 ss ts =
      (if ss.all (groundT e1) || tcFree e1 ss ts then [] else Terms.vars ss) ++
      (if ts.all (groundT e1) || tcFree e1 ts ss then [] else Terms.vars ts) ∧
    (tcFree e1 ss ts = true ↔ (∀ t ∈ ss, ∃ x, t = .var x ∧ (e1 x).isBot = true) ∧
      (Terms.vars ss).Nodup ∧ ∀ y ∈ Terms.vars ss, y ∉ Terms.vars ts) := by
  refine ⟨rfl, ?_⟩
  simp only [tcFree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not]
  rw [and_assoc]
  apply and_congr _ Iff.rfl
  apply forall_congr'; intro t; apply imp_congr_right; intro _
  cases t <;> simp [isBare, groundT, Term.vars]

end Quintessence.C47.Faith
