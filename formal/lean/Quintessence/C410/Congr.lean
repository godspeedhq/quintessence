import Quintessence.C49.MachineL
import Quintessence.C48.TCTransfer

/-!
# C-4.10 transfer, part 1: `invoke` and `metaCommit` congruence between `L0` and `L0C` (F-023)

Status: **Machine-checked.**

`L0C` is `L0` with `eval`/`evalQ` replaced (`{ L0 with eval := evalC, evalQ := evalQC }`);
every other field (`cost`, `refs`, `idents`, `outSorts`, `cvocab`, …) is `L0`'s. So:

* `applyOps_L0C`: FS-6's operation pass is logic-independent between the two (`rfl`).
* `metaCommit_congr`: a meta-commit has the same result under `L0C` and `L0` as soon as
  every guard **newly installed by the batch** has the same verdict (only `installFails`
  reads `eval`).
* `invoke_congr`: an invocation of `o` (with code `code`) has the same result under `L0C`
  and `L0` when (i) every code guard agrees on `Asig`-matching arguments (`AgreeF`),
  (ii) every code query agrees (`AgreeQ`), and (iii) every guard **in the state** whose
  scope meets `code.W` agrees (`AgreeF0`). Guards elsewhere — in particular other
  principals' guards over other relations, whose TC verdicts do change — are never read:
  step 9 evaluates only guards triggered by `Δ`, and `heads(Δ) ⊆ W`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C410

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C48

/-! ## Small list congruences -/

theorem findSome?_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.findSome?_cons, h a (List.mem_cons_self ..)]
    cases g a with
    | some _ => rfl
    | none => exact findSome?_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..),
      flatMap_congr' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem filter_congr' {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filter f = l.filter g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filter_cons, h a (List.mem_cons_self ..),
      filter_congr' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ## Logics with the same non-`eval` fields

`L0C` and `L0` differ only in `eval` and `evalQ`. Comparing `L0C` with `L0` by `rfl` makes the
elaborator unfold both evaluators (and diverge), so every "the same except `eval`" fact is
proved once for abstract logics, by destructuring. -/

/-- Two logics agree on every field except `eval` and `evalQ`. -/
def SameShape (L1 L2 : Logic Formula Query) : Prop :=
  L1.cost = L2.cost ∧ L1.refs = L2.refs ∧ L1.refsQ = L2.refsQ ∧ L1.idents = L2.idents ∧
  L1.identsQ = L2.identsQ ∧ L1.outSorts = L2.outSorts ∧ L1.arity = L2.arity ∧ L1.progOK = L2.progOK ∧
  L1.progOKQ = L2.progOKQ ∧ L1.cvocab = L2.cvocab ∧ L1.stateC = L2.stateC

theorem sameShape_L0C : SameShape L0C L0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem scope_L0C : scope L0C = scope L0 := by
  funext κ; unfold scope; rw [show L0C.refs = L0.refs from sameShape_L0C.2.1]

theorem applyOp_shape {L1 L2 : Logic Formula Query} (h : SameShape L1 L2) (p : Nat) (ws : WS Formula Query)
    (op : MetaOp Formula Query) : applyOp L1 p ws op = applyOp L2 p ws op := by
  obtain ⟨e1, c1, q1, r1, rq1, i1, iq1, o1, a1, p1, pq1, cv1, st1⟩ := L1
  obtain ⟨e2, c2, q2, r2, rq2, i2, iq2, o2, a2, p2, pq2, cv2, st2⟩ := L2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  cases op <;> rfl

theorem admissible_shape {L1 L2 : Logic Formula Query} (h : SameShape L1 L2) :
    admissible L1 = admissible L2 := by
  obtain ⟨e1, c1, q1, r1, rq1, i1, iq1, o1, a1, p1, pq1, cv1, st1⟩ := L1
  obtain ⟨e2, c2, q2, r2, rq2, i2, iq2, o2, a2, p2, pq2, cv2, st2⟩ := L2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

theorem vetoB_shape {L1 L2 : Logic Formula Query} (h : SameShape L1 L2) :
    @vetoB _ _ L1 _ _ = @vetoB _ _ L2 _ _ := by
  obtain ⟨e1, c1, q1, r1, rq1, i1, iq1, o1, a1, p1, pq1, cv1, st1⟩ := L1
  obtain ⟨e2, c2, q2, r2, rq2, i2, iq2, o2, a2, p2, pq2, cv2, st2⟩ := L2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

theorem budgetHit_shape {L1 L2 : Logic Formula Query} (h : SameShape L1 L2) :
    @budgetHit _ _ L1 _ _ = @budgetHit _ _ L2 _ _ := by
  obtain ⟨e1, c1, q1, r1, rq1, i1, iq1, o1, a1, p1, pq1, cv1, st1⟩ := L1
  obtain ⟨e2, c2, q2, r2, rq2, i2, iq2, o2, a2, p2, pq2, cv2, st2⟩ := L2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

theorem trig_shape {L1 L2 : Logic Formula Query} (h : SameShape L1 L2) : trig L1 = trig L2 := by
  obtain ⟨e1, c1, q1, r1, rq1, i1, iq1, o1, a1, p1, pq1, cv1, st1⟩ := L1
  obtain ⟨e2, c2, q2, r2, rq2, i2, iq2, o2, a2, p2, pq2, cv2, st2⟩ := L2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  rfl

/-! ## Meta-commits -/

theorem applyOps_L0C (p : Nat) : ∀ (ws : WS Formula Query) (ops : List (MetaOp Formula Query)) (i : Nat),
    applyOps L0C p ws ops i = applyOps L0 p ws ops i
  | ws, [], i => rfl
  | ws, op :: ops, i => by
    simp only [applyOps, applyOp_shape sameShape_L0C]
    cases applyOp L0 p ws op with
    | none => rfl
    | some ws' => exact applyOps_L0C p ws' ops (i + 1)

theorem installFails_congr {p : Nat} {ws : WS Formula Query}
    (h : ∀ e ∈ ws.newGuards, L0C.eval e.2.2 (idS ws.F) (metaParams p) = L0.eval e.2.2 (idS ws.F) (metaParams p)) :
    installFails L0C p ws = installFails L0 p ws := by
  unfold installFails
  congr 2
  exact filter_congr' (fun e he => by rw [h e he])

/-- **Meta-commit congruence.** -/
theorem metaCommit_congr {σ : St} {p : Nat} {ops : List (MetaOp Formula Query)}
    (h : ∀ ws, applyOps L0 p ⟨σ.F, σ.alloc, [], []⟩ ops 0 = .ok ws →
      ∀ e ∈ ws.newGuards, L0C.eval e.2.2 (idS ws.F) (metaParams p) = L0.eval e.2.2 (idS ws.F) (metaParams p)) :
    metaCommit L0C σ p ops = metaCommit L0 σ p ops := by
  unfold metaCommit
  rw [applyOps_L0C]
  cases hA : applyOps L0 p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
  | error i => simp only
  | ok ws => simp only [installFails_congr (h ws hA)]

/-- On `ok`, a meta-commit's result does not depend on the logic's `eval`: the `ok` of
`metaCommit L0C` is an `applyOps` success (shared with `L0`) with no failing new guard. -/
theorem metaCommit_ok_shape {L : Logic Formula Query} {σ σ' : St} {p : Nat} {ops : List (MetaOp Formula Query)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∃ ws, applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 = .ok ws ∧ σ' = ⟨ws.F, ws.alloc⟩ ∧
      M = ops.flatMap MetaOp.mints ∧ installFails L p ws = [] ∧ admissibleM σ.alloc ops = true := by
  unfold metaCommit at h
  by_cases hadm : admissibleM σ.alloc ops = true
  · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hA : applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
    | error i => rw [hA] at h; cases h
    | ok ws =>
      rw [hA] at h
      simp only at h
      by_cases hI : installFails L p ws = []
      · simp only [hI, ne_eq, not_true_eq_false, ↓reduceIte, MRes.ok.injEq] at h
        exact ⟨ws, rfl, h.1.symm, h.2.symm, hI, hadm⟩
      · simp only [hI, ne_eq, not_false_eq_true, ↓reduceIte] at h; cases h
  · simp only [Bool.not_eq_true] at hadm
    simp only [hadm, Bool.not_false, ↓reduceIte] at h; cases h

/-! ## Invocations -/

/-- Every fact a code's `Dl`/`In` produces has its head in `W`. -/
theorem deltaFacts_head {L : Logic Formula Query} {code : Code Formula Query} {E : List (Nat × Query)}
    {S : Struct} {P : Params} {f : FactL} (h : f ∈ deltaFacts L code E S P) : f.head ∈ code.W := by
  unfold deltaFacts at h
  obtain ⟨e, he, hf⟩ := List.mem_flatMap.1 h
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hf
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
  exact he.2.1

theorem mem_applyΔ' {F del ins : List FactL} {f : FactL} :
    f ∈ applyΔ F del ins ↔ (f ∈ F ∧ (f ∉ del ∨ f ∈ ins)) ∨ (f ∈ ins ∧ f ∉ F) := by
  simp only [applyΔ, List.mem_append, List.mem_filter, mem_dedup, Bool.or_eq_true, decide_eq_true_eq]

theorem dmdp_head {F del ins : List FactL} {W : List Nat} (hd : ∀ f ∈ del, f.head ∈ W)
    (hi : ∀ f ∈ ins, f.head ∈ W) {f : FactL}
    (h : f ∈ F.filter (fun f => decide (f ∉ applyΔ F del ins)) ++
      (applyΔ F del ins).filter (fun f => decide (f ∉ F))) : f.head ∈ W := by
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, mem_applyΔ'] at h
  rcases h with ⟨hf, hn⟩ | ⟨h1, h2⟩
  · by_cases hdl : f ∈ del
    · exact hd f hdl
    · exact absurd (Or.inl ⟨hf, Or.inl hdl⟩) hn
  · rcases h1 with ⟨hf, _⟩ | ⟨hin, _⟩
    · exact absurd hf h2
    · exact hi f hin

theorem vetoV_congr {F del ins : List FactL} {W : List Nat} (hd : ∀ f ∈ del, f.head ∈ W)
    (hi : ∀ f ∈ ins, f.head ∈ W) {p o : Nat}
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ F → (∃ x ∈ scope L0 κ, x ∈ W) → AgreeF0 κ) :
    vetoV L0C F (applyΔ F del ins) (F.filter (fun f => decide (f ∉ applyΔ F del ins)))
      ((applyΔ F del ins).filter (fun f => decide (f ∉ F))) p o =
    vetoV L0 F (applyΔ F del ins) (F.filter (fun f => decide (f ∉ applyΔ F del ins)))
      ((applyΔ F del ins).filter (fun f => decide (f ∉ F))) p o := by
  unfold vetoV
  rw [trig_shape sameShape_L0C]
  congr 2
  apply filter_congr'
  intro x hx
  obtain ⟨q, hm, ht⟩ := mem_trig.1 hx
  obtain ⟨f, hf, hfs⟩ := List.any_eq_true.1 ht
  have hfW := dmdp_head hd hi hf
  have hag := hT _ _ _ _ hm ⟨f.head, by simpa using hfs, hfW⟩
  unfold violHit
  rw [budgetHit_shape sameShape_L0C]
  congr 2
  exact hag _ _

theorem vetoV_congrD {F : List FactL} {code : Code Formula Query} {S1 S2 : Struct} {P1 P2 : Params} {p o : Nat}
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ F → (∃ x ∈ scope L0 κ, x ∈ code.W) → AgreeF0 κ) :
    vetoV L0C F (applyΔ F (deltaFacts L0 code code.Dl S1 P1) (deltaFacts L0 code code.In S2 P2))
      (F.filter (fun f => decide (f ∉ applyΔ F (deltaFacts L0 code code.Dl S1 P1) (deltaFacts L0 code code.In S2 P2))))
      ((applyΔ F (deltaFacts L0 code code.Dl S1 P1) (deltaFacts L0 code code.In S2 P2)).filter (fun f => decide (f ∉ F))) p o =
    vetoV L0 F (applyΔ F (deltaFacts L0 code code.Dl S1 P1) (deltaFacts L0 code code.In S2 P2))
      (F.filter (fun f => decide (f ∉ applyΔ F (deltaFacts L0 code code.Dl S1 P1) (deltaFacts L0 code code.In S2 P2))))
      ((applyΔ F (deltaFacts L0 code code.Dl S1 P1) (deltaFacts L0 code code.In S2 P2)).filter (fun f => decide (f ∉ F))) p o :=
  vetoV_congr (fun f hf => deltaFacts_head hf) (fun f hf => deltaFacts_head hf) hT

/-- **`invoke` congruence between `L0C` and `L0`.** -/
theorem invoke_congr {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (hG : ∀ e ∈ code.G, AgreeF code.Asig e.2)
    (hQ : ∀ q ∈ codeQueries code, AgreeQ q)
    (hT : ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → (∃ x ∈ scope L0 κ, x ∈ code.W) → AgreeF0 κ) :
    invoke L0C σ p o args w zf = invoke L0 σ p o args w zf := by
  have hN : ∀ q ∈ code.N, AgreeQ q := fun q hq => hQ q (by simp [codeQueries, hq])
  have hDl : ∀ e ∈ code.Dl, AgreeQ e.2 := fun e he => hQ e.2 (by
    simp only [codeQueries, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩)))
  have hIn : ∀ e ∈ code.In, AgreeQ e.2 := fun e he => hQ e.2 (by
    simp only [codeQueries, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨e, he, rfl⟩))
  have hOut : ∀ q ∈ code.Out, AgreeQ q := fun q hq => hQ q (by simp [codeQueries, hq])
  have hmr : ∀ S P, mintReqs L0C code.N S P = mintReqs L0 code.N S P := by
    intro S P; unfold mintReqs; congr 2
    apply List.map_congr_left; intro e he
    rw [show L0C.evalQ e.1 S P = L0.evalQ e.1 S P from hN e.1 (List.fst_mem_of_mem_zipIdx he) S P]
  have hdf : ∀ E : List (Nat × Query), (∀ e ∈ E, AgreeQ e.2) → ∀ S P,
      deltaFacts L0C code E S P = deltaFacts L0 code E S P := by
    intro E hE S P; unfold deltaFacts
    apply flatMap_congr'; intro e he
    rw [show L0C.evalQ e.2 S P = L0.evalQ e.2 S P from hE e (List.mem_filter.1 he).1 S P]
  have hout : ∀ S P, (code.Out.map fun q => L0C.evalQ q S P) = code.Out.map fun q => L0.evalQ q S P := by
    intro S P; apply List.map_congr_left; intro q hq; exact hOut q hq S P
  unfold invoke
  rw [hop]
  simp only []
  by_cases hw : wellShaped code args w = true
  · have hs : sortsMatch code.Asig args = true := by
      simp only [wellShaped, Bool.and_eq_true] at hw; exact hw.1
    have hff : ∀ S, firstFail L0C code.G S ⟨args, w, [], .prin p, none⟩ =
        firstFail L0 code.G S ⟨args, w, [], .prin p, none⟩ := by
      intro S; unfold firstFail; apply findSome?_congr; intro e he
      rw [show L0C.eval e.2 S _ = L0.eval e.2 S _ from hG e he S _ hs]
    simp only [hw, hff, hmr, hdf code.Dl hDl, hdf code.In hIn, hout,
      admissible_shape sameShape_L0C, vetoB_shape sameShape_L0C, vetoV_congrD hT]
  · simp only [Bool.not_eq_true] at hw
    simp only [hw, Bool.not_false, ↓reduceIte]

end Quintessence.C410
