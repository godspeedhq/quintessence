import Quintessence.C5.Run

/-!
# RC-25: syntactic predicates through lets, and M10-3's `safe` reading for L₅ (domain sentences included)

Status: **Machine-checked** (phase 9). Spec: `foundations/candidates/C-5.4.md` FS-3/FS-4.5 ("every
syntactic predicate over formulas (`refs`, `heads`, TC-free, safe, state constraint, `consts`,
argument context) recurses into `φ`, `u`, `k` and `ψ` of every aggregate let" [Def; RC-25]) and
§3.3 RC-25 (amended by C-5.2 R13 N-10: "M10-3's `safe` reading, extended to the domain sentences
`δ_o` that A2 to A4 now quantify over"). C-4.12 names: `C48.tcFree`, `C48.safe`,
`C48.evalDC_eq_of_safe`, `C412.M103.*_inv_safe`.

* **Transfer through lets** (`let_transfer5`, `letCat_transfer5`): for `[y := Σ_{x̄}[u : φ]] ψ` and
  `[y := CAT_{x̄;k}[u : φ]] ψ`, each of `refs`, `consts`, `args`, `argRels`, `mints`, `wits`,
  `usesPrin`, `usesInvk`, the state-constraint test `stateC`, `idents`, `tcFree5` and `safe5` is
  computed from its value on `u` (and `k`), `φ` and `ψ` — the let is transparent to every
  predicate (concatenation, `||` or `&&`).
* `Formula.tcFree5`, `Formula.safe5`: C48's `tcFree`/`safe` extended through lets. A let variable
  is **not** a safe TC start: its value is computed and need not lie in the local domain `D`
  (C-5.4 Δ9, "computed values never enter the local domain"); `safe5` removes `y` from the context.
* **M10-3 on L₅** (`evalD_eq_of_safe5`, `eval_eq_of_safe5`, `eval_eq_of_tcFree5`): L₅'s evaluator
  reads TC with the corrected clause (`C48.tcReachC`; C-4.12's M8-1/M10-3 reading). `evalDU5` is
  the same evaluator with the uncorrected clause (`C43.tcReach`). On `safe5` formulas the two
  agree, through lets. So a `safe` sentence — every domain sentence `δ_o` that is `safe` in
  particular — has the same verdict under both readings, as C-4.12's M10-3 bridge requires.
  On C-5's machine only the corrected reading is used (A2 to A4 read `δ_o` with `L5`'s `eval`),
  so M10-3 holds there by definition; the theorem is the bridge for transfers of C-4.12 results.
* Domain sentences of the model: `WF_Seq` (`Run.wfSeq`) and E-7's `δ7` are TC-free, hence safe,
  and their verdicts agree under both readings (`wfSeq_safe5`, `δ7_safe5`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL setR ifpLoop atomIn noBot sumI
  ltV SCtx setG setGL Γ0 env0 ρ0 tcReach)
open Quintessence.C48 (tcReachC tcReachC_eq)

/-! ## TC-free and safe, through lets -/

def Formula.tcFree5 : Formula → Bool
  | .tc .. => false
  | .neg φ => φ.tcFree5
  | .conj φ ψ => φ.tcFree5 && ψ.tcFree5
  | .disj φ ψ => φ.tcFree5 && ψ.tcFree5
  | .ex _ _ φ => φ.tcFree5
  | .all _ _ φ => φ.tcFree5
  | .ifp _ _ φ _ => φ.tcFree5
  | .count _ _ φ => φ.tcFree5
  | .sum _ _ _ φ => φ.tcFree5
  | .letSum _ _ _ φ ψ => φ.tcFree5 && ψ.tcFree5
  | .letCat _ _ _ _ φ ψ => φ.tcFree5 && ψ.tcFree5
  | _ => true

/-- A TC start term is safe at sort `s`: a variable bound (by a quantifier) at sort `s`, or `$j`
with `argS j = some s` (C48 `termOK`). -/
def termOK5 (argS : Nat → Option Srt) (Γ : SCtx) : Term → Srt → Bool
  | .var x, s => decide (Γ x = some s)
  | .arg j, s => decide (argS j = some s)
  | _, _ => false

def startOK5 (argS : Nat → Option Srt) (Γ : SCtx) : List (Nat × Srt) → List Term → Bool
  | [], [] => true
  | (_, s) :: xs, t :: ts => termOK5 argS Γ t s && startOK5 argS Γ xs ts
  | _, _ => false

/-- `Γ` with `y` unbound (a let variable: its value is computed, not drawn from `D`). -/
def unsetG (Γ : SCtx) (y : Nat) : SCtx := fun z => if z = y then none else Γ z

/-- **`safe`** (C48), recursing into both parts of every aggregate let. -/
def Formula.safe5 (argS : Nat → Option Srt) : SCtx → Formula → Bool
  | Γ, .neg φ => Formula.safe5 argS Γ φ
  | Γ, .conj φ ψ => Formula.safe5 argS Γ φ && Formula.safe5 argS Γ ψ
  | Γ, .disj φ ψ => Formula.safe5 argS Γ φ && Formula.safe5 argS Γ ψ
  | Γ, .ex x s φ => Formula.safe5 argS (setG Γ x s) φ
  | Γ, .all x s φ => Formula.safe5 argS (setG Γ x s) φ
  | Γ, .ifp _ xs φ _ => Formula.safe5 argS (setGL Γ xs) φ
  | Γ, .tc xs _ φ ss _ => φ.tcFree5 && startOK5 argS Γ xs ss
  | Γ, .count _ xs φ => Formula.safe5 argS (setGL Γ xs) φ
  | Γ, .sum _ xs _ φ => Formula.safe5 argS (setGL Γ xs) φ
  | Γ, .letSum y xs _ φ ψ => Formula.safe5 argS (setGL Γ xs) φ && Formula.safe5 argS (unsetG Γ y) ψ
  | Γ, .letCat y xs _ _ φ ψ => Formula.safe5 argS (setGL Γ xs) φ && Formula.safe5 argS (unsetG Γ y) ψ
  | _, _ => true

/-! ## Transfer through lets -/

/-- **RC-25, transfer through `Σ`-lets**: every syntactic predicate of `[y := Σ_{x̄}[u : φ]] ψ` is
computed from its values on `u`, `φ`, `ψ`. -/
theorem let_transfer5 (y : Nat) (xs : List (Nat × Srt)) (u : Term) (φ ψ : Formula)
    (argS : Nat → Option Srt) (Γ : SCtx) :
    let L := Formula.letSum y xs u φ ψ
    L.refs = φ.refs ++ ψ.refs ∧ L.consts = u.consts ++ φ.consts ++ ψ.consts ∧
    L.args = u.args ++ φ.args ++ ψ.args ∧ L.argRels = φ.argRels ++ ψ.argRels ∧
    L.mints = u.mints ++ φ.mints ++ ψ.mints ∧ L.wits = φ.wits ++ ψ.wits ∧
    L.usesPrin = (u.usesPrin || φ.usesPrin || ψ.usesPrin) ∧ L.usesInvk = (φ.usesInvk || ψ.usesInvk) ∧
    L.stateC = ((φ.refs ++ ψ.refs).all isPost && !(u.usesPrin || φ.usesPrin || ψ.usesPrin) &&
      !(φ.usesInvk || ψ.usesInvk)) ∧
    Formula.idents L = (φ.refs ++ ψ.refs).map Ref.head ++
      (u.consts ++ φ.consts ++ ψ.consts).filterMap Val.ident? ∧
    L.tcFree5 = (φ.tcFree5 && ψ.tcFree5) ∧
    L.safe5 argS Γ = (φ.safe5 argS (setGL Γ xs) && ψ.safe5 argS (unsetG Γ y)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **RC-25, transfer through `CAT`-lets.** -/
theorem letCat_transfer5 (y : Nat) (xs : List (Nat × Srt)) (k u : Term) (φ ψ : Formula)
    (argS : Nat → Option Srt) (Γ : SCtx) :
    let L := Formula.letCat y xs k u φ ψ
    L.refs = φ.refs ++ ψ.refs ∧ L.consts = k.consts ++ u.consts ++ φ.consts ++ ψ.consts ∧
    L.args = k.args ++ u.args ++ φ.args ++ ψ.args ∧ L.argRels = φ.argRels ++ ψ.argRels ∧
    L.mints = k.mints ++ u.mints ++ φ.mints ++ ψ.mints ∧ L.wits = φ.wits ++ ψ.wits ∧
    L.usesPrin = (k.usesPrin || u.usesPrin || φ.usesPrin || ψ.usesPrin) ∧
    L.usesInvk = (φ.usesInvk || ψ.usesInvk) ∧
    L.stateC = ((φ.refs ++ ψ.refs).all isPost && !(k.usesPrin || u.usesPrin || φ.usesPrin || ψ.usesPrin) &&
      !(φ.usesInvk || ψ.usesInvk)) ∧
    Formula.idents L = (φ.refs ++ ψ.refs).map Ref.head ++
      (k.consts ++ u.consts ++ φ.consts ++ ψ.consts).filterMap Val.ident? ∧
    L.tcFree5 = (φ.tcFree5 && ψ.tcFree5) ∧
    L.safe5 argS Γ = (φ.safe5 argS (setGL Γ xs) && ψ.safe5 argS (unsetG Γ y)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A let is a state constraint iff its parts are (state constraints recurse through lets). -/
theorem stateC_letSum5 (y : Nat) (xs : List (Nat × Srt)) (u : Term) (φ ψ : Formula) :
    (Formula.letSum y xs u φ ψ).stateC = true ↔
      ((φ.refs ++ ψ.refs).all isPost = true ∧ u.usesPrin = false ∧ φ.usesPrin = false ∧ ψ.usesPrin = false ∧
        φ.usesInvk = false ∧ ψ.usesInvk = false) := by
  simp only [Formula.stateC, Formula.refs, Formula.usesPrin, Formula.usesInvk, Bool.and_eq_true,
    Bool.not_eq_true', Bool.or_eq_false_iff, and_assoc]

/-! ## The uncorrected TC reading of L₅ (for M10-3) -/

section Unc
variable (H : Str → Str) (D : List Val) (N : Nat) (S : Struct) (P : Params)

/-- L₅'s evaluator with C43's **uncorrected** TC clause (`tcReach` in place of `tcReachC`); every
other clause is `evalD`'s. -/
def evalDU5 : Formula → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => atomIn (ts.map (evalT H P env)) (S r)
  | .wit j ts, env, _ => atomIn (ts.map (evalT H P env)) (witRel P j)
  | .xrel X ts, env, ρ => atomIn (ts.map (evalT H P env)) (ρ X)
  | .eq a b, env, _ =>
    !(evalT H P env a).isBot && !(evalT H P env b).isBot && decide (evalT H P env a = evalT H P env b)
  | .lt a b, env, _ => ltV (evalT H P env a) (evalT H P env b)
  | .invk o, _, _ => decide (P.invoked = some o)
  | .invkBot, _, _ => decide (P.invoked = none)
  | .neg φ, env, ρ => !evalDU5 φ env ρ
  | .conj φ ψ, env, ρ => evalDU5 φ env ρ && evalDU5 ψ env ρ
  | .disj φ ψ, env, ρ => evalDU5 φ env ρ || evalDU5 ψ env ρ
  | .ex x s φ, env, ρ => (domS D N s).any (fun v => evalDU5 φ (setE env x v) ρ)
  | .all x s φ, env, ρ => (domS D N s).all (fun v => evalDU5 φ (setE env x v) ρ)
  | .ifp X xs φ ts, env, ρ =>
    atomIn (ts.map (evalT H P env))
      (ifpLoop (tuples D N (xs.map Prod.snd))
        (fun R a => evalDU5 φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)))
  | .tc xs ys φ ss ts, env, ρ =>
    atomIn (ts.map (evalT H P env))
      (tcReach (tuples D N (xs.map Prod.snd))
        (fun a b => evalDU5 φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (ss.map (evalT H P env)))
  | .count t xs φ, env, ρ =>
    decide (evalT H P env t = .num ((tuples D N (xs.map Prod.snd)).countP
      (fun a => evalDU5 φ (bindL env (xs.map Prod.fst) a) ρ)))
  | .sum t xs u φ, env, ρ =>
    decide (evalT H P env t = .int (sumI ((tuples D N (xs.map Prod.snd)).map
      (fun a => if evalDU5 φ (bindL env (xs.map Prod.fst) a) ρ
        then (evalT H P (bindL env (xs.map Prod.fst) a) u).toInt else 0))))
  | .argRel i ts, env, _ => atomIn (ts.map (evalT H P env)) (argRel P i)
  | .letSum y xs u φ ψ, env, ρ =>
    evalDU5 ψ (setE env y (sumOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalDU5 φ (bindL env (xs.map Prod.fst) a) ρ))) ρ
  | .letCat y xs k u φ ψ, env, ρ =>
    evalDU5 ψ (setE env y (catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalDU5 φ (bindL env (xs.map Prod.fst) a) ρ))) ρ

/-- Uncorrected sentence satisfaction. -/
def evalU5 (φ : Formula) (S : Struct) (P : Params) : Bool :=
  let D := dom φ [] S P
  evalDU5 H D (numBound D φ) S P φ env0 ρ0

end Unc

/-! ## Agreement (M10-3 bridge) -/

section Agree
variable {H : Str → Str} {D : List Val} {N : Nat} {S : Struct} {P : Params}

theorem any_congr5 {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, h a List.mem_cons_self, any_congr5 (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem all_congr5 {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, h a List.mem_cons_self, all_congr5 (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sumOf_congr5 {cands : List (List Val)} {xs : List Nat} {env : Nat → Val} {u : Term}
    {f g : List Val → Bool} (h : ∀ a ∈ cands, f a = g a) :
    sumOf H P cands xs env u f = sumOf H P cands xs env u g := by
  unfold sumOf; rw [List.map_congr_left (fun a ha => by rw [h a ha])]

theorem catOf_congr5 {cands : List (List Val)} {xs : List Nat} {env : Nat → Val} {k u : Term}
    {f g : List Val → Bool} (h : ∀ a ∈ cands, f a = g a) :
    catOf H P cands xs env k u f = catOf H P cands xs env k u g := by
  unfold catOf; rw [List.filter_congr h]

theorem evalD_eq_of_tcFree5 : ∀ (φ : Formula), φ.tcFree5 = true → ∀ env ρ,
    evalD H D N S P φ env ρ = evalDU5 H D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel | wit | xrel | eq | lt | invk | invkBot | argRel => intro _ _ _; rfl
  | neg φ ih => intro h env ρ; simp only [evalD, evalDU5, ih h]
  | conj φ ψ ih1 ih2 =>
    intro h env ρ; simp only [Formula.tcFree5, Bool.and_eq_true] at h; simp only [evalD, evalDU5, ih1 h.1, ih2 h.2]
  | disj φ ψ ih1 ih2 =>
    intro h env ρ; simp only [Formula.tcFree5, Bool.and_eq_true] at h; simp only [evalD, evalDU5, ih1 h.1, ih2 h.2]
  | ex x s φ ih => intro h env ρ; simp only [evalD, evalDU5, ih h]
  | all x s φ ih => intro h env ρ; simp only [evalD, evalDU5, ih h]
  | ifp X xs φ ts ih => intro h env ρ; simp only [evalD, evalDU5, ih h]
  | tc => intro h; cases h
  | count t xs φ ih => intro h env ρ; simp only [evalD, evalDU5, ih h]
  | sum t xs u φ ih => intro h env ρ; simp only [evalD, evalDU5, ih h]
  | letSum y xs u φ ψ ih1 ih2 =>
    intro h env ρ; simp only [Formula.tcFree5, Bool.and_eq_true] at h; simp only [evalD, evalDU5, ih1 h.1, ih2 h.2]
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro h env ρ; simp only [Formula.tcFree5, Bool.and_eq_true] at h; simp only [evalD, evalDU5, ih1 h.1, ih2 h.2]

/-- Bound (quantified) variables range over their sorted domains. -/
def EnvOK5 (D : List Val) (N : Nat) (Γ : SCtx) (env : Nat → Val) : Prop :=
  ∀ x s, Γ x = some s → env x ∈ domS D N s

theorem envOK_setE5 {Γ : SCtx} {env : Nat → Val} (h : EnvOK5 D N Γ env) {x : Nat} {s : Srt} {v : Val}
    (hv : v ∈ domS D N s) : EnvOK5 D N (setG Γ x s) (setE env x v) := by
  intro y t hy
  simp only [setG, setE] at hy ⊢
  split at hy
  · cases hy; rw [if_pos ‹y = x›]; exact hv
  · rw [if_neg ‹¬y = x›]; exact h y t hy

theorem envOK_unset5 {Γ : SCtx} {env : Nat → Val} (h : EnvOK5 D N Γ env) (y : Nat) (v : Val) :
    EnvOK5 D N (unsetG Γ y) (setE env y v) := by
  intro z t hz
  simp only [unsetG, setE] at hz ⊢
  split at hz
  · cases hz
  · rw [if_neg ‹¬z = y›]; exact h z t hz

theorem envOK_bindL5 : ∀ (xs : List (Nat × Srt)) {Γ : SCtx} {env : Nat → Val} {a : List Val},
    EnvOK5 D N Γ env → a ∈ tuples D N (xs.map Prod.snd) →
    EnvOK5 D N (setGL Γ xs) (bindL env (xs.map Prod.fst) a)
  | [], Γ, env, a, h, ha => by
    simp only [List.map_nil, tuples, List.mem_singleton] at ha; subst ha; exact h
  | (x, s) :: xs, Γ, env, a, h, ha => by
    simp only [List.map_cons, tuples, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨v, hv, a', ha', rfl⟩ := ha
    exact envOK_bindL5 xs (envOK_setE5 h hv) ha'

theorem start_mem5 {argS : Nat → Option Srt} {Γ : SCtx} {env : Nat → Val} (h : EnvOK5 D N Γ env)
    (hargs : ∀ j s, argS j = some s → argAtom P j ∈ domS D N s) :
    ∀ (xs : List (Nat × Srt)) (ss : List Term), startOK5 argS Γ xs ss = true →
      ss.map (evalT H P env) ∈ tuples D N (xs.map Prod.snd)
  | [], [], _ => by simp [tuples]
  | (x, s) :: xs, t :: ts, hst => by
    simp only [startOK5, Bool.and_eq_true] at hst
    simp only [List.map_cons, tuples, List.mem_flatMap, List.mem_map]
    refine ⟨evalT H P env t, ?_, _, start_mem5 h hargs xs ts hst.2, rfl⟩
    have ht := hst.1
    cases t with
    | var y => simp only [termOK5, decide_eq_true_eq] at ht; exact h y s ht
    | arg j => simp only [termOK5, decide_eq_true_eq] at ht; simpa [evalT] using hargs j s ht
    | _ => simp [termOK5] at ht
  | [], _ :: _, hst => by simp [startOK5] at hst
  | _ :: _, [], hst => by simp [startOK5] at hst

theorem ifpIter_congr5 {cands : List (List Val)} {f g : List (List Val) → List Val → Bool}
    (h : ∀ X a, a ∈ cands → f X a = g X a) : ∀ n X,
    Quintessence.C43.ifpIter cands f n X = Quintessence.C43.ifpIter cands g n X
  | 0, X => rfl
  | n + 1, X => by
    have e : cands.filter (fun a => !decide (a ∈ X) && f X a) = cands.filter (fun a => !decide (a ∈ X) && g X a) :=
      List.filter_congr (fun a ha => by rw [h X a ha])
    simp only [Quintessence.C43.ifpIter, e, ifpIter_congr5 h n]

theorem ifpLoop_congr5 {cands : List (List Val)} {f g : List (List Val) → List Val → Bool}
    (h : ∀ X a, a ∈ cands → f X a = g X a) : ifpLoop cands f = ifpLoop cands g := by
  unfold ifpLoop Quintessence.C43.ifpStages; rw [ifpIter_congr5 h]

/-- **M10-3 agreement on L₅, through lets**: on a `safe5` formula, with every quantified variable
of `Γ` in its domain and every `$j` start argument in its domain, the corrected and uncorrected
TC readings agree. -/
theorem evalD_eq_of_safe5 {argS : Nat → Option Srt}
    (hargs : ∀ j s, argS j = some s → argAtom P j ∈ domS D N s) :
    ∀ (φ : Formula) (Γ : SCtx), φ.safe5 argS Γ = true → ∀ env ρ, EnvOK5 D N Γ env →
      evalD H D N S P φ env ρ = evalDU5 H D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel | wit | xrel | eq | lt | invk | invkBot | argRel => intro _ _ _ _ _; rfl
  | neg φ ih => intro Γ h env ρ he; simp only [evalD, evalDU5, ih Γ h env ρ he]
  | conj φ ψ ih1 ih2 =>
    intro Γ h env ρ he; simp only [Formula.safe5, Bool.and_eq_true] at h
    simp only [evalD, evalDU5, ih1 Γ h.1 env ρ he, ih2 Γ h.2 env ρ he]
  | disj φ ψ ih1 ih2 =>
    intro Γ h env ρ he; simp only [Formula.safe5, Bool.and_eq_true] at h
    simp only [evalD, evalDU5, ih1 Γ h.1 env ρ he, ih2 Γ h.2 env ρ he]
  | ex x s φ ih =>
    intro Γ h env ρ he
    simp only [evalD, evalDU5]
    exact any_congr5 fun v hv => ih _ h _ ρ (envOK_setE5 he hv)
  | all x s φ ih =>
    intro Γ h env ρ he
    simp only [evalD, evalDU5]
    exact all_congr5 fun v hv => ih _ h _ ρ (envOK_setE5 he hv)
  | ifp X xs φ ts ih =>
    intro Γ h env ρ he
    simp only [evalD, evalDU5]
    rw [ifpLoop_congr5 (g := fun R a => evalDU5 H D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R))
      (fun R a ha => ih _ h _ _ (envOK_bindL5 xs he ha))]
  | tc xs ys φ ss ts ih =>
    intro Γ h env ρ he
    simp only [Formula.safe5, Bool.and_eq_true] at h
    simp only [evalD, evalDU5]
    have e : (fun a b => evalD H D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ) =
        (fun a b => evalDU5 H D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ) := by
      funext a b; exact evalD_eq_of_tcFree5 φ h.1 _ _
    rw [e, tcReachC_eq (Or.inl (start_mem5 he hargs xs ss h.2))]
  | count t xs φ ih =>
    intro Γ h env ρ he
    simp only [evalD, evalDU5]
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
      List.filter_congr (fun a ha => ih _ h _ ρ (envOK_bindL5 xs he ha))]
  | sum t xs u φ ih =>
    intro Γ h env ρ he
    simp only [evalD, evalDU5]
    rw [List.map_congr_left (fun a ha => by rw [ih _ h _ ρ (envOK_bindL5 xs he ha)])]
  | letSum y xs u φ ψ ih1 ih2 =>
    intro Γ h env ρ he
    simp only [Formula.safe5, Bool.and_eq_true] at h
    simp only [evalD, evalDU5]
    rw [sumOf_congr5 (g := fun a => evalDU5 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a ha => ih1 _ h.1 _ ρ (envOK_bindL5 xs he ha))]
    exact ih2 _ h.2 _ ρ (envOK_unset5 he y _)
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro Γ h env ρ he
    simp only [Formula.safe5, Bool.and_eq_true] at h
    simp only [evalD, evalDU5]
    rw [catOf_congr5 (g := fun a => evalDU5 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a ha => ih1 _ h.1 _ ρ (envOK_bindL5 xs he ha))]
    exact ih2 _ h.2 _ ρ (envOK_unset5 he y _)

theorem safe_of_tcFree5 (argS : Nat → Option Srt) :
    ∀ (φ : Formula) (Γ : SCtx), φ.tcFree5 = true → φ.safe5 argS Γ = true := by
  intro φ
  induction φ with
  | tc => intro _ h; cases h
  | neg φ ih => intro Γ h; exact ih Γ h
  | conj φ ψ ih1 ih2 =>
    intro Γ h; simp only [Formula.tcFree5, Bool.and_eq_true] at h
    simp only [Formula.safe5, ih1 Γ h.1, ih2 Γ h.2, Bool.and_self]
  | disj φ ψ ih1 ih2 =>
    intro Γ h; simp only [Formula.tcFree5, Bool.and_eq_true] at h
    simp only [Formula.safe5, ih1 Γ h.1, ih2 Γ h.2, Bool.and_self]
  | ex x s φ ih => intro Γ h; exact ih _ h
  | all x s φ ih => intro Γ h; exact ih _ h
  | ifp X xs φ ts ih => intro Γ h; exact ih _ h
  | count t xs φ ih => intro Γ h; exact ih _ h
  | sum t xs u φ ih => intro Γ h; exact ih _ h
  | letSum y xs u φ ψ ih1 ih2 =>
    intro Γ h; simp only [Formula.tcFree5, Bool.and_eq_true] at h
    simp only [Formula.safe5, ih1 _ h.1, ih2 _ h.2, Bool.and_self]
  | letCat y xs k u φ ψ ih1 ih2 =>
    intro Γ h; simp only [Formula.tcFree5, Bool.and_eq_true] at h
    simp only [Formula.safe5, ih1 _ h.1, ih2 _ h.2, Bool.and_self]
  | _ => intro _ _; rfl

end Agree

/-- **M10-3 on L₅, sentence form** (no `$j` TC start): a sentence that is `safe5` with no argument
start terms has the same verdict under the corrected (`eval`, C-5's machine) and uncorrected TC
readings, for every `H`, structure and parameter tuple (`Rel` arguments included). -/
theorem eval_eq_of_safe5 (H : Str → Str) {φ : Formula} (h : φ.safe5 (fun _ => none) Γ0 = true)
    (S : Struct) (P : Params) : eval H φ S P = evalU5 H φ S P := by
  unfold eval evalU5
  exact evalD_eq_of_safe5 (fun j s hj => by cases hj) φ Γ0 h env0 ρ0 (fun x s hx => by cases hx)

/-- **M10-3 on L₅, TC-free sentences.** -/
theorem eval_eq_of_tcFree5 (H : Str → Str) {φ : Formula} (h : φ.tcFree5 = true) (S : Struct) (P : Params) :
    eval H φ S P = evalU5 H φ S P := by
  unfold eval evalU5; exact evalD_eq_of_tcFree5 φ h _ _

/-! ## The model's domain sentences -/

/-- `WF_Seq` (Run) and E-7's `δ7` are TC-free and `safe` (through `WF_Seq`'s `Σ`-let), so M10-3's
two readings agree on them. -/
theorem wfSeq_safe5 :
    Run.wfSeq.tcFree5 = true ∧ Run.wfSeq.safe5 (fun _ => none) Γ0 = true ∧
    Run.δ7.tcFree5 = true ∧ Run.δ7.safe5 (fun _ => none) Γ0 = true ∧
    (∀ H S P, eval H Run.wfSeq S P = evalU5 H Run.wfSeq S P) ∧
    (∀ H S P, eval H Run.δ7 S P = evalU5 H Run.δ7 S P) :=
  ⟨rfl, rfl, rfl, rfl, fun H S P => eval_eq_of_tcFree5 H rfl S P, fun H S P => eval_eq_of_tcFree5 H rfl S P⟩

/-- `safe5` is not vacuous: a TC whose start is a let variable is rejected (its value is computed),
one whose start is a quantified variable is accepted. -/
theorem safe5_let_start :
    (Formula.letSum 2 [] (.const (.int 1)) (.eq (.var 9) (.var 9))
      (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.var 2] [.const (.int 5)])).safe5 (fun _ => none) Γ0 = false ∧
    (Formula.ex 2 .int
      (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.var 2] [.const (.int 5)])).safe5 (fun _ => none) Γ0 = true :=
  ⟨rfl, rfl⟩

end Quintessence.C5
