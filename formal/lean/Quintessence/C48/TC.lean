import Quintessence.C47.Faith.Values
import Quintessence.C44.Accommodation2.TRTC

/-!
# C-4.3-TC corrected: the start tuple must lie in `D_{s̄}` (F-021, divergence 1 of F-018)

Status: **Machine-checked.**

F-018 (`C47.Faith.tcReach_iff_false`) showed the model's `tcReach` starts from
`val(s̄)` without checking `ā₀ = val(s̄) ∈ D_{s̄}`. Here:

* `tcReachC` — the corrected closure: empty unless the start is a candidate;
* `tcReachC_iff` — **C-4.3-TC holds for `tcReachC`**, verbatim the clause
  `tcReach_iff_stmt` of F-018 with `tcReachC` in place of `tcReach`;
* `evalDC`, `evalC`, `evalQC`, `L0C` — the corrected evaluator / logic (only the TC
  clause differs; cost is untouched);
* agreement: `evalDC_eq_of_safe` (a syntactic check `safe`: every TC body is TC-free and
  every TC start term is a variable bound at the TC's sort, or a `$j` of that sort), with
  the sentence form `evalC_eq_of_safe` and the TC-free form `evalC_eq_of_tcFree`,
  `evalQC_eq_of_tcFree`;
* non-vacuity: the F-018 counterexamples evaluate to `false` under `evalC`
  (`Cex.tcC_start_bot`, `Cex.tcC_start_outside_D`), a TC with an in-domain start still
  evaluates to `true` (`Cex.tcC_start_inside`), and `safe` rejects F-018's formulas.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C48

open Quintessence.C43

/-! ## The corrected closure -/

/-- **Corrected TC reach**: FS-4.3 requires a path `ā₀ … ā_k` in `D_{s̄}` with
`ā₀ = val(s̄)`, so nothing is reached from a start outside the candidates. -/
def tcReachC (cands : List (List Val)) (edge : List Val → List Val → Bool) (s : List Val) :
    List (List Val) :=
  if s ∈ cands then tcReach cands edge s else []

/-- C-4.3-TC, the clause as the row states it, for `tcReachC` (F-018's
`tcReach_iff_stmt` with `tcReachC` in place of `tcReach`). -/
def tcReachC_iff_stmt : Prop :=
  ∀ (cands : List (List Val)) (edge : List Val → List Val → Bool) (s b : List Val),
    b ∈ tcReachC cands edge s ↔
      ∃ path : List (List Val), path.length ≥ 2 ∧ path.head? = some s ∧ path.getLast? = some b ∧
        (∀ a ∈ path, a ∈ cands) ∧
        ∀ i, i + 1 < path.length → ∃ a a', path[i]? = some a ∧ path[i + 1]? = some a' ∧ edge a a' = true

section Path
variable {cands : List (List Val)} {edge : List Val → List Val → Bool} {s : List Val}

theorem path_of_tcp (hs : s ∈ cands) {b : List Val} (h : C44.AccTR.TCP cands edge s b) :
    ∃ path : List (List Val), path.length ≥ 2 ∧ path.head? = some s ∧ path.getLast? = some b ∧
      (∀ a ∈ path, a ∈ cands) ∧
      ∀ i, i + 1 < path.length → ∃ a a', path[i]? = some a ∧ path[i + 1]? = some a' ∧ edge a a' = true := by
  induction h with
  | @base b hc he =>
    refine ⟨[s, b], by simp, rfl, rfl, ?_, ?_⟩
    · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this; exact ⟨s, b, rfl, rfl, he⟩
  | @step a b _ hc he ih =>
    obtain ⟨p, hl, hh, hla, hc', he'⟩ := ih
    refine ⟨p ++ [b], by simp; omega, ?_, by simp, ?_, ?_⟩
    · cases p with
      | nil => simp at hl
      | cons x l => simpa using hh
    · intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact hc' x hx
      · simp at hx; subst hx; exact hc
    · intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases hlt : i + 1 < p.length
      · obtain ⟨x, y, h1, h2, h3⟩ := he' i hlt
        refine ⟨x, y, ?_, ?_, h3⟩
        · rw [List.getElem?_append_left (by omega)]; exact h1
        · rw [List.getElem?_append_left hlt]; exact h2
      · have hi' : i + 1 = p.length := by omega
        refine ⟨a, b, ?_, ?_, he⟩
        · rw [List.getElem?_append_left (by omega)]
          rw [List.getLast?_eq_getElem?] at hla
          rw [show i = p.length - 1 by omega]; exact hla
        · rw [List.getElem?_append_right (by omega), hi']; simp

theorem tcp_of_path : ∀ (n : Nat) (path : List (List Val)) (b : List Val), path.length = n + 2 →
    path.head? = some s → path.getLast? = some b → (∀ a ∈ path, a ∈ cands) →
    (∀ i, i + 1 < path.length → ∃ a a', path[i]? = some a ∧ path[i + 1]? = some a' ∧ edge a a' = true) →
    C44.AccTR.TCP cands edge s b
  | 0, path, b, hl, hh, hla, hc, he => by
    match path, hl with
    | [x, y], _ =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hla
      subst hh; subst hla
      obtain ⟨a, a', h1, h2, h3⟩ := he 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at h1 h2
      subst h1; subst h2
      exact .base (hc _ (by simp)) h3
  | n + 1, path, b, hl, hh, hla, hc, he => by
    rcases List.eq_nil_or_concat path with rfl | ⟨p, b', rfl⟩
    · simp at hl
    simp only [List.concat_eq_append] at hl hh hla hc he
    have hb : b' = b := by simpa using hla
    subst hb
    have hpl : p.length = n + 2 := by simp at hl; omega
    obtain ⟨a, ha⟩ : ∃ a, p.getLast? = some a := by
      cases hp : p.getLast? with
      | none => simp at hp; subst hp; simp at hpl
      | some a => exact ⟨a, rfl⟩
    have hph : p.head? = some s := by
      cases p with
      | nil => simp at hpl
      | cons x l => simpa using hh
    have ih := tcp_of_path n p a hpl hph ha (fun x hx => hc x (List.mem_append_left _ hx)) (by
      intro i hi
      obtain ⟨x, y, h1, h2, h3⟩ := he i (by simp; omega)
      refine ⟨x, y, ?_, ?_, h3⟩
      · rw [List.getElem?_append_left (by omega)] at h1; exact h1
      · rw [List.getElem?_append_left hi] at h2; exact h2)
    obtain ⟨x, y, h1, h2, h3⟩ := he (p.length - 1) (by simp; omega)
    rw [List.getElem?_append_left (by omega)] at h1
    rw [List.getLast?_eq_getElem?] at ha
    rw [ha, Option.some.injEq] at h1
    rw [show p.length - 1 + 1 = p.length by omega, List.getElem?_append_right (Nat.le_refl _)] at h2
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h2
    subst h1; subst h2
    exact .step ih (hc _ (by simp)) h3

end Path

/-- **C-4.3-TC holds for the corrected closure.** -/
theorem tcReachC_iff : tcReachC_iff_stmt := by
  intro cands edge s b
  unfold tcReachC
  constructor
  · intro hb
    split at hb
    · rename_i hs
      exact path_of_tcp hs (C44.AccTR.tc_iff.1 hb)
    · cases hb
  · rintro ⟨path, hl, hh, hla, hc, he⟩
    have hs : s ∈ cands := hc s (List.mem_of_mem_head? hh)
    rw [if_pos hs]
    exact C44.AccTR.tc_iff.2 (tcp_of_path (path.length - 2) path b (by omega) hh hla hc he)

/-- The model's and the corrected closures agree whenever the start is a candidate,
or nothing is one edge from the start. -/
theorem tcReachC_eq {cands : List (List Val)} {edge : List Val → List Val → Bool} {s : List Val}
    (h : s ∈ cands ∨ ∀ b, edge s b = false) : tcReachC cands edge s = tcReach cands edge s := by
  unfold tcReachC
  rcases h with h | h
  · rw [if_pos h]
  · split
    · rfl
    · symm
      apply List.eq_nil_iff_forall_not_mem.2
      intro b hb
      have := C44.AccTR.tc_iff.1 hb
      have key : ∀ c, C44.AccTR.TCP cands edge s c → False := by
        intro c hc
        induction hc with
        | base _ he => rw [h] at he; cases he
        | step _ _ _ ih => exact ih
      exact key _ this

/-! ## The corrected evaluator -/

/-- Satisfaction over `D` with the corrected TC clause (every other clause is `evalD`'s). -/
def evalDC (D : List Val) (N : Nat) (S : Struct) (P : Params) :
    Formula → (Nat → Val) → (Nat → List (List Val)) → Bool
  | .rel r ts, env, _ => atomIn (ts.map (evalT P env)) (S r)
  | .wit j ts, env, _ => atomIn (ts.map (evalT P env)) (witRel P j)
  | .xrel X ts, env, ρ => atomIn (ts.map (evalT P env)) (ρ X)
  | .eq a b, env, _ =>
    !(evalT P env a).isBot && !(evalT P env b).isBot && decide (evalT P env a = evalT P env b)
  | .lt a b, env, _ => ltV (evalT P env a) (evalT P env b)
  | .invk o, _, _ => decide (P.invoked = some o)
  | .invkBot, _, _ => decide (P.invoked = none)
  | .neg φ, env, ρ => !evalDC D N S P φ env ρ
  | .conj φ ψ, env, ρ => evalDC D N S P φ env ρ && evalDC D N S P ψ env ρ
  | .disj φ ψ, env, ρ => evalDC D N S P φ env ρ || evalDC D N S P ψ env ρ
  | .ex x s φ, env, ρ => (domS D N s).any (fun v => evalDC D N S P φ (setE env x v) ρ)
  | .all x s φ, env, ρ => (domS D N s).all (fun v => evalDC D N S P φ (setE env x v) ρ)
  | .ifp X xs φ ts, env, ρ =>
    atomIn (ts.map (evalT P env))
      (ifpLoop (tuples D N (xs.map Prod.snd))
        (fun R a => evalDC D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)))
  | .tc xs ys φ ss ts, env, ρ =>
    atomIn (ts.map (evalT P env))
      (tcReachC (tuples D N (xs.map Prod.snd))
        (fun a b => evalDC D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
        (ss.map (evalT P env)))
  | .count t xs φ, env, ρ =>
    decide (evalT P env t = .num ((tuples D N (xs.map Prod.snd)).countP
      (fun a => evalDC D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
  | .sum t xs u φ, env, ρ =>
    decide (evalT P env t = .int (sumI ((tuples D N (xs.map Prod.snd)).map
      (fun a => if evalDC D N S P φ (bindL env (xs.map Prod.fst) a) ρ
        then (evalT P (bindL env (xs.map Prod.fst) a) u).toInt else 0))))

/-- Corrected sentence satisfaction (same `D`, same `N` as `eval`). -/
def evalC (φ : Formula) (S : Struct) (P : Params) : Bool :=
  let D := dom φ [] S P
  evalDC D (numBound D φ) S P φ env0 ρ0

/-- Corrected query answer. -/
def evalQC (q : Query) (S : Struct) (P : Params) : List (List Val) :=
  let D := dom q.φ q.out S P
  (((tuples D (numBound D q.φ) (q.xs.map Prod.snd)).filter
      (fun a => evalDC D (numBound D q.φ) S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0)).map
    (fun a => q.out.map (evalT P (bindL env0 (q.xs.map Prod.fst) a)))).filter noBot

/-- **`L0C`**: L₀ with the corrected TC clause (every other field is `L0`'s). -/
def L0C : Logic Formula Query := { L0 with eval := evalC, evalQ := evalQC }

theorem L0C_eval : L0C.eval = evalC := rfl
theorem L0C_evalQ : L0C.evalQ = evalQC := rfl
theorem L0C_cost : L0C.cost = L0.cost := rfl

/-! ## Where the correction is invisible -/

/-- No TC subformula. -/
def tcFree : Formula → Bool
  | .tc .. => false
  | .neg φ => tcFree φ
  | .conj φ ψ => tcFree φ && tcFree ψ
  | .disj φ ψ => tcFree φ && tcFree ψ
  | .ex _ _ φ => tcFree φ
  | .all _ _ φ => tcFree φ
  | .ifp _ _ φ _ => tcFree φ
  | .count _ _ φ => tcFree φ
  | .sum _ _ _ φ => tcFree φ
  | _ => true

/-- A TC start term is safe at sort `s`: a variable bound at sort `s`, or `$j` with
`argS j = some s`. -/
def termOK (argS : Nat → Option Srt) (Γ : SCtx) : Term → Srt → Bool
  | .var x, s => decide (Γ x = some s)
  | .arg j, s => decide (argS j = some s)
  | _, _ => false

def startOK (argS : Nat → Option Srt) (Γ : SCtx) : List (Nat × Srt) → List Term → Bool
  | [], [] => true
  | (_, s) :: xs, t :: ts => termOK argS Γ t s && startOK argS Γ xs ts
  | _, _ => false

/-- **`safe`**: every TC has a TC-free body and safe start terms (Γ = the sorts of the
variables bound so far). -/
def safe (argS : Nat → Option Srt) : SCtx → Formula → Bool
  | Γ, .neg φ => safe argS Γ φ
  | Γ, .conj φ ψ => safe argS Γ φ && safe argS Γ ψ
  | Γ, .disj φ ψ => safe argS Γ φ && safe argS Γ ψ
  | Γ, .ex x s φ => safe argS (setG Γ x s) φ
  | Γ, .all x s φ => safe argS (setG Γ x s) φ
  | Γ, .ifp _ xs φ _ => safe argS (setGL Γ xs) φ
  | Γ, .tc xs _ φ ss _ => tcFree φ && startOK argS Γ xs ss
  | Γ, .count _ xs φ => safe argS (setGL Γ xs) φ
  | Γ, .sum _ xs _ φ => safe argS (setGL Γ xs) φ
  | _, _ => true

section Agree
variable {D : List Val} {N : Nat} {S : Struct} {P : Params}

theorem any_congr' {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, h a List.mem_cons_self, any_congr' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem all_congr' {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, h a List.mem_cons_self, all_congr' (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem countP_congr' {α : Type} {f g : α → Bool} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.countP f = l.countP g := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_congr h]

theorem ifpIter_congr {cands : List (List Val)} {f g : List (List Val) → List Val → Bool}
    (h : ∀ X a, a ∈ cands → f X a = g X a) : ∀ n X, ifpIter cands f n X = ifpIter cands g n X
  | 0, X => rfl
  | n + 1, X => by
    have e : cands.filter (fun a => !decide (a ∈ X) && f X a) = cands.filter (fun a => !decide (a ∈ X) && g X a) :=
      List.filter_congr (fun a ha => by rw [h X a ha])
    simp only [ifpIter, e, ifpIter_congr h n]

theorem ifpLoop_congr {cands : List (List Val)} {f g : List (List Val) → List Val → Bool}
    (h : ∀ X a, a ∈ cands → f X a = g X a) : ifpLoop cands f = ifpLoop cands g := by
  unfold ifpLoop ifpStages; rw [ifpIter_congr h]

theorem evalDC_eq_of_tcFree : ∀ (φ : Formula), tcFree φ = true → ∀ env ρ,
    evalDC D N S P φ env ρ = evalD D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel | wit | xrel | eq | lt | invk | invkBot => intro _ _ _; rfl
  | neg φ ih => intro h env ρ; simp only [evalDC, evalD, ih h]
  | conj φ ψ ih1 ih2 =>
    intro h env ρ; simp only [tcFree, Bool.and_eq_true] at h; simp only [evalDC, evalD, ih1 h.1, ih2 h.2]
  | disj φ ψ ih1 ih2 =>
    intro h env ρ; simp only [tcFree, Bool.and_eq_true] at h; simp only [evalDC, evalD, ih1 h.1, ih2 h.2]
  | ex x s φ ih => intro h env ρ; simp only [evalDC, evalD, ih h]
  | all x s φ ih => intro h env ρ; simp only [evalDC, evalD, ih h]
  | ifp X xs φ ts ih => intro h env ρ; simp only [evalDC, evalD, ih h]
  | tc => intro h; cases h
  | count t xs φ ih => intro h env ρ; simp only [evalDC, evalD, ih h]
  | sum t xs u φ ih => intro h env ρ; simp only [evalDC, evalD, ih h]

/-- Bound variables range over their sorted domains. -/
def EnvOK (D : List Val) (N : Nat) (Γ : SCtx) (env : Nat → Val) : Prop :=
  ∀ x s, Γ x = some s → env x ∈ domS D N s

theorem envOK_setE {Γ : SCtx} {env : Nat → Val} (h : EnvOK D N Γ env) {x : Nat} {s : Srt} {v : Val}
    (hv : v ∈ domS D N s) : EnvOK D N (setG Γ x s) (setE env x v) := by
  intro y t hy
  simp only [setG, setE] at hy ⊢
  split at hy
  · cases hy; rw [if_pos ‹y = x›]; exact hv
  · rw [if_neg ‹¬y = x›]; exact h y t hy

theorem envOK_bindL : ∀ (xs : List (Nat × Srt)) {Γ : SCtx} {env : Nat → Val} {a : List Val},
    EnvOK D N Γ env → a ∈ tuples D N (xs.map Prod.snd) →
    EnvOK D N (setGL Γ xs) (bindL env (xs.map Prod.fst) a)
  | [], Γ, env, a, h, ha => by
    simp only [List.map_nil, tuples, List.mem_singleton] at ha; subst ha; exact h
  | (x, s) :: xs, Γ, env, a, h, ha => by
    simp only [List.map_cons, tuples, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨v, hv, a', ha', rfl⟩ := ha
    exact envOK_bindL xs (envOK_setE h hv) ha'

theorem start_mem {argS : Nat → Option Srt} {Γ : SCtx} {env : Nat → Val} (h : EnvOK D N Γ env)
    (hargs : ∀ j s, argS j = some s → P.args.getD j .bot ∈ domS D N s) :
    ∀ (xs : List (Nat × Srt)) (ss : List Term), startOK argS Γ xs ss = true →
      ss.map (evalT P env) ∈ tuples D N (xs.map Prod.snd)
  | [], [], _ => by simp [tuples]
  | (x, s) :: xs, t :: ts, hst => by
    simp only [startOK, Bool.and_eq_true] at hst
    simp only [List.map_cons, tuples, List.mem_flatMap, List.mem_map]
    refine ⟨evalT P env t, ?_, _, start_mem h hargs xs ts hst.2, rfl⟩
    have ht := hst.1
    cases t with
    | var y => simp only [termOK, decide_eq_true_eq] at ht; exact h y s ht
    | arg j => simp only [termOK, decide_eq_true_eq] at ht; exact hargs j s ht
    | _ => simp [termOK] at ht
  | [], _ :: _, hst => by simp [startOK] at hst
  | _ :: _, [], hst => by simp [startOK] at hst

/-- **Agreement on safe formulas.** -/
theorem evalDC_eq_of_safe {argS : Nat → Option Srt}
    (hargs : ∀ j s, argS j = some s → P.args.getD j .bot ∈ domS D N s) :
    ∀ (φ : Formula) (Γ : SCtx), safe argS Γ φ = true → ∀ env ρ, EnvOK D N Γ env →
      evalDC D N S P φ env ρ = evalD D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel | wit | xrel | eq | lt | invk | invkBot => intro _ _ _ _ _; rfl
  | neg φ ih => intro Γ h env ρ he; simp only [evalDC, evalD, ih Γ h env ρ he]
  | conj φ ψ ih1 ih2 =>
    intro Γ h env ρ he; simp only [safe, Bool.and_eq_true] at h
    simp only [evalDC, evalD, ih1 Γ h.1 env ρ he, ih2 Γ h.2 env ρ he]
  | disj φ ψ ih1 ih2 =>
    intro Γ h env ρ he; simp only [safe, Bool.and_eq_true] at h
    simp only [evalDC, evalD, ih1 Γ h.1 env ρ he, ih2 Γ h.2 env ρ he]
  | ex x s φ ih =>
    intro Γ h env ρ he
    simp only [evalDC, evalD]
    exact any_congr' fun v hv => ih _ h _ ρ (envOK_setE he hv)
  | all x s φ ih =>
    intro Γ h env ρ he
    simp only [evalDC, evalD]
    exact all_congr' fun v hv => ih _ h _ ρ (envOK_setE he hv)
  | ifp X xs φ ts ih =>
    intro Γ h env ρ he
    simp only [evalDC, evalD]
    rw [ifpLoop_congr (g := fun R a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R))
      (fun R a ha => ih _ h _ _ (envOK_bindL xs he ha))]
  | tc xs ys φ ss ts ih =>
    intro Γ h env ρ he
    simp only [safe, Bool.and_eq_true] at h
    simp only [evalDC, evalD]
    have e : (fun a b => evalDC D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ) =
        (fun a b => evalD D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ) := by
      funext a b; exact evalDC_eq_of_tcFree φ h.1 _ _
    rw [e, tcReachC_eq (Or.inl (start_mem he hargs xs ss h.2))]
  | count t xs φ ih =>
    intro Γ h env ρ he
    simp only [evalDC, evalD]
    rw [countP_congr' (fun a ha => ih _ h _ ρ (envOK_bindL xs he ha))]
  | sum t xs u φ ih =>
    intro Γ h env ρ he
    simp only [evalDC, evalD]
    rw [List.map_congr_left (fun a ha => by rw [ih _ h _ ρ (envOK_bindL xs he ha)])]

theorem safe_of_tcFree (argS : Nat → Option Srt) : ∀ (φ : Formula) (Γ : SCtx), tcFree φ = true → safe argS Γ φ = true := by
  intro φ
  induction φ with
  | tc => intro _ h; cases h
  | neg φ ih => intro Γ h; exact ih Γ h
  | conj φ ψ ih1 ih2 =>
    intro Γ h; simp only [tcFree, Bool.and_eq_true] at h; simp only [safe, ih1 Γ h.1, ih2 Γ h.2, Bool.and_self]
  | disj φ ψ ih1 ih2 =>
    intro Γ h; simp only [tcFree, Bool.and_eq_true] at h; simp only [safe, ih1 Γ h.1, ih2 Γ h.2, Bool.and_self]
  | ex x s φ ih => intro Γ h; exact ih _ h
  | all x s φ ih => intro Γ h; exact ih _ h
  | ifp X xs φ ts ih => intro Γ h; exact ih _ h
  | count t xs φ ih => intro Γ h; exact ih _ h
  | sum t xs u φ ih => intro Γ h; exact ih _ h
  | _ => intro _ _; rfl

end Agree

/-! ## Sentence and query forms -/

/-- Argument sorts restricted to the `$j` that occur in `φ` (only those are in `D`). -/
def argSortsIn (Asig : List Srt) (φ : Formula) (j : Nat) : Option Srt :=
  if j ∈ φ.args then Asig[j]? else none

theorem arg_mem_dom {φ : Formula} {S : Struct} {P : Params} {j : Nat} (hj : j ∈ φ.args)
    (hok : domOK (P.args.getD j .bot) = true) : P.args.getD j .bot ∈ dom φ [] S P := by
  unfold dom
  rw [mem_dedup, List.mem_filter]
  refine ⟨?_, hok⟩
  apply List.mem_append_right
  unfold mvals
  simp only [List.append_assoc]
  apply List.mem_append_left
  exact List.mem_map.2 ⟨j, by simp [Terms.args, hj], rfl⟩

theorem sortsMatch_get {Asig : List Srt} {args : List Val} (h : sortsMatch Asig args = true) {j : Nat} {s : Srt}
    (hj : Asig[j]? = some s) : (args.getD j .bot).srt? = some s := by
  simp only [sortsMatch, decide_eq_true_eq] at h
  have h2 := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, hj, Option.map_some] at h2
  cases ha : args[j]? with
  | none => rw [ha] at h2; cases h2
  | some v =>
    rw [ha, Option.map_some, Option.some.injEq] at h2
    simp [List.getD_eq_getElem?_getD, ha, h2]

/-- **Sentence agreement**: if `φ` is `safe` for the `$j` of `Asig` occurring in it, and
the arguments match `Asig` (FS-7 step 2, checked by `invoke` before any guard), with no
`Num` argument sort, then `evalC φ = eval φ`. -/
theorem evalC_eq_of_safe {Asig : List Srt} (hnum : Srt.num ∉ Asig) {φ : Formula}
    (h : safe (argSortsIn Asig φ) Γ0 φ = true) (S : Struct) {P : Params}
    (hP : sortsMatch Asig P.args = true) : evalC φ S P = eval φ S P := by
  unfold evalC eval
  apply evalDC_eq_of_safe _ φ Γ0 h env0 ρ0 (fun x s hx => by simp [Γ0] at hx)
  intro j s hjs
  simp only [argSortsIn] at hjs
  split at hjs
  · rename_i hj
    have hsrt := sortsMatch_get hP hjs
    have hs : s ≠ .num := fun e => hnum (e ▸ List.mem_of_getElem? hjs)
    simp only [domS, hs, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
    refine ⟨arg_mem_dom hj ?_, hsrt⟩
    simp only [domOK, hsrt]
  · cases hjs

/-- **Sentence agreement, TC-free formulas** (no hypothesis on the parameters). -/
theorem evalC_eq_of_tcFree {φ : Formula} (h : tcFree φ = true) (S : Struct) (P : Params) :
    evalC φ S P = eval φ S P := by
  unfold evalC eval; exact evalDC_eq_of_tcFree φ h _ _

/-- **Query agreement, TC-free queries.** -/
theorem evalQC_eq_of_tcFree {q : Query} (h : tcFree q.φ = true) (S : Struct) (P : Params) :
    evalQC q S P = evalQ q S P := by
  unfold evalQC evalQ
  simp only [evalDC_eq_of_tcFree q.φ h]

/-! ## Non-vacuity -/

namespace Cex

/-- F-018's `tc_start_bot`: the model says `true`; the corrected evaluator says `false`. -/
theorem tcC_start_bot :
    eval (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.arg 0] [.const (.int 5)])
      (fun _ => []) ⟨[], [], [], .prin 0, none⟩ = true ∧
    evalC (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.arg 0] [.const (.int 5)])
      (fun _ => []) ⟨[], [], [], .prin 0, none⟩ = false := by
  decide

/-- F-018's `tc_start_outside_D`: the model says `true`; the corrected evaluator `false`. -/
theorem tcC_start_outside_D :
    eval (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.len (.const (.str [97, 98]))]
      [.const (.int 5)]) (fun _ => []) ⟨[], [], [], .prin 0, none⟩ = true ∧
    evalC (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.len (.const (.str [97, 98]))]
      [.const (.int 5)]) (fun _ => []) ⟨[], [], [], .prin 0, none⟩ = false := by
  decide

/-- The correction does not empty TC: with the start `5 ∈ D`, `[TC_{x,y} y = y](5, 5)`
still holds. -/
theorem tcC_start_inside :
    evalC (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.const (.int 5)] [.const (.int 5)])
      (fun _ => []) ⟨[], [], [], .prin 0, none⟩ = true := by
  decide

/-- `safe` rejects F-018's two formulas (so `evalC_eq_of_safe` does not cover them). -/
theorem safe_rejects :
    safe (argSortsIn [] (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.arg 0] [.const (.int 5)])) Γ0
      (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1)) [.arg 0] [.const (.int 5)]) = false ∧
    safe (fun _ => none) Γ0 (.tc [(0, .int)] [(1, .int)] (.eq (.var 1) (.var 1))
      [.len (.const (.str [97, 98]))] [.const (.int 5)]) = false := by
  decide

/-- The model's `tcReach` fails C-4.3-TC (F-018) while `tcReachC` satisfies it. -/
theorem tc_repaired : ¬ C47.Faith.tcReach_iff_stmt ∧ tcReachC_iff_stmt :=
  ⟨C47.Faith.tcReach_iff_false, tcReachC_iff⟩

end Cex

end Quintessence.C48
