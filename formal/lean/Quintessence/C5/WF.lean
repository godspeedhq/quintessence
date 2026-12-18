import Quintessence.C5.Run

/-!
# NO-14: the let-variable test of 𝓛0 (C-5.4 Δ9, Lean issue 2, §1.0M M-1)

Status: **Machine-checked** (phase 3). Spec: `foundations/candidates/C-5.4.md` Δ9 ("No
rebinding of a let variable (𝓛0)", "Queries"), §1.0L issue 2, §1.0M M-1, §3.5 NO-14.

The test itself lives in `C5/Core.lean` (`Formula.binders`, `Formula.letOK`), and is now part of
`Formula.progOK` (with `sc = []`) and `Query.progOK` (with `sc = x̄`), hence of FS-6's `codeOK`.
The concrete run of `C5/Run.lean` (`run_commitB`, which installs `WF_Seq` and `qLog` through
`codeOK`) still reduces by `rfl` with the new test.

Machine-checked here:

* `letOK_noShadow` — on a formula that passes the test, **no binder ever rebinds a let
  variable in scope** (`noShadow`): at every quantifier, IFP/TC, aggregate or let binder, the bound
  variables are disjoint from the let variables in scope. These are exactly the places where the
  evaluator would shadow a let variable by `setE`/`bindL` and where `Cost5.costE5` applies its
  rebinding clause `dropB`; `Cost5Gen.dropB_of_noShadow`-style use: `dropB_self`;
* `letOK_prefix` — a query that passes the test has a let prefix whose variables are pairwise
  distinct and distinct from the output variables `x̄` (Δ9 "Queries");
* `letOK_dec` — the test is a `Bool` function (decidable); its linear-time bound is not stated
  (RC-1);
* concrete instances: `wfSeq_letOK`, `qLog_letOK` (Δ5's `WF_Seq` and the CAT query of the run
  pass), `rebind_rejected` (a quantifier re-binding `y` inside `ψ` is rejected),
  `prefix_clash_rejected` (a prefix let variable equal to an output variable is rejected).

Since the test only restricts which formulas are well-formed, every earlier [MC-C5] theorem (all
stated for **all** formulas) holds unchanged for well-formed ones; no evaluator or cost
definition changed.
-/

set_option linter.unusedVariables false

namespace Quintessence.C5

/-- No binder inside the formula binds a variable of `B` (the let variables in scope); a let
adds its variable to `B` for its body `ψ`. -/
def Formula.noShadow : List Nat → Formula → Bool
  | B, .ex x _ φ | B, .all x _ φ => !decide (x ∈ B) && φ.noShadow B
  | B, .ifp _ xs φ _ | B, .count _ xs φ | B, .sum _ xs _ φ =>
    (xs.map Prod.fst).all (fun x => !decide (x ∈ B)) && φ.noShadow B
  | B, .tc xs ys φ _ _ =>
    (xs.map Prod.fst ++ ys.map Prod.fst).all (fun x => !decide (x ∈ B)) && φ.noShadow B
  | B, .neg φ => φ.noShadow B
  | B, .conj φ ψ | B, .disj φ ψ => φ.noShadow B && ψ.noShadow B
  | B, .letSum y xs _ φ ψ | B, .letCat y xs _ _ φ ψ =>
    !decide (y ∈ B) && (xs.map Prod.fst).all (fun x => !decide (x ∈ B)) && φ.noShadow B &&
      ψ.noShadow (y :: B)
  | _, _ => true

def letOK_dec (sc : List Nat) (φ : Formula) : Decidable (φ.letOK sc = true) := inferInstance

private theorem all_notin {l B : List Nat} (h : ∀ y ∈ B, y ∉ l) :
    l.all (fun x => !decide (x ∈ B)) = true := by
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun x hx hxB => h x hxB hx

/-- **NO-14 (harmlessness).** If `φ` passes the let-variable test in some scope, and no binder
of `φ` is in `B`, then no binder of `φ` rebinds a let variable: `noShadow B φ`. With `B = []`
(`letOK_noShadow_nil`) this covers every program sentence and query body. -/
theorem letOK_noShadow : ∀ (φ : Formula) (sc B : List Nat), φ.letOK sc = true →
    (∀ y ∈ B, y ∉ φ.binders) → φ.noShadow B = true := by
  intro φ
  induction φ with
  | ex x s φ ih | all x s φ ih =>
    intro sc B h hB
    simp only [Formula.letOK] at h
    simp only [Formula.binders] at hB
    simp only [Formula.noShadow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun hx => hB x hx (List.mem_cons_self ..),
      ih _ B h (fun y hy hm => hB y hy (List.mem_cons_of_mem _ hm))⟩
  | ifp X xs φ ts ih | count t xs φ ih | sum t xs w φ ih =>
    intro sc B h hB
    simp only [Formula.letOK] at h
    simp only [Formula.binders] at hB
    simp only [Formula.noShadow, Bool.and_eq_true]
    exact ⟨all_notin (fun y hy hm => hB y hy (List.mem_append_left _ hm)),
      ih _ B h (fun y hy hm => hB y hy (List.mem_append_right _ hm))⟩
  | tc xs ys φ ss ts ih =>
    intro sc B h hB
    simp only [Formula.letOK] at h
    simp only [Formula.binders] at hB
    simp only [Formula.noShadow, Bool.and_eq_true]
    exact ⟨all_notin (fun y hy hm => hB y hy (List.mem_append_left _ hm)),
      ih _ B h (fun y hy hm => hB y hy (List.mem_append_right _ hm))⟩
  | neg φ ih =>
    intro sc B h hB
    exact ih sc B h hB
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro sc B h hB
    simp only [Formula.letOK, Bool.and_eq_true] at h
    simp only [Formula.binders] at hB
    simp only [Formula.noShadow, Bool.and_eq_true]
    exact ⟨ih1 sc B h.1 (fun y hy hm => hB y hy (List.mem_append_left _ hm)),
      ih2 sc B h.2 (fun y hy hm => hB y hy (List.mem_append_right _ hm))⟩
  | letSum y xs w φ ψ ih1 ih2 | letCat y xs k w φ ψ ih1 ih2 =>
    intro sc B h hB
    simp only [Formula.letOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    simp only [Formula.binders] at hB
    simp only [Formula.noShadow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨⟨fun hy => hB y hy (List.mem_cons_self ..),
      all_notin (fun z hz hm => hB z hz (by simp [hm]))⟩,
      ih1 _ B h5 (fun z hz hm => hB z hz (by simp [hm]))⟩, ih2 _ (y :: B) h6 ?_⟩
    intro z hz hm
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h4 hm
    · exact hB z hz (by simp [hm])
  | _ => intros; rfl

theorem letOK_noShadow_nil (φ : Formula) (sc : List Nat) (h : φ.letOK sc = true) :
    φ.noShadow [] = true :=
  letOK_noShadow φ sc [] h (fun _ hy => by cases hy)

/-- **NO-14 (query prefix).** The let prefix of a query that passes the test has pairwise
distinct variables, none of them among the enclosing scope (for `Query.progOK`, `x̄`). -/
theorem letOK_prefix : ∀ (φ : Formula) (sc : List Nat), φ.letOK sc = true →
    (φ.letSorts.map Prod.fst).Nodup ∧ ∀ y ∈ φ.letSorts.map Prod.fst, y ∉ sc := by
  intro φ
  induction φ with
  | letSum y xs w φ ψ ih1 ih2 | letCat y xs k w φ ψ ih1 ih2 =>
    intro sc h
    simp only [Formula.letOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨hn, hs⟩ := ih2 _ h6
    simp only [Formula.letSorts, List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨⟨fun hm => hs y hm (List.mem_cons_self ..), hn⟩, ?_⟩
    rintro z (rfl | hz)
    · exact h1
    · exact fun hm => hs z hz (List.mem_cons_of_mem _ hm)
  | _ => intro sc _; simp [Formula.letSorts]

/-- For a well-formed query (`Query.progOK`), the let prefix variables are distinct and avoid `x̄`. -/
theorem query_prefix_distinct (asig : List ASrt) (nW : Nat) (mintArs : List Nat) (mintOK : Bool)
    (q : Query) (h : q.progOK asig nW mintArs mintOK = true) :
    (q.φ.letSorts.map Prod.fst).Nodup ∧ ∀ y ∈ q.φ.letSorts.map Prod.fst, y ∉ q.xs.map Prod.fst := by
  simp only [Query.progOK, Bool.and_eq_true] at h
  exact letOK_prefix q.φ _ h.1.1.2

/-! ## Concrete instances -/

theorem wfSeq_letOK : Run.wfSeq.letOK [] = true := by decide
theorem qLog_letOK : Run.qLog.φ.letOK (Run.qLog.xs.map Prod.fst) = true := by decide

/-- `[y := Σ_{x}[x : ⊤]] ∃y. y = y` (y = 0, x = 1): a quantifier inside `ψ` rebinds `y`. -/
theorem rebind_rejected :
    (Formula.letSum 0 [(1, .int)] (.var 1) Run.tt (.ex 0 .int (.eq (.var 0) (.var 0)))).letOK [] = false := by
  decide

/-- `{x : [x := Σ_{z}[z : ⊤]] ⊤}`: a prefix let variable equal to an output variable. -/
theorem prefix_clash_rejected :
    (Formula.letSum 0 [(1, .int)] (.var 1) Run.tt Run.tt).letOK [0] = false := by
  decide

end Quintessence.C5
