import Quintessence.C4.Logic

/-!
# Properties of L₀: locality (MC-T4, 𝓛6) and genericity (MC-T10(a), 𝓛1)

Status: **Machine-checked**, about the deep embedding in `Logic.lean`, for both
readings of the parameter part of the local domain (`lit`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C4

/-! ## Locality (MC-T4) -/

/-- `F|H`: the structure restricted to the head constants `H`. -/
def restrict (S : Struct) (H : List Ref) : Struct := fun r => if r ∈ H then S r else []

theorem evalD_congr {D : List Val} {S S' : Struct} {P : Params} :
    ∀ (φ : Formula), (∀ r ∈ φ.refs, S r = S' r) →
      ∀ env ρ, evalD D S P φ env ρ = evalD D S' P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro h env ρ; simp [evalD, h r (by simp [Formula.refs])]
  | wit | xrel | eq | lt | invk => intro _ env ρ; rfl
  | neg φ ih => intro h env ρ; simp only [evalD, ih h]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro h env ρ
    have h1 := ih1 (fun r hr => h r (by simp [Formula.refs, hr]))
    have h2 := ih2 (fun r hr => h r (by simp [Formula.refs, hr]))
    simp only [evalD, h1, h2]
  | ex x s φ ih | all x s φ ih => intro h env ρ; simp only [evalD, ih h]
  | ifp X xs φ ts ih => intro h env ρ; simp only [evalD, ih h]
  | tc xs ys φ ss ts ih => intro h env ρ; simp only [evalD, ih h]
  | count t xs φ ih => intro h env ρ; simp only [evalD, ih h]
  | sum t xs u φ ih => intro h env ρ; simp only [evalD, ih h]

theorem costD_congr {D : List Val} {S S' : Struct} {P : Params} :
    ∀ (φ : Formula), (∀ r ∈ φ.refs, S r = S' r) →
      ∀ env ρ, costD D S P φ env ρ = costD D S' P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro h env ρ; simp [costD, h r (by simp [Formula.refs])]
  | wit | xrel | eq | lt | invk => intro _ env ρ; rfl
  | neg φ ih => intro h env ρ; simp only [costD, ih h]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro h env ρ
    have h1' : ∀ r ∈ φ.refs, S r = S' r := fun r hr => h r (by simp [Formula.refs, hr])
    have h1 := ih1 h1'
    have h2 := ih2 (fun r hr => h r (by simp [Formula.refs, hr]))
    simp only [costD, h1, h2, evalD_congr φ h1']
  | ex x s φ ih | all x s φ ih => intro h env ρ; simp only [costD, ih h]
  | ifp X xs φ ts ih => intro h env ρ; simp only [costD, ih h, evalD_congr φ h]
  | tc xs ys φ ss ts ih => intro h env ρ; simp only [costD, ih h]
  | count t xs φ ih => intro h env ρ; simp only [costD, ih h]
  | sum t xs u φ ih => intro h env ρ; simp only [costD, ih h]

theorem headVals_congr {rs : List Ref} {S S' : Struct} (h : ∀ r ∈ rs, S r = S' r) :
    headVals rs S = headVals rs S' := by
  unfold headVals
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons]
    rw [h r (by simp), ih (fun r' hr' => h r' (by simp [hr']))]

theorem dom_congr {lit : Bool} {φ : Formula} {ts : List Term} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ φ.refs, S r = S' r) : dom lit φ ts S P = dom lit φ ts S' P := by
  simp only [dom, headVals_congr h]

/-- Agreement on `heads(φ)` determines the verdict. -/
theorem eval_congr {lit : Bool} {φ : Formula} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ φ.refs, S r = S' r) : eval lit φ S P = eval lit φ S' P := by
  simp only [eval, dom_congr (ts := []) h, evalD_congr φ h]

theorem cost_congr {lit : Bool} {φ : Formula} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ φ.refs, S r = S' r) : cost lit φ S P = cost lit φ S' P := by
  simp only [cost, dom_congr (ts := []) h, costD_congr φ h]

theorem evalQ_congr {lit : Bool} {q : Query} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ q.φ.refs, S r = S' r) : evalQ lit q S P = evalQ lit q S' P := by
  simp only [evalQ, dom_congr (ts := q.out) h, evalD_congr q.φ h]

theorem costQ_congr {lit : Bool} {q : Query} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ q.φ.refs, S r = S' r) : costQ lit q S P = costQ lit q S' P := by
  simp only [costQ, dom_congr (ts := q.out) h, costD_congr q.φ h]

theorem restrict_agree (S : Struct) (H : List Ref) : ∀ r ∈ H, S r = restrict S H r := by
  intro r hr; simp [restrict, hr]

/-- **MC-T4 (Locality of L₀, 𝓛6).** `eval φ F π̄ = eval φ (F|heads φ) π̄`, for
every formula, under both readings of the local domain. -/
theorem locality (lit : Bool) (φ : Formula) (S : Struct) (P : Params) :
    eval lit φ S P = eval lit φ (restrict S φ.refs) P :=
  eval_congr (restrict_agree S φ.refs)

/-- Locality of the E₀ charge. -/
theorem cost_locality (lit : Bool) (φ : Formula) (S : Struct) (P : Params) :
    cost lit φ S P = cost lit φ (restrict S φ.refs) P :=
  cost_congr (restrict_agree S φ.refs)

theorem query_locality (lit : Bool) (q : Query) (S : Struct) (P : Params) :
    evalQ lit q S P = evalQ lit q (restrict S q.φ.refs) P :=
  evalQ_congr (restrict_agree S q.φ.refs)

/-! ## Genericity (MC-T10(a)) -/

section Gen
variable {α β : Type}

theorem mem_map_inj {f : α → β} (hf : ∀ a b, f a = f b → a = b) {a : α} {l : List α} :
    f a ∈ l.map f ↔ a ∈ l := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.1 h
    rw [hf _ _ he] at hb; exact hb
  · exact List.mem_map_of_mem

theorem any_map_congr {l : List α} {f : α → β} {p : β → Bool} {q : α → Bool}
    (h : ∀ a, p (f a) = q a) : (l.map f).any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h, ih]

theorem all_map_congr {l : List α} {f : α → β} {p : β → Bool} {q : α → Bool}
    (h : ∀ a, p (f a) = q a) : (l.map f).all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h, ih]

theorem countP_map_congr {l : List α} {f : α → β} {p : β → Bool} {q : α → Bool}
    (h : ∀ a, p (f a) = q a) : (l.map f).countP p = l.countP q := by
  rw [List.countP_map]; congr 1; funext a; exact h a

theorem map_map_congr {γ : Type} {l : List α} {f : α → β} {g : β → γ} {k : α → γ}
    (h : ∀ a, g (f a) = k a) : (l.map f).map g = l.map k := by
  rw [List.map_map]; congr 1; funext a; exact h a

theorem filter_map_congr {γ δ : Type} {l : List α} {f : α → β} {p : β → Bool} {q : α → Bool}
    {g : β → γ} {k : α → δ} {m : δ → γ}
    (hp : ∀ a, p (f a) = q a) (hg : ∀ a, g (f a) = m (k a)) :
    ((l.map f).filter p).map g = ((l.filter q).map k).map m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons, hp]
    split <;> simp_all

end Gen

section Ren
variable (π : Nat → Nat)

def renL (l : List Val) : List Val := l.map (Val.ren π)
def renLL (R : List (List Val)) : List (List Val) := R.map (List.map (Val.ren π))
def renE (env : Nat → Val) : Nat → Val := fun y => Val.ren π (env y)
def renR (ρ : Nat → List (List Val)) : Nat → List (List Val) := fun X => renLL π (ρ X)
def renS (S : Struct) : Struct := fun r => renLL π (S r)
def renP (P : Params) : Params where
  args := P.args.map (Val.ren π)
  wit := P.wit.map (fun e => (e.1, e.2.map (Val.ren π)))
  minted := P.minted.map (fun e => (e.1, e.2.1.map (Val.ren π), π e.2.2))
  principal := Val.ren π P.principal
  invoked := P.invoked.map π

variable {π}

theorem ren_inj (hπ : ∀ a b, π a = π b → a = b) : ∀ a b, Val.ren π a = Val.ren π b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [Val.ren]
  exact hπ _ _ h

theorem renL_inj (hπ : ∀ a b, π a = π b → a = b) :
    ∀ a b : List Val, a.map (Val.ren π) = b.map (Val.ren π) → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all
  | cons x a ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [ren_inj hπ _ _ h.1, ih b h.2]

@[simp] theorem ren_srt (v : Val) : (Val.ren π v).srt = v.srt := by cases v <;> rfl
@[simp] theorem ren_dflt : Val.ren π Val.dflt = Val.dflt := rfl
@[simp] theorem ren_num (n : Nat) : Val.ren π (.num n) = .num n := rfl
@[simp] theorem ren_int (z : Int) : Val.ren π (.int z) = .int z := rfl
@[simp] theorem ren_toInt (v : Val) : (Val.ren π v).toInt = v.toInt := by cases v <;> rfl

theorem addV_ren (a b : Val) : addV (Val.ren π a) (Val.ren π b) = Val.ren π (addV a b) := by
  cases a <;> cases b <;> rfl
theorem subV_ren (a b : Val) : subV (Val.ren π a) (Val.ren π b) = Val.ren π (subV a b) := by
  cases a <;> cases b <;> rfl
theorem lenV_ren (a : Val) : lenV (Val.ren π a) = Val.ren π (lenV a) := by
  cases a <;> rfl
theorem ltV_ren (a b : Val) : ltV (Val.ren π a) (Val.ren π b) = ltV a b := by
  cases a <;> cases b <;> rfl

theorem domS_ren (D : List Val) (s : Srt) :
    domS (D.map (Val.ren π)) s = (domS D s).map (Val.ren π) := by
  unfold domS
  split
  · simp [List.map_map, Function.comp_def]
  · rw [List.filter_map]; congr 1; congr 1; funext v; simp

theorem tuples_ren (D : List Val) :
    ∀ ss, tuples (D.map (Val.ren π)) ss = (tuples D ss).map (List.map (Val.ren π)) := by
  intro ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [tuples, domS_ren, ih, List.flatMap_map, List.map_flatMap, List.map_map]
    congr 1

theorem getD_ren (l : List Val) (i : Nat) :
    (l.map (Val.ren π)).getD i Val.dflt = Val.ren π (l.getD i Val.dflt) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem mintLookup_ren (hπ : ∀ a b, π a = π b → a = b) (P : Params) (j : Nat) (t : List Val) :
    mintLookup (renP π P) j (t.map (Val.ren π)) = Val.ren π (mintLookup P j t) := by
  unfold mintLookup
  simp only [renP, List.find?_map]
  have : ((fun e : Nat × List Val × Nat => decide (e.1 = j) && decide (e.2.1 = t.map (Val.ren π))) ∘
      (fun e : Nat × List Val × Nat => (e.1, e.2.1.map (Val.ren π), π e.2.2))) =
      (fun e => decide (e.1 = j) && decide (e.2.1 = t)) := by
    funext e
    simp only [Function.comp]
    congr 1
    exact decide_eq_decide.2 ⟨renL_inj hπ _ _, fun h => by rw [h]⟩
  rw [this]
  cases List.find? _ P.minted <;> rfl

theorem setE_ren (env : Nat → Val) (x : Nat) (v : Val) :
    setE (renE π env) x (Val.ren π v) = renE π (setE env x v) := by
  funext y; simp only [setE, renE]; split <;> rfl

theorem bindL_ren : ∀ (env : Nat → Val) (xs : List Nat) (vs : List Val),
    bindL (renE π env) xs (vs.map (Val.ren π)) = renE π (bindL env xs vs) := by
  intro env xs
  induction xs generalizing env with
  | nil => intro vs; rfl
  | cons x xs ih =>
    intro vs
    cases vs with
    | nil => rfl
    | cons v vs => simp only [bindL, List.map_cons, setE_ren, ih]

theorem setR_ren (ρ : Nat → List (List Val)) (X : Nat) (R : List (List Val)) :
    setR (renR π ρ) X (renLL π R) = renR π (setR ρ X R) := by
  funext Y; simp only [setR, renR]; split <;> rfl

/-- Constants are fixed. -/
def Fixes (π : Nat → Nat) (vs : List Val) : Prop := ∀ v ∈ vs, Val.ren π v = v

theorem evalT_ren (hπ : ∀ a b, π a = π b → a = b) (P : Params) (env : Nat → Val) :
    ∀ t : Term, Fixes π t.consts →
      evalT (renP π P) (renE π env) t = Val.ren π (evalT P env t) := by
  intro t
  induction t with
  | var x => intro _; rfl
  | const v => intro h; exact (h v (by simp [Term.consts])).symm
  | arg i => intro _; simp only [evalT, renP, getD_ren]
  | mint j xs =>
    intro _
    simp only [evalT]
    rw [← mintLookup_ren hπ]
    congr 1
    simp [renE, List.map_map, Function.comp_def]
  | principal => intro _; rfl
  | add a b iha ihb =>
    intro h
    simp only [evalT, iha (fun v hv => h v (by simp [Term.consts, hv])),
      ihb (fun v hv => h v (by simp [Term.consts, hv])), addV_ren]
  | sub a b iha ihb =>
    intro h
    simp only [evalT, iha (fun v hv => h v (by simp [Term.consts, hv])),
      ihb (fun v hv => h v (by simp [Term.consts, hv])), subV_ren]
  | len a ih => intro h; simp only [evalT, ih h, lenV_ren]

theorem evalTs_ren (hπ : ∀ a b, π a = π b → a = b) (P : Params) (env : Nat → Val)
    (ts : List Term) (h : Fixes π (Terms.consts ts)) :
    ts.map (evalT (renP π P) (renE π env)) = (ts.map (evalT P env)).map (Val.ren π) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  exact evalT_ren hπ P env t (fun v hv => h v (by
    simp only [Terms.consts, List.mem_flatMap]; exact ⟨t, ht, hv⟩))

theorem ifpIter_ren (hπ : ∀ a b, π a = π b → a = b)
    {cands : List (List Val)} {step step' : List (List Val) → List Val → Bool}
    (hs : ∀ R a, step' (renLL π R) (a.map (Val.ren π)) = step R a) :
    ∀ n X, ifpIter (renLL π cands) step' n (renLL π X) =
      (ifpIter cands step n X).map (renLL π) := by
  intro n
  induction n with
  | zero => intro X; rfl
  | succ n ih =>
    intro X
    have hnew : (renLL π cands).filter (fun a => !decide (a ∈ renLL π X) && step' (renLL π X) a) =
        renLL π (cands.filter (fun a => !decide (a ∈ X) && step X a)) := by
      have hs' : ∀ R a, step' (R.map (List.map (Val.ren π))) (a.map (Val.ren π)) = step R a := hs
      unfold renLL
      rw [List.filter_map]
      congr 1
      congr 1
      funext a
      simp only [Function.comp]
      rw [hs']
      congr 2
      exact decide_eq_decide.2 (mem_map_inj (renL_inj hπ))
    simp only [ifpIter, hnew]
    by_cases he : cands.filter (fun a => !decide (a ∈ X) && step X a) = []
    · simp [he, renLL]
    · have he' : renLL π (cands.filter (fun a => !decide (a ∈ X) && step X a)) ≠ [] := by
        simp [renLL, he]
      simp only [he, he', ite_false, List.map_cons]
      rw [← ih]
      simp [renLL, List.map_append]

theorem ifpLoop_ren (hπ : ∀ a b, π a = π b → a = b)
    {cands : List (List Val)} {step step' : List (List Val) → List Val → Bool}
    (hs : ∀ R a, step' (renLL π R) (a.map (Val.ren π)) = step R a) :
    ifpLoop (renLL π cands) step' = renLL π (ifpLoop cands step) := by
  unfold ifpLoop ifpStages
  have : (renLL π cands).length = cands.length := by simp [renLL]
  rw [this]
  have key := ifpIter_ren (cands := cands) hπ hs (cands.length + 1) []
  simp only [renLL, List.map_nil] at key ⊢
  rw [key]
  exact List.getLastD_map (a := [])

theorem ifpStages_ren (hπ : ∀ a b, π a = π b → a = b)
    {cands : List (List Val)} {step step' : List (List Val) → List Val → Bool}
    (hs : ∀ R a, step' (renLL π R) (a.map (Val.ren π)) = step R a) :
    ifpStages (renLL π cands) step' = (ifpStages cands step).map (renLL π) := by
  unfold ifpStages
  have : (renLL π cands).length = cands.length := by simp [renLL]
  rw [this]
  exact ifpIter_ren (cands := cands) hπ hs (cands.length + 1) []

theorem tcReach_ren (hπ : ∀ a b, π a = π b → a = b)
    {cands : List (List Val)} {edge edge' : List Val → List Val → Bool}
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) (s : List Val) :
    tcReach (renLL π cands) edge' (s.map (Val.ren π)) = renLL π (tcReach cands edge s) := by
  unfold tcReach
  apply ifpLoop_ren hπ
  intro R b
  rw [he]
  congr 1
  unfold renLL
  exact any_map_congr (fun a => he a b)

theorem tuples_ren' (D : List Val) (ss : List Srt) :
    tuples (D.map (Val.ren π)) ss = renLL π (tuples D ss) := tuples_ren D ss

@[simp] theorem ren_eq_num (x : Val) (n : Nat) : (Val.ren π x = .num n) ↔ x = .num n := by
  cases x <;> simp [Val.ren]
@[simp] theorem ren_eq_int (x : Val) (z : Int) : (Val.ren π x = .int z) ↔ x = .int z := by
  cases x <;> simp [Val.ren]

theorem fixes_sub {π : Nat → Nat} {l l' : List Val} (h : Fixes π l) (hs : ∀ v ∈ l', v ∈ l) :
    Fixes π l' := fun v hv => h v (hs v hv)

/-- **MC-T10(a), core lemma.** Satisfaction over a fixed local domain commutes
with every injective renaming of `Ident`s that fixes the formula's constants. -/
theorem evalD_ren (hπ : ∀ a b, π a = π b → a = b) :
    ∀ φ : Formula, Fixes π φ.consts → ∀ (D : List Val) (S : Struct) (P : Params) env ρ,
      evalD (D.map (Val.ren π)) (renS π S) (renP π P) φ (renE π env) (renR π ρ) =
        evalD D S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro h D S P env ρ
    simp only [evalD, evalTs_ren hπ P env ts h, renS, renLL]
    exact decide_eq_decide.2 (mem_map_inj (f := List.map (Val.ren π)) (renL_inj hπ))
  | wit j ts =>
    intro h D S P env ρ
    simp only [evalD, evalTs_ren hπ P env ts h]
    apply decide_eq_decide.2
    have hinj : ∀ a b : Nat × List Val, (a.1, a.2.map (Val.ren π)) = (b.1, b.2.map (Val.ren π)) →
        a = b := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (renL_inj hπ _ _ hab.2)
    exact mem_map_inj (f := fun e : Nat × List Val => (e.1, e.2.map (Val.ren π))) hinj
      (a := (j, ts.map (evalT P env)))
  | xrel X ts =>
    intro h D S P env ρ
    simp only [evalD, evalTs_ren hπ P env ts h, renR, renLL]
    exact decide_eq_decide.2 (mem_map_inj (f := List.map (Val.ren π)) (renL_inj hπ))
  | eq a b =>
    intro h D S P env ρ
    simp only [evalD, evalT_ren hπ P env a (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])),
      evalT_ren hπ P env b (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))]
    exact decide_eq_decide.2 ⟨ren_inj hπ _ _, fun e => by rw [e]⟩
  | lt a b =>
    intro h D S P env ρ
    simp only [evalD, evalT_ren hπ P env a (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])),
      evalT_ren hπ P env b (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])), ltV_ren]
  | invk o =>
    intro h D S P env ρ
    have ho : π o = o := by
      have := h (.id o) (by simp [Formula.consts]); simpa [Val.ren] using this
    cases P with
    | mk args wit minted principal invoked =>
    simp only [evalD, renP]
    cases invoked with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact decide_eq_decide.2 ⟨fun e => hπ _ _ (e.trans ho.symm), fun e => by rw [e, ho]⟩
  | neg φ ih =>
    intro h D S P env ρ
    simp only [evalD, ih h]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro h D S P env ρ
    simp only [evalD, ih1 (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])),
      ih2 (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))]
  | ex x s φ ih | all x s φ ih =>
    intro h D S P env ρ
    simp only [evalD, domS_ren, List.any_map, List.all_map, Function.comp_def, setE_ren, ih h]
  | ifp X xs φ ts ih =>
    intro h D S P env ρ
    have hφ := ih (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))
    have hts : Fixes π (Terms.consts ts) :=
      fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])
    have hs : ∀ R a,
        (fun R a => evalD (D.map (Val.ren π)) (renS π S) (renP π P) φ
          (bindL (renE π env) (xs.map Prod.fst) a) (setR (renR π ρ) X R))
          (renLL π R) (a.map (Val.ren π)) =
        (fun R a => evalD D S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)) R a := by
      intro R a
      simp only [bindL_ren, setR_ren, hφ]
    simp only [evalD]
    rw [tuples_ren', ifpLoop_ren hπ hs, evalTs_ren hπ P env ts hts]
    exact decide_eq_decide.2 (mem_map_inj (f := List.map (Val.ren π)) (renL_inj hπ))
  | tc xs ys φ ss ts ih =>
    intro h D S P env ρ
    have hφ := ih (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))
    have hss : Fixes π (Terms.consts ss) :=
      fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])
    have hts : Fixes π (Terms.consts ts) :=
      fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])
    have he : ∀ a b,
        (fun a b => evalD (D.map (Val.ren π)) (renS π S) (renP π P) φ
          (bindL (bindL (renE π env) (xs.map Prod.fst) a) (ys.map Prod.fst) b) (renR π ρ))
          (a.map (Val.ren π)) (b.map (Val.ren π)) =
        (fun a b => evalD D S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
          a b := by
      intro a b
      simp only [bindL_ren, hφ]
    simp only [evalD]
    rw [tuples_ren', evalTs_ren hπ P env ss hss, tcReach_ren hπ he, evalTs_ren hπ P env ts hts]
    exact decide_eq_decide.2 (mem_map_inj (f := List.map (Val.ren π)) (renL_inj hπ))
  | count t xs φ ih =>
    intro h D S P env ρ
    have hφ := ih (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))
    have ht : Fixes π t.consts := fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])
    simp only [evalD, tuples_ren, List.countP_map, Function.comp_def, bindL_ren, hφ,
      evalT_ren hπ P env t ht, ren_eq_num]
  | sum t xs u φ ih =>
    intro h D S P env ρ
    have hφ := ih (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))
    have ht : Fixes π t.consts :=
      fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])
    have hu : Fixes π u.consts :=
      fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])
    simp only [evalD, tuples_ren, List.map_map, Function.comp_def, bindL_ren, hφ,
      evalT_ren hπ P _ u hu, ren_toInt, evalT_ren hπ P env t ht, ren_eq_int]

theorem renL_eq_iff (hπ : ∀ a b, π a = π b → a = b) (a b : List Val) :
    a.map (Val.ren π) = b.map (Val.ren π) ↔ a = b := ⟨renL_inj hπ a b, fun h => by rw [h]⟩

theorem renW_eq_iff (hπ : ∀ a b, π a = π b → a = b) (a b : Nat × List Val) :
    (a.1, a.2.map (Val.ren π)) = (b.1, b.2.map (Val.ren π)) ↔ a = b := by
  constructor
  · intro hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (renL_inj hπ _ _ hab.2)
  · intro h; rw [h]

/-- E₀ is generic too: the charge does not depend on which `Ident`s are used. -/
theorem costD_ren (hπ : ∀ a b, π a = π b → a = b) :
    ∀ φ : Formula, Fixes π φ.consts → ∀ (D : List Val) (S : Struct) (P : Params) env ρ,
      costD (D.map (Val.ren π)) (renS π S) (renP π P) φ (renE π env) (renR π ρ) =
        costD D S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro h D S P env ρ
    simp only [costD, evalTs_ren hπ P env ts h, renS, renLL, List.countP_map, Function.comp_def,
      renL_eq_iff hπ]
  | wit j ts =>
    intro h D S P env ρ
    simp only [costD, evalTs_ren hπ P env ts h]
    simp only [renP, List.countP_map, Function.comp_def]
    have := renW_eq_iff hπ
    congr 2
    congr 1
    funext e
    exact decide_eq_decide.2 (this e (j, ts.map (evalT P env)))
  | xrel | eq | lt | invk => intro _ D S P env ρ; rfl
  | neg φ ih => intro h D S P env ρ; simp only [costD, ih h]
  | conj φ ψ ih1 ih2 =>
    intro h D S P env ρ
    have h1 : Fixes π φ.consts := fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])
    simp only [costD, ih1 h1, ih2 (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])),
      evalD_ren hπ φ h1]
  | disj φ ψ ih1 ih2 =>
    intro h D S P env ρ
    simp only [costD, ih1 (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])),
      ih2 (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))]
  | ex x s φ ih | all x s φ ih =>
    intro h D S P env ρ
    simp only [costD, domS_ren, List.map_map, Function.comp_def, setE_ren, ih h]
  | ifp X xs φ ts ih =>
    intro h D S P env ρ
    have h1 : Fixes π φ.consts := fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv])
    have hφ := ih h1
    have hs : ∀ R a,
        (fun R a => evalD (D.map (Val.ren π)) (renS π S) (renP π P) φ
          (bindL (renE π env) (xs.map Prod.fst) a) (setR (renR π ρ) X R))
          (renLL π R) (a.map (Val.ren π)) =
        (fun R a => evalD D S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)) R a := by
      intro R a
      simp only [bindL_ren, setR_ren, evalD_ren hπ φ h1]
    simp only [costD]
    rw [tuples_ren', ifpStages_ren hπ hs]
    simp only [renLL, List.map_map, Function.comp_def]
    congr 2
    congr 1
    funext R
    congr 1
    congr 1
    funext a
    have := hφ D S P (bindL env (xs.map Prod.fst) a) (setR ρ X R)
    rw [← bindL_ren, ← setR_ren] at this
    exact this
  | tc xs ys φ ss ts ih =>
    intro h D S P env ρ
    have hφ := ih (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))
    simp only [costD, tuples_ren, List.map_map, Function.comp_def, bindL_ren, hφ]
  | count t xs φ ih =>
    intro h D S P env ρ
    have hφ := ih (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))
    simp only [costD, tuples_ren, List.map_map, Function.comp_def, bindL_ren, hφ]
  | sum t xs u φ ih =>
    intro h D S P env ρ
    have hφ := ih (fixes_sub h (by simp [Formula.consts]; intro v hv; simp [hv]))
    simp only [costD, tuples_ren, List.map_map, Function.comp_def, bindL_ren, hφ]

theorem dedup_ren (hπ : ∀ a b, π a = π b → a = b) :
    ∀ l : List Val, dedup (l.map (Val.ren π)) = (dedup l).map (Val.ren π) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hm : (Val.ren π a ∈ l.map (Val.ren π)) ↔ a ∈ l := mem_map_inj (ren_inj hπ)
    by_cases h : a ∈ l
    · simp only [List.map_cons, dedup, hm, h, ite_true, ih]
    · simp only [List.map_cons, dedup, hm, h, ite_false, ih, List.map_cons]

theorem headVals_ren (rs : List Ref) (S : Struct) :
    headVals rs (renS π S) = (headVals rs S).map (Val.ren π) := by
  simp [headVals, renS, renLL, List.map_flatMap, List.map_flatten]

theorem paramVals_ren (lit : Bool) (as ms ws : List Nat) (pr iv : Bool) (P : Params) :
    paramVals lit as ms ws pr iv (renP π P) = (paramVals lit as ms ws pr iv P).map (Val.ren π) := by
  rcases P with ⟨args, wit, minted, principal, invoked⟩
  cases invoked <;> cases lit <;> cases pr <;> cases iv <;>
    simp only [paramVals, renP, List.map_append, List.map_flatMap, List.flatMap_map, List.filter_map,
      Function.comp_def, List.map_map, getD_ren, Option.map, Option.toList, List.map_cons,
      List.map_nil, ite_true, ite_false, Bool.false_eq_true] <;> rfl

theorem map_fix {l : List Val} (h : Fixes π l) : l.map (Val.ren π) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, h a (by simp), ih (fun v hv => h v (by simp [hv]))]

theorem dom_ren (hπ : ∀ a b, π a = π b → a = b) (lit : Bool) (φ : Formula) (ts : List Term)
    (S : Struct) (P : Params) (h : Fixes π (φ.consts ++ Terms.consts ts)) :
    dom lit φ ts (renS π S) (renP π P) = (dom lit φ ts S P).map (Val.ren π) := by
  unfold dom
  rw [← dedup_ren hπ]
  congr 1
  simp only [List.map_append, headVals_ren, paramVals_ren]
  congr 2
  rw [← List.map_append, map_fix h]

theorem env0_ren : renE π env0 = env0 := rfl
theorem ρ0_ren : renR π ρ0 = ρ0 := rfl

/-- **MC-T10(a) (𝓛1, genericity of L₀).** For every injective renaming π of
`Ident`s fixing the constants of φ, `eval φ (π·F) (π·π̄) = eval φ F π̄`, under both
readings of the local domain. -/
theorem eval_generic (hπ : ∀ a b, π a = π b → a = b) (lit : Bool) (φ : Formula) (S : Struct)
    (P : Params) (h : Fixes π φ.consts) :
    eval lit φ (renS π S) (renP π P) = eval lit φ S P := by
  unfold eval
  rw [dom_ren hπ lit φ [] S P (by simpa [Terms.consts] using h)]
  exact evalD_ren hπ φ h _ S P env0 ρ0

/-- The E₀ charge is generic. -/
theorem cost_generic (hπ : ∀ a b, π a = π b → a = b) (lit : Bool) (φ : Formula) (S : Struct)
    (P : Params) (h : Fixes π φ.consts) :
    cost lit φ (renS π S) (renP π P) = cost lit φ S P := by
  unfold cost
  rw [dom_ren hπ lit φ [] S P (by simpa [Terms.consts] using h)]
  exact costD_ren hπ φ h _ S P env0 ρ0

/-- **MC-T10(a) for queries.** A query's answer is renamed by π. -/
theorem evalQ_generic (hπ : ∀ a b, π a = π b → a = b) (lit : Bool) (q : Query) (S : Struct)
    (P : Params) (h : Fixes π (q.φ.consts ++ Terms.consts q.out)) :
    evalQ lit q (renS π S) (renP π P) = renLL π (evalQ lit q S P) := by
  have hφ : Fixes π q.φ.consts := fixes_sub h (fun v hv => by simp [hv])
  have ho : Fixes π (Terms.consts q.out) := fixes_sub h (fun v hv => by simp [hv])
  unfold evalQ
  simp only []
  rw [dom_ren hπ lit q.φ q.out S P h, tuples_ren]
  unfold renLL
  apply filter_map_congr
  · intro a
    rw [← env0_ren (π := π), bindL_ren, ← ρ0_ren (π := π)]
    exact evalD_ren hπ q.φ hφ _ S P _ ρ0
  · intro a
    rw [← env0_ren (π := π), bindL_ren, evalTs_ren hπ P _ q.out ho]
    rfl

end Ren

end Quintessence.C4
