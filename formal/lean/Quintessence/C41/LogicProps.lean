import Quintessence.C41.Logic

/-!
# Properties of Model-C4.1's L₀: locality (MC-T4), parameter independence,
and genericity for renamings that move constants (MC-T10a′)

Status: **Machine-checked**, about `C41/Logic.lean` (R-DOM domain, `⊥`, bounded
`Num`, byte strings; E₀ = the total-binding charge, M11 not applied).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C41

/-! ## Locality (MC-T4, 𝓛6) -/

def restrict (S : Struct) (H : List Ref) : Struct := fun r => if r ∈ H then S r else []

theorem evalD_congr {D : List Val} {N : Nat} {S S' : Struct} {P : Params} :
    ∀ (φ : Formula), (∀ r ∈ φ.refs, S r = S' r) →
      ∀ env ρ, evalD D N S P φ env ρ = evalD D N S' P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro h env ρ; simp [evalD, h r (by simp [Formula.refs])]
  | wit | xrel | eq | lt | invk | invkBot => intro _ env ρ; rfl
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

theorem costD_congr {D : List Val} {N : Nat} {S S' : Struct} {P : Params} :
    ∀ (φ : Formula), (∀ r ∈ φ.refs, S r = S' r) →
      ∀ env ρ, costD D N S P φ env ρ = costD D N S' P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro h env ρ; simp [costD, h r (by simp [Formula.refs])]
  | wit | xrel | eq | lt | invk | invkBot => intro _ env ρ; rfl
  | neg φ ih => intro h env ρ; simp only [costD, ih h]
  | conj φ ψ ih1 ih2 =>
    intro h env ρ
    have h1' : ∀ r ∈ φ.refs, S r = S' r := fun r hr => h r (by simp [Formula.refs, hr])
    have h1 := ih1 h1'
    have h2 := ih2 (fun r hr => h r (by simp [Formula.refs, hr]))
    simp only [costD, h1, h2, evalD_congr φ h1']
  | disj φ ψ ih1 ih2 =>
    intro h env ρ
    have h1 := ih1 (fun r hr => h r (by simp [Formula.refs, hr]))
    have h2 := ih2 (fun r hr => h r (by simp [Formula.refs, hr]))
    simp only [costD, h1, h2]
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

theorem dom_congr {φ : Formula} {ts : List Term} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ φ.refs, S r = S' r) : dom φ ts S P = dom φ ts S' P := by
  simp only [dom, headVals_congr h]

theorem eval_congr {φ : Formula} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ φ.refs, S r = S' r) : eval φ S P = eval φ S' P := by
  simp only [eval, dom_congr (ts := []) h, evalD_congr φ h]

theorem cost_congr {φ : Formula} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ φ.refs, S r = S' r) : cost φ S P = cost φ S' P := by
  simp only [cost, dom_congr (ts := []) h, costD_congr φ h]

theorem evalQ_congr {q : Query} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ q.φ.refs, S r = S' r) : evalQ q S P = evalQ q S' P := by
  simp only [evalQ, dom_congr (ts := q.out) h, evalD_congr q.φ h]

theorem costQ_congr {q : Query} {S S' : Struct} {P : Params}
    (h : ∀ r ∈ q.φ.refs, S r = S' r) : costQ q S P = costQ q S' P := by
  simp only [costQ, dom_congr (ts := q.out) h, costD_congr q.φ h]

theorem restrict_agree (S : Struct) (H : List Ref) : ∀ r ∈ H, S r = restrict S H r := by
  intro r hr; simp [restrict, hr]

/-- **MC-T4 (locality, 𝓛6) on Model-C4.1.** `eval`, `evalQ` and the E₀ charge
are unchanged when `S` is replaced by `S|refs(φ)`. -/
theorem locality (φ : Formula) (S : Struct) (P : Params) :
    eval φ S P = eval φ (restrict S φ.refs) P ∧ cost φ S P = cost φ (restrict S φ.refs) P :=
  ⟨eval_congr (restrict_agree S φ.refs), cost_congr (restrict_agree S φ.refs)⟩

theorem query_locality (q : Query) (S : Struct) (P : Params) :
    evalQ q S P = evalQ q (restrict S q.φ.refs) P ∧ costQ q S P = costQ q (restrict S q.φ.refs) P :=
  ⟨evalQ_congr (restrict_agree S q.φ.refs), costQ_congr (restrict_agree S q.φ.refs)⟩

/-! ## Parameter independence (R-DOM) -/

theorem evalT_params {P P' : Params} (ha : P.args = P'.args) (hm : P.minted = P'.minted)
    (env : Nat → Val) : ∀ t : Term, t.usesPrin = false → evalT P env t = evalT P' env t := by
  intro t
  induction t with
  | var | const => intro _; rfl
  | arg i => intro _; simp [evalT, ha]
  | mint j xs => intro _; simp [evalT, mintLookup, hm]
  | principal => intro h; simp [Term.usesPrin] at h
  | add a b iha ihb | sub a b iha ihb =>
    intro h; simp only [Term.usesPrin, Bool.or_eq_false_iff] at h
    simp only [evalT, iha h.1, ihb h.2]
  | len a ih => intro h; simp only [Term.usesPrin] at h; simp only [evalT, ih h]

theorem evalTs_params {P P' : Params} (ha : P.args = P'.args) (hm : P.minted = P'.minted)
    (env : Nat → Val) (ts : List Term) (h : Terms.usesPrin ts = false) :
    ts.map (evalT P env) = ts.map (evalT P' env) := by
  apply List.map_congr_left
  intro t ht
  apply evalT_params ha hm env t
  simp only [Terms.usesPrin, List.any_eq_false] at h
  simpa using h t ht

theorem evalD_params {D : List Val} {N : Nat} {S : Struct} {P P' : Params} (ha : P.args = P'.args)
    (hw : P.wit = P'.wit) (hm : P.minted = P'.minted) :
    ∀ φ : Formula, φ.usesPrin = false → φ.usesInvk = false →
      ∀ env ρ, evalD D N S P φ env ρ = evalD D N S P' φ env ρ := by
  intro φ
  induction φ with
  | rel r ts => intro hp _ env ρ; simp only [evalD, evalTs_params ha hm env ts hp]
  | wit j ts => intro hp _ env ρ; simp only [evalD, evalTs_params ha hm env ts hp, hw]
  | xrel X ts => intro hp _ env ρ; simp only [evalD, evalTs_params ha hm env ts hp]
  | eq a b | lt a b =>
    intro hp _ env ρ
    simp only [Formula.usesPrin, Bool.or_eq_false_iff] at hp
    simp only [evalD, evalT_params ha hm env a hp.1, evalT_params ha hm env b hp.2]
  | invk o => intro _ hi; simp [Formula.usesInvk] at hi
  | invkBot => intro _ hi; simp [Formula.usesInvk] at hi
  | neg φ ih => intro hp hi env ρ; simp only [evalD, ih hp hi]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih1 hp.1 hi.1, ih2 hp.2 hi.2]
  | ex x s φ ih | all x s φ ih => intro hp hi env ρ; simp only [evalD, ih hp hi]
  | ifp X xs φ ts ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.1 hi, evalTs_params ha hm env ts hp.2]
  | tc xs ys φ ss ts ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.1.1 hi, evalTs_params ha hm env ss hp.1.2,
      evalTs_params ha hm env ts hp.2]
  | count t xs φ ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.2 hi, evalT_params ha hm env t hp.1]
  | sum t xs u φ ih =>
    intro hp hi env ρ
    simp only [Formula.usesPrin, Formula.usesInvk, Bool.or_eq_false_iff] at hp hi
    simp only [evalD, ih hp.2 hi, evalT_params ha hm _ t hp.1.1, evalT_params ha hm _ u hp.1.2]

theorem mvals_params {as ms ws : List Nat} {P P' : Params} (ha : P.args = P'.args)
    (hw : P.wit = P'.wit) (hm : P.minted = P'.minted) :
    mvals as ms ws false false P = mvals as ms ws false false P' := by
  simp only [mvals, ha, hw, hm]; rfl

/-- **R-DOM parameter independence.** A formula that mentions neither
`principal` nor `invoked` has a verdict that does not depend on them. (F-006
`inv_state_false` shows this fails for the literal C-4 domain.) -/
theorem eval_params {S : Struct} {P P' : Params} (ha : P.args = P'.args) (hw : P.wit = P'.wit)
    (hm : P.minted = P'.minted) {φ : Formula} (hp : φ.usesPrin = false) (hi : φ.usesInvk = false) :
    eval φ S P = eval φ S P' := by
  unfold eval dom
  simp only [Terms.usesPrin, List.any_nil, Bool.or_false, hp, hi]
  rw [mvals_params ha hw hm, evalD_params ha hw hm φ hp hi]

/-! ## Genericity for renamings that move constants (MC-T10a′, 𝓛1) -/

section Ren
variable (π : Nat → Nat)

def Term.ren : Term → Term
  | .var x => .var x
  | .const v => .const (v.ren π)
  | .arg i => .arg i
  | .mint j xs => .mint j xs
  | .principal => .principal
  | .add a b => .add (Term.ren a) (Term.ren b)
  | .sub a b => .sub (Term.ren a) (Term.ren b)
  | .len a => .len (Term.ren a)

/-- `πφ`: π applied to every Ident in φ: head references, constants, and the
`o` of `invoked = o`. -/
def Formula.ren : Formula → Formula
  | .rel r ts => .rel (r.ren π) (ts.map (Term.ren π))
  | .wit j ts => .wit j (ts.map (Term.ren π))
  | .xrel X ts => .xrel X (ts.map (Term.ren π))
  | .eq a b => .eq (Term.ren π a) (Term.ren π b)
  | .lt a b => .lt (Term.ren π a) (Term.ren π b)
  | .invk o => .invk (π o)
  | .invkBot => .invkBot
  | .neg φ => .neg (Formula.ren φ)
  | .conj φ ψ => .conj (Formula.ren φ) (Formula.ren ψ)
  | .disj φ ψ => .disj (Formula.ren φ) (Formula.ren ψ)
  | .ex x s φ => .ex x s (Formula.ren φ)
  | .all x s φ => .all x s (Formula.ren φ)
  | .ifp X xs φ ts => .ifp X xs (Formula.ren φ) (ts.map (Term.ren π))
  | .tc xs ys φ ss ts => .tc xs ys (Formula.ren φ) (ss.map (Term.ren π)) (ts.map (Term.ren π))
  | .count t xs φ => .count (Term.ren π t) xs (Formula.ren φ)
  | .sum t xs u φ => .sum (Term.ren π t) xs (Term.ren π u) (Formula.ren φ)

def Query.ren (q : Query) : Query := ⟨q.xs, q.out.map (Term.ren π), Formula.ren π q.φ⟩

def renL (l : List Val) : List Val := l.map (Val.ren π)
def renLL (R : List (List Val)) : List (List Val) := R.map (List.map (Val.ren π))
def renE (env : Nat → Val) : Nat → Val := fun y => Val.ren π (env y)
def renR (ρ : Nat → List (List Val)) : Nat → List (List Val) := fun X => renLL π (ρ X)
def renP (P : Params) : Params where
  args := P.args.map (Val.ren π)
  wit := P.wit.map (fun e => (e.1, e.2.map (Val.ren π)))
  minted := P.minted.map (fun e => (e.1, e.2.1.map (Val.ren π), π e.2.2))
  principal := Val.ren π P.principal
  invoked := P.invoked.map π

/-- `S'` is `π·S` for the renamed formula: `S'(π r) = π·S(r)`. -/
def RenS (S S' : Struct) : Prop := ∀ r, S' (r.ren π) = renLL π (S r)

variable {π}

section Gen
variable {α β : Type}

theorem mem_map_inj {f : α → β} (hf : ∀ a b, f a = f b → a = b) {a : α} {l : List α} :
    f a ∈ l.map f ↔ a ∈ l := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.1 h
    rw [hf _ _ he] at hb; exact hb
  · exact List.mem_map_of_mem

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

theorem renL_eq_iff (hπ : ∀ a b, π a = π b → a = b) (a b : List Val) :
    a.map (Val.ren π) = b.map (Val.ren π) ↔ a = b := ⟨renL_inj hπ a b, fun h => by rw [h]⟩

theorem Ref.ren_inj (hπ : ∀ a b, π a = π b → a = b) : ∀ a b : Ref, a.ren π = b.ren π → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [Ref.ren] <;> exact hπ _ _ h

@[simp] theorem ren_srt (v : Val) : (Val.ren π v).srt? = v.srt? := by cases v <;> rfl
@[simp] theorem ren_isBot (v : Val) : (Val.ren π v).isBot = v.isBot := by cases v <;> rfl
@[simp] theorem ren_bot : Val.ren π .bot = .bot := rfl
@[simp] theorem ren_num (n : Nat) : Val.ren π (.num n) = .num n := rfl
@[simp] theorem ren_int (z : Int) : Val.ren π (.int z) = .int z := rfl
@[simp] theorem ren_toInt (v : Val) : (Val.ren π v).toInt = v.toInt := by cases v <;> rfl
@[simp] theorem ren_head (r : Ref) : (r.ren π).head = π r.head := by cases r <;> rfl

theorem noBot_ren (vs : List Val) : noBot (vs.map (Val.ren π)) = noBot vs := by
  simp [noBot, List.all_map, Function.comp_def]

theorem addV_ren (a b : Val) : addV (Val.ren π a) (Val.ren π b) = Val.ren π (addV a b) := by
  cases a <;> cases b <;> rfl
theorem subV_ren (a b : Val) : subV (Val.ren π a) (Val.ren π b) = Val.ren π (subV a b) := by
  cases a <;> cases b <;> rfl
theorem lenV_ren (a : Val) : lenV (Val.ren π a) = Val.ren π (lenV a) := by
  cases a <;> rfl
theorem ltV_ren (a b : Val) : ltV (Val.ren π a) (Val.ren π b) = ltV a b := by
  cases a <;> cases b <;> rfl

theorem domS_ren (D : List Val) (N : Nat) (s : Srt) :
    domS (D.map (Val.ren π)) N s = (domS D N s).map (Val.ren π) := by
  unfold domS
  split
  · simp [List.map_map, Function.comp_def]
  · rw [List.filter_map]; congr 1; congr 1; funext v; simp

theorem tuples_ren (D : List Val) (N : Nat) :
    ∀ ss, tuples (D.map (Val.ren π)) N ss = (tuples D N ss).map (List.map (Val.ren π)) := by
  intro ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [tuples, domS_ren, ih, List.flatMap_map, List.map_flatMap, List.map_map]
    congr 1

theorem getD_ren (l : List Val) (i : Nat) :
    (l.map (Val.ren π)).getD i .bot = Val.ren π (l.getD i .bot) := by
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

theorem evalT_ren (hπ : ∀ a b, π a = π b → a = b) (P : Params) (env : Nat → Val) :
    ∀ t : Term, evalT (renP π P) (renE π env) (Term.ren π t) = Val.ren π (evalT P env t) := by
  intro t
  induction t with
  | var x => rfl
  | const v => rfl
  | arg i => simp only [evalT, Term.ren, renP, getD_ren]
  | mint j xs =>
    simp only [evalT, Term.ren]
    rw [← mintLookup_ren hπ]
    congr 1
    simp [renE, List.map_map, Function.comp_def]
  | principal => rfl
  | add a b iha ihb => simp only [evalT, Term.ren, iha, ihb, addV_ren]
  | sub a b iha ihb => simp only [evalT, Term.ren, iha, ihb, subV_ren]
  | len a ih => simp only [evalT, Term.ren, ih, lenV_ren]

theorem evalTs_ren (hπ : ∀ a b, π a = π b → a = b) (P : Params) (env : Nat → Val)
    (ts : List Term) :
    (ts.map (Term.ren π)).map (evalT (renP π P) (renE π env)) =
      (ts.map (evalT P env)).map (Val.ren π) := by
  simp only [List.map_map, Function.comp_def, evalT_ren hπ]

theorem atomIn_ren (hπ : ∀ a b, π a = π b → a = b) (vs : List Val) (R : List (List Val)) :
    atomIn (vs.map (Val.ren π)) (renLL π R) = atomIn vs R := by
  simp only [atomIn, noBot_ren, renLL]
  congr 1
  exact decide_eq_decide.2 (mem_map_inj (f := List.map (Val.ren π)) (renL_inj hπ))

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

theorem any_map_congr {α β : Type} {l : List α} {f : α → β} {p : β → Bool} {q : α → Bool}
    (h : ∀ a, p (f a) = q a) : (l.map f).any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h, ih]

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

@[simp] theorem ren_eq_num (x : Val) (n : Nat) : (Val.ren π x = .num n) ↔ x = .num n := by
  cases x <;> simp [Val.ren]
@[simp] theorem ren_eq_int (x : Val) (z : Int) : (Val.ren π x = .int z) ↔ x = .int z := by
  cases x <;> simp [Val.ren]

/-- **MC-T10a′, core lemma.** Satisfaction over a fixed local domain commutes
with every injective renaming π of Idents applied to the formula (constants and
heads included), the structure, the parameters and the domain. -/
theorem evalD_ren (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} (hS : RenS π S S') :
    ∀ φ : Formula, ∀ (D : List Val) (N : Nat) (P : Params) env ρ,
      evalD (D.map (Val.ren π)) N S' (renP π P) (Formula.ren π φ) (renE π env) (renR π ρ) =
        evalD D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, evalTs_ren hπ P env ts]
    rw [hS r]
    exact atomIn_ren hπ _ _
  | wit j ts =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, evalTs_ren hπ P env ts, noBot_ren]
    congr 1
    apply decide_eq_decide.2
    have hinj : ∀ a b : Nat × List Val, (a.1, a.2.map (Val.ren π)) = (b.1, b.2.map (Val.ren π)) →
        a = b := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (renL_inj hπ _ _ hab.2)
    exact mem_map_inj (f := fun e : Nat × List Val => (e.1, e.2.map (Val.ren π))) hinj
      (a := (j, ts.map (evalT P env)))
  | xrel X ts =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, evalTs_ren hπ P env ts, renR]
    exact atomIn_ren hπ _ _
  | eq a b =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, evalT_ren hπ P env a, evalT_ren hπ P env b, ren_isBot]
    congr 1
    exact decide_eq_decide.2 ⟨ren_inj hπ _ _, fun e => by rw [e]⟩
  | lt a b =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, evalT_ren hπ P env a, evalT_ren hπ P env b, ltV_ren]
  | invk o =>
    intro D N P env ρ
    cases P with
    | mk args wit minted principal invoked =>
    simp only [evalD, Formula.ren, renP]
    cases invoked with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact decide_eq_decide.2 ⟨fun e => hπ _ _ e, fun e => by rw [e]⟩
  | invkBot =>
    intro D N P env ρ
    cases P with
    | mk args wit minted principal invoked =>
    cases invoked <;> rfl
  | neg φ ih =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, ih]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, ih1, ih2]
  | ex x s φ ih | all x s φ ih =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, domS_ren, List.any_map, List.all_map, Function.comp_def,
      setE_ren, ih]
  | ifp X xs φ ts ih =>
    intro D N P env ρ
    have hs : ∀ R a,
        (fun R a => evalD (D.map (Val.ren π)) N S' (renP π P) (Formula.ren π φ)
          (bindL (renE π env) (xs.map Prod.fst) a) (setR (renR π ρ) X R))
          (renLL π R) (a.map (Val.ren π)) =
        (fun R a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)) R a := by
      intro R a
      simp only [bindL_ren, setR_ren, ih]
    simp only [evalD, Formula.ren]
    rw [tuples_ren, ← renLL, ifpLoop_ren hπ hs, evalTs_ren hπ P env ts]
    exact atomIn_ren hπ _ _
  | tc xs ys φ ss ts ih =>
    intro D N P env ρ
    have he : ∀ a b,
        (fun a b => evalD (D.map (Val.ren π)) N S' (renP π P) (Formula.ren π φ)
          (bindL (bindL (renE π env) (xs.map Prod.fst) a) (ys.map Prod.fst) b) (renR π ρ))
          (a.map (Val.ren π)) (b.map (Val.ren π)) =
        (fun a b => evalD D N S P φ (bindL (bindL env (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ)
          a b := by
      intro a b
      simp only [bindL_ren, ih]
    simp only [evalD, Formula.ren]
    rw [tuples_ren, ← renLL, evalTs_ren hπ P env ss, tcReach_ren hπ he, evalTs_ren hπ P env ts]
    exact atomIn_ren hπ _ _
  | count t xs φ ih =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, tuples_ren, List.countP_map, Function.comp_def, bindL_ren, ih,
      evalT_ren hπ P env t, ren_eq_num]
  | sum t xs u φ ih =>
    intro D N P env ρ
    simp only [evalD, Formula.ren, tuples_ren, List.map_map, Function.comp_def, bindL_ren, ih,
      evalT_ren hπ P _ u, ren_toInt, evalT_ren hπ P env t, ren_eq_int]

@[simp] theorem Term.cost_ren (t : Term) : (Term.ren π t).cost = t.cost := by
  induction t <;> simp_all [Term.ren, Term.cost]

@[simp] theorem Terms.cost_ren (ts : List Term) : Terms.cost (ts.map (Term.ren π)) = Terms.cost ts := by
  simp [Terms.cost, List.map_map, Function.comp_def]

theorem costD_ren (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} (hS : RenS π S S') :
    ∀ φ : Formula, ∀ (D : List Val) (N : Nat) (P : Params) env ρ,
      costD (D.map (Val.ren π)) N S' (renP π P) (Formula.ren π φ) (renE π env) (renR π ρ) =
        costD D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro D N P env ρ
    simp only [costD, Formula.ren, evalTs_ren hπ P env ts, Terms.cost_ren]
    rw [hS r, atomIn_ren hπ]
  | wit j ts =>
    intro D N P env ρ
    simp only [costD, Formula.ren, evalTs_ren hπ P env ts, Terms.cost_ren]
    have hinj : ∀ a b : Nat × List Val, (a.1, a.2.map (Val.ren π)) = (b.1, b.2.map (Val.ren π)) →
        a = b := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 (renL_inj hπ _ _ hab.2)
    have := mem_map_inj (f := fun e : Nat × List Val => (e.1, e.2.map (Val.ren π))) hinj
      (a := (j, ts.map (evalT P env))) (l := P.wit)
    have e2 : decide ((j, (ts.map (evalT P env)).map (Val.ren π)) ∈ (renP π P).wit) =
        decide ((j, ts.map (evalT P env)) ∈ P.wit) :=
      decide_eq_decide.2 this
    rw [e2]
  | xrel X ts => intro D N P env ρ; simp only [costD, Formula.ren, Terms.cost_ren]
  | eq a b | lt a b => intro D N P env ρ; simp only [costD, Formula.ren, Term.cost_ren]
  | invk | invkBot => intro D N P env ρ; rfl
  | neg φ ih => intro D N P env ρ; simp only [costD, Formula.ren, ih]
  | conj φ ψ ih1 ih2 =>
    intro D N P env ρ
    simp only [costD, Formula.ren, ih1, ih2, evalD_ren hπ hS φ]
  | disj φ ψ ih1 ih2 =>
    intro D N P env ρ
    simp only [costD, Formula.ren, ih1, ih2]
  | ex x s φ ih | all x s φ ih =>
    intro D N P env ρ
    simp only [costD, Formula.ren, domS_ren, List.map_map, Function.comp_def, setE_ren, ih]
  | ifp X xs φ ts ih =>
    intro D N P env ρ
    have hs : ∀ R a,
        (fun R a => evalD (D.map (Val.ren π)) N S' (renP π P) (Formula.ren π φ)
          (bindL (renE π env) (xs.map Prod.fst) a) (setR (renR π ρ) X R))
          (renLL π R) (a.map (Val.ren π)) =
        (fun R a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) (setR ρ X R)) R a := by
      intro R a
      simp only [bindL_ren, setR_ren, evalD_ren hπ hS φ]
    simp only [costD, Formula.ren, Terms.cost_ren]
    rw [tuples_ren, ← renLL, ifpStages_ren hπ hs]
    simp only [renLL, List.map_map, Function.comp_def]
    congr 2
    congr 1
    funext R
    congr 1
    congr 1
    funext a
    have := ih D N P (bindL env (xs.map Prod.fst) a) (setR ρ X R)
    rw [← bindL_ren, ← setR_ren] at this
    exact this
  | tc xs ys φ ss ts ih =>
    intro D N P env ρ
    simp only [costD, Formula.ren, tuples_ren, List.map_map, Function.comp_def, bindL_ren, ih,
      Terms.cost_ren]
  | count t xs φ ih =>
    intro D N P env ρ
    simp only [costD, Formula.ren, tuples_ren, List.map_map, Function.comp_def, bindL_ren, ih,
      Term.cost_ren]
  | sum t xs u φ ih =>
    intro D N P env ρ
    simp only [costD, Formula.ren, tuples_ren, List.map_map, Function.comp_def, bindL_ren, ih,
      Term.cost_ren]

/-! ### Syntax under renaming -/

@[simp] theorem Term.consts_ren (t : Term) : (Term.ren π t).consts = t.consts.map (Val.ren π) := by
  induction t <;> simp_all [Term.ren, Term.consts]
@[simp] theorem Term.args_ren (t : Term) : (Term.ren π t).args = t.args := by
  induction t <;> simp_all [Term.ren, Term.args]
@[simp] theorem Term.mints_ren (t : Term) : (Term.ren π t).mints = t.mints := by
  induction t <;> simp_all [Term.ren, Term.mints]
@[simp] theorem Term.usesPrin_ren (t : Term) : (Term.ren π t).usesPrin = t.usesPrin := by
  induction t <;> simp_all [Term.ren, Term.usesPrin]

@[simp] theorem Terms.consts_ren (ts : List Term) :
    Terms.consts (ts.map (Term.ren π)) = (Terms.consts ts).map (Val.ren π) := by
  simp [Terms.consts, List.flatMap_map, List.map_flatMap]
@[simp] theorem Terms.args_ren (ts : List Term) : Terms.args (ts.map (Term.ren π)) = Terms.args ts := by
  simp [Terms.args, List.flatMap_map]
@[simp] theorem Terms.mints_ren (ts : List Term) : Terms.mints (ts.map (Term.ren π)) = Terms.mints ts := by
  simp [Terms.mints, List.flatMap_map]
@[simp] theorem Terms.usesPrin_ren (ts : List Term) :
    Terms.usesPrin (ts.map (Term.ren π)) = Terms.usesPrin ts := by
  simp [Terms.usesPrin, List.any_map, Function.comp_def]

@[simp] theorem Formula.refs_ren (φ : Formula) : (Formula.ren π φ).refs = φ.refs.map (Ref.ren π) := by
  induction φ <;> simp_all [Formula.ren, Formula.refs]
@[simp] theorem Formula.consts_ren (φ : Formula) :
    (Formula.ren π φ).consts = φ.consts.map (Val.ren π) := by
  induction φ <;> simp_all [Formula.ren, Formula.consts, Val.ren]
@[simp] theorem Formula.args_ren (φ : Formula) : (Formula.ren π φ).args = φ.args := by
  induction φ <;> simp_all [Formula.ren, Formula.args]
@[simp] theorem Formula.mints_ren (φ : Formula) : (Formula.ren π φ).mints = φ.mints := by
  induction φ <;> simp_all [Formula.ren, Formula.mints]
@[simp] theorem Formula.wits_ren (φ : Formula) : (Formula.ren π φ).wits = φ.wits := by
  induction φ <;> simp_all [Formula.ren, Formula.wits]
@[simp] theorem Formula.usesPrin_ren (φ : Formula) : (Formula.ren π φ).usesPrin = φ.usesPrin := by
  induction φ <;> simp_all [Formula.ren, Formula.usesPrin]
@[simp] theorem Formula.usesInvk_ren (φ : Formula) : (Formula.ren π φ).usesInvk = φ.usesInvk := by
  induction φ <;> simp_all [Formula.ren, Formula.usesInvk]
@[simp] theorem Formula.cntAr_ren (φ : Formula) : (Formula.ren π φ).cntAr = φ.cntAr := by
  induction φ <;> simp_all [Formula.ren, Formula.cntAr]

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

theorem headVals_ren {S S' : Struct} (hS : RenS π S S') (rs : List Ref) :
    headVals (rs.map (Ref.ren π)) S' = (headVals rs S).map (Val.ren π) := by
  unfold headVals
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext a; rw [hS a]; simp [renLL, List.map_flatten]

theorem filter_domOK_ren (l : List Val) :
    (l.map (Val.ren π)).filter domOK = (l.filter domOK).map (Val.ren π) := by
  rw [List.filter_map]; congr 1; congr 1; funext v; cases v <;> rfl

theorem mvals_ren (as ms ws : List Nat) (pr iv : Bool) (P : Params) :
    mvals as ms ws pr iv (renP π P) = (mvals as ms ws pr iv P).map (Val.ren π) := by
  rcases P with ⟨args, wit, minted, principal, invoked⟩
  cases invoked <;> cases pr <;> cases iv <;>
    simp only [mvals, renP, List.map_append, List.map_flatMap, List.flatMap_map, List.filter_map,
      Function.comp_def, List.map_map, getD_ren, Option.map, Option.toList, List.map_cons,
      List.map_nil, ite_true, ite_false, Bool.false_eq_true] <;> rfl

theorem dom_ren (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} (hS : RenS π S S') (φ : Formula)
    (ts : List Term) (P : Params) :
    dom (Formula.ren π φ) (ts.map (Term.ren π)) S' (renP π P) = (dom φ ts S P).map (Val.ren π) := by
  unfold dom
  rw [← dedup_ren hπ, ← filter_domOK_ren]
  congr 2
  simp only [Formula.refs_ren, headVals_ren hS, Formula.consts_ren, Terms.consts_ren,
    Formula.args_ren, Terms.args_ren, Formula.mints_ren, Terms.mints_ren, Formula.wits_ren,
    Formula.usesPrin_ren, Terms.usesPrin_ren, Formula.usesInvk_ren, mvals_ren, ← List.map_append]

theorem evalQ_shape {T : List (List Val)} {p p' : List Val → Bool} {o o' : List Val → List Val}
    (hp : ∀ a, p' (a.map (Val.ren π)) = p a) (ho : ∀ a, o' (a.map (Val.ren π)) = (o a).map (Val.ren π)) :
    (((T.map (List.map (Val.ren π))).filter p').map o').filter noBot =
      renLL π (((T.filter p).map o).filter noBot) := by
  rw [filter_map_congr (k := o) (m := List.map (Val.ren π)) hp ho]
  unfold renLL
  rw [List.filter_map]
  congr 1; congr 1; funext v; simp [Function.comp_def, noBot_ren]

theorem env0_ren : renE π env0 = env0 := rfl
theorem ρ0_ren : renR π ρ0 = ρ0 := rfl

/-- **MC-T10a′ (𝓛1) for sentences.** For every injective renaming π of Idents —
which may move the formula's constants and heads — `eval(πφ, πS, ππ̄) =
eval(φ, S, π̄)` and the E₀ charge is equal. -/
theorem eval_generic (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} (hS : RenS π S S')
    (φ : Formula) (P : Params) :
    eval (Formula.ren π φ) S' (renP π P) = eval φ S P ∧
      cost (Formula.ren π φ) S' (renP π P) = cost φ S P := by
  have hd := dom_ren hπ hS φ [] P
  simp only [List.map_nil] at hd
  unfold eval cost numBound
  simp only [hd, List.length_map, Formula.cntAr_ren]
  exact ⟨evalD_ren hπ hS φ _ _ P env0 ρ0, costD_ren hπ hS φ _ _ P env0 ρ0⟩

/-- **MC-T10a′ for queries.** `evalQ(πq, πS, ππ̄) = π·evalQ(q, S, π̄)` and the
query charge is equal. -/
theorem evalQ_generic (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} (hS : RenS π S S')
    (q : Query) (P : Params) :
    evalQ (Query.ren π q) S' (renP π P) = renLL π (evalQ q S P) ∧
      costQ (Query.ren π q) S' (renP π P) = costQ q S P := by
  have hd := dom_ren hπ hS q.φ q.out P
  constructor
  · unfold evalQ numBound
    simp only [Query.ren, hd, List.length_map, Formula.cntAr_ren]
    rw [tuples_ren]
    apply evalQ_shape
    · intro a
      rw [← env0_ren (π := π), bindL_ren, ← ρ0_ren (π := π)]
      exact evalD_ren hπ hS q.φ _ _ P _ ρ0
    · intro a
      rw [← env0_ren (π := π), bindL_ren, evalTs_ren hπ P _ q.out]
      rfl
  · unfold costQ numBound
    simp only [Query.ren, hd, List.length_map, Formula.cntAr_ren, Terms.cost_ren, tuples_ren,
      List.map_map, Function.comp_def]
    congr 2
    congr 1
    funext a
    rw [← env0_ren (π := π), bindL_ren, ← ρ0_ren (π := π)]
    exact costD_ren hπ hS q.φ _ _ P _ ρ0

end Ren

end Quintessence.C41
