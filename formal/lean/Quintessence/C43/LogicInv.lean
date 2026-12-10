import Quintessence.C43.Logic

/-!
# Invariance of Model-C4.2's L₀ and E₀: locality (MC-T4(a–c)), set-extensionality
(MC-T4(d), 𝓛6′) and renaming genericity (MC-T10a′, MC-T14′(a))

Status: **Machine-checked.** One induction (`evalD_inv`, `costE_inv`) relates a
formula over `(D, S, π̄, env, ρ)` to its renaming over `(D′, S′, π̄′, π·env, ρ′)`
where
* π is any **injective** renaming of Idents (constants and heads move too);
* `D′` is a permutation of `π·D`;
* every `S′(π·r)`, `r ∈ refs φ`, has the same members as `π·S(r)` (any order,
  any duplication);
* `ρ′(X)` has the same members as `π·ρ(X)`;
* `π̄′` is related to `π̄` by `PRel` (arguments renamed; witness and minted sets
  equal up to order; `z_j` lookups commute).

Taking `π = id` gives locality and set-extensionality; taking `S′ = π·S`,
`π̄′ = π·π̄` gives genericity. All three hold for `eval`, `evalQ` (as a set),
and for the FS-12.7 charges `E₀^u` and `costQ^u` at **every** cell width `u`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

/-! ## Renaming -/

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

def renLL (R : List (List Val)) : List (List Val) := R.map (List.map (Val.ren π))
def renE (env : Nat → Val) : Nat → Val := fun y => Val.ren π (env y)
def renP (P : Params) : Params where
  args := P.args.map (Val.ren π)
  wit := P.wit.map (fun e => (e.1, e.2.map (Val.ren π)))
  minted := P.minted.map (fun e => (e.1, e.2.1.map (Val.ren π), π e.2.2))
  principal := Val.ren π P.principal
  invoked := P.invoked.map π

end Ren

/-! ## Basic facts about renaming -/

section Basic
variable {π : Nat → Nat}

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
@[simp] theorem ren_domOK (v : Val) : domOK (Val.ren π v) = domOK v := by cases v <;> rfl
@[simp] theorem cellsV_ren (u : Nat) (v : Val) : cellsV u (Val.ren π v) = cellsV u v := by
  cases v <;> rfl
@[simp] theorem ren_eq_num (x : Val) (n : Nat) : (Val.ren π x = .num n) ↔ x = .num n := by
  cases x <;> simp [Val.ren]
@[simp] theorem ren_eq_int (x : Val) (z : Int) : (Val.ren π x = .int z) ↔ x = .int z := by
  cases x <;> simp [Val.ren]

theorem cellsT_ren (u : Nat) (vs : List Val) : cellsT u (vs.map (Val.ren π)) = cellsT u vs := by
  simp [cellsT, List.map_map, Function.comp_def]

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

theorem getD_ren (l : List Val) (i : Nat) :
    (l.map (Val.ren π)).getD i .bot = Val.ren π (l.getD i .bot) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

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

theorem unbind_ren (env : Nat → Val) (xs : List Nat) :
    unbind (renE π env) xs = renE π (unbind env xs) := by
  funext y; simp only [unbind, renE]; split <;> rfl

theorem env0_ren : renE π env0 = env0 := rfl

@[simp] theorem renE_isBot (env : Nat → Val) (x : Nat) : (renE π env x).isBot = (env x).isBot := by
  simp [renE]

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

/-! ### Syntax under renaming -/

@[simp] theorem Term.consts_ren (t : Term) : (Term.ren π t).consts = t.consts.map (Val.ren π) := by
  induction t <;> simp_all [Term.ren, Term.consts]
@[simp] theorem Term.args_ren (t : Term) : (Term.ren π t).args = t.args := by
  induction t <;> simp_all [Term.ren, Term.args]
@[simp] theorem Term.mints_ren (t : Term) : (Term.ren π t).mints = t.mints := by
  induction t <;> simp_all [Term.ren, Term.mints]
@[simp] theorem Term.mintAr_ren (t : Term) : (Term.ren π t).mintAr = t.mintAr := by
  induction t <;> simp_all [Term.ren, Term.mintAr]
@[simp] theorem Term.usesPrin_ren (t : Term) : (Term.ren π t).usesPrin = t.usesPrin := by
  induction t <;> simp_all [Term.ren, Term.usesPrin]
@[simp] theorem Term.vars_ren (t : Term) : (Term.ren π t).vars = t.vars := by
  induction t <;> simp_all [Term.ren, Term.vars]
@[simp] theorem isBare_ren (t : Term) : isBare (Term.ren π t) = isBare t := by
  cases t <;> rfl
@[simp] theorem Term.sortOf_ren (xs : List (Nat × Srt)) (asig : List Srt) (t : Term) :
    (Term.ren π t).sortOf xs asig = t.sortOf xs asig := by
  cases t <;> simp [Term.ren, Term.sortOf]

@[simp] theorem Terms.consts_ren (ts : List Term) :
    Terms.consts (ts.map (Term.ren π)) = (Terms.consts ts).map (Val.ren π) := by
  simp [Terms.consts, List.flatMap_map, List.map_flatMap]
@[simp] theorem Terms.args_ren (ts : List Term) : Terms.args (ts.map (Term.ren π)) = Terms.args ts := by
  simp [Terms.args, List.flatMap_map]
@[simp] theorem Terms.mints_ren (ts : List Term) : Terms.mints (ts.map (Term.ren π)) = Terms.mints ts := by
  simp [Terms.mints, List.flatMap_map]
@[simp] theorem Terms.mintAr_ren (ts : List Term) :
    Terms.mintAr (ts.map (Term.ren π)) = Terms.mintAr ts := by
  simp [Terms.mintAr, List.flatMap_map]
@[simp] theorem Terms.usesPrin_ren (ts : List Term) :
    Terms.usesPrin (ts.map (Term.ren π)) = Terms.usesPrin ts := by
  simp [Terms.usesPrin, List.any_map, Function.comp_def]
@[simp] theorem Terms.vars_ren (ts : List Term) : Terms.vars (ts.map (Term.ren π)) = Terms.vars ts := by
  simp [Terms.vars, List.flatMap_map]

@[simp] theorem Formula.refs_ren (φ : Formula) : (Formula.ren π φ).refs = φ.refs.map (Ref.ren π) := by
  induction φ <;> simp_all [Formula.ren, Formula.refs]
@[simp] theorem Formula.consts_ren (φ : Formula) :
    (Formula.ren π φ).consts = φ.consts.map (Val.ren π) := by
  induction φ <;> simp_all [Formula.ren, Formula.consts, Val.ren]
@[simp] theorem Formula.args_ren (φ : Formula) : (Formula.ren π φ).args = φ.args := by
  induction φ <;> simp_all [Formula.ren, Formula.args]
@[simp] theorem Formula.mints_ren (φ : Formula) : (Formula.ren π φ).mints = φ.mints := by
  induction φ <;> simp_all [Formula.ren, Formula.mints]
@[simp] theorem Formula.mintAr_ren (φ : Formula) : (Formula.ren π φ).mintAr = φ.mintAr := by
  induction φ <;> simp_all [Formula.ren, Formula.mintAr]
@[simp] theorem Formula.wits_ren (φ : Formula) : (Formula.ren π φ).wits = φ.wits := by
  induction φ <;> simp_all [Formula.ren, Formula.wits]
@[simp] theorem Formula.usesPrin_ren (φ : Formula) : (Formula.ren π φ).usesPrin = φ.usesPrin := by
  induction φ <;> simp_all [Formula.ren, Formula.usesPrin]
@[simp] theorem Formula.usesInvk_ren (φ : Formula) : (Formula.ren π φ).usesInvk = φ.usesInvk := by
  induction φ <;> simp_all [Formula.ren, Formula.usesInvk]
@[simp] theorem Formula.cntAr_ren (φ : Formula) : (Formula.ren π φ).cntAr = φ.cntAr := by
  induction φ <;> simp_all [Formula.ren, Formula.cntAr]
@[simp] theorem Formula.fv_ren (φ : Formula) : (Formula.ren π φ).fv = φ.fv := by
  induction φ <;> simp_all [Formula.ren, Formula.fv]

@[simp] theorem unboundV_ren (Γ : SCtx) (env : Nat → Val) (xs : List Nat) :
    unboundV Γ (renE π env) xs = unboundV Γ env xs := by
  simp [unboundV]

@[simp] theorem Uf_ren (Γ : SCtx) (env : Nat → Val) (φ : Formula) :
    Uf Γ (renE π env) (Formula.ren π φ) = Uf Γ env φ := by
  simp [Uf]

theorem groundT_ren (env : Nat → Val) (t : Term) : groundT (renE π env) (Term.ren π t) = groundT env t := by
  simp [groundT]

theorem groundT_ren' (env : Nat → Val) : groundT (renE π env) ∘ Term.ren π = groundT env := by
  funext t; exact groundT_ren env t

end Basic

/-! ## Related parameter tuples -/

/-- `π̄′` is related to `π̄` under π: arguments renamed; witness and minted sets
equal (any order) to the renamed ones; `z_j` lookups commute with π. -/
structure PRel (π : Nat → Nat) (P P' : Params) : Prop where
  args : P'.args = P.args.map (Val.ren π)
  wit : SetEq P'.wit (P.wit.map (fun e => (e.1, e.2.map (Val.ren π))))
  minted : SetEq P'.minted (P.minted.map (fun e => (e.1, e.2.1.map (Val.ren π), π e.2.2)))
  look : ∀ j t, mintLookup P' j (t.map (Val.ren π)) = Val.ren π (mintLookup P j t)
  prin : P'.principal = Val.ren π P.principal
  inv : P'.invoked = P.invoked.map π

theorem PRel.renP {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (P : Params) :
    PRel π P (renP π P) :=
  ⟨rfl, SetEq.refl _, SetEq.refl _, mintLookup_ren hπ P, rfl, rfl⟩

/-- Relation on structures for the references `rs`. -/
def SRel (π : Nat → Nat) (rs : List Ref) (S S' : Struct) : Prop :=
  ∀ r ∈ rs, SetEq (S' (r.ren π)) (renLL π (S r))

/-- Relation on relation-variable valuations. -/
def RRel (π : Nat → Nat) (ρ ρ' : Nat → List (List Val)) : Prop :=
  ∀ X, SetEq (ρ' X) (renLL π (ρ X))

section Gen

theorem SetEq.flatMap_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a, SetEq (f a) (g a)) :
    SetEq (l.flatMap f) (l.flatMap g) := by
  intro x; simp only [List.mem_flatMap]
  exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, ha, (h a x).1 hx⟩, fun ⟨a, ha, hx⟩ => ⟨a, ha, (h a x).2 hx⟩⟩

theorem cmpC_inv {π : Nat → Nat} (u : Nat) (v v' : Val) : cmpC u (Val.ren π v) (Val.ren π v') = cmpC u v v' := by
  simp [cmpC]

theorem any_perm_map {α β : Type} {l' : List β} {l : List α} {f : α → β} (h : l'.Perm (l.map f))
    {p' : β → Bool} {p : α → Bool} (hp : ∀ a, p' (f a) = p a) : l'.any p' = l.any p := by
  rw [h.any_eq, List.any_map]; congr 1; funext a; exact hp a

theorem all_perm_map {α β : Type} {l' : List β} {l : List α} {f : α → β} (h : l'.Perm (l.map f))
    {p' : β → Bool} {p : α → Bool} (hp : ∀ a, p' (f a) = p a) : l'.all p' = l.all p := by
  rw [h.all_eq, List.all_map]; congr 1; funext a; exact hp a

theorem countP_perm_map {α β : Type} {l' : List β} {l : List α} {f : α → β} (h : l'.Perm (l.map f))
    {p' : β → Bool} {p : α → Bool} (hp : ∀ a, p' (f a) = p a) : l'.countP p' = l.countP p := by
  rw [h.countP_eq, List.countP_map]; congr 1; funext a; exact hp a

theorem sumI_perm {l1 l2 : List Int} (h : l1.Perm l2) : sumI l1 = sumI l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumI, ih]
  | swap x y l => simp only [sumI]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem SetEq.any_map {α β : Type} {l' : List β} {l : List α} {f : α → β} (h : SetEq l' (l.map f))
    {p' : β → Bool} {p : α → Bool} (hp : ∀ a, p' (f a) = p a) : l'.any p' = l.any p := by
  rw [h.any, List.any_map]; congr 1; funext a; exact hp a


end Gen

section Inv
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem renLL_mem {R : List (List Val)} {a : List Val} :
    a.map (Val.ren π) ∈ renLL π R ↔ a ∈ R :=
  mem_map_inj (renL_inj hπ)

theorem atomIn_inv {R' R : List (List Val)} (h : SetEq R' (renLL π R)) (vs : List Val) :
    atomIn (vs.map (Val.ren π)) R' = atomIn vs R := by
  simp only [atomIn, noBot_ren]
  congr 1
  exact decide_eq_decide.2 ((h _).trans (renLL_mem hπ))

theorem RRel.setR {ρ ρ' : Nat → List (List Val)} (h : RRel π ρ ρ') (X : Nat)
    {R R' : List (List Val)} (hR : SetEq R' (renLL π R)) : RRel π (setR ρ X R) (setR ρ' X R') := by
  intro Y
  show SetEq (if Y = X then R' else ρ' Y) (renLL π (if Y = X then R else ρ Y))
  split
  · exact hR
  · exact h Y

theorem RRel.ρ0 : RRel π ρ0 ρ0 := fun _ => SetEq.refl _

theorem SetEq.renLL {R1 R2 : List (List Val)} (h : SetEq R1 R2) :
    SetEq (renLL π R1) (renLL π R2) := h.map _

theorem renLL_append (A B : List (List Val)) : renLL π (A ++ B) = renLL π A ++ renLL π B := by
  simp [renLL]

theorem renLL_nil_iff (A : List (List Val)) : renLL π A = [] ↔ A = [] := by
  simp [renLL]

/-! ### Terms -/

variable {P P' : Params}

theorem witRel_rel (hP : PRel π P P') (j : Nat) : SetEq (witRel P' j) (renLL π (witRel P j)) := by
  intro x
  simp only [witRel, renLL, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ((hP.wit e).1 he)
    exact ⟨e0.2, ⟨e0, ⟨he0, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨e0, ⟨he0, hj⟩, rfl⟩, rfl⟩
    refine ⟨(e0.1, e0.2.map (Val.ren π)), ⟨(hP.wit _).2 (List.mem_map_of_mem he0), hj⟩, rfl⟩


theorem evalT_inv (hP : PRel π P P') (env : Nat → Val) :
    ∀ t : Term, evalT P' (renE π env) (Term.ren π t) = Val.ren π (evalT P env t) := by
  intro t
  induction t with
  | var x => rfl
  | const v => rfl
  | arg i => simp only [evalT, Term.ren, hP.args, getD_ren]
  | mint j xs =>
    simp only [evalT, Term.ren]
    rw [← hP.look]
    congr 1
    simp [renE, List.map_map, Function.comp_def]
  | principal => simp only [evalT, Term.ren, hP.prin]
  | add a b iha ihb => simp only [evalT, Term.ren, iha, ihb, addV_ren]
  | sub a b iha ihb => simp only [evalT, Term.ren, iha, ihb, subV_ren]
  | len a ih => simp only [evalT, Term.ren, ih, lenV_ren]

theorem evalTs_inv (hP : PRel π P P') (env : Nat → Val) (ts : List Term) :
    (ts.map (Term.ren π)).map (evalT P' (renE π env)) = (ts.map (evalT P env)).map (Val.ren π) := by
  simp only [List.map_map, Function.comp_def, evalT_inv hπ hP]

theorem tcost_inv (hP : PRel π P P') (u : Nat) (env : Nat → Val) :
    ∀ t : Term, tcost u P' (renE π env) (Term.ren π t) = tcost u P env t := by
  intro t
  induction t with
  | mint j xs =>
    simp only [tcost, Term.ren]
    have : xs.map (renE π env) = (xs.map env).map (Val.ren π) := by simp [renE, List.map_map, Function.comp_def]
    rw [this, cellsT_ren]
  | add a b iha ihb | sub a b iha ihb =>
    simp only [tcost, Term.ren, iha, ihb, evalT_inv hπ hP, cellsV_ren]
  | len a ih => simp only [tcost, Term.ren, ih]
  | _ => rfl

/-! ### Domains -/

variable {D D' : List Val}

theorem domS_perm (hD : D'.Perm (D.map (Val.ren π))) (N : Nat) (s : Srt) :
    (domS D' N s).Perm ((domS D N s).map (Val.ren π)) := by
  unfold domS
  split
  · simp only [List.map_map]
    apply List.Perm.of_eq
    congr 1
  · refine (hD.filter _).trans ?_
    rw [List.filter_map]
    apply List.Perm.of_eq
    congr 2; funext v; simp

theorem tuples_perm (hD : D'.Perm (D.map (Val.ren π))) (N : Nat) :
    ∀ ss, (tuples D' N ss).Perm (renLL π (tuples D N ss)) := by
  intro ss
  induction ss with
  | nil => exact List.Perm.refl _
  | cons s ss ih =>
    simp only [tuples]
    refine (perm_flatMap_left (fun v _ => ih.map (v :: ·))).trans ?_
    refine ((domS_perm hπ hD N s).flatMap_right _).trans ?_
    rw [List.flatMap_map]
    apply List.Perm.of_eq
    simp only [renLL, List.map_flatMap, List.map_map]
    rfl

/-! ### IFP / TC / BFS iteration -/

theorem ifpIter_rel {cands' cands : List (List Val)} (hc : SetEq cands' (renLL π cands))
    {step' step : List (List Val) → List Val → Bool}
    (hs : ∀ R' R, SetEq R' (renLL π R) → ∀ a, step' R' (a.map (Val.ren π)) = step R a) :
    ∀ n X' X, SetEq X' (renLL π X) →
      LRel (fun A' A => SetEq A' (renLL π A)) (ifpIter cands' step' n X') (ifpIter cands step n X) := by
  intro n
  induction n with
  | zero => intro X' X hX; exact LRel.cons hX LRel.nil
  | succ n ih =>
    intro X' X hX
    have hnew : SetEq (cands'.filter (fun a => !decide (a ∈ X') && step' X' a))
        (renLL π (cands.filter (fun a => !decide (a ∈ X) && step X a))) := by
      intro x
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, renLL,
        List.mem_map]
      constructor
      · rintro ⟨hx, hn, hst⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ((hc x).1 hx)
        refine ⟨a, ⟨ha, fun hm => hn ((hX _).2 ((renLL_mem hπ).2 hm)), ?_⟩, rfl⟩
        rw [← hs X' X hX a]; exact hst
      · rintro ⟨a, ⟨ha, hn, hst⟩, rfl⟩
        refine ⟨(hc _).2 (List.mem_map_of_mem ha), fun hm => hn ((renLL_mem hπ).1 ((hX _).1 hm)), ?_⟩
        rw [hs X' X hX a]; exact hst
    simp only [ifpIter]
    by_cases he : cands.filter (fun a => !decide (a ∈ X) && step X a) = []
    · have he' : cands'.filter (fun a => !decide (a ∈ X') && step' X' a) = [] := by
        rw [hnew.nil_iff, he]; rfl
      simp only [he, he', ite_true]
      exact LRel.cons hX LRel.nil
    · have he' : cands'.filter (fun a => !decide (a ∈ X') && step' X' a) ≠ [] := by
        rw [Ne, hnew.nil_iff, renLL_nil_iff hπ]; exact he
      simp only [he, he', ite_false]
      refine LRel.cons hX (ih _ _ ?_)
      rw [renLL_append hπ]; exact hX.append hnew

theorem ifpStages_rel {cands' cands : List (List Val)} (hc : cands'.Perm (renLL π cands))
    {step' step : List (List Val) → List Val → Bool}
    (hs : ∀ R' R, SetEq R' (renLL π R) → ∀ a, step' R' (a.map (Val.ren π)) = step R a) :
    LRel (fun A' A => SetEq A' (renLL π A)) (ifpStages cands' step') (ifpStages cands step) := by
  unfold ifpStages
  rw [hc.length_eq]
  have : (renLL π cands).length = cands.length := by simp [renLL]
  rw [this]
  exact ifpIter_rel hπ (SetEq.of_perm hc) hs _ [] [] (SetEq.refl _)

theorem ifpLoop_rel {cands' cands : List (List Val)} (hc : cands'.Perm (renLL π cands))
    {step' step : List (List Val) → List Val → Bool}
    (hs : ∀ R' R, SetEq R' (renLL π R) → ∀ a, step' R' (a.map (Val.ren π)) = step R a) :
    SetEq (ifpLoop cands' step') (renLL π (ifpLoop cands step)) :=
  (ifpStages_rel hπ hc hs).getLastD (SetEq.refl _)

theorem tcReach_rel {cands' cands : List (List Val)} (hc : cands'.Perm (renLL π cands))
    {edge' edge : List Val → List Val → Bool}
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) (s : List Val) :
    SetEq (tcReach cands' edge' (s.map (Val.ren π))) (renLL π (tcReach cands edge s)) := by
  unfold tcReach
  apply ifpLoop_rel hπ hc
  intro R' R hR b
  rw [he]
  congr 1
  exact SetEq.any_map hR (fun a => he a b)

theorem bfs_rel {cands' cands : List (List Val)} (hc : SetEq cands' (renLL π cands))
    {edge' edge : List Val → List Val → Bool}
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) :
    ∀ n fr' fr vi' vi, SetEq fr' (renLL π fr) → SetEq vi' (renLL π vi) →
      LRel (fun A' A => SetEq A' (renLL π A)) (bfs cands' edge' n fr' vi') (bfs cands edge n fr vi) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; exact LRel.nil
  | succ n ih =>
    intro fr' fr vi' vi hfr hvi
    have hnx : SetEq (cands'.filter (fun b => !decide (b ∈ vi') && fr'.any (fun a => edge' a b)))
        (renLL π (cands.filter (fun b => !decide (b ∈ vi) && fr.any (fun a => edge a b)))) := by
      intro x
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, renLL,
        List.mem_map]
      constructor
      · rintro ⟨hx, hn, hst⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ((hc x).1 hx)
        refine ⟨a, ⟨ha, fun hm => hn ((hvi _).2 ((renLL_mem hπ).2 hm)), ?_⟩, rfl⟩
        rw [← SetEq.any_map hfr (p' := fun x => edge' x (a.map (Val.ren π))) (fun b => he b a)]; exact hst
      · rintro ⟨a, ⟨ha, hn, hst⟩, rfl⟩
        refine ⟨(hc _).2 (List.mem_map_of_mem ha), fun hm => hn ((renLL_mem hπ).1 ((hvi _).1 hm)), ?_⟩
        rw [SetEq.any_map hfr (p' := fun x => edge' x (a.map (Val.ren π))) (fun b => he b a)]; exact hst
    simp only [bfs]
    by_cases hz : cands.filter (fun b => !decide (b ∈ vi) && fr.any (fun a => edge a b)) = []
    · have hz' : cands'.filter (fun b => !decide (b ∈ vi') && fr'.any (fun a => edge' a b)) = [] := by
        rw [hnx.nil_iff, hz]; rfl
      simp only [hz, hz', ite_true]; exact LRel.nil
    · have hz' : cands'.filter (fun b => !decide (b ∈ vi') && fr'.any (fun a => edge' a b)) ≠ [] := by
        rw [Ne, hnx.nil_iff, renLL_nil_iff hπ]; exact hz
      simp only [hz, hz', ite_false]
      refine LRel.cons hnx (ih _ _ _ _ hnx ?_)
      rw [renLL_append hπ]; exact hvi.append hnx

theorem layers_rel {cands' cands : List (List Val)} (hc : cands'.Perm (renLL π cands))
    {edge' edge : List Val → List Val → Bool}
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) (a : List Val) :
    LRel (fun A' A => SetEq A' (renLL π A)) (layers cands' edge' (a.map (Val.ren π)))
      (layers cands edge a) := by
  unfold layers
  rw [hc.length_eq]
  have : (renLL π cands).length = cands.length := by simp [renLL]
  rw [this]
  apply bfs_rel hπ (SetEq.of_perm hc) he
  · intro x; simp [renLL]
  · exact SetEq.refl _

theorem firstIdx_rel {Ls' Ls : List (List (List Val))}
    (h : LRel (fun A' A => SetEq A' (renLL π A)) Ls' Ls) (c : List Val) :
    firstIdx (c.map (Val.ren π)) Ls' = firstIdx c Ls := by
  induction h with
  | nil => rfl
  | @cons A' A l1 l2 hA _ ih =>
    simp only [firstIdx]
    have : (c.map (Val.ren π) ∈ A') ↔ c ∈ A := (hA _).trans (renLL_mem hπ)
    by_cases hc : c ∈ A
    · simp [hc, this.2 hc]
    · have : ¬ c.map (Val.ren π) ∈ A' := fun h' => hc (this.1 h')
      simp [hc, this, ih]

theorem flatten_rel {Ls' Ls : List (List (List Val))}
    (h : LRel (fun A' A => SetEq A' (renLL π A)) Ls' Ls) :
    SetEq Ls'.flatten (renLL π Ls.flatten) := by
  induction h with
  | nil => exact SetEq.refl _
  | cons hA _ ih =>
    simp only [List.flatten_cons]
    rw [renLL_append hπ]; exact hA.append ih

variable {cands' cands : List (List Val)} {edge' edge : List Val → List Val → Bool}

theorem dplus_inv (hc : cands'.Perm (renLL π cands))
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) (a c : List Val) :
    dplus cands' edge' (a.map (Val.ren π)) (c.map (Val.ren π)) = dplus cands edge a c := by
  unfold dplus; rw [firstIdx_rel hπ (layers_rel hπ hc he a)]

theorem lev_inv (hc : cands'.Perm (renLL π cands))
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) (a a' : List Val) :
    lev cands' edge' (a.map (Val.ren π)) (a'.map (Val.ren π)) = lev cands edge a a' := by
  unfold lev
  have : (a'.map (Val.ren π) = a.map (Val.ren π)) ↔ a' = a := ⟨renL_inj hπ _ _, fun h => by rw [h]⟩
  by_cases h : a' = a
  · simp [h]
  · simp [h, this, dplus_inv hπ hc he]

theorem expS_perm (hc : cands'.Perm (renLL π cands))
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b) (a : List Val) :
    (expS cands' edge' (a.map (Val.ren π))).Perm ((expS cands edge a).map (List.map (Val.ren π))) := by
  unfold expS
  apply dedup_perm_map (renL_inj hπ)
  have h := flatten_rel hπ (layers_rel hπ hc he a)
  intro x
  simp only [List.mem_cons, List.map_cons]
  rw [h x]; rfl

theorem fwdAll_inv (hc : cands'.Perm (renLL π cands))
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b)
    {fx' fx : List Val → Nat} (hf : ∀ a, fx' (a.map (Val.ren π)) = fx a) (a : List Val) :
    fwdAll cands' edge' fx' (a.map (Val.ren π)) = fwdAll cands edge fx a := by
  unfold fwdAll
  exact sumL_perm_map (expS_perm hπ hc he a) _ _ (fun b _ => hf b)

theorem fwdUntil_inv (hc : cands'.Perm (renLL π cands))
    (he : ∀ a b, edge' (a.map (Val.ren π)) (b.map (Val.ren π)) = edge a b)
    {fx' fx : List Val → Nat} (hf : ∀ a, fx' (a.map (Val.ren π)) = fx a) (a c : List Val) :
    fwdUntil cands' edge' fx' (a.map (Val.ren π)) (c.map (Val.ren π)) = fwdUntil cands edge fx a c := by
  unfold fwdUntil
  refine sumL_perm_map (expS_perm hπ hc he a) _ _ (fun b _ => ?_)
  rw [lev_inv hπ hc he, dplus_inv hπ hc he, hf]

theorem cardDiff_inv {Y' Y X' X : List (List Val)} (hY : SetEq Y' (renLL π Y)) (hX : SetEq X' (renLL π X)) :
    cardDiff Y' X' = cardDiff Y X := by
  unfold cardDiff
  apply card_seteq_map (renL_inj hπ)
  intro x
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map]
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ((hY x).1 hx)
    exact ⟨a, ⟨ha, fun hm => hn ((hX _).2 ((renLL_mem hπ).2 hm))⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
    exact ⟨(hY _).2 (List.mem_map_of_mem ha), fun hm => hn ((renLL_mem hπ).1 ((hX _).1 hm))⟩

theorem stageSum_rel {st' st : List (List (List Val))}
    (h : LRel (fun A' A => SetEq A' (renLL π A)) st' st)
    {F' F : List (List Val) → Nat} (hF : ∀ R' R, SetEq R' (renLL π R) → F' R' = F R) (c : Nat) :
    stageSum F' c st' = stageSum F c st := by
  induction h with
  | nil => rfl
  | @cons a' a l1 l2 ha hl ih =>
    cases hl with
    | nil => simp only [stageSum]; exact hF _ _ ha
    | @cons b' b m1 m2 hb hm =>
      simp only [stageSum] at ih ⊢
      rw [ih, hF _ _ ha, cardDiff_inv hπ hb ha]

/-! ### Enumeration sums -/

theorem sumL_enumE (hD : D'.Perm (D.map (Val.ren π))) (N : Nat) (Γ : SCtx) :
    ∀ (U : List Nat) (env : Nat → Val) (F' F : (Nat → Val) → Nat),
      (∀ e, F' (renE π e) = F e) →
      sumL (enumE D' N Γ U (renE π env)) F' = sumL (enumE D N Γ U env) F := by
  intro U
  induction U with
  | nil => intro env F' F hF; simp only [enumE, sumL_cons, sumL_nil, hF]
  | cons x xs ih =>
    intro env F' F hF
    simp only [enumE]
    cases Γ x with
    | none => exact ih env F' F hF
    | some s =>
      simp only [sumL_flatMap]
      refine sumL_perm_map (domS_perm hπ hD N s) _ _ (fun v _ => ?_)
      rw [setE_ren]; exact ih _ F' F hF

end Inv

/-! ## The main induction -/

section Main
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
  {D D' : List Val} (hD : D'.Perm (D.map (Val.ren π))) (N : Nat)
  {S S' : Struct} {P P' : Params} (hP : PRel π P P')
include hπ hD hP

/-- **The semantic half of the main induction.** -/
theorem evalD_inv : ∀ φ : Formula, SRel π φ.refs S S' →
    ∀ env ρ ρ', RRel π ρ ρ' →
      evalD D' N S' P' (Formula.ren π φ) (renE π env) ρ' = evalD D N S P φ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS env ρ ρ' _
    simp only [evalD, Formula.ren, evalTs_inv hπ hP env ts]
    exact atomIn_inv hπ (hS r (by simp [Formula.refs])) _
  | wit j ts =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalTs_inv hπ hP env ts]
    exact atomIn_inv hπ (witRel_rel hπ hP j) _
  | xrel X ts =>
    intro _ env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalTs_inv hπ hP env ts]
    exact atomIn_inv hπ (hρ X) _
  | eq a b =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalT_inv hπ hP env a, evalT_inv hπ hP env b, ren_isBot]
    congr 1
    exact decide_eq_decide.2 ⟨ren_inj hπ _ _, fun e => by rw [e]⟩
  | lt a b =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, evalT_inv hπ hP env a, evalT_inv hπ hP env b, ltV_ren]
  | invk o =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, hP.inv]
    cases P.invoked with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.some.injEq]
      exact decide_eq_decide.2 ⟨fun e => hπ _ _ e, fun e => by rw [e]⟩
  | invkBot =>
    intro _ env ρ ρ' _
    simp only [evalD, Formula.ren, hP.inv]
    cases P.invoked <;> rfl
  | neg φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, ih hS env ρ ρ' hρ]
  | conj φ ψ ih1 ih2 | disj φ ψ ih1 ih2 =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren,
      ih1 (fun r hr => hS r (by simp [Formula.refs, hr])) env ρ ρ' hρ,
      ih2 (fun r hr => hS r (by simp [Formula.refs, hr])) env ρ ρ' hρ]
  | ex x s φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren]
    exact any_perm_map (domS_perm hπ hD N s) (fun v => by rw [setE_ren]; exact ih hS _ ρ ρ' hρ)
  | all x s φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren]
    exact all_perm_map (domS_perm hπ hD N s) (fun v => by rw [setE_ren]; exact ih hS _ ρ ρ' hρ)
  | ifp X xs φ ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalTs_inv hπ hP env ts]
    apply atomIn_inv hπ
    apply ifpLoop_rel hπ (tuples_perm hπ hD N _)
    intro R' R hR a
    rw [bindL_ren]
    exact ih hS _ _ _ (RRel.setR hπ hρ X hR)
  | tc xs ys φ ss ts ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalTs_inv hπ hP env ts, evalTs_inv hπ hP env ss]
    apply atomIn_inv hπ
    apply tcReach_rel hπ (tuples_perm hπ hD N _)
    intro a b
    rw [bindL_ren, bindL_ren]
    exact ih hS _ ρ ρ' hρ
  | count t xs φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalT_inv hπ hP env t]
    rw [countP_perm_map (tuples_perm hπ hD N _) (p := fun a => evalD D N S P φ (bindL env (xs.map Prod.fst) a) ρ)
      (fun a => by rw [bindL_ren]; exact ih hS _ ρ ρ' hρ)]
    simp only [ren_eq_num]
  | sum t xs u φ ih =>
    intro hS env ρ ρ' hρ
    simp only [evalD, Formula.ren, evalT_inv hπ hP env t]
    have hp := ((tuples_perm hπ hD N (xs.map Prod.snd)).map (fun a => if evalD D' N S' P' (Formula.ren π φ)
        (bindL (renE π env) (xs.map Prod.fst) a) ρ' then
          (evalT P' (bindL (renE π env) (xs.map Prod.fst) a) (Term.ren π u)).toInt else 0))
    rw [sumI_perm hp]
    simp only [renLL, List.map_map, Function.comp_def, bindL_ren, ih hS _ ρ ρ' hρ, evalT_inv hπ hP,
      ren_toInt, ren_eq_int]

theorem atomCost_inv (u : Nat) (Γ : SCtx) (env : Nat → Val) (ts : List Term)
    {R' R : List (List Val)} (hR : SetEq R' (renLL π R)) :
    atomCost u D' N P' Γ (renE π env) (ts.map (Term.ren π)) R' = atomCost u D N P Γ env ts R := by
  unfold atomCost
  have hv : Terms.vars ((ts.map (Term.ren π)).filter (fun t => !isBare t)) =
      Terms.vars (ts.filter (fun t => !isBare t)) := by
    rw [List.filter_map]
    have : ((fun t => !isBare t) ∘ Term.ren π) = (fun t => !isBare t) := by funext t; simp
    rw [this, Terms.vars_ren]
  rw [hv, unboundV_ren]
  apply sumL_enumE hπ hD N Γ
  intro e
  dsimp only
  have hz : (ts.map (Term.ren π)).zipIdx = ts.zipIdx.map (fun ti : Term × Nat => (Term.ren π ti.1, ti.2)) := by
    simp [List.zipIdx_map]
  rw [hz, List.filter_map]
  have hg : ((fun ti : Term × Nat => groundT (renE π e) ti.1) ∘ (fun ti : Term × Nat => (Term.ren π ti.1, ti.2))) =
      (fun ti => groundT e ti.1) := by funext ti; simp [groundT_ren]
  rw [hg]
  generalize hgp : ts.zipIdx.filter (fun ti => groundT e ti.1) = gp
  simp only [sumL_map, List.any_map, List.all_map]
  have h1 : sumL gp ((fun ti : Term × Nat => tcost u P' (renE π e) ti.1 + cellsV u (evalT P' (renE π e) ti.1)) ∘
      (fun ti : Term × Nat => (Term.ren π ti.1, ti.2))) = sumL gp (fun ti => tcost u P e ti.1 + cellsV u (evalT P e ti.1)) := by
    apply sumL_congr; intro ti _; simp [tcost_inv hπ hP, evalT_inv hπ hP]
  rw [h1]
  have h2 : (gp.any ((fun ti : Term × Nat => (evalT P' (renE π e) ti.1).isBot) ∘ (fun ti : Term × Nat => (Term.ren π ti.1, ti.2)))) =
      gp.any (fun ti => (evalT P e ti.1).isBot) := by
    congr 1; funext ti; simp [evalT_inv hπ hP]
  rw [h2]
  congr 2
  apply card_filter_seteq_map (renL_inj hπ) hR
  intro r
  congr 1; funext ti
  simp only [Function.comp, evalT_inv hπ hP, List.getElem?_map]
  apply decide_eq_decide.2
  constructor
  · intro h
    cases hr : r[ti.2]? with
    | none => rw [hr] at h; cases h
    | some v => rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; rw [ren_inj hπ _ _ h]
  · intro h; rw [h]; rfl

/-- **The cost half of the main induction**: the FS-12.7 table is invariant. -/
theorem costE_inv (u : Nat) : ∀ φ : Formula, SRel π φ.refs S S' →
    ∀ Γ env ρ ρ', RRel π ρ ρ' →
      costE u D' N S' P' (Formula.ren π φ) Γ (renE π env) ρ' = costE u D N S P φ Γ env ρ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hS Γ env ρ ρ' _
    simp only [costE, Formula.ren]
    exact atomCost_inv hπ hD N hP u Γ env ts (hS r (by simp [Formula.refs]))
  | wit j ts =>
    intro _ Γ env ρ ρ' _
    simp only [costE, Formula.ren]
    exact atomCost_inv hπ hD N hP u Γ env ts (witRel_rel hπ hP j)
  | xrel X ts =>
    intro _ Γ env ρ ρ' hρ
    simp only [costE, Formula.ren]
    exact atomCost_inv hπ hD N hP u Γ env ts (hρ X)
  | eq a b =>
    intro _ Γ env ρ ρ' _
    simp only [costE, Formula.ren, groundT_ren, isBare_ren, tcost_inv hπ hP, evalT_inv hπ hP,
      cmpC_inv, Term.vars_ren, unboundV_ren]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · apply sumL_enumE hπ hD N Γ
          intro e; simp only [tcost_inv hπ hP, evalT_inv hπ hP, cmpC_inv]
  | lt a b =>
    intro _ Γ env ρ ρ' _
    simp only [costE, Formula.ren, Term.vars_ren, unboundV_ren]
    apply sumL_enumE hπ hD N Γ
    intro e; simp only [tcost_inv hπ hP, evalT_inv hπ hP, cmpC_inv]
  | invk o => intro _ Γ env ρ ρ' _; rfl
  | invkBot => intro _ Γ env ρ ρ' _; rfl
  | neg φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costE, Formula.ren, Uf_ren]
    exact sumL_enumE hπ hD N Γ _ env _ _ (fun e => by rw [ih hS Γ e ρ ρ' hρ])
  | conj φ ψ ih1 ih2 =>
    intro hS Γ env ρ ρ' hρ
    have h1 : SRel π φ.refs S S' := fun r hr => hS r (by simp [Formula.refs, hr])
    have h2 : SRel π ψ.refs S S' := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [costE, Formula.ren, Uf_ren, ih1 h1 Γ env ρ ρ' hρ]
    congr 1
    exact sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
      rw [evalD_inv hπ hD N hP φ h1 e ρ ρ' hρ, ih2 h2 Γ e ρ ρ' hρ])
  | disj φ ψ ih1 ih2 =>
    intro hS Γ env ρ ρ' hρ
    have h1 : SRel π φ.refs S S' := fun r hr => hS r (by simp [Formula.refs, hr])
    have h2 : SRel π ψ.refs S S' := fun r hr => hS r (by simp [Formula.refs, hr])
    simp only [costE, Formula.ren, Uf_ren, Formula.fv_ren, unboundV_ren]
    split
    · rw [ih1 h1 Γ env ρ ρ' hρ, ih2 h2 Γ env ρ ρ' hρ]
    · exact sumL_enumE hπ hD N Γ _ env _ _ (fun e => by
        rw [ih1 h1 Γ e ρ ρ' hρ, ih2 h2 Γ e ρ ρ' hρ])
  | ex x s φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costE, Formula.ren, unbind_ren, ih hS _ _ ρ ρ' hρ]
  | all x s φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costE, Formula.ren, Formula.fv_ren, unboundV_ren]
    apply sumL_enumE hπ hD N Γ
    intro e
    rw [unbind_ren, Uf_ren]
    congr 1
    exact sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [ih hS _ e' ρ ρ' hρ])
  | ifp X xs φ ts ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costE, Formula.ren, Formula.fv_ren, unboundV_ren]
    apply sumL_enumE hπ hD N Γ
    intro e
    have hst := ifpStages_rel hπ (tuples_perm hπ hD N (xs.map Prod.snd))
      (step' := fun R a => evalD D' N S' P' (Formula.ren π φ) (bindL (renE π e) (xs.map Prod.fst) a) (setR ρ' X R))
      (step := fun R a => evalD D N S P φ (bindL e (xs.map Prod.fst) a) (setR ρ X R))
      (fun R' R hR a => by rw [bindL_ren]; exact evalD_inv hπ hD N hP φ hS _ _ _ (RRel.setR hπ hρ X hR))
    try dsimp only
    rw [stageSum_rel hπ hst (F := fun R => costE u D N S P φ (setGL Γ xs) (unbind e (xs.map Prod.fst)) (setR ρ X R))
      (fun R' R hR => by rw [unbind_ren]; exact ih hS _ _ _ _ (RRel.setR hπ hρ X hR))]
    congr 1
    exact atomCost_inv hπ hD N hP u Γ e ts (hst.getLastD (SetEq.refl _))
  | tc xs ys φ ss ts ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costE, Formula.ren, Formula.fv_ren, unboundV_ren]
    apply sumL_enumE hπ hD N Γ
    intro e1
    simp only [unboundV_ren, List.all_map, Function.comp_def, groundT_ren, isBare_ren, Terms.vars_ren]
    apply sumL_enumE hπ hD N Γ
    intro e2
    try simp only [groundT_ren]
    have hc := tuples_perm hπ hD N (xs.map Prod.snd)
    have he : ∀ a b, evalD D' N S' P' (Formula.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (a.map (Val.ren π))) (ys.map Prod.fst)
          (b.map (Val.ren π))) ρ' =
        evalD D N S P φ (bindL (bindL e2 (xs.map Prod.fst) a) (ys.map Prod.fst) b) ρ := by
      intro a b; rw [bindL_ren, bindL_ren]; exact evalD_inv hπ hD N hP φ hS _ ρ ρ' hρ
    have hre : ∀ a b, evalD D' N S' P' (Formula.ren π φ)
        (bindL (bindL (renE π e2) (xs.map Prod.fst) (b.map (Val.ren π))) (ys.map Prod.fst)
          (a.map (Val.ren π))) ρ' =
        evalD D N S P φ (bindL (bindL e2 (xs.map Prod.fst) b) (ys.map Prod.fst) a) ρ := fun a b => he b a
    have hfx : ∀ a, 1 + costE u D' N S' P' (Formula.ren π φ) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (ys.map Prod.fst)) (xs.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costE u D N S P φ (setGL (setGL Γ xs) ys) (bindL (unbind e2 (ys.map Prod.fst)) (xs.map Prod.fst) a) ρ := by
      intro a; rw [unbind_ren, bindL_ren, ih hS _ _ ρ ρ' hρ]
    have hbx : ∀ a, 1 + costE u D' N S' P' (Formula.ren π φ) (setGL (setGL Γ xs) ys)
        (bindL (unbind (renE π e2) (xs.map Prod.fst)) (ys.map Prod.fst) (a.map (Val.ren π))) ρ' =
        1 + costE u D N S P φ (setGL (setGL Γ xs) ys) (bindL (unbind e2 (xs.map Prod.fst)) (ys.map Prod.fst) a) ρ := by
      intro a; rw [unbind_ren, bindL_ren, ih hS _ _ ρ ρ' hρ]
    have hsv : (ss.map (Term.ren π)).map (evalT P' (renE π e2)) = (ss.map (evalT P e2)).map (Val.ren π) :=
      evalTs_inv hπ hP e2 ss
    have htv : (ts.map (Term.ren π)).map (evalT P' (renE π e2)) = (ts.map (evalT P e2)).map (Val.ren π) :=
      evalTs_inv hπ hP e2 ts
    simp only [hsv, htv]
    rw [fwdUntil_inv hπ hc he hfx, fwdUntil_inv hπ hc hre hbx, fwdAll_inv hπ hc he hfx,
      fwdAll_inv hπ hc hre hbx]
    congr 1
    repeat' split
    all_goals first
      | rfl
      | exact sumL_perm_map hc _ _ (fun a _ => by rw [fwdAll_inv hπ hc he hfx])
  | count t xs φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costE, Formula.ren, Formula.fv_ren, unboundV_ren, isBare_ren, Term.vars_ren]
    apply sumL_enumE hπ hD N Γ
    intro e
    rw [tcost_inv hπ hP, unbind_ren, ih hS _ _ ρ ρ' hρ, Uf_ren]
    congr 1
    exact sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [evalD_inv hπ hD N hP φ hS e' ρ ρ' hρ])
  | sum t xs w φ ih =>
    intro hS Γ env ρ ρ' hρ
    simp only [costE, Formula.ren, Formula.fv_ren, unboundV_ren, isBare_ren, Term.vars_ren]
    apply sumL_enumE hπ hD N Γ
    intro e
    rw [tcost_inv hπ hP, unbind_ren, ih hS _ _ ρ ρ' hρ, Uf_ren]
    rw [sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by rw [evalD_inv hπ hD N hP φ hS e' ρ ρ' hρ]),
      sumL_enumE hπ hD N _ _ _ _ _ (fun e' => by
        rw [evalD_inv hπ hD N hP φ hS e' ρ ρ' hρ, tcost_inv hπ hP, evalT_inv hπ hP, cellsV_ren])]

end Main

/-! ## Sentences and queries -/

section Top
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {S S' : Struct} {P P' : Params}
  (hP : PRel π P P')
include hπ hP

theorem headVals_rel {rs : List Ref} (hS : SRel π rs S S') :
    SetEq (headVals (rs.map (Ref.ren π)) S') ((headVals rs S).map (Val.ren π)) := by
  intro x
  simp only [headVals, List.mem_flatMap, List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨r', ⟨r, hr, rfl⟩, t', ht', hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((hS r hr t').1 ht')
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact ⟨v, ⟨r, hr, t, ht, hv⟩, rfl⟩
  · rintro ⟨v, ⟨r, hr, t, ht, hv⟩, rfl⟩
    exact ⟨r.ren π, ⟨r, hr, rfl⟩, t.map (Val.ren π), (hS r hr _).2 (List.mem_map_of_mem ht),
      List.mem_map_of_mem hv⟩

theorem mvals_rel (as ms ws : List Nat) (pr iv : Bool) :
    SetEq (mvals as ms ws pr iv P') ((mvals as ms ws pr iv P).map (Val.ren π)) := by
  have hw : ∀ j, SetEq ((P'.wit.filter (fun e => decide (e.1 = j))).flatMap Prod.snd)
      (((P.wit.filter (fun e => decide (e.1 = j))).flatMap Prod.snd).map (Val.ren π)) := by
    intro j x
    simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨e, ⟨he, rfl⟩, hx⟩
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ((hP.wit e).1 he)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      exact ⟨v, ⟨e0, ⟨he0, rfl⟩, hv⟩, rfl⟩
    · rintro ⟨v, ⟨e0, ⟨he0, hj⟩, hv⟩, rfl⟩
      exact ⟨(e0.1, e0.2.map (Val.ren π)), ⟨(hP.wit _).2 (List.mem_map_of_mem he0), hj⟩,
        List.mem_map_of_mem hv⟩
  have hm : ∀ j, SetEq ((P'.minted.filter (fun e => decide (e.1 = j))).map (fun e => Val.id e.2.2))
      (((P.minted.filter (fun e => decide (e.1 = j))).map (fun e => Val.id e.2.2)).map (Val.ren π)) := by
    intro j x
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨e, ⟨he, rfl⟩, rfl⟩
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ((hP.minted e).1 he)
      exact ⟨Val.id e0.2.2, ⟨e0, ⟨he0, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨e0, ⟨he0, hj⟩, rfl⟩, rfl⟩
      exact ⟨(e0.1, e0.2.1.map (Val.ren π), π e0.2.2), ⟨(hP.minted _).2 (List.mem_map_of_mem he0), hj⟩, rfl⟩
  unfold mvals
  simp only [List.map_append]
  refine SetEq.append (SetEq.append (SetEq.append (SetEq.append ?_ ?_) ?_) ?_) ?_
  · rw [hP.args, List.map_map]
    apply SetEq.of_perm; apply List.Perm.of_eq
    congr 1; funext i; exact getD_ren _ _
  · rw [List.map_flatMap]; exact SetEq.flatMap_congr hw
  · rw [List.map_flatMap]; exact SetEq.flatMap_congr hm
  · cases pr
    · exact SetEq.refl _
    · show SetEq [P'.principal] [Val.ren π P.principal]
      rw [hP.prin]; exact SetEq.refl _
  · cases iv
    · exact SetEq.refl _
    · show SetEq (P'.invoked.map Val.id).toList ((P.invoked.map Val.id).toList.map (Val.ren π))
      rw [hP.inv]; cases P.invoked <;> exact SetEq.refl _

theorem evalQ_shape {T : List (List Val)} {p' p : List Val → Bool} {g' g : List Val → List Val}
    (hp : ∀ a, p' (a.map (Val.ren π)) = p a) (hg : ∀ a, g' (a.map (Val.ren π)) = (g a).map (Val.ren π)) :
    (((renLL π T).filter p').map g').filter noBot = renLL π (((T.filter p).map g).filter noBot) := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    simp only [renLL] at ih
    simp only [renLL, List.map_cons, List.filter_cons, hp]
    cases ha : p a
    · simpa using ih
    · simp only [ite_true, List.map_cons, List.filter_cons, hg, noBot_ren]
      cases hb : noBot (g a)
      · simpa using ih
      · simp only [ite_true, List.map_cons, ih]

theorem dom_inv {φ : Formula} (hS : SRel π φ.refs S S') (ts : List Term) :
    (dom (Formula.ren π φ) (ts.map (Term.ren π)) S' P').Perm ((dom φ ts S P).map (Val.ren π)) := by
  unfold dom
  apply dedup_perm_map (ren_inj hπ)
  have hf : ∀ A : List Val, (A.filter domOK).map (Val.ren π) = (A.map (Val.ren π)).filter domOK := by
    intro A; rw [List.filter_map]
    have : (domOK ∘ Val.ren π) = domOK := by funext v; simp
    rw [this]
  rw [hf]
  apply SetEq.filter
  simp only [Formula.refs_ren, Formula.consts_ren, Terms.consts_ren, Formula.args_ren, Terms.args_ren,
    Formula.mints_ren, Terms.mints_ren, Formula.wits_ren, Formula.usesPrin_ren, Terms.usesPrin_ren,
    Formula.usesInvk_ren, List.map_append]
  exact SetEq.append (SetEq.append (headVals_rel hπ hP hS) (SetEq.refl _)) (mvals_rel hπ hP _ _ _ _ _)

/-- **Sentences.** `eval` and `E₀^u` (every `u`) are invariant. -/
theorem eval_cost_inv {φ : Formula} (hS : SRel π φ.refs S S') (u : Nat) :
    eval (Formula.ren π φ) S' P' = eval φ S P ∧ costU u (Formula.ren π φ) S' P' = costU u φ S P := by
  have hd := dom_inv hπ hP hS []
  simp only [List.map_nil] at hd
  have hn : numBound (dom (Formula.ren π φ) [] S' P') (Formula.ren π φ) =
      numBound (dom φ [] S P) φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  unfold eval costU
  simp only [hn]
  rw [← env0_ren (π := π)]
  exact ⟨evalD_inv hπ hd _ hP φ hS env0 ρ0 ρ0 (RRel.ρ0 hπ),
    costE_inv hπ hd _ hP u φ hS Γ0 env0 ρ0 ρ0 (RRel.ρ0 hπ)⟩

/-- **Queries.** `evalQ` is invariant **as a set**; `costQ^u` (every `u`) is
invariant. -/
theorem evalQ_costQ_inv {q : Query} (hS : SRel π q.φ.refs S S') (u : Nat) :
    SetEq (evalQ (Query.ren π q) S' P') (renLL π (evalQ q S P)) ∧
      costQU u (Query.ren π q) S' P' = costQU u q S P := by
  have hd := dom_inv hπ hP hS q.out
  have hn : numBound (dom (Formula.ren π q.φ) (q.out.map (Term.ren π)) S' P') (Formula.ren π q.φ) =
      numBound (dom q.φ q.out S P) q.φ := by
    simp only [numBound, hd.length_eq, List.length_map, Formula.cntAr_ren]
  constructor
  · unfold evalQ
    simp only [Query.ren, hn]
    have hp := tuples_perm hπ hd (numBound (dom q.φ q.out S P) q.φ) (q.xs.map Prod.snd)
    apply SetEq.of_perm
    refine (((hp.filter _).map _).filter _).trans (List.Perm.of_eq ?_)
    apply evalQ_shape hπ hP
    · intro a
      have := evalD_inv hπ hd (numBound (dom q.φ q.out S P) q.φ) hP q.φ hS (bindL env0 (q.xs.map Prod.fst) a) ρ0 ρ0 (RRel.ρ0 hπ)
      rw [← bindL_ren, env0_ren] at this; exact this
    · intro a
      have := evalTs_inv hπ hP (bindL env0 (q.xs.map Prod.fst) a) q.out
      rw [← bindL_ren, env0_ren] at this; exact this
  · unfold costQU
    simp only [Query.ren, hn]
    rw [← env0_ren (π := π), costE_inv hπ hd _ hP u q.φ hS _ env0 ρ0 ρ0 (RRel.ρ0 hπ), Uf_ren]
    congr 1
    apply sumL_enumE hπ hd _ _
    intro b
    rw [evalD_inv hπ hd _ hP q.φ hS b ρ0 ρ0 (RRel.ρ0 hπ)]
    simp only [Formula.fv_ren, unboundV_ren]
    split
    · apply sumL_enumE hπ hd _ _
      intro a
      congr 1
      rw [sumL_map]; apply sumL_congr; intro t _; exact tcost_inv hπ hP u a t
    · rfl

end Top

end Quintessence.C43
