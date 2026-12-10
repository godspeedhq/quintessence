import Quintessence.C43.Sovereignty
import Quintessence.C43.LogicInv

/-!
# The instance `L0` (F₄.₂'s logic) and its core-facing properties

Status: **Machine-checked.**
* `L0` packages L₀ (R-DOM, FS-12.7 E₀ at `u = 64`) as a core `Logic`.
* `L0_local`: FS-4.4 locality + set-extensionality (MC-T4(a–d)) in the core's
  form (`Local`), from `LogicInv.eval_cost_inv` at `π = id`.
* `L0_qsound`: query answers have their static output sorts (for Inv-TYPE).
* Identity-renaming corollaries `eval_congr`, `evalQ_congr`, with parameter
  congruence `PRel (@_root_.id Nat)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

def Formula.idents (φ : Formula) : List Nat :=
  φ.refs.map Ref.head ++ φ.consts.filterMap Val.ident?

def Query.idents (q : Query) : List Nat :=
  q.φ.refs.map Ref.head ++ (q.φ.consts ++ Terms.consts q.out).filterMap Val.ident?

def isPost : Ref → Bool
  | .post _ => true
  | _ => false

/-- FS-4.5: "every relational atom of `c` with a head reference is an `h^post`
atom; `c` contains no `principal` term and no `invoked` atom." -/
def Formula.stateC (φ : Formula) : Bool :=
  φ.refs.all isPost && !φ.usesPrin && !φ.usesInvk

/-- `L₀` (R-DOM, FS-12.7 `E₀^{64}`) as a core logic. Constraint vocabulary
(FS-4.1): no `$i`, `WIT_j`, `z_j`. -/
def L0 : Logic Formula Query where
  eval := eval
  cost := cost
  evalQ := evalQ
  refs := Formula.refs
  refsQ := fun q => q.φ.refs
  idents := Formula.idents
  identsQ := Query.idents
  outSorts := Query.outSorts
  arity := fun q => q.out.length
  progOK := Formula.progOK
  progOKQ := Query.progOK
  cvocab := fun φ => φ.args.isEmpty && φ.mints.isEmpty && φ.wits.isEmpty
  stateC := Formula.stateC

/-! ## The identity renaming -/

@[simp] theorem Val.ren_id (v : Val) : Val.ren (@_root_.id Nat) v = v := by cases v <;> rfl
@[simp] theorem Val.ren_id_fun : Val.ren (@_root_.id Nat) = _root_.id := funext Val.ren_id
@[simp] theorem Ref.ren_id (r : Ref) : r.ren (@_root_.id Nat) = r := by cases r <;> rfl
@[simp] theorem Term.ren_id (t : Term) : Term.ren (@_root_.id Nat) t = t := by
  induction t <;> simp_all [Term.ren]
@[simp] theorem Terms.ren_id (ts : List Term) : ts.map (Term.ren (@_root_.id Nat)) = ts := by
  induction ts <;> simp_all
@[simp] theorem Formula.ren_id (φ : Formula) : Formula.ren (@_root_.id Nat) φ = φ := by
  induction φ <;> simp_all [Formula.ren]
@[simp] theorem Query.ren_id (q : Query) : Query.ren (@_root_.id Nat) q = q := by
  cases q; simp [Query.ren]
@[simp] theorem renLL_id (R : List (List Val)) : renLL (@_root_.id Nat) R = R := by simp [renLL]
@[simp] theorem renE_id (env : Nat → Val) : renE (@_root_.id Nat) env = env := by funext x; simp [renE]

theorem id_inj : ∀ a b : Nat, id a = id b → a = b := fun _ _ h => h

/-- Parameter congruence at the identity renaming. -/
theorem PRel.id_of {P P' : Params} (ha : P'.args = P.args) (hw : SetEq P'.wit P.wit)
    (hm : SetEq P'.minted P.minted) (hl : ∀ j t, mintLookup P' j t = mintLookup P j t)
    (hp : P'.principal = P.principal) (hi : P'.invoked = P.invoked) : PRel (@_root_.id Nat) P P' := by
  refine ⟨by simp [ha], ?_, ?_, fun j t => by simp [hl], by simp [hp], by simp [hi]⟩
  · have : P.wit.map (fun e => (e.1, e.2.map (Val.ren (@_root_.id Nat)))) = P.wit := by
      conv => rhs; rw [← List.map_id P.wit]
      congr 1; funext e; simp
    rw [this]; exact hw
  · have : P.minted.map (fun e => (e.1, e.2.1.map (Val.ren (@_root_.id Nat)), id e.2.2)) = P.minted := by
      conv => rhs; rw [← List.map_id P.minted]
      congr 1; funext e; simp
    rw [this]; exact hm

theorem PRel.refl (P : Params) : PRel (@_root_.id Nat) P P :=
  PRel.id_of rfl (SetEq.refl _) (SetEq.refl _) (fun _ _ => rfl) rfl rfl

/-- **𝓛6, 𝓛6′ (MC-T4(a–d)) for sentences, with parameter congruence.** `eval`
and `E₀^u` (every `u`) depend on `S` only through the sets `S(r)`, `r ∈ refs(φ)`,
and on `π̄` only through `PRel (@_root_.id Nat)`. -/
theorem eval_congr {φ : Formula} {S S' : Struct} {P P' : Params}
    (hS : ∀ r ∈ φ.refs, SetEq (S' r) (S r)) (hP : PRel (@_root_.id Nat) P P') (u : Nat) :
    eval φ S' P' = eval φ S P ∧ costU u φ S' P' = costU u φ S P := by
  have := eval_cost_inv id_inj hP (S := S) (S' := S') (φ := φ) (fun r hr => by simpa using hS r hr) u
  simpa using this

/-- **𝓛6, 𝓛6′ (MC-T4(a–d)) for queries.** `evalQ` (as a set) and `costQ^u`. -/
theorem evalQ_congr {q : Query} {S S' : Struct} {P P' : Params}
    (hS : ∀ r ∈ q.φ.refs, SetEq (S' r) (S r)) (hP : PRel (@_root_.id Nat) P P') (u : Nat) :
    SetEq (evalQ q S' P') (evalQ q S P) ∧ costQU u q S' P' = costQU u q S P := by
  have := evalQ_costQ_inv id_inj hP (S := S) (S' := S') (q := q) (fun r hr => by simpa using hS r hr) u
  simpa using this

/-- **MC-T4(a–c) locality**: `S` replaced by `S|refs(φ)`. -/
def restrict (S : Struct) (H : List Ref) : Struct := fun r => if r ∈ H then S r else []

theorem locality (φ : Formula) (S : Struct) (P : Params) (u : Nat) :
    eval φ (restrict S φ.refs) P = eval φ S P ∧ costU u φ (restrict S φ.refs) P = costU u φ S P :=
  eval_congr (fun r hr => by simp [restrict, hr]; exact SetEq.refl _) (PRel.refl P) u

theorem query_locality (q : Query) (S : Struct) (P : Params) (u : Nat) :
    SetEq (evalQ q (restrict S q.φ.refs) P) (evalQ q S P) ∧
      costQU u q (restrict S q.φ.refs) P = costQU u q S P :=
  evalQ_congr (fun r hr => by simp [restrict, hr]; exact SetEq.refl _) (PRel.refl P) u

/-- **MC-T4(d) set-extensionality**: "invariant under any permutation and
duplication of the rows of any `S(r)`". -/
theorem set_extensionality (φ : Formula) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r)) (P : Params)
    (u : Nat) : eval φ S' P = eval φ S P ∧ costU u φ S' P = costU u φ S P :=
  eval_congr (fun r _ => hS r) (PRel.refl P) u

theorem set_extensionalityQ (q : Query) {S S' : Struct} (hS : ∀ r, SetEq (S' r) (S r)) (P : Params)
    (u : Nat) : SetEq (evalQ q S' P) (evalQ q S P) ∧ costQU u q S' P = costQU u q S P :=
  evalQ_congr (fun r _ => hS r) (PRel.refl P) u

/-- `L0` is local in the core's sense (`Local`). -/
theorem L0_local : Local L0 := by
  intro κ S S' P h
  have := eval_congr (φ := κ) (S := S) (S' := S') (P := P) (P' := P)
    (fun r hr => (h r hr).symm) (PRel.refl P) 64
  exact ⟨this.1.symm, this.2.symm⟩

/-- **MC-T10a′ (𝓛1 genericity)** for every injective renaming that may move
constants: `eval`, `evalQ` (as a set) and `E₀^u` (every `u`), with
`S′(π r) = π·S(r)` on `refs(φ)` and `π̄′ = π·π̄`. -/
theorem eval_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (φ : Formula) {S S' : Struct}
    (hS : ∀ r ∈ φ.refs, S' (r.ren π) = renLL π (S r)) (P : Params) (u : Nat) :
    eval (Formula.ren π φ) S' (renP π P) = eval φ S P ∧
      costU u (Formula.ren π φ) S' (renP π P) = costU u φ S P :=
  eval_cost_inv hπ (PRel.renP hπ P) (fun r hr => by rw [hS r hr]; exact SetEq.refl _) u

theorem evalQ_generic {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (q : Query) {S S' : Struct}
    (hS : ∀ r ∈ q.φ.refs, S' (r.ren π) = renLL π (S r)) (P : Params) (u : Nat) :
    SetEq (evalQ (Query.ren π q) S' (renP π P)) (renLL π (evalQ q S P)) ∧
      costQU u (Query.ren π q) S' (renP π P) = costQU u q S P :=
  evalQ_costQ_inv hπ (PRel.renP hπ P) (fun r hr => by rw [hS r hr]; exact SetEq.refl _) u

/-! ## Sort soundness of query answers (for Inv-TYPE) -/

theorem domS_srt {D : List Val} {N : Nat} {s : Srt} {v : Val} (h : v ∈ domS D N s) :
    v.srt? = some s := by
  unfold domS at h
  split at h
  · rename_i hs; subst hs
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 h; rfl
  · simpa using (List.mem_filter.1 h).2

theorem bindL_notin : ∀ (env : Nat → Val) (xs : List Nat) (vs : List Val) (x : Nat), x ∉ xs →
    bindL env xs vs x = env x := by
  intro env xs
  induction xs generalizing env with
  | nil => intro vs x _; cases vs <;> rfl
  | cons y xs ih =>
    intro vs x hx
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [bindL]
      rw [ih _ vs x (fun h => hx (List.mem_cons_of_mem _ h))]
      have hxy : x ≠ y := fun e => hx (by simp [e])
      simp [setE, hxy]

theorem bindL_srt {D : List Val} {N : Nat} : ∀ (xs : List (Nat × Srt)) (env : Nat → Val) (a : List Val),
    (xs.map Prod.fst).Nodup → a ∈ tuples D N (xs.map Prod.snd) → ∀ x s, (x, s) ∈ xs →
      (bindL env (xs.map Prod.fst) a x).srt? = some s := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ x s h; simp at h
  | cons ys xs ih =>
    obtain ⟨y, t⟩ := ys
    intro env a hnd ha x s hx
    simp only [List.map_cons, tuples, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨v, hv, a', ha', rfl⟩ := ha
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, bindL]
    rcases List.mem_cons.1 hx with he | hx
    · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      rw [bindL_notin _ _ _ _ hnd.1]
      simp only [setE, ite_true]
      exact domS_srt hv
    · exact ih _ a' hnd.2 ha' x s hx

theorem sortOf_var {xs : List (Nat × Srt)} {asig : List Srt} {x : Nat} {s : Srt}
    (h : (Term.var x).sortOf xs asig = some s) : (x, s) ∈ xs := by
  simp only [Term.sortOf, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some he
  have hx := List.find?_some he
  simp only [decide_eq_true_eq] at hx
  rw [List.mem_reverse] at hm
  rw [← hx]; exact hm

theorem term_sound {D : List Val} {N : Nat} {xs : List (Nat × Srt)} (hnd : (xs.map Prod.fst).Nodup)
    {asig : List Srt} {P : Params} (hA : sortsMatch asig P.args = true)
    (hp : ∃ p, P.principal = .prin p) {a : List Val} (ha : a ∈ tuples D N (xs.map Prod.snd)) :
    ∀ (u : Term) (s : Srt), u.sortOf xs asig = some s →
      (evalT P (bindL env0 (xs.map Prod.fst) a) u).isBot = false →
      (evalT P (bindL env0 (xs.map Prod.fst) a) u).srt? = some s := by
  intro u s hs hb
  cases u with
  | var x => exact bindL_srt xs env0 a hnd ha x s (sortOf_var hs)
  | const v => simpa [Term.sortOf, evalT] using hs
  | arg i =>
    simp only [Term.sortOf] at hs
    simp only [evalT]
    simp only [sortsMatch, decide_eq_true_eq] at hA
    have h1 := congrArg (fun l => l[i]?) hA
    simp only [List.getElem?_map, hs, Option.map_some] at h1
    cases hi : P.args[i]? with
    | none => rw [hi] at h1; cases h1
    | some v =>
      rw [hi] at h1; simp only [Option.map_some, Option.some.injEq] at h1
      have : P.args.getD i .bot = v := by simp [List.getD_eq_getElem?_getD, hi]
      rw [this]; exact h1
  | mint j ys =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    unfold mintLookup at hb ⊢
    split <;> simp_all [Val.isBot, Val.srt?]
  | principal =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    obtain ⟨p, hp⟩ := hp
    simp [evalT, hp, Val.srt?]
  | add t1 t2 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT P _ t1 <;> cases evalT P _ t2 <;> simp [addV, Val.isBot, Val.srt?]
  | sub t1 t2 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT P _ t1 <;> cases evalT P _ t2 <;> simp [subV, Val.isBot, Val.srt?]
  | len t1 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT P _ t1 <;> simp [lenV, Val.isBot, Val.srt?]

theorem mapM_sound {f : Term → Option Srt} {g : Term → Val}
    (hfg : ∀ u s, f u = some s → (g u).isBot = false → (g u).srt? = some s) :
    ∀ (out : List Term) (ss : List Srt), out.mapM f = some ss → noBot (out.map g) = true →
      sortsMatch ss (out.map g) = true := by
  intro out
  induction out with
  | nil => intro ss h _; simp at h; subst h; rfl
  | cons u us ih =>
    intro ss h hn
    simp only [List.mapM_cons] at h
    cases hu : f u with
    | none => simp [hu] at h
    | some s =>
      cases hus : us.mapM f with
      | none => simp [hu, hus] at h
      | some ss' =>
        simp only [hu, hus, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        simp only [noBot, List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hn
        have h2 := ih ss' hus (by simpa [noBot] using hn.2)
        simp only [sortsMatch, decide_eq_true_eq, List.map_cons, List.cons.injEq] at h2 ⊢
        exact ⟨hfg u s hu hn.1, h2⟩

/-- **Sort soundness of L₀ queries** (used by Inv-TYPE, MC-T1). -/
theorem L0_qsound : QSound L0 := by
  intro asig q ss S P hO hA hp t ht
  simp only [L0, Query.outSorts] at hO
  split at hO
  · rename_i hnd
    simp only [L0, evalQ, List.mem_filter, List.mem_map] at ht
    obtain ⟨⟨a, ⟨ha, _⟩, rfl⟩, hnb⟩ := ht
    exact mapM_sound (fun u s hs hb => term_sound hnd hA hp ha u s hs hb) q.out ss hO hnb
  · cases hO

end Quintessence.C43
