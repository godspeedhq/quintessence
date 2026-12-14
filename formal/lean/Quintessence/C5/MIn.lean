import Quintessence.C5.Generic

/-!
# C-5.2 Δ5 / Δ6: M-in's structural input translation `in`, argument types and D1 domains

Status: **Definitions + machine-checked lemmas** (phase 1). Spec: C-5.2 Δ5 (M-in row,
Fix 48), Δ6 (FS-13 argument types, Ident-equivariant D1 domains), §3.5 NO-1, NO-2.

* `CTy`, `CVal`: FS-13's flat argument types (atom or entity, `Set(c̄)`, `Seq(c̄)`,
  `Map(c̄; c̄′)`) and their values. Finite sets and maps are lists **read as sets** (`CVal.sem`
  compares them with `SetEq`); a `Seq` is a list. `Srt.ident` is the entity sort `E`.
* `inC`: `in(atom) = atom`; `in(Set X) = X`; `in(Seq [x̄₁…x̄ₙ]) = {(i, x̄ᵢ) : 1 ≤ i ≤ n}`,
  `i : Int`; `in(Map m) = {(k̄, v̄) : m(k̄) = v̄}` (tuples concatenated). `asigOf T` is
  `Asig(in(T))`: `Rel(c̄)`, `Rel(Int, c̄)`, `Rel(c̄, c̄′)`.

Machine-checked:
* `inC_inj` — **M-in is injective for each fixed argument type** (Fix 48): for values `a, b`
  of type `T`, `in(a)` and `in(b)` are equal argument values (as sets, for `Rel`) **iff** `a`
  and `b` are the same FS-13 value. `inArgs_inj` lifts this to argument tuples.
* `inC_ren`, `inArgs_ren` — **NO-1**: `in(π·a) = π·in(a)` for every renaming π.
* `inC_matches` — honest arguments pass FS-7 step 2: `in(a)` matches `asigOf T` (Δ4).
* `d1_equivariant` — **NO-2 (the domain-closure lemma of RC-20)**: a D1 domain sentence (no
  head reference, no `invoked` atom, no Ident constant) defines an Ident-equivariant domain:
  `in(π·arg) ⊨ δ ⇔ in(arg) ⊨ δ` for every injective π (from `eval_generic`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct renLL SetEq env0 ρ0)

/-! ## FS-13 argument types and values -/

inductive CTy where
  | atom (s : Srt)
  | set (cs : List Srt)
  | seq (cs : List Srt)
  | map (ks vs : List Srt)
  deriving DecidableEq, Repr

inductive CVal where
  | atom (v : Val)
  | set (X : List (List Val))
  | seq (xs : List (List Val))
  | map (m : List (List Val × List Val))
  deriving DecidableEq, Repr

/-- A tuple of sorts `cs`. -/
def tupleOf (cs : List Srt) (t : List Val) : Prop := t.map Val.srt? = cs.map some

/-- `a` is a value of type `T` (a `Map` value is a functional graph). -/
def CVal.hasType : CVal → CTy → Prop
  | .atom v, .atom s => v.srt? = some s
  | .set X, .set cs => ∀ t ∈ X, tupleOf cs t
  | .seq xs, .seq cs => ∀ t ∈ xs, tupleOf cs t
  | .map m, .map ks vs => (∀ e ∈ m, tupleOf ks e.1 ∧ tupleOf vs e.2) ∧
      ∀ e ∈ m, ∀ e' ∈ m, e.1 = e'.1 → e = e'
  | _, _ => False

/-- Equality of FS-13 values: sets and maps compared as sets. -/
def CVal.sem : CVal → CVal → Prop
  | .atom v, .atom w => v = w
  | .set X, .set Y => SetEq X Y
  | .seq xs, .seq ys => xs = ys
  | .map m, .map m' => SetEq m m'
  | _, _ => False

/-- Equality of argument values: `Rel` values compared as sets. -/
def AVal.sem : AVal → AVal → Prop
  | .atom v, .atom w => v = w
  | .rel R, .rel R' => SetEq R R'
  | _, _ => False

/-! ## M-in -/

/-- `{(i, x̄ᵢ) : 1 ≤ i ≤ n}` with `i : Int`. -/
def seqRel (xs : List (List Val)) : List (List Val) :=
  xs.zipIdx.map (fun e => .int ((e.2 : Int) + 1) :: e.1)

def mapRel (m : List (List Val × List Val)) : List (List Val) := m.map (fun e => e.1 ++ e.2)

/-- **M-in** (Fix 48) on one component. -/
def inC : CVal → AVal
  | .atom v => .atom v
  | .set X => .rel X
  | .seq xs => .rel (seqRel xs)
  | .map m => .rel (mapRel m)

def inArgs (as : List CVal) : List AVal := as.map inC

/-- `Asig(in(T))`. -/
def asigOf : CTy → ASrt
  | .atom s => .atom s
  | .set cs => .rel cs
  | .seq cs => .rel (.int :: cs)
  | .map ks vs => .rel (ks ++ vs)

/-- FS-7 step 2 for one argument (Δ4): "`args[i]` matches `Rel(s̄)` iff it is a finite set of
tuples, each matching `s̄` in length and sorts". -/
def AVal.matches : ASrt → AVal → Bool
  | .atom s, .atom v => decide (v.srt? = some s)
  | .rel ss, .rel R => R.all (fun t => decide (t.map Val.srt? = ss.map some))
  | _, _ => false

/-! ## Injectivity (Fix 48) -/

theorem mem_seqRel {xs : List (List Val)} {t : List Val} :
    t ∈ seqRel xs ↔ ∃ (i : Nat) (x : List Val), xs[i]? = some x ∧ t = .int ((i : Int) + 1) :: x := by
  simp only [seqRel, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨x, i⟩, h, rfl⟩
    exact ⟨i, x, by simpa using h, rfl⟩
  · rintro ⟨i, x, h, rfl⟩
    exact ⟨(x, i), by simpa using h, rfl⟩

theorem seqRel_inj {xs ys : List (List Val)} (h : SetEq (seqRel xs) (seqRel ys)) : xs = ys := by
  have key : ∀ {as bs : List (List Val)}, SetEq (seqRel as) (seqRel bs) →
      ∀ (i : Nat) (x : List Val), as[i]? = some x → bs[i]? = some x := by
    intro as bs h i x hx
    have hm : (.int ((i : Int) + 1) :: x) ∈ seqRel bs := (h _).1 (mem_seqRel.2 ⟨i, x, hx, rfl⟩)
    obtain ⟨j, y, hj, he⟩ := mem_seqRel.1 hm
    simp only [List.cons.injEq, Val.int.injEq] at he
    have hij : i = j := by omega
    subst hij; rw [he.2]; exact hj
  apply List.ext_getElem?
  intro i
  cases hx : xs[i]? with
  | some x => exact (key h i x hx).symm
  | none =>
    cases hy : ys[i]? with
    | none => rfl
    | some y => rw [key h.symm i y hy] at hx; cases hx

theorem tupleOf_length {cs : List Srt} {t : List Val} (h : tupleOf cs t) : t.length = cs.length := by
  have := congrArg List.length h; simpa using this

theorem mapRel_inj {ks : List Srt} {m m' : List (List Val × List Val)}
    (hm : ∀ e ∈ m, tupleOf ks e.1) (hm' : ∀ e ∈ m', tupleOf ks e.1)
    (h : SetEq (mapRel m) (mapRel m')) : SetEq m m' := by
  have dir : ∀ {a b : List (List Val × List Val)}, (∀ e ∈ a, tupleOf ks e.1) → (∀ e ∈ b, tupleOf ks e.1) →
      SetEq (mapRel a) (mapRel b) → ∀ e ∈ a, e ∈ b := by
    intro a b ha hb h e he
    have : e.1 ++ e.2 ∈ mapRel b := (h _).1 (List.mem_map_of_mem he)
    obtain ⟨e', he', heq⟩ := List.mem_map.1 this
    have hl : e'.1.length = e.1.length := by
      rw [tupleOf_length (hb e' he'), tupleOf_length (ha e he)]
    obtain ⟨h1, h2⟩ := List.append_inj heq hl
    have : e' = e := Prod.ext h1 h2
    exact this ▸ he'
  intro e
  exact ⟨dir hm hm' h e, dir hm' hm h.symm e⟩

/-- **M-in is injective for each fixed argument type** (Fix 48, Δ5): `in(a)` and `in(b)` are
the same argument value (a `Rel` read as a set) iff `a` and `b` are the same FS-13 value. -/
theorem inC_inj (T : CTy) (a b : CVal) (ha : a.hasType T) (hb : b.hasType T) :
    AVal.sem (inC a) (inC b) ↔ CVal.sem a b := by
  cases T <;> cases a <;> cases b <;> simp only [CVal.hasType] at ha hb <;>
    simp only [inC, AVal.sem, CVal.sem]
  case seq.seq.seq cs xs ys =>
    exact ⟨seqRel_inj, fun h => h ▸ SetEq.refl _⟩
  case map.map.map ks vs m m' =>
    exact ⟨mapRel_inj (fun e he => (ha.1 e he).1) (fun e he => (hb.1 e he).1),
      fun h => h.map _⟩

/-- Injectivity for argument tuples (componentwise, each component of its own type;
`LRel` is the pointwise relation of `C43.Lists`). -/
theorem inArgs_inj (Ts : List CTy) (as bs : List CVal)
    (ha : C43.LRel CVal.hasType as Ts) (hb : C43.LRel CVal.hasType bs Ts) :
    C43.LRel AVal.sem (inArgs as) (inArgs bs) ↔ C43.LRel CVal.sem as bs := by
  induction ha generalizing bs with
  | nil => cases hb; exact ⟨fun _ => C43.LRel.nil, fun _ => C43.LRel.nil⟩
  | cons hx _ ih =>
    cases hb with
    | cons hy hr =>
      simp only [inArgs, List.map_cons] at ih ⊢
      constructor
      · intro h
        cases h with
        | cons h1 h2 => exact C43.LRel.cons ((inC_inj _ _ _ hx hy).1 h1) ((ih _ hr).1 h2)
      · intro h
        cases h with
        | cons h1 h2 => exact C43.LRel.cons ((inC_inj _ _ _ hx hy).2 h1) ((ih _ hr).2 h2)

/-! ## Honest arguments pass FS-7 step 2 -/

theorem inC_matches (T : CTy) (a : CVal) (h : a.hasType T) : (inC a).matches (asigOf T) = true := by
  cases T <;> cases a <;> simp only [CVal.hasType] at h <;> simp only [inC, asigOf, AVal.matches]
  case atom.atom s v => simp [h]
  case set.set cs X =>
    simp only [List.all_eq_true, decide_eq_true_eq]; exact h
  case seq.seq cs xs =>
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro t ht
    obtain ⟨i, x, hx, rfl⟩ := mem_seqRel.1 ht
    simp only [List.map_cons, Val.srt?, List.cons.injEq, true_and]
    exact h x (List.mem_of_getElem? hx)
  case map.map ks vs m =>
    simp only [List.all_eq_true, decide_eq_true_eq, mapRel, List.mem_map]
    rintro t ⟨e, he, rfl⟩
    simp only [List.map_append]
    rw [(h.1 e he).1, (h.1 e he).2]

/-! ## NO-1: equivariance of `in` -/

def CVal.ren (π : Nat → Nat) : CVal → CVal
  | .atom v => .atom (v.ren π)
  | .set X => .set (renLL π X)
  | .seq xs => .seq (renLL π xs)
  | .map m => .map (m.map (fun e => (e.1.map (Val.ren π), e.2.map (Val.ren π))))

/-- **NO-1**: `in(π·a) = π·in(a)`, for every renaming π (positions are `Int`, which π fixes). -/
theorem inC_ren (π : Nat → Nat) (a : CVal) : inC (a.ren π) = (inC a).ren π := by
  cases a with
  | atom v => rfl
  | set X => rfl
  | seq xs =>
    simp only [CVal.ren, inC, AVal.ren, seqRel, renLL, List.zipIdx_map, List.map_map]
    congr 1
  | map m =>
    simp [CVal.ren, inC, AVal.ren, mapRel, renLL, List.map_map, Function.comp_def]

theorem inArgs_ren (π : Nat → Nat) (as : List CVal) :
    inArgs (as.map (CVal.ren π)) = (inArgs as).map (AVal.ren π) := by
  simp [inArgs, List.map_map, Function.comp_def, inC_ren]

/-! ## NO-2: D1 domains are Ident-equivariant -/

/-- Argument-context parameters (Δ2 context table: only `$i` and `ARG_i`). The principal is
a fixed placeholder; a D1 sentence has no `principal` term. -/
def argCtx (args : List AVal) : Params := ⟨args, [], [], .prin 0, none⟩

/-- A **D1 domain sentence** (Δ6), the part used here: no head reference, no `invoked` atom,
no Ident constant. (The full D1 test also forbids `WIT_j`, `z_j`, `principal`.) -/
def isD1 (δ : Formula) : Bool :=
  δ.refs.isEmpty && !δ.usesInvk && δ.consts.all (fun v => (Val.ident? v).isNone)

/-- `Dom := {arg : in(arg) ⊨ δ}` (Δ6). The structure is irrelevant (no head reference). -/
def inDom (H : Str → Str) (δ : Formula) (as : List CVal) : Bool :=
  eval H δ (fun _ => []) (argCtx (inArgs as))

theorem Val.ren_noIdent (π : Nat → Nat) {v : Val} (h : (Val.ident? v).isNone = true) : v.ren π = v := by
  cases v <;> simp_all [Val.ident?] <;> rfl

theorem Term.ren_self (π : Nat → Nat) :
    ∀ t : Term, t.consts.all (fun v => (Val.ident? v).isNone) = true → Term.ren π t = t := by
  intro t
  induction t <;> simp_all [Term.ren, Term.consts, Val.ren_noIdent]

theorem Terms.ren_self (π : Nat → Nat) (ts : List Term)
    (h : (Terms.consts ts).all (fun v => (Val.ident? v).isNone) = true) : ts.map (Term.ren π) = ts := by
  conv => rhs; rw [← List.map_id ts]
  apply List.map_congr_left
  intro t ht
  apply Term.ren_self
  simp only [Terms.consts, List.all_flatMap, List.all_eq_true] at h
  simpa [List.all_eq_true] using h t ht

/-- A D1 sentence is fixed by every renaming. -/
theorem Formula.ren_self (π : Nat → Nat) :
    ∀ φ : Formula, φ.refs = [] → φ.usesInvk = false →
      φ.consts.all (fun v => (Val.ident? v).isNone) = true → Formula.ren π φ = φ := by
  intro φ
  induction φ <;> simp_all [Formula.ren, Formula.refs, Formula.usesInvk, Formula.consts,
    Terms.ren_self, Term.ren_self]

theorem argCtx_ren (π : Nat → Nat) (args : List AVal) : (argCtx args).ren π = argCtx (args.map (AVal.ren π)) := rfl

/-- **NO-2 (domain closure, part of RC-20)**: for a D1 sentence `δ` and every injective π,
`π·arg ∈ Dom ⇔ arg ∈ Dom`, for every `H`. -/
theorem d1_equivariant (H : Str → Str) {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
    (δ : Formula) (hδ : isD1 δ = true) (as : List CVal) :
    inDom H δ (as.map (CVal.ren π)) = inDom H δ as := by
  simp only [isD1, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hδ
  obtain ⟨⟨hr, hi⟩, hc⟩ := hδ
  unfold inDom
  rw [inArgs_ren, ← argCtx_ren]
  conv => lhs; rw [← Formula.ren_self π δ hr hi hc]
  exact eval_generic hπ H δ (S := fun _ => []) (S' := fun _ => []) (by simp [hr]) _

end Quintessence.C5
