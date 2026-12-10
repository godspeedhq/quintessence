import Quintessence.C43.Equivariance

/-!
# Ident renamings: algebra, injectivity, fixed points, and exact L₀ equivariance

Status: **Machine-checked.** Support for `EquivInvoke.lean`, `EquivMeta.lean` and
`EquivMint.lean` (MC-T2c, MC-T2b(a), MC-T14′(d)).

* Composition and identity laws for `Val.ren`, `Ref.ren`, `Term.ren`,
  `Formula.ren`, `Query.ren`, `Code.ren`, `Fact.ren`; a classical left inverse
  `linv π` of an injective π, hence injectivity of every renaming.
* Congruence (`*_ren_congr`): a renaming only reads the Idents listed by
  `L0.idents` / `Code.idents` / `Fact.idents`. Fixed points (`*_ren_fix`) follow.
* Commutation of `idents`, `live` with renaming (π fixing `Gen`).
* **Exact** (list-level, not only set-level) equivariance of the L₀ local domain
  and of `evalQ` (`evalQ_ren`), when the structure is renamed exactly
  (`S′(π·r) = π·S(r)`) and the parameters are `renP π P`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

/-! ## Composition and identity -/

theorem Val.ren_comp (f g : Nat → Nat) (v : Val) : Val.ren g (Val.ren f v) = Val.ren (g ∘ f) v := by
  cases v <;> rfl

theorem Ref.ren_comp (f g : Nat → Nat) (r : Ref) : (r.ren f).ren g = r.ren (g ∘ f) := by
  cases r <;> rfl

theorem Term.ren_comp (f g : Nat → Nat) (t : Term) : Term.ren g (Term.ren f t) = Term.ren (g ∘ f) t := by
  induction t <;> simp_all [Term.ren, Val.ren_comp]

theorem Terms.ren_comp (f g : Nat → Nat) (ts : List Term) :
    (ts.map (Term.ren f)).map (Term.ren g) = ts.map (Term.ren (g ∘ f)) := by
  simp [List.map_map, Function.comp_def, Term.ren_comp]

theorem Formula.ren_comp (f g : Nat → Nat) (φ : Formula) :
    Formula.ren g (Formula.ren f φ) = Formula.ren (g ∘ f) φ := by
  induction φ <;> simp_all [Formula.ren, Terms.ren_comp, Term.ren_comp, Ref.ren_comp]

theorem Query.ren_comp (f g : Nat → Nat) (q : Query) : Query.ren g (Query.ren f q) = Query.ren (g ∘ f) q := by
  cases q; simp [Query.ren, List.map_map, Function.comp_def, Term.ren_comp, Formula.ren_comp]

theorem Code.ren_comp (f g : Nat → Nat) (c : Code Formula Query) :
    Code.ren g (Code.ren f c) = Code.ren (g ∘ f) c := by
  cases c; simp [Code.ren, List.map_map, Function.comp_def, Formula.ren_comp, Query.ren_comp]

theorem Query.ren_id_fun : Query.ren (@_root_.id Nat) = _root_.id := funext Query.ren_id

theorem Code.ren_id (c : Code Formula Query) : Code.ren (@_root_.id Nat) c = c := by
  cases c; simp [Code.ren, Query.ren_id_fun]

theorem Fact.ren_comp (f g : Nat → Nat) (x : Fact Formula Query) :
    Fact.ren g (Fact.ren f x) = Fact.ren (g ∘ f) x := by
  cases x <;> simp [Fact.ren, List.map_map, Function.comp_def, Val.ren_comp, Code.ren_comp, Formula.ren_comp]

theorem Fact.ren_id (x : Fact Formula Query) : Fact.ren (@_root_.id Nat) x = x := by
  cases x <;> simp [Fact.ren, Code.ren_id]

/-! ## A left inverse, and injectivity -/

/-- A left inverse of an injective π (classical). -/
noncomputable def linv (π : Nat → Nat) (b : Nat) : Nat :=
  @dite _ (∃ a, π a = b) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => b)

theorem linv_comp {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) : linv π ∘ π = @_root_.id Nat := by
  funext a
  have h : ∃ x, π x = π a := ⟨a, rfl⟩
  show (@dite _ (∃ x, π x = π a) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => π a)) = a
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact hπ _ _ (Classical.choose_spec h)

theorem inj_of_linv {α : Type} {f g : α → α} (h : ∀ x, g (f x) = x) : ∀ a b, f a = f b → a = b :=
  fun a b e => by rw [← h a, ← h b, e]

section Inj
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem Formula.ren_inj : ∀ a b, Formula.ren π a = Formula.ren π b → a = b :=
  inj_of_linv (g := Formula.ren (linv π)) fun x => by rw [Formula.ren_comp, linv_comp hπ, Formula.ren_id]

theorem Query.ren_inj : ∀ a b, Query.ren π a = Query.ren π b → a = b :=
  inj_of_linv (g := Query.ren (linv π)) fun x => by rw [Query.ren_comp, linv_comp hπ, Query.ren_id]

theorem Code.ren_inj : ∀ a b, Code.ren π a = Code.ren π b → a = b :=
  inj_of_linv (g := Code.ren (linv π)) fun x => by rw [Code.ren_comp, linv_comp hπ, Code.ren_id]

theorem Fact.ren_inj : ∀ a b, Fact.ren π a = Fact.ren π b → a = b :=
  inj_of_linv (g := Fact.ren (linv π)) fun x => by rw [Fact.ren_comp, linv_comp hπ, Fact.ren_id]

end Inj

/-! ## Congruence: a renaming reads only the listed Idents -/

theorem Val.ren_congr {f g : Nat → Nat} {v : Val} (h : ∀ i ∈ v.ident?.toList, f i = g i) :
    Val.ren f v = Val.ren g v := by
  cases v <;> simp_all [Val.ren, Val.ident?]

theorem Term.ren_congr {f g : Nat → Nat} : ∀ {t : Term},
    (∀ v ∈ t.consts, Val.ren f v = Val.ren g v) → Term.ren f t = Term.ren g t := by
  intro t
  induction t with
  | const v => intro h; simp only [Term.ren]; rw [h v (by simp [Term.consts])]
  | add a b iha ihb =>
    intro h; simp only [Term.ren]
    rw [iha (fun v hv => h v (by simp [Term.consts, hv])), ihb (fun v hv => h v (by simp [Term.consts, hv]))]
  | sub a b iha ihb =>
    intro h; simp only [Term.ren]
    rw [iha (fun v hv => h v (by simp [Term.consts, hv])), ihb (fun v hv => h v (by simp [Term.consts, hv]))]
  | len a ih => intro h; simp only [Term.ren]; rw [ih (fun v hv => h v (by simp [Term.consts, hv]))]
  | _ => intro _; rfl

theorem Terms.ren_congr {f g : Nat → Nat} {ts : List Term}
    (h : ∀ v ∈ Terms.consts ts, Val.ren f v = Val.ren g v) : ts.map (Term.ren f) = ts.map (Term.ren g) := by
  apply List.map_congr_left
  intro t ht
  exact Term.ren_congr (fun v hv => h v (List.mem_flatMap.2 ⟨t, ht, hv⟩))

theorem Ref.ren_congr {f g : Nat → Nat} {r : Ref} (h : f r.head = g r.head) : r.ren f = r.ren g := by
  cases r <;> simp_all [Ref.ren, Ref.head]

theorem Formula.ren_congr {f g : Nat → Nat} : ∀ {φ : Formula},
    (∀ r ∈ φ.refs, f r.head = g r.head) → (∀ v ∈ φ.consts, Val.ren f v = Val.ren g v) →
    Formula.ren f φ = Formula.ren g φ := by
  intro φ
  induction φ with
  | rel r ts =>
    intro hr hc; simp only [Formula.ren]
    rw [Ref.ren_congr (hr r (by simp [Formula.refs])), Terms.ren_congr (fun v hv => hc v hv)]
  | wit j ts => intro hr hc; simp only [Formula.ren]; rw [Terms.ren_congr (fun v hv => hc v hv)]
  | xrel X ts => intro hr hc; simp only [Formula.ren]; rw [Terms.ren_congr (fun v hv => hc v hv)]
  | eq a b =>
    intro hr hc; simp only [Formula.ren]
    rw [Term.ren_congr (fun v hv => hc v (by simp [Formula.consts, hv])),
      Term.ren_congr (t := b) (fun v hv => hc v (by simp [Formula.consts, hv]))]
  | lt a b =>
    intro hr hc; simp only [Formula.ren]
    rw [Term.ren_congr (fun v hv => hc v (by simp [Formula.consts, hv])),
      Term.ren_congr (t := b) (fun v hv => hc v (by simp [Formula.consts, hv]))]
  | invk o =>
    intro hr hc
    have := hc (.id o) (by simp [Formula.consts])
    simp only [Val.ren, Val.id.injEq] at this
    simp only [Formula.ren, this]
  | invkBot => intro _ _; rfl
  | neg φ ih => intro hr hc; simp only [Formula.ren]; rw [ih hr hc]
  | conj φ ψ ih1 ih2 =>
    intro hr hc; simp only [Formula.ren]
    rw [ih1 (fun r h => hr r (by simp [Formula.refs, h])) (fun v h => hc v (by simp [Formula.consts, h])),
      ih2 (fun r h => hr r (by simp [Formula.refs, h])) (fun v h => hc v (by simp [Formula.consts, h]))]
  | disj φ ψ ih1 ih2 =>
    intro hr hc; simp only [Formula.ren]
    rw [ih1 (fun r h => hr r (by simp [Formula.refs, h])) (fun v h => hc v (by simp [Formula.consts, h])),
      ih2 (fun r h => hr r (by simp [Formula.refs, h])) (fun v h => hc v (by simp [Formula.consts, h]))]
  | ex x s φ ih => intro hr hc; simp only [Formula.ren]; rw [ih hr hc]
  | all x s φ ih => intro hr hc; simp only [Formula.ren]; rw [ih hr hc]
  | ifp X xs φ ts ih =>
    intro hr hc; simp only [Formula.ren]
    rw [ih hr (fun v h => hc v (by simp [Formula.consts, h])),
      Terms.ren_congr (fun v h => hc v (by simp [Formula.consts, h]))]
  | tc xs ys φ ss ts ih =>
    intro hr hc; simp only [Formula.ren]
    rw [ih hr (fun v h => hc v (by simp [Formula.consts, h])),
      Terms.ren_congr (ts := ss) (fun v h => hc v (by simp [Formula.consts, h])),
      Terms.ren_congr (ts := ts) (fun v h => hc v (by simp [Formula.consts, h]))]
  | count t xs φ ih =>
    intro hr hc; simp only [Formula.ren]
    rw [ih hr (fun v h => hc v (by simp [Formula.consts, h])),
      Term.ren_congr (fun v h => hc v (by simp [Formula.consts, h]))]
  | sum t xs u φ ih =>
    intro hr hc; simp only [Formula.ren]
    rw [ih hr (fun v h => hc v (by simp [Formula.consts, h])),
      Term.ren_congr (t := t) (fun v h => hc v (by simp [Formula.consts, h])),
      Term.ren_congr (t := u) (fun v h => hc v (by simp [Formula.consts, h]))]

/-- Membership of an Ident value's Ident in a `filterMap ident?` list. -/
theorem mem_identsOf {l : List Val} {v : Val} (hv : v ∈ l) : ∀ i ∈ v.ident?.toList, i ∈ l.filterMap Val.ident? := by
  intro i hi
  cases v <;> simp_all [Val.ident?]
  exact ⟨_, hv, rfl⟩

theorem Formula.ren_congr_idents {f g : Nat → Nat} {φ : Formula}
    (h : ∀ i ∈ Formula.idents φ, f i = g i) : Formula.ren f φ = Formula.ren g φ :=
  Formula.ren_congr (fun r hr => h _ (by simp only [Formula.idents, List.mem_append, List.mem_map]; exact Or.inl ⟨r, hr, rfl⟩))
    (fun v hv => Val.ren_congr (fun i hi => h i (by
      simp only [Formula.idents, List.mem_append]; exact Or.inr (mem_identsOf hv i hi))))

theorem Query.ren_congr_idents {f g : Nat → Nat} {q : Query}
    (h : ∀ i ∈ Query.idents q, f i = g i) : Query.ren f q = Query.ren g q := by
  cases q with
  | mk xs out φ =>
    simp only [Query.ren]
    have e1 : Formula.ren f φ = Formula.ren g φ :=
      Formula.ren_congr (fun r hr => h _ (by
          simp only [Query.idents, List.mem_append, List.mem_map]; exact Or.inl ⟨r, hr, rfl⟩))
        (fun v hv => Val.ren_congr (fun i hi => h i (by
          simp only [Query.idents, List.mem_append]
          exact Or.inr (mem_identsOf (List.mem_append_left _ hv) i hi))))
    have e2 : out.map (Term.ren f) = out.map (Term.ren g) :=
      Terms.ren_congr (fun v hv => Val.ren_congr (fun i hi => h i (by
          simp only [Query.idents, List.mem_append]
          exact Or.inr (mem_identsOf (List.mem_append_right _ hv) i hi))))
    rw [e1, e2]

theorem Code.ren_congr_idents {f g : Nat → Nat} {c : Code Formula Query}
    (h : ∀ i ∈ Code.idents L0 c, f i = g i) : Code.ren f c = Code.ren g c := by
  cases c with
  | mk Asig W Rd Wsig β G N Dl In Out =>
    simp only [Code.idents] at h
    simp only [Code.ren, Code.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.map_congr_left (fun x hx => h x (by simp [hx]))
    · exact List.map_congr_left (fun x hx => h x (by simp [hx]))
    · apply List.map_congr_left; intro e he
      rw [Formula.ren_congr_idents (fun i hi => h i (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, hi⟩))))))]
    · apply List.map_congr_left; intro q hq
      exact Query.ren_congr_idents (fun i hi => h i (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, hi⟩)))))
    · apply List.map_congr_left; intro e he
      have h1 : f e.1 = g e.1 := h _ (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inr ⟨e, he, by simp⟩)))
      rw [h1, Query.ren_congr_idents (fun i hi => h i (by
        simp only [List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inl (Or.inr ⟨e, he, List.mem_cons_of_mem _ hi⟩))))]
    · apply List.map_congr_left; intro e he
      have h1 : f e.1 = g e.1 := h _ (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨e, he, by simp⟩))
      rw [h1, Query.ren_congr_idents (fun i hi => h i (by
        simp only [List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inr ⟨e, he, List.mem_cons_of_mem _ hi⟩)))]
    · apply List.map_congr_left; intro q hq
      exact Query.ren_congr_idents (fun i hi => h i (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inr ⟨q, hq, hi⟩))

theorem Fact.ren_congr_idents {f g : Nat → Nat} {x : Fact Formula Query}
    (h : ∀ i ∈ Fact.idents L0 x, f i = g i) : Fact.ren f x = Fact.ren g x := by
  cases x with
  | user hd vs =>
    simp only [Fact.idents, List.mem_cons] at h
    simp only [Fact.ren, h hd (Or.inl rfl), Fact.user.injEq, true_and]
    exact List.map_congr_left (fun v hv => Val.ren_congr (fun i hi => h i (Or.inr (mem_identsOf hv i hi))))
  | rel r p m s => simp only [Fact.idents] at h; simp [Fact.ren, h r (by simp)]
  | op o p c =>
    simp only [Fact.idents, List.mem_cons] at h
    simp only [Fact.ren, h o (Or.inr (Or.inl rfl)), Code.ren_congr_idents (fun i hi => h i (Or.inr (Or.inr hi)))]
  | «seal» r o => simp only [Fact.idents] at h; simp [Fact.ren, h r (by simp), h o (by simp)]
  | guard c p g κ =>
    simp only [Fact.idents, List.mem_cons] at h
    simp only [Fact.ren, h c (Or.inr (Or.inl rfl)), h g (Or.inr (Or.inr (Or.inl rfl))),
      Formula.ren_congr_idents (fun i hi => h i (Or.inr (Or.inr (Or.inr hi))))]
  | grant g a b H k b0 b1 rev =>
    simp only [Fact.idents, List.mem_cons] at h
    simp only [Fact.ren, h g (Or.inr (Or.inl rfl)), List.map_congr_left (fun x hx => h x (Or.inr (Or.inr hx)))]
  | name p s r => simp only [Fact.idents] at h; simp [Fact.ren, h r (by simp)]

theorem Fact.ren_fix {ζ : Nat → Nat} {x : Fact Formula Query} (h : ∀ i ∈ Fact.idents L0 x, ζ i = i) :
    Fact.ren ζ x = x := by
  rw [Fact.ren_congr_idents (g := @_root_.id Nat) h, Fact.ren_id]

theorem Code.ren_fix {ζ : Nat → Nat} {c : Code Formula Query} (h : ∀ i ∈ Code.idents L0 c, ζ i = i) :
    Code.ren ζ c = c := by
  rw [Code.ren_congr_idents (g := @_root_.id Nat) h, Code.ren_id]

theorem Formula.ren_fix {ζ : Nat → Nat} {φ : Formula} (h : ∀ i ∈ Formula.idents φ, ζ i = i) :
    Formula.ren ζ φ = φ := by
  rw [Formula.ren_congr_idents (g := @_root_.id Nat) h, Formula.ren_id]

/-! ## Idents and liveness commute with renaming -/

@[simp] theorem L0_idents_eq : L0.idents = Formula.idents := rfl
@[simp] theorem L0_identsQ_eq : L0.identsQ = Query.idents := rfl
@[simp] theorem L0_refs_eq : L0.refs = Formula.refs := rfl
@[simp] theorem L0_refsQ_eq : L0.refsQ = fun q => q.φ.refs := rfl

theorem filterMap_ident_ren (π : Nat → Nat) (l : List Val) :
    (l.map (Val.ren π)).filterMap Val.ident? = (l.filterMap Val.ident?).map π := by
  induction l with
  | nil => rfl
  | cons v l ih => cases v <;> simp [List.filterMap_cons, Val.ren, Val.ident?, ih]

@[simp] theorem filterMap_ident_ren' (π : Nat → Nat) (l : List Val) :
    l.filterMap (fun x => (Val.ren π x).ident?) = (l.filterMap Val.ident?).map π := by
  rw [← filterMap_ident_ren, List.filterMap_map]; rfl

@[simp] theorem filterMap_ident_ren'' (π : Nat → Nat) (l : List Val) :
    l.filterMap (Val.ident? ∘ Val.ren π) = (l.filterMap Val.ident?).map π := by
  rw [← filterMap_ident_ren, List.filterMap_map]

theorem Formula.idents_ren (π : Nat → Nat) (φ : Formula) :
    Formula.idents (Formula.ren π φ) = (Formula.idents φ).map π := by
  simp [Formula.idents, filterMap_ident_ren, List.map_map, Function.comp_def]

theorem Query.idents_ren (π : Nat → Nat) (q : Query) :
    Query.idents (Query.ren π q) = (Query.idents q).map π := by
  cases q
  simp [Query.idents, Query.ren, filterMap_ident_ren, List.map_map, Function.comp_def]

theorem Code.idents_ren (π : Nat → Nat) (c : Code Formula Query) :
    Code.idents L0 (Code.ren π c) = (Code.idents L0 c).map π := by
  cases c
  simp [Code.idents, Code.ren, List.map_flatMap, List.flatMap_map, Function.comp_def,
    Formula.idents_ren, Query.idents_ren]

section GenFix
variable {π : Nat → Nat} (hG : ∀ i ∈ genesisIds, π i = i)
include hG

theorem gen_fix : π REL = REL ∧ π OP = OP ∧ π SEAL = SEAL ∧ π GUARD = GUARD ∧ π GRANT = GRANT ∧
    π NAME = NAME ∧ π SELF = SELF :=
  ⟨hG _ (by decide), hG _ (by decide), hG _ (by decide), hG _ (by decide), hG _ (by decide),
    hG _ (by decide), hG _ (by decide)⟩

theorem Fact.idents_ren (x : Fact Formula Query) :
    Fact.idents L0 (Fact.ren π x) = (Fact.idents L0 x).map π := by
  obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := gen_fix hG
  cases x <;> simp [Fact.idents, Fact.ren, filterMap_ident_ren, Code.idents_ren, Formula.idents_ren, h0, h1, h2,
    h3, h4, h5]

theorem live_ren (F : List (Fact Formula Query)) : live L0 (F.map (Fact.ren π)) = (live L0 F).map π := by
  simp [live, List.flatMap_map, List.map_flatMap, Fact.idents_ren hG]

theorem Fact.head_ren (x : Fact Formula Query) : (Fact.ren π x).head = π x.head := by
  obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := gen_fix hG
  cases x <;> simp [Fact.ren, Fact.head, h0, h1, h2, h3, h4, h5]

theorem mem_gen_ren (hπ : ∀ a b, π a = π b → a = b) (i : Nat) : (π i ∈ genesisIds) ↔ i ∈ genesisIds := by
  constructor
  · intro h
    have := hG _ h
    rw [hπ _ _ this] at h; exact h
  · intro h; rw [hG i h]; exact h

theorem isMetaHead_ren (hπ : ∀ a b, π a = π b → a = b) (i : Nat) : isMetaHead (π i) = isMetaHead i := by
  have key : ∀ j, j < 6 → π j = j := fun j hj => hG j (by
    simp only [genesisIds, List.mem_cons, List.not_mem_nil]; omega)
  unfold isMetaHead
  apply decide_eq_decide.2
  constructor
  · intro h
    have := key _ h
    rw [hπ _ _ this] at h; exact h
  · intro h; rw [key i h]; exact h

theorem self_ren (hπ : ∀ a b, π a = π b → a = b) (g : Nat) : (π g = SELF) ↔ g = SELF := by
  have hs := (gen_fix hG).2.2.2.2.2.2
  constructor
  · intro h; rw [← hs] at h; exact hπ _ _ h
  · intro h; rw [h, hs]

end GenFix

/-! ## Exact (list-level) equivariance of L₀'s domain and query answers -/

section Exact
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)

theorem domS_ren (D : List Val) (N : Nat) (s : Srt) :
    domS (D.map (Val.ren π)) N s = (domS D N s).map (Val.ren π) := by
  unfold domS
  split
  · simp [List.map_map, Function.comp_def]
  · rw [List.filter_map]; congr 2; funext v; simp

theorem tuples_ren (D : List Val) (N : Nat) : ∀ ss, tuples (D.map (Val.ren π)) N ss = renLL π (tuples D N ss)
  | [] => rfl
  | s :: ss => by
    simp only [tuples, domS_ren, tuples_ren D N ss, renLL, List.flatMap_map, List.map_flatMap, List.map_map,
      Function.comp_def, List.map_cons]

theorem headVals_ren {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (rs : List Ref) :
    headVals (rs.map (Ref.ren π)) S' = (headVals rs S).map (Val.ren π) := by
  simp only [headVals, List.flatMap_map, hS, renLL, List.map_flatMap, List.map_flatten]

@[simp] theorem Val.ren_idv (π : Nat → Nat) (i : Nat) : Val.ren π (.id i) = .id (π i) := rfl

theorem mvals_ren (as ms ws : List Nat) (pr iv : Bool) (P : Params) :
    mvals as ms ws pr iv (renP π P) = (mvals as ms ws pr iv P).map (Val.ren π) := by
  have ha : as.map (fun i => (P.args.map (Val.ren π)).getD i .bot) =
      (as.map (fun i => P.args.getD i .bot)).map (Val.ren π) := by
    simp only [List.map_map, Function.comp_def, getD_ren]
  unfold mvals
  rw [show (renP π P).args = P.args.map (Val.ren π) from rfl, ha]
  cases pr <;> cases iv <;> cases h : P.invoked <;>
    simp [renP, h, List.filter_map, Function.comp_def, List.map_flatMap, List.flatMap_map, List.map_map]

include hπ

theorem dom_ren {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (φ : Formula) (ts : List Term)
    (P : Params) :
    dom (Formula.ren π φ) (ts.map (Term.ren π)) S' (renP π P) = (dom φ ts S P).map (Val.ren π) := by
  unfold dom
  rw [Formula.refs_ren, headVals_ren hS, mvals_ren]
  simp only [Formula.consts_ren, Terms.consts_ren, Formula.args_ren, Terms.args_ren, Formula.mints_ren,
    Terms.mints_ren, Formula.wits_ren, Formula.usesPrin_ren, Terms.usesPrin_ren, Formula.usesInvk_ren]
  rw [← List.map_append, ← List.map_append, ← List.map_append, List.filter_map]
  have : (domOK ∘ Val.ren π) = domOK := by funext v; simp
  rw [this, dedup_map (ren_inj hπ)]

/-- **Exact L₀ query equivariance**: with `S′(π·r) = π·S(r)` and `π̄′ = π·π̄`,
`evalQ(π·q, S′, π̄′)` **is** the list `π·evalQ(q, S, π̄)` (not only the same set). -/
theorem evalQ_ren {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (q : Query) (P : Params) :
    evalQ (Query.ren π q) S' (renP π P) = renLL π (evalQ q S P) := by
  have hd := dom_ren hπ hS q.φ q.out P
  have hSR : SRel π q.φ.refs S S' := fun r _ => by rw [hS r]; exact SetEq.refl _
  have hn : numBound ((dom q.φ q.out S P).map (Val.ren π)) (Formula.ren π q.φ) =
      numBound (dom q.φ q.out S P) q.φ := by
    simp [numBound]
  unfold evalQ
  simp only [Query.ren, hd, hn, tuples_ren]
  apply evalQ_shape hπ (PRel.renP hπ P)
  · intro a
    have := evalD_inv hπ (List.Perm.refl ((dom q.φ q.out S P).map (Val.ren π))) (numBound (dom q.φ q.out S P) q.φ) (PRel.renP hπ P) q.φ hSR
      (bindL env0 (q.xs.map Prod.fst) a) ρ0 ρ0 (RRel.ρ0 hπ)
    rw [← bindL_ren, env0_ren] at this; exact this
  · intro a
    have := evalTs_inv hπ (PRel.renP hπ P) (bindL env0 (q.xs.map Prod.fst) a) q.out
    rw [← bindL_ren, env0_ren] at this; exact this

/-- Sentences: `eval` and `E₀^{64}` are invariant (from `eval_generic`). -/
theorem eval_ren {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (φ : Formula) (P : Params) :
    eval (Formula.ren π φ) S' (renP π P) = eval φ S P ∧ cost (Formula.ren π φ) S' (renP π P) = cost φ S P :=
  eval_generic hπ φ (fun r _ => hS r) P 64

end Exact

end Quintessence.C43
