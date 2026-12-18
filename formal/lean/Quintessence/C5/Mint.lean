import Quintessence.C5.Reach

/-!
# RC-10: determinism and mint renaming (MC-T2b(a)) on the C-5 machine

Status: **Machine-checked** (phase 4). Spec: `foundations/candidates/C-5.4.md` §3.3 RC-10
("Determinism / mint renaming (MC-T2b(a))", C-4.12 names `C43.EquivMint.mintRenaming`,
`mintRenamingMeta`, `C413.EquivE.mintRenamingE`); FS-7 step 6 and FS-6 (allocator choices).

**Determinism** is by construction: `invoke` and `metaCommitP` are functions of the state, the
call and the allocator choices (`zf`, `M`); nothing else is read.

**Mint renaming**: the allocator's choice matters only up to renaming. If an injective ζ fixing
`Gen` fixes every Ident the step can read — `σ.alloc`, `live(σ.F)` and the call's literals
(`litsI o args w`, Idents inside `Rel` arguments included, resp. `litsP ops`) — then choosing
`ζ ∘ zf` (resp. `ζ·M`) instead of `zf` (resp. `M`) gives the ζ-image of the result:

* `LRen.mintRenaming` — invocations, any logic with an `LRen` whose renamings fix formulas and
  queries whose Idents they fix (`LRen.FixOK`);
* `LRen.mintRenamingMeta` — meta-commits (needs `MetaOK` too);
* L₅ instances with E₅, every `H`, no hypothesis: `mintRenaming_L5E`, `mintRenamingMeta_L5E`.

The proof instantiates `invoke_ren` / `metaCommitP_ren` at ζ and shows that ζ fixes the state,
the code, the arguments and (by `Tof_ren`) every step-6 mint request.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq Mode Kind GrantP renLL genesisIds PH)

theorem map_self5 {α : Type} {f : α → α} {l : List α} (h : ∀ a ∈ l, f a = a) : l.map f = l :=
  (List.map_congr_left h).trans (List.map_id _)

/-! ## Fixing lemmas for L₅ syntax -/

section Fix5
variable {π : Nat → Nat}

theorem Val.ren_fix5 {v : Val} (h : ∀ i ∈ v.ident?.toList, π i = i) : v.ren π = v := by
  cases v <;> simp_all [Val.ren, Val.ident?]

theorem vals_fix5 {l : List Val} (h : ∀ i ∈ l.filterMap Val.ident?, π i = i) : l.map (Val.ren π) = l :=
  map_self5 fun v hv => Val.ren_fix5 fun i hi => h i (List.mem_filterMap.2 ⟨v, hv, by simpa using hi⟩)

theorem Term.ren_fix5 (t : Term) (h : ∀ v ∈ t.consts, v.ren π = v) : Term.ren π t = t := by
  induction t <;> simp_all [Term.ren, Term.consts]

theorem Terms.ren_fix5 {ts : List Term} (h : ∀ v ∈ Terms.consts ts, v.ren π = v) :
    ts.map (Term.ren π) = ts :=
  map_self5 fun t ht => Term.ren_fix5 t fun v hv => h v (List.mem_flatMap.2 ⟨t, ht, hv⟩)

theorem Formula.ren_fix5 (φ : Formula) (hr : ∀ r ∈ φ.refs, r.ren π = r) (hc : ∀ v ∈ φ.consts, v.ren π = v) :
    Formula.ren π φ = φ := by
  induction φ <;> simp_all [Formula.ren, Formula.refs, Formula.consts, Terms.ren_fix5]
  all_goals (repeat' constructor)
  all_goals first
    | exact Term.ren_fix5 _ fun v hv => hc v (by simp [hv])
    | exact Terms.ren_fix5 fun v hv => hc v (by simp [hv])

theorem Ref.ren_fix5 {r : Ref} (h : π r.head = r.head) : r.ren π = r := by
  cases r <;> simp_all [Ref.ren, Ref.head]

theorem Formula.ren_fixI5 (φ : Formula) (h : ∀ i ∈ Formula.idents φ, π i = i) : Formula.ren π φ = φ :=
  Formula.ren_fix5 φ (fun r hr => Ref.ren_fix5 (h _ (List.mem_append_left _ (List.mem_map_of_mem hr))))
    (fun v hv => Val.ren_fix5 fun i hi => h i (List.mem_append_right _
      (List.mem_filterMap.2 ⟨v, hv, by simpa using hi⟩)))

theorem Query.ren_fixI5 (q : Query) (h : ∀ i ∈ Query.idents q, π i = i) : Query.ren π q = q := by
  obtain ⟨xs, out, φ⟩ := q
  have hφ : Formula.ren π φ = φ :=
    Formula.ren_fix5 φ (fun r hr => Ref.ren_fix5 (h _ (List.mem_append_left _ (List.mem_map_of_mem hr))))
      (fun v hv => Val.ren_fix5 fun i hi => h i (List.mem_append_right _
        (List.mem_filterMap.2 ⟨v, List.mem_append_left _ hv, by simpa using hi⟩)))
  have ho : out.map (Term.ren π) = out :=
    Terms.ren_fix5 fun v hv => Val.ren_fix5 fun i hi => h i (List.mem_append_right _
      (List.mem_filterMap.2 ⟨v, List.mem_append_right _ hv, by simpa using hi⟩))
  simp only [Query.ren, hφ, ho]

theorem PH.ren_fix5 {x : PH} (h : ∀ i ∈ x.lits, π i = i) : x.ren π = x := by
  cases x <;> simp_all [PH.ren, PH.lits]

end Fix5

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem findOp_mem {F : List (Fact Fm Qm)} {o : Nat} {c : Code Fm Qm} (h : findOp F o = some c) :
    ∃ p, Fact.op o p c ∈ F := by
  unfold findOp at h
  cases hop : opOf F o with
  | none => rw [hop] at h; cases h
  | some e =>
    rw [hop] at h
    obtain ⟨p', cd⟩ := e
    obtain rfl : cd = c := by simpa using h
    unfold opOf at hop
    obtain ⟨f, hf, hf'⟩ := List.mem_filterMap.1 (C43.uniq?_mem hop)
    cases f with
    | op o' p'' cd' =>
      by_cases ho : o' = o
      · subst ho; simp at hf'; obtain ⟨rfl, rfl⟩ := hf'; exact ⟨_, hf⟩
      · simp [ho] at hf'
    | _ => simp at hf'

namespace LRen
variable {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π)

/-- The renamings of formulas and queries fix those whose Idents π fixes. -/
structure FixOK : Prop where
  fixF : ∀ φ, (∀ i ∈ L.idents φ, π i = i) → R.rF φ = φ
  fixQ : ∀ q, (∀ i ∈ L.identsQ q, π i = i) → R.rQ q = q

variable {R} (hF : R.FixOK)
include hF

theorem code_fix {c : Code Fm Qm} (h : ∀ i ∈ c.idents L, π i = i) : R.code c = c := by
  obtain ⟨A, W, Rd, Ws, β, G, N, Dl, In, Out⟩ := c
  simp only [Code.idents, List.mem_append, List.mem_flatMap, List.mem_cons] at h
  simp only [code, Code.mk.injEq]
  refine ⟨trivial, map_self5 fun i hi => h i ?_, map_self5 fun i hi => h i ?_, trivial, trivial,
    map_self5 fun e he => Prod.ext rfl (hF.fixF e.2 fun i hi => h i ?_),
    map_self5 fun q hq => hF.fixQ q fun i hi => h i ?_,
    map_self5 fun e he => Prod.ext (h _ ?_) (hF.fixQ e.2 fun i hi => h i ?_),
    map_self5 fun e he => Prod.ext (h _ ?_) (hF.fixQ e.2 fun i hi => h i ?_),
    map_self5 fun q hq => hF.fixQ q fun i hi => h i ?_⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, hi⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, hi⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨e, he, Or.inl rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨e, he, Or.inr hi⟩))
  · exact Or.inl (Or.inr ⟨e, he, Or.inl rfl⟩)
  · exact Or.inl (Or.inr ⟨e, he, Or.inr hi⟩)
  · exact Or.inr ⟨q, hq, hi⟩

theorem fact_fix {f : Fact Fm Qm} (h : ∀ i ∈ f.idents L, π i = i) : R.fact f = f := by
  cases f with
  | user hd vs =>
    simp only [Fact.idents, List.mem_cons] at h
    simp only [fact, h hd (Or.inl rfl), vals_fix5 fun i hi => h i (Or.inr hi)]
  | rel r p m s => simp only [Fact.idents, List.mem_cons] at h; simp [fact, h r (by simp)]
  | op o p c =>
    simp only [Fact.idents, List.mem_cons] at h
    simp only [fact, h o (Or.inr (Or.inl rfl)), code_fix hF fun i hi => h i (Or.inr (Or.inr hi))]
  | «seal» r o => simp only [Fact.idents, List.mem_cons] at h; simp [fact, h r (by simp), h o (by simp)]
  | guard c p g κ =>
    simp only [Fact.idents, List.mem_cons] at h
    simp only [fact, h c (Or.inr (Or.inl rfl)), h g (Or.inr (Or.inr (Or.inl rfl))),
      hF.fixF κ fun i hi => h i (Or.inr (Or.inr (Or.inr hi)))]
  | grant g a b H k b0 b1 rev =>
    simp only [Fact.idents, List.mem_cons] at h
    simp only [fact, h g (Or.inr (Or.inl rfl)), map_self5 fun i hi => h i (Or.inr (Or.inr hi))]
  | name p s r => simp only [Fact.idents, List.mem_cons] at h; simp [fact, h r (by simp)]

theorem st_fix {σ : State Fm Qm} (h : ∀ i ∈ σ.alloc ++ live L σ.F, π i = i) : R.st σ = σ := by
  obtain ⟨F, A⟩ := σ
  simp only [st, State.mk.injEq]
  exact ⟨map_self5 fun f hf => fact_fix hF fun i hi =>
      h i (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, hi⟩)),
    map_self5 fun i hi => h i (List.mem_append_left _ hi)⟩

omit hF in
theorem aval_fix {a : AVal} (h : ∀ i ∈ a.idents, π i = i) : a.ren π = a := by
  cases a with
  | atom v => simp only [AVal.ren, Val.ren_fix5 h]
  | rel R0 =>
    simp only [AVal.ren, renLL]
    exact congrArg AVal.rel (map_self5 fun t ht => vals_fix5 fun i hi => h i
      (by simp only [AVal.idents]; exact List.mem_filterMap.2 (by
        obtain ⟨v, hv, e⟩ := List.mem_filterMap.1 hi; exact ⟨v, List.mem_flatten.2 ⟨t, ht, hv⟩, e⟩)))

omit hF in
theorem args_fix {args : List AVal} {w : List (Nat × List Val)} (h : ∀ i ∈ argIdents args w, π i = i) :
    args.map (AVal.ren π) = args ∧ wren5 π w = w := by
  unfold argIdents at h
  refine ⟨map_self5 fun a ha => aval_fix fun i hi => h i (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, hi⟩)),
    map_self5 fun e he => Prod.ext rfl (vals_fix5 fun i hi => h i (List.mem_append_right _ ?_))⟩
  obtain ⟨v, hv, ev⟩ := List.mem_filterMap.1 hi
  exact List.mem_filterMap.2 ⟨v, List.mem_flatMap.2 ⟨e, he, hv⟩, ev⟩

/-- **RC-10 / MC-T2b(a), invocations: mint renaming.** If ζ (injective, fixing `Gen`) fixes
`σ.alloc`, `live(σ.F)` and `litsI o args w`, then the allocator choice `ζ ∘ zf` gives the ζ-image
of the result of `zf`. -/
theorem mintRenaming (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (σ : State Fm Qm) (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live L σ.F ++ litsI o args w, π i = i) (hzf : ∀ e, zf' e = π (zf e)) :
    invoke L σ p o args w zf' = R.res (invoke L σ p o args w zf) := by
  have hS : ∀ i ∈ σ.alloc ++ live L σ.F, π i = i := fun i hi => hfix i (List.mem_append_left _ hi)
  have hl : ∀ i ∈ litsI o args w, π i = i := fun i hi => hfix i (List.mem_append_right _ hi)
  have hst : R.st σ = σ := st_fix hF hS
  have ho : π o = o := hl o (List.mem_cons_self ..)
  obtain ⟨ha, hw⟩ := args_fix (π := π) fun i hi => hl i (List.mem_cons_of_mem _ hi)
  have hz : ∀ c, findOp σ.F o = some c → ∀ e ∈ Tof L c p args w σ.F, zf' (Tg5 π e) = π (zf e) := by
    intro c hc e he
    obtain ⟨q, hq⟩ := findOp_mem hc
    have hcode : R.code c = c := code_fix hF fun i hi => hS i (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, hq, by simp [Fact.idents, hi]⟩))
    have hT := R.Tof_ren hπ c p args w σ.F
    rw [hcode, ha, hw, show σ.F.map R.fact = σ.F from congrArg State.F hst] at hT
    rw [C43.map_eq_self_of hT.symm e he, hzf]
  have := R.invoke_ren hπ hG σ p o args w zf zf' hz
  rwa [hst, ho, ha, hw] at this

/-! ### Slot alpha-conversion (phase 9, spec issue 32; C-4.12 `C45.Acc.resolveR_slot_alpha`)

A batch placeholder's slot name inside a code or constraint is not a literal (FS-0), so ζ need not
fix it; resolution substitutes it away, so renaming the slot names gives the same resolved batch. -/

omit hF in
theorem lookup_keyren5 (hπ : ∀ a b, π a = π b → a = b) (x : Nat) :
    ∀ rs : List (Nat × Nat), (rs.map fun e => (π e.1, e.2)).lookup (π x) = rs.lookup x
  | [] => rfl
  | (k, v) :: rs => by
    by_cases h : x = k
    · subst h; simp [List.lookup]
    · have h' : π x ≠ π k := fun e => h (hπ _ _ e)
      have hb1 : (π x == π k) = false := by simp [h']
      have hb2 : (x == k) = false := by simp [h]
      simp only [List.map_cons, List.lookup, hb1, hb2]
      exact lookup_keyren5 hπ x rs

omit hF in
theorem lookup_none5 {x : Nat} : ∀ {rs : List (Nat × Nat)}, rs.lookup x = none → x ∉ rs.map Prod.fst
  | [], _ => by simp
  | (k, v) :: rs, h => by
    by_cases hx : x = k
    · subst hx; simp [List.lookup] at h
    · have hb : (x == k) = false := by simp [hx]
      simp only [List.lookup, hb] at h
      simp only [List.map_cons, List.mem_cons, hx, false_or]
      exact lookup_none5 h

omit hF in
theorem resSub5_keys {prev : List (List Nat)} : ∀ {sub : List (Nat × PH)} {rs : List (Nat × Nat)},
    resSub5 prev sub = some rs → rs.map Prod.fst = subKeys5 sub
  | [], rs, h => by simp only [resSub5, List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | (k, x) :: sub, rs, h => by
    simp only [resSub5, List.mapM_cons] at h
    cases hx : PH.res prev x with
    | none => simp [hx] at h
    | some y =>
      cases hs : sub.mapM (fun e => (e.2.res prev).map (fun y => (e.1, y))) with
      | none => simp [hx, hs] at h
      | some rs' =>
        have h' : (k, y) :: rs' = rs := by simpa [hx, hs] using h
        subst h'
        simp only [List.map_cons, subKeys5]
        rw [show rs'.map Prod.fst = subKeys5 sub from resSub5_keys (by simpa [resSub5] using hs)]; rfl

omit hF in
theorem resSub5_keyren (ζ : Nat → Nat) (prev : List (List Nat)) : ∀ sub : List (Nat × PH),
    resSub5 prev (sub.map fun e => (ζ e.1, e.2)) = (resSub5 prev sub).map (List.map fun e => (ζ e.1, e.2))
  | [] => rfl
  | (k, x) :: sub => by
    have ih := resSub5_keyren ζ prev sub
    simp only [resSub5] at ih ⊢
    simp only [List.map_cons, List.mapM_cons, ih]
    cases PH.res prev x <;> cases sub.mapM (fun e => (e.2.res prev).map (fun y => (e.1, y))) <;> rfl

omit hF in
theorem substF5_alpha (hπ : ∀ a b, π a = π b → a = b) {prev : List (List Nat)} {sub : List (Nat × PH)}
    {rs : List (Nat × Nat)} (hrs : resSub5 prev sub = some rs) {x : Nat} (hx : x ∉ subKeys5 sub → π x = x) :
    substF5 (rs.map fun e => (π e.1, e.2)) (π x) = substF5 rs x := by
  unfold substF5
  rw [lookup_keyren5 hπ x rs]
  cases hl : rs.lookup x with
  | some y => rfl
  | none =>
    have := lookup_none5 hl
    rw [resSub5_keys hrs] at this
    exact hx this

omit hF in
theorem subst_code_alpha (hM : R.MetaOK) {f f' : Nat → Nat} {c : Code Fm Qm}
    (h : ∀ i ∈ c.idents L, f' (π i) = f i) : Code.subst L f' (R.code c) = Code.subst L f c := by
  have hF' : ∀ φ, (∀ i ∈ L.idents φ, f' (π i) = f i) → L.renF f' (R.rF φ) = L.renF f φ := fun φ hφ => by
    rw [hM.rF_eq, hM.renF_comp]; exact hM.renF_congr _ _ φ hφ
  have hQ' : ∀ q, (∀ i ∈ L.identsQ q, f' (π i) = f i) → L.renQ f' (R.rQ q) = L.renQ f q := fun q hq => by
    rw [hM.rQ_eq, hM.renQ_comp]; exact hM.renQ_congr _ _ q hq
  obtain ⟨A, W, Rd, Ws, β, G, N, Dl, In, Out⟩ := c
  simp only [Code.idents, List.mem_append, List.mem_flatMap, List.mem_cons] at h
  simp only [Code.subst, code, List.map_map, Code.mk.injEq]
  refine ⟨trivial, List.map_congr_left fun i hi => h i ?_, List.map_congr_left fun i hi => h i ?_, trivial, trivial,
    List.map_congr_left fun e he => Prod.ext rfl (hF' e.2 fun i hi => h i ?_),
    List.map_congr_left fun q hq => hQ' q fun i hi => h i ?_,
    List.map_congr_left fun e he => Prod.ext (h _ ?_) (hQ' e.2 fun i hi => h i ?_),
    List.map_congr_left fun e he => Prod.ext (h _ ?_) (hQ' e.2 fun i hi => h i ?_),
    List.map_congr_left fun q hq => hQ' q fun i hi => h i ?_⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, hi⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, hi⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨e, he, Or.inl rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨e, he, Or.inr hi⟩))
  · exact Or.inl (Or.inr ⟨e, he, Or.inl rfl⟩)
  · exact Or.inl (Or.inr ⟨e, he, Or.inr hi⟩)
  · exact Or.inr ⟨q, hq, hi⟩

/-- **Slot alpha for one operation** (C-4.12 `resolveR_slot_alpha`, one step): if π fixes the
operation's literals, `π·op` resolves exactly as `op` (π may move slot names). Before phase 9 this
was `mopP_fix` (`π·op = op`), which is false for an operation with slots. -/
theorem resolveOne_fix (hM : R.MetaOK) (hπ : ∀ a b, π a = π b → a = b) {op : MetaOpP Fm Qm}
    (h : ∀ i ∈ op.litIdents L, π i = i) (prev : List (List Nat)) (mine : List Nat) :
    resolveOne L prev mine (R.mopP op) = resolveOne L prev mine op := by
  cases op with
  | register sorts mode => rfl
  | installOp code => simp only [mopP, MetaOpP.ren5, code_fix hF h]
  | «seal» r o =>
    simp only [MetaOpP.litIdents, List.mem_append] at h
    simp only [mopP, MetaOpP.ren5, PH.ren_fix5 fun i hi => h i (Or.inl hi), PH.ren_fix5 fun i hi => h i (Or.inr hi)]
  | «unseal» r o =>
    simp only [MetaOpP.litIdents, List.mem_append] at h
    simp only [mopP, MetaOpP.ren5, PH.ren_fix5 fun i hi => h i (Or.inl hi), PH.ren_fix5 fun i hi => h i (Or.inr hi)]
  | installGuard κ g =>
    simp only [MetaOpP.litIdents, List.mem_append] at h
    simp only [mopP, MetaOpP.ren5, hF.fixF κ fun i hi => h i (Or.inl hi), PH.ren_fix5 fun i hi => h i (Or.inr hi)]
  | removeGuard c => simp only [mopP, MetaOpP.ren5, PH.ren_fix5 h]
  | grant b H kind b0 b1 rev =>
    simp only [MetaOpP.litIdents, List.mem_flatMap] at h
    simp only [mopP, MetaOpP.ren5, map_self5 fun x hx => PH.ren_fix5 fun i hi => h i ⟨x, hx, hi⟩]
  | revoke g => simp only [mopP, MetaOpP.ren5, PH.ren_fix5 h]
  | name s r => simp only [mopP, MetaOpP.ren5, PH.ren_fix5 h]
  | unname s => rfl
  | installOpS code sub =>
    simp only [MetaOpP.litIdents, List.mem_append, List.mem_filter, subLits5, List.mem_flatMap] at h
    have hsub : (sub.map fun e => (π e.1, e.2.ren π)) = sub.map fun e => (π e.1, e.2) :=
      List.map_congr_left fun e he => by rw [PH.ren_fix5 fun i hi => h i (Or.inr ⟨e, he, hi⟩)]
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [mopP, MetaOpP.ren5, resolveOne, hsub, resSub5_keyren]
      cases hrs : resSub5 prev sub with
      | none => rfl
      | some rs =>
        simp only [Option.map_some]
        rw [subst_code_alpha hM fun i hi => substF5_alpha hπ hrs fun hk =>
          h i (Or.inl ⟨hi, by simpa using hk⟩)]
    · rfl
  | installGuardS κ sub g =>
    simp only [MetaOpP.litIdents, List.mem_append, List.mem_filter, subLits5, List.mem_flatMap] at h
    have hsub : (sub.map fun e => (π e.1, e.2.ren π)) = sub.map fun e => (π e.1, e.2) :=
      List.map_congr_left fun e he => by rw [PH.ren_fix5 fun i hi => h i (Or.inl (Or.inr ⟨e, he, hi⟩))]
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [mopP, MetaOpP.ren5, resolveOne, hsub, resSub5_keyren, PH.ren_fix5 fun i hi => h i (Or.inr hi)]
      cases hrs : resSub5 prev sub with
      | none => rfl
      | some rs =>
        simp only [Option.map_some, Option.bind_some]
        have : L.renF (substF5 (rs.map fun e => (π e.1, e.2))) (R.rF κ) = L.renF (substF5 rs) κ := by
          rw [hM.rF_eq, hM.renF_comp]
          exact hM.renF_congr _ _ κ fun i hi => substF5_alpha hπ hrs fun hk =>
            h i (Or.inl (Or.inl ⟨hi, by simpa using hk⟩))
        rw [this]
    · rfl

theorem resolveGo_fix (hM : R.MetaOK) (hπ : ∀ a b, π a = π b → a = b) :
    ∀ (ops : List (MetaOpP Fm Qm)), (∀ i ∈ litsP L ops, π i = i) →
      ∀ (prev : List (List Nat)) (k : Nat) (M : List Nat),
      resolveGo L prev k (ops.map R.mopP) M = resolveGo L prev k ops M
  | [], _, _, _, _ => rfl
  | op :: ops, h, prev, k, M => by
    have h1 : ∀ i ∈ op.litIdents L, π i = i := fun i hi => h i (by simp [litsP, hi])
    have h2 : ∀ i ∈ litsP L ops, π i = i := fun i hi => h i (by
      simp only [litsP, List.flatMap_cons, List.mem_append] at hi ⊢; exact Or.inr hi)
    simp only [List.map_cons, resolveGo, R.nMints_ren, resolveOne_fix hF hM hπ h1, resolveGo_fix hM hπ ops h2]

/-- **Slot alpha for a meta-commit** (C-4.12 `metaCommitR_slot_alpha`): if π fixes `litsP ops`,
`π·ops` and `ops` give the same result for every mint list. -/
theorem metaCommitP_slot_alpha (hM : R.MetaOK) (hπ : ∀ a b, π a = π b → a = b) (σ : State Fm Qm) (p : Nat)
    (ops : List (MetaOpP Fm Qm)) (M : List Nat) (h : ∀ i ∈ litsP L ops, π i = i) :
    metaCommitP L σ p (ops.map R.mopP) M = metaCommitP L σ p ops M := by
  have hl : litsP L (ops.map R.mopP) = litsP L ops := by rw [R.litsP_ren hπ]; exact map_self5 h
  have hn : ((ops.map R.mopP).map MetaOpP.nMints).sum = (ops.map MetaOpP.nMints).sum := by
    simp only [List.map_map, Function.comp_def, R.nMints_ren]
  unfold metaCommitP admissibleMP resolveP
  rw [hl, hn, resolveGo_fix hF hM hπ ops h]

/-- **RC-10 / MC-T2b(a), meta-commits: mint renaming.** If ζ (injective, fixing `Gen`) fixes
`σ.alloc`, `live(σ.F)` and `litsP ops`, then the mint list `ζ·M` gives the ζ-image of the result
of `M`. (Phase 9: ζ need not fix slot names inside codes or constraints; `metaCommitP_slot_alpha`.) -/
theorem mintRenamingMeta (hM : R.MetaOK) (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (σ : State Fm Qm) (p : Nat) (ops : List (MetaOpP Fm Qm)) (M : List Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live L σ.F ++ litsP L ops, π i = i) :
    metaCommitP L σ p ops (M.map π) = R.mres (metaCommitP L σ p ops M) := by
  have hst : R.st σ = σ := st_fix hF fun i hi => hfix i (List.mem_append_left _ hi)
  have hops : ∀ M', metaCommitP L σ p (ops.map R.mopP) M' = metaCommitP L σ p ops M' := fun M' =>
    metaCommitP_slot_alpha hF hM hπ σ p ops M' fun i hi => hfix i (List.mem_append_right _ hi)
  have := R.metaCommitP_ren hM hπ hG σ p ops M
  rwa [hst, hops] at this

end LRen

/-! ## L₅ instances -/

theorem fixOK_L5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
    (c : Formula → Struct → Params → Nat)
    (hc : ∀ φ (S S' : Struct) (P : Params), (∀ r, S' (r.ren π) = renLL π (S r)) →
      c (Formula.ren π φ) S' (P.ren π) = c φ S P) : (renL5 hπ H c hc).FixOK where
  fixF φ h := Formula.ren_fixI5 φ h
  fixQ q h := Query.ren_fixI5 q h

/-- **RC-10 (invocations) on C-5's L₅ machine with E₅, every `H`, no hypothesis.** -/
theorem mintRenaming_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (H : Str → Str) (σ : State Formula Query) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf zf' : Nat × List Val → Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live (L5 H (cost5 H)) σ.F ++ litsI o args w, π i = i)
    (hzf : ∀ e, zf' e = π (zf e)) :
    invoke (L5 H (cost5 H)) σ p o args w zf' = (renL5E hπ H).res (invoke (L5 H (cost5 H)) σ p o args w zf) :=
  LRen.mintRenaming (fixOK_L5 hπ H _ _) hπ hG σ p o args w zf zf' hfix hzf

/-- **RC-10 (meta-commits) on C-5's L₅ machine with E₅, every `H`, no hypothesis.** -/
theorem mintRenamingMeta_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (H : Str → Str) (σ : State Formula Query) (p : Nat) (ops : List (MetaOpP Formula Query)) (M : List Nat)
    (hfix : ∀ i ∈ σ.alloc ++ live (L5 H (cost5 H)) σ.F ++ litsP (L5 H (cost5 H)) ops, π i = i) :
    metaCommitP (L5 H (cost5 H)) σ p ops (M.map π) =
      (renL5E hπ H).mres (metaCommitP (L5 H (cost5 H)) σ p ops M) :=
  LRen.mintRenamingMeta (fixOK_L5 hπ H _ _) (metaOK_L5E hπ H) hπ hG σ p ops M hfix

end Quintessence.C5
