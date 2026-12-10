import Quintessence.C4.Inversion

/-!
# FS-8 core invariants: MC-T1 (Inv-META), MC-T2 (Inv-ID, Inv-NORES, Inv-FRESH,
repaired), MC-T7 (no orphans), MC-T8 (Inv-CONSENT)

Status: **Machine-checked**, for every logic `C.L` (the invariants do not depend
on L₀), every principal behaviour and every admissible allocator. Inv-ID is
proved under the repair switch `C.metaDead = true` (R-ID); without it,
`Counterexamples.inv_id_false` refutes it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C4

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## Meta queries as propositions -/

theorem owns_iff {F : List (Fact Fm Qm)} {p r : Nat} :
    owns F p r = true ↔ ∃ m s, Fact.rel r p m s ∈ F := by
  unfold owns
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | rel r' p' m s =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl⟩ := he; exact ⟨m, s, hf⟩
    | _ => simp at he
  · rintro ⟨m, s, h⟩; exact ⟨_, h, by simp⟩

theorem hasMode_iff {F : List (Fact Fm Qm)} {r : Nat} {m : Mode} :
    hasMode F r m = true ↔ ∃ p s, Fact.rel r p m s ∈ F := by
  unfold hasMode
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | rel r' p m' s =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl⟩ := he; exact ⟨p, s, hf⟩
    | _ => simp at he
  · rintro ⟨p, s, h⟩; exact ⟨_, h, by simp⟩

theorem findOp_mem {F : List (Fact Fm Qm)} {o : Nat} {code : Code Fm Qm}
    (h : findOp F o = some code) : ∃ q, Fact.op o q code ∈ F := by
  obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some h
  cases f with
  | op o' q c =>
    simp only at he; split at he
    · cases he; rename_i h'; subst h'; exact ⟨q, hf⟩
    · cases he
  | _ => simp at he

theorem fresh_iff {alloc zs : List Nat} :
    fresh alloc zs = true ↔ zs.Nodup ∧ ∀ z ∈ zs, z ∉ alloc := by
  simp [fresh, List.all_eq_true]

theorem mem_live {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {i : Nat} :
    i ∈ live L F ↔ ∃ f ∈ F, i ∈ Fact.idents L f := by
  simp [live, List.mem_flatMap]

/-! ## The bundled invariant -/

/-- FS-2.4 / FS-8 core invariants (all but the step properties). -/
structure Good (C : Core Fm Qm) (F : List (Fact Fm Qm)) (alloc : List Nat) : Prop where
  gen : ∀ i ∈ genesisIds, i ∈ alloc
  relA : ∀ r q m s, Fact.rel r q m s ∈ F → r ∈ alloc ∧ r ∉ genesisIds
  relU : ∀ r q m s q' m' s', Fact.rel r q m s ∈ F → Fact.rel r q' m' s' ∈ F →
    q = q' ∧ m = m' ∧ s = s'
  sealR : ∀ r o, Fact.seal r o ∈ F → ∃ q m s, Fact.rel r q m s ∈ F
  userR : ∀ f ∈ F, f.isUser = true → ∃ q m s, Fact.rel f.head q m s ∈ F
  opM : ∀ o q code, Fact.op o q code ∈ F → ∀ h ∈ code.W ++ code.Rd, isMetaHead h = false
  guardM : ∀ c q g code, Fact.guard c q g code ∈ F → ∀ h ∈ scope C.L code, isMetaHead h = false
  noOrphan : ∀ c q g code, Fact.guard c q g code ∈ F →
    g = SELF ∨ ∃ a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ F
  consent : ∀ c q g code, Fact.guard c q g code ∈ F → ∀ h ∈ scope C.L code,
    (g = SELF ∧ owns F q h = true) ∨
    ∃ a H Cs k b0 b1 rev, Fact.grant g a q H Cs k b0 b1 rev ∈ F ∧
      (h ∈ H ∨ (h ∈ Cs ∧ owns F q h = true))
  liveA : C.metaDead = true → ∀ i ∈ live C.L F, i ∈ alloc

theorem good_genesis (C : Core Fm Qm) : Good C ([] : List (Fact Fm Qm)) genesisIds where
  gen := fun i hi => hi
  relA := by simp
  relU := by simp
  sealR := by simp
  userR := by simp
  opM := by simp
  guardM := by simp
  noOrphan := by simp
  consent := by simp
  liveA := by simp [live]

theorem not_meta_of_not_gen {h : Nat} (hg : h ∉ genesisIds) : isMetaHead h = false := by
  simp only [isMetaHead, decide_eq_false_iff_not]
  intro hl
  apply hg
  simp only [genesisIds, List.mem_cons, List.not_mem_nil]
  omega

/-! ### Appending facts -/

theorem good_append {C : Core Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hG : Good C F alloc)
    (n1 : ∀ r q m s, Fact.rel r q m s ∈ new → r ∈ zs ∧ r ∉ alloc)
    (n1u : ∀ r q m s q' m' s', Fact.rel r q m s ∈ new → Fact.rel r q' m' s' ∈ new →
      q = q' ∧ m = m' ∧ s = s')
    (n2 : ∀ r o, Fact.seal r o ∈ new → ∃ q m s, Fact.rel r q m s ∈ F)
    (n3 : ∀ f ∈ new, f.isUser = false)
    (n4 : ∀ o q code, Fact.op o q code ∈ new → ∀ h ∈ code.W ++ code.Rd, isMetaHead h = false)
    (n5 : ∀ c q g code, Fact.guard c q g code ∈ new →
      (∀ h ∈ scope C.L code, isMetaHead h = false) ∧
      ((g = SELF ∧ ∀ h ∈ scope C.L code, owns F q h = true) ∨
       ∃ a H Cs k b0 b1 rev, Fact.grant g a q H Cs k b0 b1 rev ∈ F ∧
         ∀ h ∈ scope C.L code, h ∈ H ∨ (h ∈ Cs ∧ owns F q h = true)))
    (n6 : C.metaDead = true → ∀ f ∈ new, ∀ i ∈ Fact.idents C.L f, i ∈ alloc ++ zs) :
    Good C (F ++ new) (alloc ++ zs) := by
  have ownsM : ∀ q h, owns F q h = true → owns (F ++ new) q h = true := by
    intro q h ho
    obtain ⟨m, s, hm⟩ := owns_iff.1 ho
    exact owns_iff.2 ⟨m, s, List.mem_append_left _ hm⟩
  have genIn : ∀ i ∈ genesisIds, i ∈ alloc := hG.gen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact List.mem_append_left _ (hG.gen i hi)
  · intro r q m s hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨h1, h2⟩ := hG.relA r q m s hm; exact ⟨List.mem_append_left _ h1, h2⟩
    · obtain ⟨h1, h2⟩ := n1 r q m s hm
      exact ⟨List.mem_append_right _ h1, fun hg => h2 (genIn r hg)⟩
  · intro r q m s q' m' s' h1 h2
    rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
    · exact hG.relU r q m s q' m' s' h1 h2
    · exact absurd (hG.relA r q m s h1).1 (n1 r q' m' s' h2).2
    · exact absurd (hG.relA r q' m' s' h2).1 (n1 r q m s h1).2
    · exact n1u r q m s q' m' s' h1 h2
  · intro r o hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h⟩ := hG.sealR r o hm; exact ⟨q, m, s, List.mem_append_left _ h⟩
    · obtain ⟨q, m, s, h⟩ := n2 r o hm; exact ⟨q, m, s, List.mem_append_left _ h⟩
  · intro f hf hu
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨q, m, s, h⟩ := hG.userR f hf hu; exact ⟨q, m, s, List.mem_append_left _ h⟩
    · rw [n3 f hf] at hu; cases hu
  · intro o q code hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hG.opM o q code hm
    · exact n4 o q code hm
  · intro c q g code hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hG.guardM c q g code hm
    · exact (n5 c q g code hm).1
  · intro c q g code hm
    rcases List.mem_append.1 hm with hm | hm
    · rcases hG.noOrphan c q g code hm with h | ⟨a, b, H, Cs, k, b0, b1, rev, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, H, Cs, k, b0, b1, rev, List.mem_append_left _ h⟩
    · rcases (n5 c q g code hm).2 with ⟨h, _⟩ | ⟨a, H, Cs, k, b0, b1, rev, h, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, q, H, Cs, k, b0, b1, rev, List.mem_append_left _ h⟩
  · intro c q g code hm h hh
    rcases List.mem_append.1 hm with hm | hm
    · rcases hG.consent c q g code hm h hh with ⟨h1, h2⟩ | ⟨a, H, Cs, k, b0, b1, rev, h1, h2⟩
      · exact Or.inl ⟨h1, ownsM q h h2⟩
      · refine Or.inr ⟨a, H, Cs, k, b0, b1, rev, List.mem_append_left _ h1, ?_⟩
        rcases h2 with h2 | ⟨h2, h3⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h2, ownsM q h h3⟩
    · rcases (n5 c q g code hm).2 with ⟨h1, h2⟩ | ⟨a, H, Cs, k, b0, b1, rev, h1, h2⟩
      · exact Or.inl ⟨h1, ownsM q h (h2 h hh)⟩
      · refine Or.inr ⟨a, H, Cs, k, b0, b1, rev, List.mem_append_left _ h1, ?_⟩
        rcases h2 h hh with h2 | ⟨h2, h3⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h2, ownsM q h h3⟩
  · intro hd i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    rcases List.mem_append.1 hf with hf | hf
    · exact List.mem_append_left _ (hG.liveA hd i (mem_live.2 ⟨f, hf, hi⟩))
    · exact n6 hd f hf i hi

/-! ### Filtering facts -/

theorem good_filter {C : Core Fm Qm} {F : List (Fact Fm Qm)} {alloc : List Nat}
    {keep : Fact Fm Qm → Bool} (hG : Good C F alloc)
    (krel : ∀ r q m s, keep (.rel r q m s) = true)
    (kgrant : ∀ c q g code g' a b H Cs k b0 b1 rev, keep (.guard c q g code) = true →
      Fact.grant g a b H Cs k b0 b1 rev ∈ F → g' = g → keep (.grant g' a b H Cs k b0 b1 rev) = true) :
    Good C (F.filter keep) alloc := by
  have memF : ∀ f, f ∈ F.filter keep ↔ f ∈ F ∧ keep f = true := fun f => List.mem_filter
  have relE : ∀ r q m s, Fact.rel r q m s ∈ F.filter keep ↔ Fact.rel r q m s ∈ F := by
    intro r q m s; rw [memF]; exact ⟨fun h => h.1, fun h => ⟨h, krel r q m s⟩⟩
  have ownsE : ∀ q h, owns (F.filter keep) q h = owns F q h := by
    intro q h
    apply Bool.eq_iff_iff.2
    rw [owns_iff, owns_iff]
    simp only [relE]
  refine ⟨hG.gen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r q m s hm; exact hG.relA r q m s ((relE r q m s).1 hm)
  · intro r q m s q' m' s' h1 h2
    exact hG.relU r q m s q' m' s' ((relE _ _ _ _).1 h1) ((relE _ _ _ _).1 h2)
  · intro r o hm
    obtain ⟨q, m, s, h⟩ := hG.sealR r o ((memF _).1 hm).1
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro f hf hu
    obtain ⟨q, m, s, h⟩ := hG.userR f ((memF _).1 hf).1 hu
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro o q code hm; exact hG.opM o q code ((memF _).1 hm).1
  · intro c q g code hm; exact hG.guardM c q g code ((memF _).1 hm).1
  · intro c q g code hm
    obtain ⟨hm, hk⟩ := (memF _).1 hm
    rcases hG.noOrphan c q g code hm with h | ⟨a, b, H, Cs, k, b0, b1, rev, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, H, Cs, k, b0, b1, rev,
        (memF _).2 ⟨h, kgrant c q g code g a b H Cs k b0 b1 rev hk h rfl⟩⟩
  · intro c q g code hm h hh
    obtain ⟨hm, hk⟩ := (memF _).1 hm
    rw [ownsE]
    rcases hG.consent c q g code hm h hh with h1 | ⟨a, H, Cs, k, b0, b1, rev, h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, H, Cs, k, b0, b1, rev,
        (memF _).2 ⟨h1, kgrant c q g code g a q H Cs k b0 b1 rev hk h1 rfl⟩, h2⟩
  · intro hd i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    exact hG.liveA hd i (mem_live.2 ⟨f, ((memF _).1 hf).1, hi⟩)

theorem zip_fst_unique {β : Type} :
    ∀ (l1 : List Nat) (l2 : List β) {a : Nat} {x y : β}, l1.Nodup →
      (a, x) ∈ l1.zip l2 → (a, y) ∈ l1.zip l2 → x = y := by
  intro l1
  induction l1 with
  | nil => intro l2 a x y _ h; simp at h
  | cons b l1 ih =>
    intro l2 a x y hn hx hy
    cases l2 with
    | nil => simp at hx
    | cons c l2 =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hx hy
      have hn' := List.nodup_cons.1 hn
      rcases hx with ⟨rfl, rfl⟩ | hx <;> rcases hy with ⟨h1, rfl⟩ | hy
      · rfl
      · exact absurd (List.of_mem_zip hy).1 hn'.1
      · subst h1; exact absurd (List.of_mem_zip hx).1 hn'.1
      · exact ih l2 hn'.2 hx hy

/-- The live-set step property behind Inv-NORES. -/
def LiveStep (L : Logic Fm Qm) (F F' : List (Fact Fm Qm)) (alloc : List Nat) : Prop :=
  ∀ i ∈ live L F', i ∈ live L F ∨ i ∉ alloc ∨ i ∈ genesisIds

theorem liveStep_append {L : Logic Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hz : ∀ z ∈ zs, z ∉ alloc)
    (hnew : ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ live L F ∨ i ∈ zs ∨ i ∈ genesisIds) :
    LiveStep L F (F ++ new) alloc := by
  intro i hi
  obtain ⟨f, hf, hi⟩ := mem_live.1 hi
  rcases List.mem_append.1 hf with hf | hf
  · exact Or.inl (mem_live.2 ⟨f, hf, hi⟩)
  · rcases hnew f hf i hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hz i h))
    · exact Or.inr (Or.inr h)

theorem liveStep_filter {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {alloc : List Nat}
    {keep : Fact Fm Qm → Bool} : LiveStep L F (F.filter keep) alloc := by
  intro i hi
  obtain ⟨f, hf, hi⟩ := mem_live.1 hi
  exact Or.inl (mem_live.2 ⟨f, (List.mem_filter.1 hf).1, hi⟩)

theorem n6_of_hnew {C : Core Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hG : Good C F alloc)
    (hnew : C.metaDead = true → ∀ f ∈ new, ∀ i ∈ Fact.idents C.L f,
      i ∈ live C.L F ∨ i ∈ zs ∨ i ∈ genesisIds) :
    C.metaDead = true → ∀ f ∈ new, ∀ i ∈ Fact.idents C.L f, i ∈ alloc ++ zs := by
  intro hd f hf i hi
  rcases hnew hd f hf i hi with h | h | h
  · exact List.mem_append_left _ (hG.liveA hd i h)
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (hG.gen i h)

theorem idsOK_true {C : Core Fm Qm} {F : List (Fact Fm Qm)} {ids minted : List Nat}
    (h : idsOK C F ids minted = true) (hd : C.metaDead = true) :
    ∀ i ∈ ids, i ∈ live C.L F ∨ i ∈ minted ∨ i ∈ genesisIds := by
  simp only [idsOK, hd, Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem live_of_rel {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {r q m s}
    (h : Fact.rel r q m s ∈ F) : r ∈ live L F :=
  mem_live.2 ⟨_, h, by simp [Fact.idents]⟩

/-- Per-operation preservation: `Good`, monotone `Alloc`, and the live-set step. -/
theorem op_good {C : Core Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hG : Good C ws.F ws.alloc) (h : applyOp C p ws op = some ws') :
    Good C ws'.F ws'.alloc ∧ (∀ x ∈ ws.alloc, x ∈ ws'.alloc) ∧
      (C.metaDead = true → LiveStep C.L ws.F ws'.F ws.alloc) := by
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, fresh_iff] at hc
      obtain ⟨⟨hnd, hfr⟩, _⟩ := hc
      have hmem : ∀ r q m s, (Fact.rel r q m s : Fact Fm Qm) ∈ (rs.zip sorts).map (fun e => Fact.rel e.1 p mode e.2) →
          q = p ∧ m = mode ∧ (r, s) ∈ rs.zip sorts := by
        intro r q m s hm
        obtain ⟨⟨r', s'⟩, he, heq⟩ := List.mem_map.1 hm
        simp only [Fact.rel.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, he⟩
      have hnew : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          ∀ i ∈ Fact.idents C.L f, i ∈ live C.L ws.F ∨ i ∈ rs ∨ i ∈ genesisIds := by
        intro f hf i hi
        obtain ⟨⟨r', s'⟩, he, rfl⟩ := List.mem_map.1 hf
        simp only [Fact.idents, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inr (by simp [REL, genesisIds]))
        · exact Or.inr (Or.inl (List.of_mem_zip he).1)
      refine ⟨good_append hG ?_ ?_ ?_ ?_ ?_ ?_ (n6_of_hnew hG (fun _ => hnew)),
        fun x hx => List.mem_append_left _ hx, fun _ => liveStep_append hfr hnew⟩
      · intro r q m s hm
        obtain ⟨_, _, he⟩ := hmem r q m s hm
        have := (List.of_mem_zip he).1
        exact ⟨this, hfr r this⟩
      · intro r q m s q' m' s' h1 h2
        obtain ⟨rfl, rfl, he1⟩ := hmem r q m s h1
        obtain ⟨rfl, rfl, he2⟩ := hmem r q' m' s' h2
        exact ⟨rfl, rfl, zip_fst_unique rs sorts hnd he1 he2⟩
      · intro r o hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; rfl
      · intro o q code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro c q g code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
    · cases h
  | installOp o code =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨_, hfr⟩, hcode⟩, hids⟩ := hc
      have hnew : C.metaDead = true → ∀ f ∈ [Fact.op o p code], ∀ i ∈ Fact.idents C.L f,
          i ∈ live C.L ws.F ∨ i ∈ [o] ∨ i ∈ genesisIds := by
        intro hd f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact idsOK_true hids hd i hi
      refine ⟨good_append hG ?_ ?_ ?_ ?_ ?_ ?_ (n6_of_hnew hG hnew),
        fun x hx => List.mem_append_left _ hx, fun hd => liveStep_append hfr (hnew hd)⟩
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o' q code' hm h' hh
        simp only [List.mem_singleton, Fact.op.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        simp only [codeOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcode
        exact (hcode.1.2 h' hh).1
      · intro c q g code' hm; simp at hm
    · cases h
  | «seal» r o =>
    simp only [applyOp] at h
    cases hfo : findOp ws.F o with
    | none => simp [hfo] at h
    | some code =>
    simp only [hfo] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hown, _⟩, _⟩ := hc
      obtain ⟨m, s, hrel⟩ := owns_iff.1 hown
      obtain ⟨q, hq⟩ := findOp_mem hfo
      have hnew : ∀ f ∈ [Fact.seal r o], ∀ i ∈ Fact.idents C.L f,
          i ∈ live C.L ws.F ∨ i ∈ ([] : List Nat) ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        simp only [Fact.idents, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact Or.inr (Or.inr (by simp [SEAL, genesisIds]))
        · exact Or.inl (live_of_rel hrel)
        · exact Or.inl (mem_live.2 ⟨_, hq, by simp [Fact.idents]⟩)
      have hgood := good_append (zs := []) hG ?_ ?_ ?_ ?_ ?_ ?_ (n6_of_hnew hG (fun _ => hnew))
      · simp only [List.append_nil] at hgood
        refine ⟨hgood, fun x hx => hx, fun _ => ?_⟩
        have := liveStep_append (alloc := ws.alloc) (by simp) hnew
        exact this
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r' o' hm
        simp only [List.mem_singleton, Fact.seal.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨p, m, s, hrel⟩
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g code hm; simp at hm
    · cases h
  | «unseal» r o =>
    simp only [applyOp] at h
    split at h
    · cases h
      refine ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx,
        fun _ => liveStep_filter⟩
    · cases h
  | installGuard c code g =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨_, hfr⟩, ⟨_, hvoc⟩⟩, hauth⟩, hids⟩ := hc
      have hnew : C.metaDead = true → ∀ f ∈ [Fact.guard c p g code], ∀ i ∈ Fact.idents C.L f,
          i ∈ live C.L ws.F ∨ i ∈ [c] ∨ i ∈ genesisIds := by
        intro hd f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact idsOK_true hids hd i hi
      refine ⟨good_append hG ?_ ?_ ?_ ?_ ?_ ?_ (n6_of_hnew hG hnew),
        fun x hx => List.mem_append_left _ hx, fun hd => liveStep_append hfr (hnew hd)⟩
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c' q g' code' hm
        simp only [List.mem_singleton, Fact.guard.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        refine ⟨fun h hh => by
          simp only [List.all_eq_true, Bool.not_eq_true'] at hvoc; exact hvoc h hh, ?_⟩
        rcases hauth with hown | hgr
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hown
          exact Or.inl ⟨hown.1, fun h hh => (hown.2 h hh).1⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hgr
          obtain ⟨_, f, hf, hm⟩ := hgr
          cases f with
          | grant g'' a b H Cs kind b0 b1 rev =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
            obtain ⟨⟨⟨⟨rfl, rfl⟩, hsc⟩, hco⟩, _⟩ := hm
            refine Or.inr ⟨a, H, Cs, kind, b0, b1, rev, hf, fun h hh => ?_⟩
            rcases hsc h hh with hH | hC
            · exact Or.inl hH
            · have := hco h hh
              simp only [hC, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
              exact Or.inr ⟨hC, this.1⟩
          | _ => simp at hm
    · cases h
  | removeGuard c =>
    simp only [applyOp] at h
    split at h
    · split at h
      · cases h
        refine ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx,
          fun _ => liveStep_filter⟩
      · cases h
    · cases h
  | grant g b H Cs kind b0 b1 rev =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨_, hfr⟩, _⟩, _⟩, hids⟩ := hc
      have hnew : C.metaDead = true → ∀ f ∈ [Fact.grant g p b H Cs kind b0 b1 rev],
          ∀ i ∈ Fact.idents C.L f, i ∈ live C.L ws.F ∨ i ∈ [g] ∨ i ∈ genesisIds := by
        intro hd f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact idsOK_true hids hd i hi
      refine ⟨good_append hG ?_ ?_ ?_ ?_ ?_ ?_ (n6_of_hnew hG hnew),
        fun x hx => List.mem_append_left _ hx, fun hd => liveStep_append hfr (hnew hd)⟩
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g code hm; simp at hm
    · cases h
  | revoke g =>
    simp only [applyOp] at h
    split at h
    · cases h
      refine ⟨good_filter hG (by intros; simp) ?_, fun x hx => hx, fun _ => liveStep_filter⟩
      intro c q g' code g'' a b H Cs k b0 b1 rev hk _ he
      subst he
      simpa using hk
    · cases h
  | name s r =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨m, s', hrel⟩ := owns_iff.1 hc.1
      have hnew : ∀ f ∈ [Fact.name p s r], ∀ i ∈ Fact.idents C.L f,
          i ∈ live C.L ws.F ∨ i ∈ ([] : List Nat) ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        simp only [Fact.idents, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inr (by simp [NAME, genesisIds]))
        · exact Or.inl (live_of_rel hrel)
      have hgood := good_append (zs := []) hG ?_ ?_ ?_ ?_ ?_ ?_ (n6_of_hnew hG (fun _ => hnew))
      · simp only [List.append_nil] at hgood
        exact ⟨hgood, fun x hx => hx, fun _ => liveStep_append (alloc := ws.alloc) (by simp) hnew⟩
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g code hm; simp at hm
    · cases h
  | unname s =>
    simp only [applyOp] at h
    cases h
    exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx,
      fun _ => liveStep_filter⟩

/-- A meta-commit preserves `Good`, grows `Alloc`, and (under R-ID) satisfies
the live-set step. -/
theorem meta_good {C : Core Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    (h : metaCommit C σ p ops = .ok σ') (hG : Good C σ.F σ.alloc) :
    Good C σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧
      (C.metaDead = true → LiveStep C.L σ.F σ'.F σ.alloc) := by
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (C := C) (p := p) (P := fun ws => Good C ws.F ws.alloc)
    (R := fun a b => (∀ x ∈ a.alloc, x ∈ b.alloc) ∧
      (C.metaDead = true → LiveStep C.L a.F b.F a.alloc))
    (fun ws => ⟨fun x hx => hx, fun _ i hi => Or.inl hi⟩)
    (fun a b c hab hbc => ⟨fun x hx => hbc.1 x (hab.1 x hx), fun hd i hi => by
      rcases hbc.2 hd i hi with h1 | h1 | h1
      · rcases hab.2 hd i h1 with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (fun ha => h1 (hab.1 i ha)))
      · exact Or.inr (Or.inr h1)⟩)
    (fun ws op ws' hP hop => by
      obtain ⟨h1, h2, h3⟩ := op_good hP hop
      exact ⟨h1, h2, h3⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws hG hws
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem nonuser_applyΔ {F del ins : List (Fact Fm Qm)} (hu : ∀ f ∈ del ++ ins, f.isUser = true)
    {g : Fact Fm Qm} (hg : g.isUser = false) : g ∈ applyΔ F del ins ↔ g ∈ F := by
  rw [mem_applyΔ]
  constructor
  · rintro (⟨h, _⟩ | h)
    · exact h
    · have := hu g (List.mem_append_right _ h); rw [hg] at this; cases this
  · intro h
    refine Or.inl ⟨h, fun hd => ?_⟩
    have := hu g (List.mem_append_left _ hd); rw [hg] at this; cases this

/-- An admitted invocation changes only user facts. -/
theorem invoke_nonuser {C : Core Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zs : List Nat} {outs : List (List (List Val))}
    (h : invoke C σ p o args w zs = .ok σ' outs) {g : Fact Fm Qm} (hg : g.isUser = false) :
    g ∈ σ'.F ↔ g ∈ σ.F := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  rw [hI.hF]; exact nonuser_applyΔ hI.huser hg

theorem invoke_good {C : Core Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zs : List Nat} {outs : List (List (List Val))}
    (h : invoke C σ p o args w zs = .ok σ' outs) (hG : Good C σ.F σ.alloc) :
    Good C σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep C.L σ.F σ'.F σ.alloc := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  have hz := (fresh_iff.1 hI.hfresh).2
  have E : ∀ g : Fact Fm Qm, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F) := fun g hg =>
    invoke_nonuser h hg
  have relE : ∀ r q m s, (Fact.rel r q m s : Fact Fm Qm) ∈ σ'.F ↔ Fact.rel r q m s ∈ σ.F :=
    fun r q m s => E _ rfl
  have ownsE : ∀ q x, owns σ'.F q x = owns σ.F q x := by
    intro q x
    apply Bool.eq_iff_iff.2
    rw [owns_iff, owns_iff]
    simp only [relE]
  have newF : ∀ f ∈ σ'.F, f ∉ σ.F → f ∈ σ'.F.filter (fun f => decide (f ∉ σ.F)) := by
    intro f hf hn; exact List.mem_filter.2 ⟨hf, by simpa using hn⟩
  have liveS : LiveStep C.L σ.F σ'.F σ.alloc := by
    intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    by_cases hfo : f ∈ σ.F
    · exact Or.inl (mem_live.2 ⟨f, hfo, hi⟩)
    · rcases hI.hdead f (newF f hf hfo) i hi with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hz i h1))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, liveS⟩
  · intro i hi; rw [hI.halloc]; exact List.mem_append_left _ (hG.gen i hi)
  · intro r q m s hm
    obtain ⟨h1, h2⟩ := hG.relA r q m s ((relE _ _ _ _).1 hm)
    rw [hI.halloc]; exact ⟨List.mem_append_left _ h1, h2⟩
  · intro r q m s q' m' s' h1 h2
    exact hG.relU r q m s q' m' s' ((relE _ _ _ _).1 h1) ((relE _ _ _ _).1 h2)
  · intro r o' hm
    obtain ⟨q, m, s, h⟩ := hG.sealR r o' ((E _ rfl).1 hm)
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro f hf hu
    by_cases hfo : f ∈ σ.F
    · obtain ⟨q, m, s, h⟩ := hG.userR f hfo hu; exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
    · have := hI.hsealed f (List.mem_append_right _ (newF f hf hfo))
      simp only [sealedBy, decide_eq_true_eq] at this
      obtain ⟨q, m, s, h⟩ := hG.sealR _ _ this
      exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro o' q code' hm; exact hG.opM o' q code' ((E _ rfl).1 hm)
  · intro c q g code' hm; exact hG.guardM c q g code' ((E _ rfl).1 hm)
  · intro c q g code' hm
    rcases hG.noOrphan c q g code' ((E _ rfl).1 hm) with h1 | ⟨a, b, H, Cs, k, b0, b1, rev, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, b, H, Cs, k, b0, b1, rev, (E _ rfl).2 h1⟩
  · intro c q g code' hm x hx
    rw [ownsE]
    rcases hG.consent c q g code' ((E _ rfl).1 hm) x hx with h1 | ⟨a, H, Cs, k, b0, b1, rev, h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, H, Cs, k, b0, b1, rev, (E _ rfl).2 h1, h2⟩
  · intro hd i hi
    rw [hI.halloc]
    rcases liveS i hi with h1 | h1 | h1
    · exact List.mem_append_left _ (hG.liveA hd i h1)
    · obtain ⟨f, hf, hi'⟩ := mem_live.1 hi
      by_cases hfo : f ∈ σ.F
      · exact List.mem_append_left _ (hG.liveA hd i (mem_live.2 ⟨f, hfo, hi'⟩))
      · rcases hI.hdead f (newF f hf hfo) i hi' with h2 | h2
        · exact List.mem_append_left _ (hG.liveA hd i h2)
        · exact List.mem_append_right _ h2
    · exact List.mem_append_left _ (hG.gen i h1)
  · intro x hx; rw [hI.halloc]; exact List.mem_append_left _ hx

theorem step_good {C : Core Fm Qm} {σ σ' : State Fm Qm} (h : Step C σ σ')
    (hG : Good C σ.F σ.alloc) :
    Good C σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧
      (C.metaDead = true → LiveStep C.L σ.F σ'.F σ.alloc) := by
  cases h with
  | inv p o args w zs outs h =>
    obtain ⟨h1, h2, h3⟩ := invoke_good h hG; exact ⟨h1, h2, fun _ => h3⟩
  | mc p ops h => exact meta_good h hG

theorem Steps.good {C : Core Fm Qm} {σ σ' : State Fm Qm} (h : Steps C σ σ')
    (hG : Good C σ.F σ.alloc) : Good C σ'.F σ'.alloc := by
  induction h with
  | refl => exact hG
  | tail _ hs ih => exact (step_good hs ih).1

theorem good_reachable {C : Core Fm Qm} {σ : State Fm Qm} (h : Reachable C σ) :
    Good C σ.F σ.alloc :=
  Steps.good h (good_genesis C)

/-! ## MC-T1: Inv-META -/

/-- **MC-T1 (`MetaInv_reachable` for C-4; FS-8 Inv-META).** In every reachable
state, for every logic and every principal behaviour: no principal owns a meta
head; no installed program names one in `W ∪ Rd`; no installed constraint names
one; every registered head is allocated; and no user fact has a meta head. -/
theorem MetaInv_reachable {C : Core Fm Qm} {σ : State Fm Qm} (h : Reachable C σ) :
    (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
    (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope C.L code, isMetaHead x = false) ∧
    (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false) := by
  have hG := good_reachable h
  refine ⟨fun r q m s hm => ⟨not_meta_of_not_gen (hG.relA r q m s hm).2, (hG.relA r q m s hm).1⟩,
    hG.opM, hG.guardM, fun f hf hu => ?_⟩
  obtain ⟨q, m, s, hr⟩ := hG.userR f hf hu
  exact not_meta_of_not_gen (hG.relA _ _ _ _ hr).2

/-- FS-6 "constraints in scope are evaluated … None are": a meta-commit's
effective delta contains only meta facts, and in a reachable state no installed
constraint's scope contains a meta head; so no constraint is touched. -/
theorem meta_commit_touches_no_guard {C : Core Fm Qm} {σ σ' : State Fm Qm} {p : Nat}
    {ops : List (MetaOp Fm Qm)} (hr : Reachable C σ) (h : metaCommit C σ p ops = .ok σ') :
    (∀ f : Fact Fm Qm, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F)) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope C.L code, isMetaHead x = false) := by
  refine ⟨?_, (MetaInv_reachable hr).2.2.1⟩
  intro f hf
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (C := C) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ b.F ↔ f ∈ a.F))
    (fun _ _ _ => Iff.rfl) (fun a b c hab hbc f hf => (hbc f hf).trans (hab f hf))
    (fun ws op ws' _ hop => ⟨trivial, fun f hf => by
      cases op <;> simp only [applyOp] at hop <;>
        (try split at hop) <;> (try split at hop) <;> (try cases hop) <;>
        (try cases f) <;> (try simp only [Fact.isUser] at hf) <;> simp_all⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2 f hf

end Quintessence.C4
