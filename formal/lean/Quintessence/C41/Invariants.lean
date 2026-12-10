import Quintessence.C41.Inversion

/-!
# FS-8 core invariants on Model-C4.1: the bundled invariant `Good`

Status: **Machine-checked**, for every logic `L` (the invariants do not depend on
L₀), every principal behaviour and every admissible allocator choice.

`Good` bundles Inv-META (MC-T1), Inv-ID and Inv-ENT (MC-T2), Inv-ORDER
(MC-T2b(b)), Inv-CONSENT (MC-T8′(a)), the static part of Inv-COSCOPE (MC-T8′(c)),
uniqueness of object Idents, and no-orphan (MC-T7). Unlike F-006, Inv-ID needs no
repair switch: H1/H2 are part of FS-6 in C-4.1.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C41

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

theorem registered_iff {F : List (Fact Fm Qm)} {r : Nat} :
    registered F r = true ↔ ∃ p m s, Fact.rel r p m s ∈ F := by
  unfold registered sortsOf
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨f, hf, he⟩ := List.exists_of_findSome?_eq_some hv
    cases f with
    | rel r' p m s =>
      simp only at he; split at he
      · rename_i e; subst e; exact ⟨p, m, s, hf⟩
      · cases he
    | _ => simp at he
  · rintro ⟨p, m, s, h⟩
    apply Option.isSome_iff_exists.2
    cases hfs : F.findSome? (fun f => match f with
        | .rel r' _ _ s => if r' = r then some s else none | _ => none) with
    | some v => exact ⟨v, rfl⟩
    | none =>
      have := List.findSome?_eq_none_iff.1 hfs _ h
      simp at this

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

theorem vals_sub_idents {L : Logic Fm Qm} {f : Fact Fm Qm} {i : Nat} (h : i ∈ f.vals) :
    i ∈ Fact.idents L f := by
  cases f with
  | user hh vs => exact List.mem_cons_of_mem _ h
  | _ => simp [Fact.vals] at h

theorem mem_liveRd {X : List Nat} {F : List (Fact Fm Qm)} {i : Nat} :
    i ∈ liveRd X F ↔ i ∈ X ∨ ∃ f ∈ F, f.isUser = true ∧ f.head ∈ X ∧ i ∈ f.vals := by
  simp [liveRd, List.mem_flatMap, List.mem_filter, and_assoc]

theorem H1_true {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {ids minted : List Nat}
    (h : H1 L F ids minted = true) : ∀ i ∈ ids, i ∈ live L F ∨ i ∈ minted ∨ i ∈ genesisIds := by
  simp only [H1, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem live_of_rel {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {r q m s}
    (h : Fact.rel r q m s ∈ F) : r ∈ live L F :=
  mem_live.2 ⟨_, h, by simp [Fact.idents]⟩

/-! ## The bundled invariant -/

/-- No object fact (`OP`, `GUARD`, `GRANT`) has Ident `v`. -/
def NotObj (F : List (Fact Fm Qm)) (v : Nat) : Prop :=
  (∀ q c, Fact.op v q c ∉ F) ∧ (∀ q g n c, Fact.guard v q g n c ∉ F) ∧
    (∀ a b H Cs k b0 b1 rev, Fact.grant v a b H Cs k b0 b1 rev ∉ F)

/-- FS-8 core invariants (all but the step properties). -/
structure Good (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (alloc : List Nat) : Prop where
  gen : ∀ i ∈ genesisIds, i ∈ alloc
  relA : ∀ r q m s, Fact.rel r q m s ∈ F → r ∈ alloc ∧ r ∉ genesisIds
  relU : ∀ r q m s q' m' s', Fact.rel r q m s ∈ F → Fact.rel r q' m' s' ∈ F →
    q = q' ∧ m = m' ∧ s = s'
  sealR : ∀ r o, Fact.seal r o ∈ F → ∃ q m s, Fact.rel r q m s ∈ F
  userR : ∀ f ∈ F, f.isUser = true → ∃ q m s, Fact.rel f.head q m s ∈ F
  opM : ∀ o q code, Fact.op o q code ∈ F → ∀ h ∈ code.W ++ code.Rd, isMetaHead h = false
  opR : ∀ o q code, Fact.op o q code ∈ F → ∀ h ∈ code.Rd, ∃ q m s, Fact.rel h q m s ∈ F
  guardM : ∀ c q g n code, Fact.guard c q g n code ∈ F → ∀ h ∈ scope L code, isMetaHead h = false
  noOrphan : ∀ c q g n code, Fact.guard c q g n code ∈ F →
    g = SELF ∨ ∃ a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ F
  consent : ∀ c q g n code, Fact.guard c q g n code ∈ F → ∀ h ∈ scope L code,
    (g = SELF ∧ owns F q h = true) ∨
    ∃ a H Cs k b0 b1 rev, Fact.grant g a q H Cs k b0 b1 rev ∈ F ∧ (h ∈ H ∨ h ∈ Cs)
  cosc : ∀ g a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ F → ∀ h ∈ Cs,
    ∃ s, Fact.rel h b .frozen s ∈ F
  liveA : ∀ i ∈ live L F, i ∈ alloc
  opA : ∀ o q code, Fact.op o q code ∈ F → o ∈ alloc ∧ o ∉ genesisIds
  guardA : ∀ c q g n code, Fact.guard c q g n code ∈ F → c ∈ alloc ∧ c ∉ genesisIds
  grantA : ∀ g a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ F →
    g ∈ alloc ∧ g ∉ genesisIds
  opU : ∀ o q c q' c', Fact.op o q c ∈ F → Fact.op o q' c' ∈ F → q = q' ∧ c = c'
  /-- Inv-ORDER (and guard-Ident uniqueness) -/
  guardU : ∀ c q g n code c' q' g' n' code', Fact.guard c q g n code ∈ F →
    Fact.guard c' q' g' n' code' ∈ F → (c = c' ∨ n = n') →
    c = c' ∧ q = q' ∧ g = g' ∧ n = n' ∧ code = code'
  grantU : ∀ g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev',
    Fact.grant g a b H Cs k b0 b1 rev ∈ F → Fact.grant g a' b' H' Cs' k' b0' b1' rev' ∈ F →
    a = a' ∧ b = b' ∧ H = H' ∧ Cs = Cs' ∧ k = k' ∧ b0 = b0' ∧ b1 = b1' ∧ rev = rev'
  /-- Inv-ENT (state form) -/
  ent : ∀ f ∈ F, f.isUser = true → ∀ v ∈ f.vals,
    (∃ q m s, Fact.rel v q m s ∈ F) ∨ (v ∉ genesisIds ∧ NotObj F v)

theorem good_genesis (L : Logic Fm Qm) : Good L ([] : List (Fact Fm Qm)) genesisIds where
  gen := fun i hi => hi
  relA := by simp
  relU := by simp
  sealR := by simp
  userR := by simp
  opM := by simp
  opR := by simp
  guardM := by simp
  noOrphan := by simp
  consent := by simp
  cosc := by simp
  liveA := by simp [live]
  opA := by simp
  guardA := by simp
  grantA := by simp
  opU := by simp
  guardU := by simp
  grantU := by simp
  ent := by simp

theorem not_meta_of_not_gen {h : Nat} (hg : h ∉ genesisIds) : isMetaHead h = false := by
  simp only [isMetaHead, decide_eq_false_iff_not]
  intro hl
  apply hg
  simp only [genesisIds, List.mem_cons, List.not_mem_nil]
  omega

theorem le_maxSeq {F : List (Fact Fm Qm)} {c q g n code} (h : Fact.guard c q g n code ∈ F) :
    n ≤ maxSeq F := by
  induction F with
  | nil => simp at h
  | cons f F ih =>
    simp only [maxSeq, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · have := ih h
      unfold maxSeq at this
      cases f <;> simp <;> omega

/-! ### Appending facts -/

theorem good_append {L : Logic Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hG : Good L F alloc) (hz : ∀ z ∈ zs, z ∉ alloc)
    (n1 : ∀ r q m s, Fact.rel r q m s ∈ new → r ∈ zs)
    (n1u : ∀ r q m s q' m' s', Fact.rel r q m s ∈ new → Fact.rel r q' m' s' ∈ new →
      q = q' ∧ m = m' ∧ s = s')
    (n2 : ∀ r o, Fact.seal r o ∈ new → ∃ q m s, Fact.rel r q m s ∈ F)
    (n3 : ∀ f ∈ new, f.isUser = false)
    (n4 : ∀ o q code, Fact.op o q code ∈ new → o ∈ zs ∧
      (∀ h ∈ code.W ++ code.Rd, isMetaHead h = false) ∧
      (∀ h ∈ code.Rd, ∃ q m s, Fact.rel h q m s ∈ F) ∧
      ∀ q' c', Fact.op o q' c' ∈ new → q = q' ∧ code = c')
    (n5 : ∀ c q g n code, Fact.guard c q g n code ∈ new → c ∈ zs ∧
      (∀ h ∈ scope L code, isMetaHead h = false) ∧
      ((g = SELF ∧ ∀ h ∈ scope L code, owns F q h = true) ∨
       ∃ a H Cs k b0 b1 rev, Fact.grant g a q H Cs k b0 b1 rev ∈ F ∧
         ∀ h ∈ scope L code, h ∈ H ∨ h ∈ Cs) ∧
      (∀ c' q' g' n' code', Fact.guard c' q' g' n' code' ∈ F → n' < n) ∧
      (∀ c' q' g' n' code', Fact.guard c' q' g' n' code' ∈ new →
        c = c' ∧ q = q' ∧ g = g' ∧ n = n' ∧ code = code'))
    (n6 : ∀ g a b H Cs k b0 b1 rev, Fact.grant g a b H Cs k b0 b1 rev ∈ new → g ∈ zs ∧
      (∀ h ∈ Cs, ∃ s, Fact.rel h b .frozen s ∈ F) ∧
      ∀ a' b' H' Cs' k' b0' b1' rev', Fact.grant g a' b' H' Cs' k' b0' b1' rev' ∈ new →
        a = a' ∧ b = b' ∧ H = H' ∧ Cs = Cs' ∧ k = k' ∧ b0 = b0' ∧ b1 = b1' ∧ rev = rev')
    (n7 : ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ alloc ++ zs) :
    Good L (F ++ new) (alloc ++ zs) := by
  have relM : ∀ r q m s, Fact.rel r q m s ∈ F → Fact.rel r q m s ∈ F ++ new :=
    fun _ _ _ _ h => List.mem_append_left _ h
  have ownsM : ∀ q h, owns F q h = true → owns (F ++ new) q h = true := by
    intro q h ho
    obtain ⟨m, s, hm⟩ := owns_iff.1 ho
    exact owns_iff.2 ⟨m, s, relM _ _ _ _ hm⟩
  have genIn : ∀ i ∈ genesisIds, i ∈ alloc := hG.gen
  have zsNG : ∀ z ∈ zs, z ∉ genesisIds := fun z hz' hg => hz z hz' (genIn z hg)
  refine ⟨?gen, ?relA, ?relU, ?sealR, ?userR, ?opM, ?opR, ?guardM, ?noOrphan, ?consent, ?cosc,
    ?liveA, ?opA, ?guardA, ?grantA, ?opU, ?guardU, ?grantU, ?ent⟩
  case gen => intro i hi; exact List.mem_append_left _ (hG.gen i hi)
  case relA =>
    intro r q m s hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨h1, h2⟩ := hG.relA r q m s hm; exact ⟨List.mem_append_left _ h1, h2⟩
    · have := n1 r q m s hm; exact ⟨List.mem_append_right _ this, zsNG r this⟩
  case relU =>
    intro r q m s q' m' s' h1 h2
    rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
    · exact hG.relU r q m s q' m' s' h1 h2
    · exact absurd (hG.relA r q m s h1).1 (hz r (n1 r q' m' s' h2))
    · exact absurd (hG.relA r q' m' s' h2).1 (hz r (n1 r q m s h1))
    · exact n1u r q m s q' m' s' h1 h2
  case sealR =>
    intro r o hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h⟩ := hG.sealR r o hm; exact ⟨q, m, s, relM _ _ _ _ h⟩
    · obtain ⟨q, m, s, h⟩ := n2 r o hm; exact ⟨q, m, s, relM _ _ _ _ h⟩
  case userR =>
    intro f hf hu
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨q, m, s, h⟩ := hG.userR f hf hu; exact ⟨q, m, s, relM _ _ _ _ h⟩
    · rw [n3 f hf] at hu; cases hu
  case opM =>
    intro o q code hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hG.opM o q code hm
    · exact (n4 o q code hm).2.1
  case opR =>
    intro o q code hm h hh
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h⟩ := hG.opR o q code hm h hh; exact ⟨q, m, s, relM _ _ _ _ h⟩
    · obtain ⟨q, m, s, h⟩ := (n4 o q code hm).2.2.1 h hh; exact ⟨q, m, s, relM _ _ _ _ h⟩
  case guardM =>
    intro c q g n code hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hG.guardM c q g n code hm
    · exact (n5 c q g n code hm).2.1
  case noOrphan =>
    intro c q g n code hm
    rcases List.mem_append.1 hm with hm | hm
    · rcases hG.noOrphan c q g n code hm with h | ⟨a, b, H, Cs, k, b0, b1, rev, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, H, Cs, k, b0, b1, rev, List.mem_append_left _ h⟩
    · rcases (n5 c q g n code hm).2.2.1 with ⟨h, _⟩ | ⟨a, H, Cs, k, b0, b1, rev, h, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, q, H, Cs, k, b0, b1, rev, List.mem_append_left _ h⟩
  case consent =>
    intro c q g n code hm h hh
    rcases List.mem_append.1 hm with hm | hm
    · rcases hG.consent c q g n code hm h hh with ⟨h1, h2⟩ | ⟨a, H, Cs, k, b0, b1, rev, h1, h2⟩
      · exact Or.inl ⟨h1, ownsM q h h2⟩
      · exact Or.inr ⟨a, H, Cs, k, b0, b1, rev, List.mem_append_left _ h1, h2⟩
    · rcases (n5 c q g n code hm).2.2.1 with ⟨h1, h2⟩ | ⟨a, H, Cs, k, b0, b1, rev, h1, h2⟩
      · exact Or.inl ⟨h1, ownsM q h (h2 h hh)⟩
      · exact Or.inr ⟨a, H, Cs, k, b0, b1, rev, List.mem_append_left _ h1, h2 h hh⟩
  case cosc =>
    intro g a b H Cs k b0 b1 rev hm h hh
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨s, hs⟩ := hG.cosc g a b H Cs k b0 b1 rev hm h hh; exact ⟨s, relM _ _ _ _ hs⟩
    · obtain ⟨s, hs⟩ := (n6 g a b H Cs k b0 b1 rev hm).2.1 h hh; exact ⟨s, relM _ _ _ _ hs⟩
  case liveA =>
    intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    rcases List.mem_append.1 hf with hf | hf
    · exact List.mem_append_left _ (hG.liveA i (mem_live.2 ⟨f, hf, hi⟩))
    · exact n7 f hf i hi
  case opA =>
    intro o q code hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨h1, h2⟩ := hG.opA o q code hm; exact ⟨List.mem_append_left _ h1, h2⟩
    · have := (n4 o q code hm).1; exact ⟨List.mem_append_right _ this, zsNG o this⟩
  case guardA =>
    intro c q g n code hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨h1, h2⟩ := hG.guardA c q g n code hm; exact ⟨List.mem_append_left _ h1, h2⟩
    · have := (n5 c q g n code hm).1; exact ⟨List.mem_append_right _ this, zsNG c this⟩
  case grantA =>
    intro g a b H Cs k b0 b1 rev hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨h1, h2⟩ := hG.grantA g a b H Cs k b0 b1 rev hm; exact ⟨List.mem_append_left _ h1, h2⟩
    · have := (n6 g a b H Cs k b0 b1 rev hm).1; exact ⟨List.mem_append_right _ this, zsNG g this⟩
  case opU =>
    intro o q c q' c' h1 h2
    rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
    · exact hG.opU o q c q' c' h1 h2
    · exact absurd (hG.opA o q c h1).1 (hz o (n4 o q' c' h2).1)
    · exact absurd (hG.opA o q' c' h2).1 (hz o (n4 o q c h1).1)
    · exact (n4 o q c h1).2.2.2 q' c' h2
  case guardU =>
    intro c q g n code c' q' g' n' code' h1 h2 he
    rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
    · exact hG.guardU c q g n code c' q' g' n' code' h1 h2 he
    · exfalso
      have hlt := (n5 c' q' g' n' code' h2).2.2.2.1 c q g n code h1
      rcases he with rfl | rfl
      · exact hz c (n5 c q' g' n' code' h2).1 (hG.guardA c q g n code h1).1
      · exact Nat.lt_irrefl _ hlt
    · exfalso
      have hlt := (n5 c q g n code h1).2.2.2.1 c' q' g' n' code' h2
      rcases he with rfl | rfl
      · exact hz c (n5 c q g n code h1).1 (hG.guardA c q' g' n' code' h2).1
      · exact Nat.lt_irrefl _ hlt
    · exact (n5 c q g n code h1).2.2.2.2 c' q' g' n' code' h2
  case grantU =>
    intro g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev' h1 h2
    rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
    · exact hG.grantU g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev' h1 h2
    · exact absurd (hG.grantA _ _ _ _ _ _ _ _ _ h1).1 (hz g (n6 _ _ _ _ _ _ _ _ _ h2).1)
    · exact absurd (hG.grantA _ _ _ _ _ _ _ _ _ h2).1 (hz g (n6 _ _ _ _ _ _ _ _ _ h1).1)
    · exact (n6 _ _ _ _ _ _ _ _ _ h1).2.2 _ _ _ _ _ _ _ _ h2
  case ent =>
    intro f hf hu v hv
    rcases List.mem_append.1 hf with hf | hf
    · have hva : v ∈ alloc := hG.liveA v (mem_live.2 ⟨f, hf, vals_sub_idents hv⟩)
      rcases hG.ent f hf hu v hv with ⟨q, m, s, h⟩ | ⟨hg, ho1, ho2, ho3⟩
      · exact Or.inl ⟨q, m, s, relM _ _ _ _ h⟩
      · refine Or.inr ⟨hg, ?_, ?_, ?_⟩
        · intro q c hm
          rcases List.mem_append.1 hm with hm | hm
          · exact ho1 q c hm
          · exact hz v (n4 v q c hm).1 hva
        · intro q g n c hm
          rcases List.mem_append.1 hm with hm | hm
          · exact ho2 q g n c hm
          · exact hz v (n5 v q g n c hm).1 hva
        · intro a b H Cs k b0 b1 rev hm
          rcases List.mem_append.1 hm with hm | hm
          · exact ho3 a b H Cs k b0 b1 rev hm
          · exact hz v (n6 v a b H Cs k b0 b1 rev hm).1 hva
    · rw [n3 f hf] at hu; cases hu

/-! ### Filtering facts -/

theorem good_filter {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {alloc : List Nat}
    {keep : Fact Fm Qm → Bool} (hG : Good L F alloc)
    (krel : ∀ r q m s, keep (.rel r q m s) = true)
    (kgrant : ∀ c q g n code a b H Cs k b0 b1 rev, keep (.guard c q g n code) = true →
      Fact.grant g a b H Cs k b0 b1 rev ∈ F → keep (.grant g a b H Cs k b0 b1 rev) = true) :
    Good L (F.filter keep) alloc := by
  have memF : ∀ f, f ∈ F.filter keep ↔ f ∈ F ∧ keep f = true := fun f => List.mem_filter
  have sub : ∀ f, f ∈ F.filter keep → f ∈ F := fun f h => ((memF f).1 h).1
  have relE : ∀ r q m s, Fact.rel r q m s ∈ F.filter keep ↔ Fact.rel r q m s ∈ F := by
    intro r q m s; rw [memF]; exact ⟨fun h => h.1, fun h => ⟨h, krel r q m s⟩⟩
  have ownsE : ∀ q h, owns (F.filter keep) q h = owns F q h := by
    intro q h
    apply Bool.eq_iff_iff.2
    rw [owns_iff, owns_iff]
    simp only [relE]
  refine ⟨hG.gen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r q m s hm; exact hG.relA r q m s (sub _ hm)
  · intro r q m s q' m' s' h1 h2; exact hG.relU r q m s q' m' s' (sub _ h1) (sub _ h2)
  · intro r o hm
    obtain ⟨q, m, s, h⟩ := hG.sealR r o (sub _ hm)
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro f hf hu
    obtain ⟨q, m, s, h⟩ := hG.userR f (sub _ hf) hu
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro o q code hm; exact hG.opM o q code (sub _ hm)
  · intro o q code hm h hh
    obtain ⟨q, m, s, h⟩ := hG.opR o q code (sub _ hm) h hh
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro c q g n code hm; exact hG.guardM c q g n code (sub _ hm)
  · intro c q g n code hm
    obtain ⟨hm, hk⟩ := (memF _).1 hm
    rcases hG.noOrphan c q g n code hm with h | ⟨a, b, H, Cs, k, b0, b1, rev, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, H, Cs, k, b0, b1, rev,
        (memF _).2 ⟨h, kgrant c q g n code a b H Cs k b0 b1 rev hk h⟩⟩
  · intro c q g n code hm h hh
    obtain ⟨hm, hk⟩ := (memF _).1 hm
    rw [ownsE]
    rcases hG.consent c q g n code hm h hh with h1 | ⟨a, H, Cs, k, b0, b1, rev, h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, H, Cs, k, b0, b1, rev,
        (memF _).2 ⟨h1, kgrant c q g n code a q H Cs k b0 b1 rev hk h1⟩, h2⟩
  · intro g a b H Cs k b0 b1 rev hm h hh
    obtain ⟨s, hs⟩ := hG.cosc g a b H Cs k b0 b1 rev (sub _ hm) h hh
    exact ⟨s, (relE _ _ _ _).2 hs⟩
  · intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    exact hG.liveA i (mem_live.2 ⟨f, sub _ hf, hi⟩)
  · intro o q code hm; exact hG.opA o q code (sub _ hm)
  · intro c q g n code hm; exact hG.guardA c q g n code (sub _ hm)
  · intro g a b H Cs k b0 b1 rev hm; exact hG.grantA g a b H Cs k b0 b1 rev (sub _ hm)
  · intro o q c q' c' h1 h2; exact hG.opU o q c q' c' (sub _ h1) (sub _ h2)
  · intro c q g n code c' q' g' n' code' h1 h2
    exact hG.guardU c q g n code c' q' g' n' code' (sub _ h1) (sub _ h2)
  · intro g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev' h1 h2
    exact hG.grantU g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev' (sub _ h1) (sub _ h2)
  · intro f hf hu v hv
    rcases hG.ent f (sub _ hf) hu v hv with ⟨q, m, s, h⟩ | ⟨hg, ho1, ho2, ho3⟩
    · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h⟩
    · exact Or.inr ⟨hg, fun q c hm => ho1 q c (sub _ hm), fun q g n c hm => ho2 q g n c (sub _ hm),
        fun a b H Cs k b0 b1 rev hm => ho3 a b H Cs k b0 b1 rev (sub _ hm)⟩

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

theorem n7_of {L : Logic Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hG : Good L F alloc)
    (hnew : ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ live L F ∨ i ∈ zs ∨ i ∈ genesisIds) :
    ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ alloc ++ zs := by
  intro f hf i hi
  rcases hnew f hf i hi with h | h | h
  · exact List.mem_append_left _ (hG.liveA i h)
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (hG.gen i h)

/-- The per-operation result. -/
def OpPost (L : Logic Fm Qm) (ws ws' : WS Fm Qm) : Prop :=
  Good L ws'.F ws'.alloc ∧ (∀ x ∈ ws.alloc, x ∈ ws'.alloc) ∧ LiveStep L ws.F ws'.F ws.alloc

theorem addF_eq (F : List (Fact Fm Qm)) (f : Fact Fm Qm) :
    addF F f = F ∨ addF F f = F ++ [f] := by
  unfold addF; split <;> simp

end Quintessence.C41
