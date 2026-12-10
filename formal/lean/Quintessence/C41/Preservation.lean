import Quintessence.C41.Invariants

/-!
# Preservation of `Good` by every commit; MC-T1 (Inv-META)

Status: **Machine-checked**, for every logic, principal and admissible choice.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C41

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem op_good {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hG : Good L ws.F ws.alloc) (h : applyOp L p ws op = some ws') : OpPost L ws ws' := by
  have keepAll : ∀ ws'' : WS Fm Qm, ws''.F = ws.F → ws''.alloc = ws.alloc → OpPost L ws ws'' := by
    intro ws'' hF hA
    refine ⟨?_, fun x hx => by rw [hA]; exact hx, fun i hi => Or.inl (by rw [hF] at hi; exact hi)⟩
    rw [hF, hA]; exact hG
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, fresh_iff] at hc
      obtain ⟨⟨⟨⟨hnd, hfr⟩, _⟩, _⟩, _⟩ := hc
      have hmem : ∀ r q m s, (Fact.rel r q m s : Fact Fm Qm) ∈
          (rs.zip sorts).map (fun e => Fact.rel e.1 p mode e.2) →
          q = p ∧ m = mode ∧ (r, s) ∈ rs.zip sorts := by
        intro r q m s hm
        obtain ⟨⟨r', s'⟩, he, heq⟩ := List.mem_map.1 hm
        simp only [Fact.rel.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨rfl, rfl, he⟩
      have hnew : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          ∀ i ∈ Fact.idents L f, i ∈ live L ws.F ∨ i ∈ rs ∨ i ∈ genesisIds := by
        intro f hf i hi
        obtain ⟨⟨r', s'⟩, he, rfl⟩ := List.mem_map.1 hf
        simp only [Fact.idents, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inr (by simp [REL, genesisIds]))
        · exact Or.inr (Or.inl (List.of_mem_zip he).1)
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew),
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro r q m s hm; exact (List.of_mem_zip (hmem r q m s hm).2.2).1
      · intro r q m s q' m' s' h1 h2
        obtain ⟨rfl, rfl, he1⟩ := hmem r q m s h1
        obtain ⟨rfl, rfl, he2⟩ := hmem r q' m' s' h2
        exact ⟨rfl, rfl, zip_fst_unique rs sorts hnd he1 he2⟩
      · intro r o hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; rfl
      · intro o q code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro c q g n code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro g a b H Cs k b0 b1 rev hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
    · cases h
  | installOp o code =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨_, hfr⟩, hcode⟩, _⟩, hids⟩ := hc
      simp only [codeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hcode
      obtain ⟨⟨⟨⟨⟨hWR, hRd⟩, _⟩, _⟩, _⟩, _⟩ := hcode
      have hnew : ∀ f ∈ [Fact.op o p code], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [o] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew),
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o' q code' hm
        simp only [List.mem_singleton, Fact.op.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        refine ⟨by simp, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact (hRd x (hWR x hx)).1
          · exact (hRd x hx).1
        · intro x hx
          obtain ⟨q, m, s, h⟩ := registered_iff.1 (hRd x hx).2
          exact ⟨q, m, s, h⟩
        · intro q' c' h'
          simp only [List.mem_singleton, Fact.op.injEq] at h'
          exact ⟨h'.2.1.symm, h'.2.2.symm⟩
      · intro c q g n code hm; simp at hm
      · intro g a b H Cs k b0 b1 rev hm; simp at hm
    · cases h
  | «seal» r o =>
    simp only [applyOp] at h
    cases hfo : findOp ws.F o with
    | none => simp [hfo] at h
    | some code0 =>
    simp only [hfo] at h
    split at h
    · rename_i hc
      injection h with h; subst h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hown, _⟩, _⟩, hids⟩ := hc
      obtain ⟨m, s, hrel⟩ := owns_iff.1 hown
      rcases addF_eq ws.F (.seal r o) with he | he
      · exact keepAll _ he rfl
      · have hnew : ∀ f ∈ [Fact.seal r o], ∀ i ∈ Fact.idents L f,
            i ∈ live L ws.F ∨ i ∈ ([] : List Nat) ∨ i ∈ genesisIds := by
          intro f hf i hi
          simp only [List.mem_singleton] at hf; subst hf
          exact H1_true hids i hi
        have hgood := good_append (zs := []) hG (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew)
        · simp only [List.append_nil] at hgood
          refine ⟨?_, fun x hx => hx, ?_⟩
          · show Good L (addF ws.F (.seal r o)) ws.alloc
            rw [he]; exact hgood
          · show LiveStep L ws.F (addF ws.F (.seal r o)) ws.alloc
            rw [he]; exact liveStep_append (by simp) hnew
        · intro r q m s hm; simp at hm
        · intro r q m s q' m' s' h1; simp at h1
        · intro r' o' hm
          simp only [List.mem_singleton, Fact.seal.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact ⟨p, m, s, hrel⟩
        · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
        · intro o q code hm; simp at hm
        · intro c q g n code hm; simp at hm
        · intro g a b H Cs k b0 b1 rev hm; simp at hm
    · cases h
  | «unseal» r o =>
    simp only [applyOp] at h
    split at h
    · cases h
      exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx, liveStep_filter⟩
    · cases h
  | installGuard c code g =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨⟨_, hfr⟩, ⟨⟨_, _⟩, hvoc⟩⟩, hauth⟩, _⟩, hids⟩ := hc
      have hnew : ∀ f ∈ [Fact.guard c p g (maxSeq ws.F + 1) code], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [c] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew),
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c' q g' n code' hm
        simp only [List.mem_singleton, Fact.guard.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
        refine ⟨by simp, fun h hh => by
          simp only [List.all_eq_true, Bool.not_eq_true'] at hvoc; exact hvoc h hh, ?_, ?_, ?_⟩
        · rcases hauth with hown | hgr
          · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hown
            exact Or.inl ⟨hown.1, fun h hh => (hown.2 h hh).1⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hgr
            obtain ⟨_, f, hf, hm⟩ := hgr
            cases f with
            | grant g'' a b H Cs kind b0 b1 rev =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
              obtain ⟨⟨⟨rfl, rfl⟩, hsc⟩, _⟩ := hm
              exact Or.inr ⟨a, H, Cs, kind, b0, b1, rev, hf, hsc⟩
            | _ => simp at hm
        · intro c' q' g' n' code' hm
          have := le_maxSeq hm; omega
        · intro c' q' g' n' code' hm
          simp only [List.mem_singleton, Fact.guard.injEq] at hm
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · intro g a b H Cs k b0 b1 rev hm; simp at hm
    · cases h
  | removeGuard c =>
    simp only [applyOp] at h
    split at h
    · split at h
      · cases h
        exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx, liveStep_filter⟩
      · cases h
    · cases h
  | grant g b H Cs kind b0 b1 rev =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨⟨⟨_, hfr⟩, _⟩, _⟩, hCs⟩, _⟩, hids⟩ := hc
      have hnew : ∀ f ∈ [Fact.grant g p b H Cs kind b0 b1 rev], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [g] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew),
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g n code hm; simp at hm
      · intro g' a b' H' Cs' k b0' b1' rev' hm
        simp only [List.mem_singleton, Fact.grant.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        refine ⟨by simp, fun h hh => ?_, ?_⟩
        · simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hCs
          obtain ⟨⟨hob, hfz⟩, _⟩ := hCs h hh
          obtain ⟨m, s, h1⟩ := owns_iff.1 hob
          obtain ⟨q', s', h2⟩ := hasMode_iff.1 hfz
          obtain ⟨_, hm, _⟩ := hG.relU _ _ _ _ _ _ _ h1 h2
          subst hm; exact ⟨s, h1⟩
        · intro a' b'' H'' Cs'' k' b0'' b1'' rev'' h'
          simp only [List.mem_singleton, Fact.grant.injEq] at h'
          obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h'
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  | revoke g =>
    simp only [applyOp] at h
    split at h
    · cases h
      refine ⟨good_filter hG (by intros; simp) ?_, fun x hx => hx, liveStep_filter⟩
      intro c q g' n code a b H Cs k b0 b1 rev hk _
      simpa using hk
    · cases h
  | name s r =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have hids := hc.2
      have hnew : ∀ f ∈ [Fact.name p s r], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ ([] : List Nat) ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      have hgood := good_append (zs := []) hG (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew)
      · simp only [List.append_nil] at hgood
        exact ⟨hgood, fun x hx => hx, liveStep_append (alloc := ws.alloc) (by simp) hnew⟩
      · intro r q m s hm; simp at hm
      · intro r q m s q' m' s' h1; simp at h1
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g n code hm; simp at hm
      · intro g a b H Cs k b0 b1 rev hm; simp at hm
    · cases h
  | unname s =>
    simp only [applyOp] at h
    split at h
    · cases h
      exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx, liveStep_filter⟩
    · cases h

/-- A meta-commit preserves `Good`, grows `Alloc`, and satisfies the live-set
step. -/
theorem meta_good {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) (hG : Good L σ.F σ.alloc) :
    Good L σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L σ.F σ'.F σ.alloc := by
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun ws => Good L ws.F ws.alloc)
    (R := fun a b => (∀ x ∈ a.alloc, x ∈ b.alloc) ∧ LiveStep L a.F b.F a.alloc)
    (fun ws => ⟨fun x hx => hx, fun i hi => Or.inl hi⟩)
    (fun a b c hab hbc => ⟨fun x hx => hbc.1 x (hab.1 x hx), fun i hi => by
      rcases hbc.2 i hi with h1 | h1 | h1
      · rcases hab.2 i h1 with h2 | h2 | h2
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

theorem nonuser_applyΔ {F del ins : List (Fact Fm Qm)}
    (hd : ∀ f ∈ del, f.isUser = true) (hi : ∀ f ∈ ins, f.isUser = true)
    {g : Fact Fm Qm} (hg : g.isUser = false) : g ∈ applyΔ F del ins ↔ g ∈ F := by
  rw [mem_applyΔ]
  constructor
  · rintro (⟨h, _⟩ | h)
    · exact h
    · have := hi g h; rw [hg] at this; cases this
  · intro h
    refine Or.inl ⟨h, fun hd' => ?_⟩
    have := hd g hd'; rw [hg] at this; cases this

/-- An admitted invocation changes only user facts. -/
theorem invoke_nonuser {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) {g : Fact Fm Qm} (hg : g.isUser = false) :
    g ∈ σ'.F ↔ g ∈ σ.F := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  rw [hI.hF]; exact nonuser_applyΔ (fun f hf => (hI.hdel f hf).1) (fun f hf => (hI.hins f hf).1) hg

theorem invoke_good {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) (hG : Good L σ.F σ.alloc) :
    Good L σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L σ.F σ'.F σ.alloc := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  obtain ⟨qo, hopf⟩ := findOp_mem hI.hop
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
  -- new user facts: head registered, values in liveRd or minted
  have newHead : ∀ f ∈ σ'.F, f ∉ σ.F → ∃ q m s, Fact.rel f.head q m s ∈ σ.F := by
    intro f hf hn
    have := hI.hsealed f (List.mem_append_right _ (newF f hf hn))
    simp only [sealedBy, decide_eq_true_eq] at this
    exact hG.sealR _ _ this
  have newUser : ∀ f ∈ σ'.F, f ∉ σ.F → f.isUser = true := by
    intro f hf hn
    cases hu : f.isUser
    · exact absurd ((E f hu).1 hf) hn
    · rfl
  have rdLive : ∀ i ∈ liveRd code.Rd σ.F, i ∈ live L σ.F := by
    intro i hi
    rcases mem_liveRd.1 hi with hi | ⟨f, hf, _, _, hv⟩
    · obtain ⟨q, m, s, hr⟩ := hG.opR _ _ _ hopf i hi
      exact live_of_rel hr
    · exact mem_live.2 ⟨f, hf, vals_sub_idents hv⟩
  have newIdents : ∀ f ∈ σ'.F, f ∉ σ.F → ∀ i ∈ Fact.idents L f, i ∈ live L σ.F ∨ i ∈ (Z.map fun e => e.2.2) := by
    intro f hf hn i hi
    have hu := newUser f hf hn
    cases f with
    | user hh vs =>
      simp only [Fact.idents, List.mem_cons] at hi
      rcases hi with rfl | hi
      · obtain ⟨q, m, s, hr⟩ := newHead _ hf hn
        exact Or.inl (live_of_rel hr)
      · rcases hI.hdead _ (newF _ hf hn) i hi with h1 | h1
        · exact Or.inl (rdLive i h1)
        · exact Or.inr h1
    | _ => simp [Fact.isUser] at hu
  have liveS : LiveStep L σ.F σ'.F σ.alloc := by
    intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    by_cases hfo : f ∈ σ.F
    · exact Or.inl (mem_live.2 ⟨f, hfo, hi⟩)
    · rcases newIdents f hf hfo i hi with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hz i h1))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, liveS⟩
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
    · obtain ⟨q, m, s, h⟩ := newHead f hf hfo; exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro o' q code' hm; exact hG.opM o' q code' ((E _ rfl).1 hm)
  · intro o' q code' hm x hx
    obtain ⟨q, m, s, h⟩ := hG.opR o' q code' ((E _ rfl).1 hm) x hx
    exact ⟨q, m, s, (relE _ _ _ _).2 h⟩
  · intro c q g n code' hm; exact hG.guardM c q g n code' ((E _ rfl).1 hm)
  · intro c q g n code' hm
    rcases hG.noOrphan c q g n code' ((E _ rfl).1 hm) with h1 | ⟨a, b, H, Cs, k, b0, b1, rev, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, b, H, Cs, k, b0, b1, rev, (E _ rfl).2 h1⟩
  · intro c q g n code' hm x hx
    rw [ownsE]
    rcases hG.consent c q g n code' ((E _ rfl).1 hm) x hx with h1 | ⟨a, H, Cs, k, b0, b1, rev, h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, H, Cs, k, b0, b1, rev, (E _ rfl).2 h1, h2⟩
  · intro g a b H Cs k b0 b1 rev hm x hx
    obtain ⟨s, hs⟩ := hG.cosc g a b H Cs k b0 b1 rev ((E _ rfl).1 hm) x hx
    exact ⟨s, (relE _ _ _ _).2 hs⟩
  · intro i hi
    rw [hI.halloc]
    rcases liveS i hi with h1 | h1 | h1
    · exact List.mem_append_left _ (hG.liveA i h1)
    · obtain ⟨f, hf, hi'⟩ := mem_live.1 hi
      by_cases hfo : f ∈ σ.F
      · exact List.mem_append_left _ (hG.liveA i (mem_live.2 ⟨f, hfo, hi'⟩))
      · rcases newIdents f hf hfo i hi' with h2 | h2
        · exact List.mem_append_left _ (hG.liveA i h2)
        · exact List.mem_append_right _ h2
    · exact List.mem_append_left _ (hG.gen i h1)
  · intro o' q c hm
    obtain ⟨h1, h2⟩ := hG.opA o' q c ((E _ rfl).1 hm); rw [hI.halloc]
    exact ⟨List.mem_append_left _ h1, h2⟩
  · intro c q g n code' hm
    obtain ⟨h1, h2⟩ := hG.guardA c q g n code' ((E _ rfl).1 hm); rw [hI.halloc]
    exact ⟨List.mem_append_left _ h1, h2⟩
  · intro g a b H Cs k b0 b1 rev hm
    obtain ⟨h1, h2⟩ := hG.grantA g a b H Cs k b0 b1 rev ((E _ rfl).1 hm); rw [hI.halloc]
    exact ⟨List.mem_append_left _ h1, h2⟩
  · intro o' q c q' c' h1 h2; exact hG.opU o' q c q' c' ((E _ rfl).1 h1) ((E _ rfl).1 h2)
  · intro c q g n code' c' q' g' n' code'' h1 h2
    exact hG.guardU c q g n code' c' q' g' n' code'' ((E _ rfl).1 h1) ((E _ rfl).1 h2)
  · intro g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev' h1 h2
    exact hG.grantU g a b H Cs k b0 b1 rev a' b' H' Cs' k' b0' b1' rev' ((E _ rfl).1 h1) ((E _ rfl).1 h2)
  · have notObjE : ∀ v, NotObj σ.F v → NotObj σ'.F v := by
      intro v ⟨h1, h2, h3⟩
      exact ⟨fun q c hm => h1 q c ((E _ rfl).1 hm), fun q g n c hm => h2 q g n c ((E _ rfl).1 hm),
        fun a b H Cs k b0 b1 rev hm => h3 a b H Cs k b0 b1 rev ((E _ rfl).1 hm)⟩
    intro f hf hu v hv
    by_cases hfo : f ∈ σ.F
    · rcases hG.ent f hfo hu v hv with ⟨q, m, s, h1⟩ | ⟨hg, hno⟩
      · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h1⟩
      · exact Or.inr ⟨hg, notObjE v hno⟩
    · rcases hI.hdead f (newF f hf hfo) v hv with h1 | h1
      · rcases mem_liveRd.1 h1 with h1 | ⟨f', hf', hu', _, hv'⟩
        · obtain ⟨q, m, s, hr⟩ := hG.opR _ _ _ hopf v h1
          exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 hr⟩
        · rcases hG.ent f' hf' hu' v hv' with ⟨q, m, s, h2⟩ | ⟨hg, hno⟩
          · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h2⟩
          · exact Or.inr ⟨hg, notObjE v hno⟩
      · have hva := hz v h1
        refine Or.inr ⟨fun hg => hva (hG.gen v hg), notObjE v ⟨?_, ?_, ?_⟩⟩
        · intro q c hm; exact hva (hG.opA v q c hm).1
        · intro q g n c hm; exact hva (hG.guardA v q g n c hm).1
        · intro a b H Cs k b0 b1 rev hm; exact hva (hG.grantA v a b H Cs k b0 b1 rev hm).1
  · intro x hx; rw [hI.halloc]; exact List.mem_append_left _ hx

theorem step_good {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : Step L σ σ')
    (hG : Good L σ.F σ.alloc) :
    Good L σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L σ.F σ'.F σ.alloc := by
  cases h with
  | inv p o args w zf Z outs h => exact invoke_good h hG
  | mc p ops M h => exact meta_good h hG

theorem Steps.good {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : Steps L σ σ')
    (hG : Good L σ.F σ.alloc) : Good L σ'.F σ'.alloc := by
  induction h with
  | refl => exact hG
  | tail _ hs ih => exact (step_good hs ih).1

theorem good_reachable {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    Good L σ.F σ.alloc :=
  Steps.good h (good_genesis L)

/-- Meta-commits leave every user fact unchanged. -/
theorem meta_user {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F) := by
  intro f hf
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ b.F ↔ f ∈ a.F))
    (fun _ _ _ => Iff.rfl) (fun a b c hab hbc f hf => (hbc f hf).trans (hab f hf))
    (fun ws op ws' _ hop => ⟨trivial, fun f hf => by
      cases op <;> simp only [applyOp] at hop <;>
        (try split at hop) <;> (try split at hop) <;> (try cases hop) <;>
        (try cases f) <;> (try simp only [Fact.isUser] at hf) <;> simp_all [addF] <;>
        (try split) <;> simp_all⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2 f hf

/-- **MC-T1 (Inv-META) on Model-C4.1.** In every reachable state, for every
logic and principal behaviour: no principal owns a meta head; no installed
program names one in `W ∪ Rd`; no installed constraint names one; every
registered head is allocated; no user fact has a meta head; meta-commits change
no user fact; invocations change no meta fact. -/
theorem MetaInv_reachable {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
    (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
    (∀ c q g n code, Fact.guard c q g n code ∈ σ.F → ∀ x ∈ scope L code, isMetaHead x = false) ∧
    (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false) := by
  have hG := good_reachable h
  refine ⟨fun r q m s hm => ⟨not_meta_of_not_gen (hG.relA r q m s hm).2, (hG.relA r q m s hm).1⟩,
    hG.opM, hG.guardM, fun f hf hu => ?_⟩
  obtain ⟨q, m, s, hr⟩ := hG.userR f hf hu
  exact not_meta_of_not_gen (hG.relA _ _ _ _ hr).2

end Quintessence.C41
