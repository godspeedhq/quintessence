import Quintessence.C43.Invariants

/-!
# Preservation of `Good` by every commit; MC-T1 (Inv-META and Inv-TYPE)

Status: **Machine-checked**, for every logic, principal and admissible choice.
Inv-TYPE additionally assumes the logic's query answers have the static output
sorts (`QSound`), which `C42/L0.lean` proves for L₀.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C43

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

theorem subj_not_user {f : Fact Fm Qm} {i : Nat} (h : f.subj = some i) : f.isUser = false := by
  cases f <;> simp_all [Fact.subj, Fact.isUser]

/-- Unpacking FS-5.2 (only the parts the invariants use). -/
theorem codeOK_parts {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {c : Code Fm Qm}
    (h : codeOK L F c = true) :
    (∀ x ∈ c.W, x ∈ c.Rd) ∧ (∀ x ∈ c.Rd, isMetaHead x = false ∧ registered F x = true) ∧
    refsIn (c.allRefs L) c.Rd = true ∧
    (∀ e ∈ c.Dl ++ c.In, e.1 ∈ c.W ∧ ∃ ss, sortsOf F e.1 = some ss ∧ L.outSorts c.Asig e.2 = some ss) := by
  unfold codeOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h12⟩ := h
  refine ⟨h1, h2, h3, fun e he => ?_⟩
  have := h12 e he
  revert this
  cases hs : sortsOf F e.1 with
  | none => simp
  | some ss => simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun ⟨a, b⟩ => ⟨a, ss, rfl, b⟩

/-- Unpacking MO5's authorisation. -/
theorem guardAuth_spec {L : Logic Fm Qm} {p : Nat} {ws : WS Fm Qm} {code : Fm} {g : Nat}
    (h : guardAuth L p ws code g = true) :
    L.cvocab code = true ∧ scope L code ≠ [] ∧ (∀ x ∈ scope L code, isMetaHead x = false) ∧
    ((g = SELF ∧ ∀ x ∈ scope L code, owns ws.F p x = true ∧
        (hasMode ws.F x .owner = true ∨ x ∈ ws.regc)) ∨
     (g ≠ SELF ∧ ∃ e, grantOf ws.F g = some e ∧ e.b = p ∧ (∀ x ∈ scope L code, x ∈ e.H) ∧
        (e.kind = .state → L.stateC code = true) ∧ guardUnder ws.F g = false)) := by
  unfold guardAuth at h
  cases hg : grantOf ws.F g with
  | none =>
    simp only [hg, Bool.and_false, Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
    exact ⟨h1, h2, h3, Or.inl ⟨h4, h5⟩⟩
  | some e =>
    simp only [hg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨h1, h2, h3, ?_⟩
    rcases h4 with ⟨h4, h5⟩ | ⟨⟨h4, ⟨h5, h6⟩, h7⟩, h8⟩
    · exact Or.inl ⟨h4, h5⟩
    · refine Or.inr ⟨h4, e, rfl, h5, h6, fun hk => ?_, h8⟩
      rcases h7 with h7 | h7
      · exact absurd hk (by simpa using h7)
      · exact h7

theorem op_good {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (hG : Good L ws.F ws.alloc) (h : applyOp L p ws op = some ws') : OpPost L ws ws' := by
  have nsNone : ∀ (l : List (Fact Fm Qm)), (∀ f ∈ l, f.subj = none) →
      (∀ f ∈ l, ∀ i, f.subj = some i → i ∈ ([] : List Nat)) ∧ Uniq l := by
    intro l hl
    constructor
    · intro f hf i hi; rw [hl f hf] at hi; cases hi
    · intro f hf f' _ i hi _; rw [hl f hf] at hi; cases hi
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, fresh_iff] at hc
      obtain ⟨⟨⟨⟨hnd, hfr⟩, _⟩, _⟩, _⟩ := hc
      have hmem : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          ∃ r s, f = Fact.rel r p mode s ∧ (r, s) ∈ rs.zip sorts := by
        intro f hf
        obtain ⟨⟨r', s'⟩, he, rfl⟩ := List.mem_map.1 hf
        exact ⟨r', s', rfl, he⟩
      have hnew : ∀ f ∈ (rs.zip sorts).map (fun e => (Fact.rel e.1 p mode e.2 : Fact Fm Qm)),
          ∀ i ∈ Fact.idents L f, i ∈ live L ws.F ∨ i ∈ rs ∨ i ∈ genesisIds := by
        intro f hf i hi
        obtain ⟨r, s, rfl, he⟩ := hmem f hf
        simp only [Fact.idents, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inr (by simp [REL, genesisIds]))
        · exact Or.inr (Or.inl (List.of_mem_zip he).1)
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew) ?_,
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro f hf i hi
        obtain ⟨r, s, rfl, he⟩ := hmem f hf
        simp only [Fact.subj, Option.some.injEq] at hi; subst hi
        exact (List.of_mem_zip he).1
      · intro f hf f' hf' i h1 h2
        obtain ⟨r, s, rfl, he⟩ := hmem f hf
        obtain ⟨r', s', rfl, he'⟩ := hmem f' hf'
        simp only [Fact.subj, Option.some.injEq] at h1 h2; subst h1 h2
        rw [zip_fst_unique rs sorts hnd he he']
      · intro r o hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; rfl
      · intro o q code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro c q g code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
      · intro c q g code hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; cases he
    · cases h
  | installOp o code =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨_, hfr⟩, hcode⟩, _⟩, hids⟩ := hc
      obtain ⟨hWR, hRd, _, hkeys⟩ := codeOK_parts hcode
      have hnew : ∀ f ∈ [Fact.op o p code], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [o] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew) (by intro c q g κ hm; simp at hm),
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        simp only [Fact.subj, Option.some.injEq] at hi; subst hi; simp
      · intro f hf f' hf' i _ _
        simp only [List.mem_singleton] at hf hf'; rw [hf, hf']
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o' q code' hm
        simp only [List.mem_singleton, Fact.op.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact (hRd x (hWR x hx)).1
          · exact (hRd x hx).1
        · intro x hx; exact registered_mem (hRd x hx).2
        · intro e he
          obtain ⟨_, ss, hs, ho⟩ := hkeys e he
          obtain ⟨q, m, hr⟩ := sortsOf_mem hs
          exact ⟨q, m, ss, hr, ho⟩
      · intro c q g code hm; simp at hm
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
      obtain ⟨m, s, hrel⟩ := owns_mem hown
      rcases addF_eq ws.F (.seal r o) with he | he
      · refine ⟨?_, fun x hx => hx, ?_⟩
        · show Good L (addF ws.F (.seal r o)) ws.alloc
          rw [he]; exact hG
        · show LiveStep L ws.F (addF ws.F (.seal r o)) ws.alloc
          rw [he]; exact fun i hi => Or.inl hi
      · have hnew : ∀ f ∈ [Fact.seal r o], ∀ i ∈ Fact.idents L f,
            i ∈ live L ws.F ∨ i ∈ ([] : List Nat) ∨ i ∈ genesisIds := by
          intro f hf i hi
          simp only [List.mem_singleton] at hf; subst hf
          exact H1_true hids i hi
        have hn := nsNone [Fact.seal r o] (by simp [Fact.subj])
        have hgood := good_append (zs := []) hG (by simp) hn.1 hn.2 ?_ ?_ ?_ ?_ (n7_of hG hnew)
          (by intro c q g κ hm; simp at hm)
        · simp only [List.append_nil] at hgood
          refine ⟨?_, fun x hx => hx, ?_⟩
          · show Good L (addF ws.F (.seal r o)) ws.alloc
            rw [he]; exact hgood
          · show LiveStep L ws.F (addF ws.F (.seal r o)) ws.alloc
            rw [he]; exact liveStep_append (by simp) hnew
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
      exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx, liveStep_filter⟩
    · cases h
  | installGuard c code g =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨_, hfr⟩, hauth⟩, _⟩, hids⟩ := hc
      obtain ⟨_, _, hvoc, hau⟩ := guardAuth_spec hauth
      have hnew : ∀ f ∈ [Fact.guard c p g code], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [c] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      have hn8 : ∀ c0 q0 g0 κ0, (Fact.guard c0 q0 g0 κ0 : Fact Fm Qm) ∈ [Fact.guard c p g code] → g0 ≠ SELF →
          (∀ c' q' κ', (Fact.guard c' q' g0 κ' : Fact Fm Qm) ∉ ws.F) ∧
          ∀ c' q' κ', (Fact.guard c' q' g0 κ' : Fact Fm Qm) ∈ [Fact.guard c p g code] →
            c0 = c' ∧ q0 = q' ∧ κ0 = κ' := by
        intro c0 q0 g0 κ0 hm hg0
        simp only [List.mem_singleton, Fact.guard.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        refine ⟨fun c' q' κ' hin => ?_, fun c' q' κ' hm' => ?_⟩
        · rcases hau with ⟨h1, _⟩ | ⟨_, _, _, _, _, _, hgu⟩
          · exact hg0 h1
          · have : guardUnder ws.F g0 = true := List.any_eq_true.2 ⟨_, hin, by simp⟩
            rw [hgu] at this; cases this
        · simp only [List.mem_singleton, Fact.guard.injEq] at hm'
          obtain ⟨rfl, rfl, _, rfl⟩ := hm'; exact ⟨rfl, rfl, rfl⟩
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew) hn8,
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        simp only [Fact.subj, Option.some.injEq] at hi; subst hi; simp
      · intro f hf f' hf' i _ _
        simp only [List.mem_singleton] at hf hf'; rw [hf, hf']
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c' q g' code' hm
        simp only [List.mem_singleton, Fact.guard.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
        refine ⟨hvoc, ?_⟩
        rcases hau with ⟨h1, h2⟩ | ⟨h1, e, he, hb, hH, _, _⟩
        · exact Or.inl ⟨h1, fun x hx => owns_mem (h2 x hx).1⟩
        · subst hb
          exact Or.inr ⟨h1, e.a, e.H, e.kind, e.b0, e.b1, e.rev, grantOf_mem he, hH⟩
    · cases h
  | removeGuard c =>
    simp only [applyOp] at h
    split at h
    · split at h
      · cases h
        exact ⟨good_filter hG (by intros; simp) (by intros; simp), fun x hx => hx, liveStep_filter⟩
      · cases h
    · cases h
  | grant g b H kind b0 b1 rev =>
    simp only [applyOp] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, fresh_iff] at hc
      obtain ⟨⟨⟨⟨⟨⟨_, hfr⟩, _⟩, _⟩, _⟩, _⟩, hids⟩ := hc
      have hnew : ∀ f ∈ [Fact.grant g p b H kind b0 b1 rev], ∀ i ∈ Fact.idents L f,
          i ∈ live L ws.F ∨ i ∈ [g] ∨ i ∈ genesisIds := by
        intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        exact H1_true hids i hi
      refine ⟨good_append hG hfr ?_ ?_ ?_ ?_ ?_ ?_ (n7_of hG hnew) (by intro c q g κ hm; simp at hm),
        fun x hx => List.mem_append_left _ hx, liveStep_append hfr hnew⟩
      · intro f hf i hi
        simp only [List.mem_singleton] at hf; subst hf
        simp only [Fact.subj, Option.some.injEq] at hi; subst hi; simp
      · intro f hf f' hf' i _ _
        simp only [List.mem_singleton] at hf hf'; rw [hf, hf']
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g code hm; simp at hm
    · cases h
  | revoke g =>
    simp only [applyOp] at h
    cases hgo : grantOf ws.F g with
    | none => simp [hgo] at h
    | some e0 =>
    simp only [hgo] at h
    split at h
    · cases h
      refine ⟨good_filter hG (by intros; simp) ?_, fun x hx => hx, liveStep_filter⟩
      intro c q g' code a b H k b0 b1 rev hk _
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
      have hn := nsNone [Fact.name p s r] (by simp [Fact.subj])
      have hgood := good_append (zs := []) hG (by simp) hn.1 hn.2 ?_ ?_ ?_ ?_ (n7_of hG hnew)
        (by intro c q g κ hm; simp at hm)
      · simp only [List.append_nil] at hgood
        exact ⟨hgood, fun x hx => hx, liveStep_append (alloc := ws.alloc) (by simp) hnew⟩
      · intro r o hm; simp at hm
      · intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
      · intro o q code hm; simp at hm
      · intro c q g code hm; simp at hm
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

/-- An admitted invocation changes only user facts (Inv-META: "Invocations change
no meta fact"). -/
theorem invoke_nonuser {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))}
    (h : invoke L σ p o args w zf = .ok σ' Z outs) {g : Fact Fm Qm} (hg : g.isUser = false) :
    g ∈ σ'.F ↔ g ∈ σ.F := by
  obtain ⟨code, del, ins, hI⟩ := invoke_ok h
  rw [hI.hF]; exact nonuser_applyΔ (fun f hf => (hI.del_user f hf).1) (fun f hf => (hI.ins_user f hf).1) hg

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
  have newF : ∀ f ∈ σ'.F, f ∉ σ.F → f ∈ σ'.F.filter (fun f => decide (f ∉ σ.F)) := by
    intro f hf hn; exact List.mem_filter.2 ⟨hf, by simpa using hn⟩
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
  have newIdents : ∀ f ∈ σ'.F, f ∉ σ.F → ∀ i ∈ Fact.idents L f,
      i ∈ live L σ.F ∨ i ∈ (Z.map fun e => e.2.2) := by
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
  have subjE : ∀ f ∈ σ'.F, ∀ i, f.subj = some i → f ∈ σ.F := fun f hf i hi =>
    (E f (subj_not_user hi)).1 hf
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c q g κ c' q' κ' h1 h2 hg =>
    hG.gpg c q g κ c' q' κ' ((E _ rfl).1 h1) ((E _ rfl).1 h2) hg⟩, ?_, liveS⟩
  · intro i hi; rw [hI.halloc]; exact List.mem_append_left _ (hG.gen i hi)
  · intro f hf i hi
    obtain ⟨h1, h2⟩ := hG.subjA f (subjE f hf i hi) i hi
    rw [hI.halloc]; exact ⟨List.mem_append_left _ h1, h2⟩
  · intro f hf f' hf' i h1 h2
    exact hG.uniq f (subjE f hf i h1) f' (subjE f' hf' i h2) i h1 h2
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
  · intro o' q code' hm e he
    obtain ⟨q, m, s, h, h2⟩ := hG.opS o' q code' ((E _ rfl).1 hm) e he
    exact ⟨q, m, s, (relE _ _ _ _).2 h, h2⟩
  · intro c q g code' hm; exact hG.guardM c q g code' ((E _ rfl).1 hm)
  · intro c q g code' hm
    rcases hG.consent c q g code' ((E _ rfl).1 hm) with ⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩
    · exact Or.inl ⟨h1, fun x hx => let ⟨m, s, e⟩ := h2 x hx; ⟨m, s, (relE _ _ _ _).2 e⟩⟩
    · exact Or.inr ⟨h1, a, H, k, b0, b1, rev, (E _ rfl).2 h2, h3⟩
  · intro i hi
    rw [hI.halloc]
    obtain ⟨f, hf, hi'⟩ := mem_live.1 hi
    by_cases hfo : f ∈ σ.F
    · exact List.mem_append_left _ (hG.liveA i (mem_live.2 ⟨f, hfo, hi'⟩))
    · rcases newIdents f hf hfo i hi' with h2 | h2
      · exact List.mem_append_left _ (hG.liveA i h2)
      · exact List.mem_append_right _ h2
  · have noSubjE : ∀ v, (∀ f' ∈ σ.F, f'.subj ≠ some v) → ∀ f' ∈ σ'.F, f'.subj ≠ some v :=
      fun v hno f' hf' he => hno f' (subjE f' hf' v he) he
    intro f hf hu v hv
    by_cases hfo : f ∈ σ.F
    · rcases hG.ent f hfo hu v hv with ⟨q, m, s, h1⟩ | ⟨hg, hno⟩
      · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h1⟩
      · exact Or.inr ⟨hg, noSubjE v hno⟩
    · rcases hI.hdead f (newF f hf hfo) v hv with h1 | h1
      · rcases mem_liveRd.1 h1 with h1 | ⟨f', hf', hu', _, hv'⟩
        · obtain ⟨q, m, s, hr⟩ := hG.opR _ _ _ hopf v h1
          exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 hr⟩
        · rcases hG.ent f' hf' hu' v hv' with ⟨q, m, s, h2⟩ | ⟨hg, hno⟩
          · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h2⟩
          · exact Or.inr ⟨hg, noSubjE v hno⟩
      · have hva := hz v h1
        refine Or.inr ⟨fun hg => hva (hG.gen v hg), noSubjE v ?_⟩
        intro f' hf' he; exact hva (hG.subjA f' hf' v he).1
  · intro x hx; rw [hI.halloc]; exact List.mem_append_left _ hx

theorem step_good {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : Step L σ σ')
    (hG : Good L σ.F σ.alloc) :
    Good L σ'.F σ'.alloc ∧ (∀ x ∈ σ.alloc, x ∈ σ'.alloc) ∧ LiveStep L σ.F σ'.F σ.alloc := by
  cases h with
  | inv p o args w zf Z outs h => exact invoke_good h hG
  | mc p ops M h =>
    obtain ⟨_, _, h, _⟩ := metaCommitP_ok h
    exact meta_good h hG

theorem Steps.good {L : Logic Fm Qm} {σ σ' : State Fm Qm} (h : Steps L σ σ')
    (hG : Good L σ.F σ.alloc) : Good L σ'.F σ'.alloc := by
  induction h with
  | refl => exact hG
  | tail _ hs ih => exact (step_good hs ih).1

theorem good_reachable {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    Good L σ.F σ.alloc :=
  Steps.good h (good_genesis L)

/-- Meta-commits leave every user fact unchanged (Inv-META: "Meta-commits change
no user fact"). -/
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

/-- `REL` facts are never deleted ("No operation changes or deletes a `REL` fact"). -/
theorem op_rel_mono {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ∀ r q m s, Fact.rel r q m s ∈ ws.F → Fact.rel r q m s ∈ ws'.F := by
  intro r q m s hr
  cases op <;> simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [addF] <;>
    (try split) <;> simp_all

theorem meta_rel_mono {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∀ r q m s, Fact.rel r q m s ∈ σ.F → Fact.rel r q m s ∈ σ'.F := by
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ r q m s, Fact.rel r q m s ∈ a.F → Fact.rel r q m s ∈ b.F)
    (fun _ _ _ _ _ h => h) (fun a b c hab hbc r q m s h => hbc r q m s (hab r q m s h))
    (fun ws op ws' _ hop => ⟨trivial, op_rel_mono hop⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2

/-- **MC-T1, Inv-META on Model-C4.2.** In every reachable state, for every logic and
principal behaviour: no principal owns a meta head; no installed program names
one in `W ∪ Rd`; no installed constraint names one; every registered head is
allocated; no user fact has a meta head. (Meta-commits change no user fact:
`meta_user`; invocations change no meta fact: `invoke_nonuser`.) -/
theorem MetaInv_reachable {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
    (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
    (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L code, isMetaHead x = false) ∧
    (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false) := by
  have hG := good_reachable h
  refine ⟨fun r q m s hm => ⟨not_meta_of_not_gen (hG.subjA _ hm r rfl).2, (hG.subjA _ hm r rfl).1⟩,
    hG.opM, hG.guardM, fun f hf hu => ?_⟩
  obtain ⟨q, m, s, hr⟩ := hG.userR f hf hu
  exact not_meta_of_not_gen (hG.subjA _ hr _ rfl).2

/-! ## Inv-TYPE -/

/-- The logic's query answers have their static output sorts, when the
arguments match `Asig` and the principal is a `Prin`. -/
def QSound (L : Logic Fm Qm) : Prop :=
  ∀ asig q ss S P, L.outSorts asig q = some ss → sortsMatch asig P.args = true →
    (∃ p, P.principal = .prin p) → ∀ t ∈ L.evalQ q S P, sortsMatch ss t = true

/-- **Inv-TYPE**: "Every user fact is well-typed": `REL[h]` is defined, equals
`REL(h, p, m, (s₁, …, s_k))`, and `vᵢ` has sort `sᵢ`. (`REL[h]` is defined by
`relOf_iff` under Inv-UNIQ.) -/
def Typed (F : List (Fact Fm Qm)) : Prop :=
  ∀ h vs, Fact.user h vs ∈ F → ∃ q m s, Fact.rel h q m s ∈ F ∧ sortsMatch s vs = true

theorem typed_step {L : Logic Fm Qm} (hQ : QSound L) {σ σ' : State Fm Qm} (h : Step L σ σ')
    (hG : Good L σ.F σ.alloc) (hT : Typed σ.F) : Typed σ'.F := by
  cases h with
  | mc p ops M h =>
    obtain ⟨_, _, h, _⟩ := metaCommitP_ok h
    intro hh vs hm
    obtain ⟨q, m, s, hr, hs⟩ := hT hh vs ((meta_user h _ rfl).1 hm)
    exact ⟨q, m, s, meta_rel_mono h _ _ _ _ hr, hs⟩
  | inv p o args w zf Z outs h =>
    obtain ⟨code, del, ins, hI⟩ := invoke_ok h
    obtain ⟨qo, hopf⟩ := findOp_mem hI.hop
    have relE : ∀ r q m s, (Fact.rel r q m s : Fact Fm Qm) ∈ σ'.F ↔ Fact.rel r q m s ∈ σ.F :=
      fun r q m s => invoke_nonuser h rfl
    intro hh vs hm
    rw [hI.hF, mem_applyΔ] at hm
    rcases hm with ⟨hm, _⟩ | hm
    · obtain ⟨q, m, s, hr, hs⟩ := hT hh vs hm
      exact ⟨q, m, s, (relE _ _ _ _).2 hr, hs⟩
    · rw [hI.hins, mem_deltaFacts] at hm
      obtain ⟨e, he, _, _, vs', hvs, heq⟩ := hm
      simp only [Fact.user.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨q, m, s, hr, ho⟩ := hG.opS _ _ _ hopf e (List.mem_append_right _ he)
      refine ⟨q, m, s, (relE _ _ _ _).2 hr, hQ _ _ _ _ _ ho ?_ ⟨p, rfl⟩ vs hvs⟩
      have := hI.hshape
      simp only [wellShaped, Bool.and_eq_true] at this
      exact this.1

/-- **MC-T1, Inv-TYPE**, for every logic whose queries are sort-sound (L₀:
`L0_qsound`). -/
theorem typed_reachable {L : Logic Fm Qm} (hQ : QSound L) {σ : State Fm Qm} (h : Reachable L σ) :
    Typed σ.F := by
  have : ∀ σ1 σ2, Steps L σ1 σ2 → Good L σ1.F σ1.alloc → Typed σ1.F → Typed σ2.F := by
    intro σ1 σ2 hs
    induction hs with
    | refl => exact fun _ h => h
    | tail hs1 hs2 ih =>
      intro hG hT
      exact typed_step hQ hs2 (Steps.good hs1 hG) (ih hG hT)
  exact this _ _ h (good_genesis L) (by intro h vs hm; simp [genesis] at hm)

end Quintessence.C43
