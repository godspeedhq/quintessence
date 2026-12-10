import Quintessence.C43.Inversion

/-!
# FS-8 core invariants on Model-C4.3: the bundled invariant `Good`

Status: **Machine-checked** (preservation in `C42/Preservation.lean`), for every
logic `L`, every principal behaviour and every admissible allocator choice.

`Good` bundles Inv-META (MC-T1), Inv-ID, Inv-ENT and **Inv-UNIQ across the four
defining forms** (MC-T2), Inv-CONSENT with `scope ⊆ H` (MC-T8′(a)) and the facts
needed for Inv-TYPE. Under Inv-UNIQ the FS-2.4 lookups `relOf`, `opOf`,
`guardOf`, `grantOf` coincide with membership (`relOf_iff` etc.).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C43

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## Inv-UNIQ and the unique-or-undefined lookups -/

/-- **Inv-UNIQ**: "For every Ident `i`, at most one fact in `F` has the form
`REL(i, …)`, `OP(i, …)`, `GUARD(i, …)` or `GRANT(i, …)` (across all four
forms)." -/
def Uniq (F : List (Fact Fm Qm)) : Prop :=
  ∀ f ∈ F, ∀ f' ∈ F, ∀ i, f.subj = some i → f'.subj = some i → f = f'

theorem Uniq.of_sub {F F' : List (Fact Fm Qm)} (h : Uniq F) (hs : ∀ f ∈ F', f ∈ F) : Uniq F' :=
  fun f hf f' hf' i h1 h2 => h f (hs f hf) f' (hs f' hf') i h1 h2

theorem relOf_mem {F : List (Fact Fm Qm)} {r : Nat} {x : Nat × Mode × List Srt}
    (h : relOf F r = some x) : Fact.rel r x.1 x.2.1 x.2.2 ∈ F := by
  have hm := uniq?_mem h
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
  cases f with
  | rel r' p m s =>
    simp only at he; split at he
    · cases he; rename_i e; subst e; exact hf
    · cases he
  | _ => simp at he

theorem relOf_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {r p : Nat} {m : Mode} {s : List Srt} :
    relOf F r = some (p, m, s) ↔ Fact.rel r p m s ∈ F := by
  refine ⟨fun h => relOf_mem h, fun h => ?_⟩
  apply uniq?_of_unique
  · exact List.mem_filterMap.2 ⟨_, h, by simp⟩
  · intro y hy
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hy
    cases f with
    | rel r' p' m' s' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e
        have := hU _ hf _ h r' rfl rfl
        cases this; rfl
      · cases he
    | _ => simp at he

theorem relOf_none {F : List (Fact Fm Qm)} (hU : Uniq F) {r : Nat} :
    relOf F r = none ↔ ∀ p m s, Fact.rel r p m s ∉ F := by
  constructor
  · intro h p m s hm; rw [(relOf_iff hU).2 hm] at h; cases h
  · intro h
    cases e : relOf F r with
    | none => rfl
    | some x => exact absurd (relOf_mem e) (h _ _ _)

theorem opOf_mem {F : List (Fact Fm Qm)} {o : Nat} {x : Nat × Code Fm Qm}
    (h : opOf F o = some x) : Fact.op o x.1 x.2 ∈ F := by
  have hm := uniq?_mem h
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
  cases f with
  | op o' p c =>
    simp only at he; split at he
    · cases he; rename_i e; subst e; exact hf
    · cases he
  | _ => simp at he

theorem opOf_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {o p : Nat} {c : Code Fm Qm} :
    opOf F o = some (p, c) ↔ Fact.op o p c ∈ F := by
  refine ⟨fun h => opOf_mem h, fun h => ?_⟩
  apply uniq?_of_unique
  · exact List.mem_filterMap.2 ⟨_, h, by simp⟩
  · intro y hy
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hy
    cases f with
    | op o' p' c' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e
        have := hU _ hf _ h o' rfl rfl
        cases this; rfl
      · cases he
    | _ => simp at he

theorem guardOf_mem {F : List (Fact Fm Qm)} {c : Nat} {x : Nat × Nat × Fm}
    (h : guardOf F c = some x) : Fact.guard c x.1 x.2.1 x.2.2 ∈ F := by
  have hm := uniq?_mem h
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
  cases f with
  | guard c' p g κ =>
    simp only at he; split at he
    · cases he; rename_i e; subst e; exact hf
    · cases he
  | _ => simp at he

theorem guardOf_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {c q g : Nat} {κ : Fm} :
    guardOf F c = some (q, g, κ) ↔ Fact.guard c q g κ ∈ F := by
  refine ⟨fun h => guardOf_mem h, fun h => ?_⟩
  apply uniq?_of_unique
  · exact List.mem_filterMap.2 ⟨_, h, by simp⟩
  · intro y hy
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hy
    cases f with
    | guard c' q' g' κ' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e
        have := hU _ hf _ h c' rfl rfl
        cases this; rfl
      · cases he
    | _ => simp at he

theorem grantOf_mem {F : List (Fact Fm Qm)} {g : Nat} {x : GrantP}
    (h : grantOf F g = some x) : Fact.grant g x.a x.b x.H x.kind x.b0 x.b1 x.rev ∈ F := by
  have hm := uniq?_mem h
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hm
  cases f with
  | grant g' a b H k b0 b1 rev =>
    simp only at he; split at he
    · cases he; rename_i e; subst e; exact hf
    · cases he
  | _ => simp at he

theorem grantOf_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {g a b : Nat} {H : List Nat} {k : Kind}
    {b0 b1 : Nat} {rev : Bool} :
    grantOf F g = some ⟨a, b, H, k, b0, b1, rev⟩ ↔ Fact.grant g a b H k b0 b1 rev ∈ F := by
  refine ⟨fun h => grantOf_mem h, fun h => ?_⟩
  apply uniq?_of_unique
  · exact List.mem_filterMap.2 ⟨_, h, by simp⟩
  · intro y hy
    obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 hy
    cases f with
    | grant g' a' b' H' k' b0' b1' rev' =>
      simp only at he; split at he
      · cases he; rename_i e; subst e
        have := hU _ hf _ h g' rfl rfl
        cases this; rfl
      · cases he
    | _ => simp at he

theorem grantOf_some_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {g : Nat} {x : GrantP} :
    grantOf F g = some x ↔ Fact.grant g x.a x.b x.H x.kind x.b0 x.b1 x.rev ∈ F := by
  cases x; exact grantOf_iff hU

theorem owns_mem {F : List (Fact Fm Qm)} {p r : Nat} (h : owns F p r = true) :
    ∃ m s, Fact.rel r p m s ∈ F := by
  unfold owns at h
  split at h
  · rename_i x hx
    simp only [decide_eq_true_eq] at h; subst h
    exact ⟨_, _, relOf_mem hx⟩
  · cases h

theorem owns_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {p r : Nat} :
    owns F p r = true ↔ ∃ m s, Fact.rel r p m s ∈ F := by
  refine ⟨owns_mem, fun ⟨m, s, h⟩ => ?_⟩
  unfold owns; rw [(relOf_iff hU).2 h]; simp

theorem hasMode_mem {F : List (Fact Fm Qm)} {r : Nat} {m : Mode} (h : hasMode F r m = true) :
    ∃ p s, Fact.rel r p m s ∈ F := by
  unfold hasMode at h
  split at h
  · rename_i x hx
    simp only [decide_eq_true_eq] at h; subst h
    exact ⟨_, _, relOf_mem hx⟩
  · cases h

theorem hasMode_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {r : Nat} {m : Mode} :
    hasMode F r m = true ↔ ∃ p s, Fact.rel r p m s ∈ F := by
  refine ⟨hasMode_mem, fun ⟨p, s, h⟩ => ?_⟩
  unfold hasMode; rw [(relOf_iff hU).2 h]; simp

theorem registered_mem {F : List (Fact Fm Qm)} {r : Nat} (h : registered F r = true) :
    ∃ p m s, Fact.rel r p m s ∈ F := by
  unfold registered at h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  exact ⟨_, _, _, relOf_mem hx⟩

theorem registered_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {r : Nat} :
    registered F r = true ↔ ∃ p m s, Fact.rel r p m s ∈ F := by
  refine ⟨registered_mem, fun ⟨p, m, s, h⟩ => ?_⟩
  unfold registered; rw [(relOf_iff hU).2 h]; rfl

theorem sortsOf_mem {F : List (Fact Fm Qm)} {r : Nat} {s : List Srt} (h : sortsOf F r = some s) :
    ∃ p m, Fact.rel r p m s ∈ F := by
  unfold sortsOf at h
  cases hx : relOf F r with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨_, _, relOf_mem hx⟩

theorem findOp_mem {F : List (Fact Fm Qm)} {o : Nat} {code : Code Fm Qm}
    (h : findOp F o = some code) : ∃ q, Fact.op o q code ∈ F := by
  unfold findOp at h
  cases hx : opOf F o with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨_, opOf_mem hx⟩

theorem findOp_iff {F : List (Fact Fm Qm)} (hU : Uniq F) {o : Nat} {code : Code Fm Qm} :
    findOp F o = some code ↔ ∃ q, Fact.op o q code ∈ F := by
  refine ⟨findOp_mem, fun ⟨q, h⟩ => ?_⟩
  unfold findOp; rw [(opOf_iff hU).2 h]; rfl

theorem mem_live {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {i : Nat} :
    i ∈ live L F ↔ ∃ f ∈ F, i ∈ Fact.idents L f := by
  simp [live, List.mem_flatMap]

theorem vals_sub_idents {L : Logic Fm Qm} {f : Fact Fm Qm} {i : Nat} (h : i ∈ f.vals) :
    i ∈ Fact.idents L f := by
  cases f with
  | user hh vs => exact List.mem_cons_of_mem _ h
  | _ => simp [Fact.vals] at h

theorem subj_mem_idents {L : Logic Fm Qm} {f : Fact Fm Qm} {i : Nat} (h : f.subj = some i) :
    i ∈ Fact.idents L f := by
  cases f <;> simp [Fact.subj] at h <;> subst h <;> simp [Fact.idents]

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

/-- FS-8 core invariants (all but the step properties). -/
structure Good (L : Logic Fm Qm) (F : List (Fact Fm Qm)) (alloc : List Nat) : Prop where
  gen : ∀ i ∈ genesisIds, i ∈ alloc
  /-- every object Ident is allocated and not genesis (Inv-META: "Every registered
  head is in `Alloc`"; no principal owns a meta head) -/
  subjA : ∀ f ∈ F, ∀ i, f.subj = some i → i ∈ alloc ∧ i ∉ genesisIds
  /-- Inv-UNIQ -/
  uniq : Uniq F
  sealR : ∀ r o, Fact.seal r o ∈ F → ∃ q m s, Fact.rel r q m s ∈ F
  userR : ∀ f ∈ F, f.isUser = true → ∃ q m s, Fact.rel f.head q m s ∈ F
  opM : ∀ o q code, Fact.op o q code ∈ F → ∀ h ∈ code.W ++ code.Rd, isMetaHead h = false
  opR : ∀ o q code, Fact.op o q code ∈ F → ∀ h ∈ code.Rd, ∃ q m s, Fact.rel h q m s ∈ F
  /-- FS-5.2(5) persists: output sorts of every `D_h`/`I_h` equal `sorts(h)` -/
  opS : ∀ o q code, Fact.op o q code ∈ F → ∀ e ∈ code.Dl ++ code.In,
    ∃ q m s, Fact.rel e.1 q m s ∈ F ∧ L.outSorts code.Asig e.2 = some s
  guardM : ∀ c q g code, Fact.guard c q g code ∈ F → ∀ h ∈ scope L code, isMetaHead h = false
  /-- **Inv-CONSENT** (MC-T8′(a)): "if `g = self`, then `q` owns every head in
  `scope(c)`; otherwise `GRANT[g] = GRANT(g, a, q, H, …)` is defined and
  `scope(c) ⊆ H`". -/
  consent : ∀ c q g code, Fact.guard c q g code ∈ F →
    (g = SELF ∧ ∀ h ∈ scope L code, ∃ m s, Fact.rel h q m s ∈ F) ∨
    (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ F ∧ ∀ h ∈ scope L code, h ∈ H)
  liveA : ∀ i ∈ live L F, i ∈ alloc
  /-- **Inv-ENT** (state form) -/
  ent : ∀ f ∈ F, f.isUser = true → ∀ v ∈ f.vals,
    (∃ q m s, Fact.rel v q m s ∈ F) ∨ (v ∉ genesisIds ∧ ∀ f' ∈ F, f'.subj ≠ some v)
  /-- **Inv-GPG** (C-4.3): "For every `g ≠ self`, at most one fact of the form
  `GUARD(·, ·, g, ·)` is in `F`". -/
  gpg : ∀ c q g κ c' q' κ', Fact.guard c q g κ ∈ F → Fact.guard c' q' g κ' ∈ F → g ≠ SELF →
    c = c' ∧ q = q' ∧ κ = κ'

theorem good_genesis (L : Logic Fm Qm) : Good L ([] : List (Fact Fm Qm)) genesisIds where
  gen := fun i hi => hi
  subjA := by simp
  uniq := by simp [Uniq]
  sealR := by simp
  userR := by simp
  opM := by simp
  opR := by simp
  opS := by simp
  guardM := by simp
  consent := by simp
  liveA := by simp [live]
  ent := by simp
  gpg := by simp

theorem not_meta_of_not_gen {h : Nat} (hg : h ∉ genesisIds) : isMetaHead h = false := by
  simp only [isMetaHead, decide_eq_false_iff_not]
  intro hl
  apply hg
  simp only [genesisIds, List.mem_cons, List.not_mem_nil]
  omega

/-! ### Appending facts -/

theorem good_append {L : Logic Fm Qm} {F new : List (Fact Fm Qm)} {alloc zs : List Nat}
    (hG : Good L F alloc) (hz : ∀ z ∈ zs, z ∉ alloc)
    (nS : ∀ f ∈ new, ∀ i, f.subj = some i → i ∈ zs)
    (nU : Uniq new)
    (n2 : ∀ r o, Fact.seal r o ∈ new → ∃ q m s, Fact.rel r q m s ∈ F)
    (n3 : ∀ f ∈ new, f.isUser = false)
    (n4 : ∀ o q code, Fact.op o q code ∈ new →
      (∀ h ∈ code.W ++ code.Rd, isMetaHead h = false) ∧
      (∀ h ∈ code.Rd, ∃ q m s, Fact.rel h q m s ∈ F) ∧
      (∀ e ∈ code.Dl ++ code.In, ∃ q m s, Fact.rel e.1 q m s ∈ F ∧ L.outSorts code.Asig e.2 = some s))
    (n5 : ∀ c q g code, Fact.guard c q g code ∈ new →
      (∀ h ∈ scope L code, isMetaHead h = false) ∧
      ((g = SELF ∧ ∀ h ∈ scope L code, ∃ m s, Fact.rel h q m s ∈ F) ∨
       (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ F ∧ ∀ h ∈ scope L code, h ∈ H)))
    (n7 : ∀ f ∈ new, ∀ i ∈ Fact.idents L f, i ∈ alloc ++ zs)
    (n8 : ∀ c q g κ, Fact.guard c q g κ ∈ new → g ≠ SELF →
      (∀ c' q' κ', Fact.guard c' q' g κ' ∉ F) ∧
      ∀ c' q' κ', Fact.guard c' q' g κ' ∈ new → c = c' ∧ q = q' ∧ κ = κ') :
    Good L (F ++ new) (alloc ++ zs) := by
  have sub : ∀ f ∈ F, f ∈ F ++ new := fun _ h => List.mem_append_left _ h
  have zsNG : ∀ z ∈ zs, z ∉ genesisIds := fun z hz' hg => hz z hz' (hG.gen z hg)
  refine ⟨?gen, ?subjA, ?uniq, ?sealR, ?userR, ?opM, ?opR, ?opS, ?guardM, ?consent, ?liveA, ?ent, ?gpg⟩
  case gpg =>
    intro c q g κ c' q' κ' h1 h2 hg
    rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
    · exact hG.gpg c q g κ c' q' κ' h1 h2 hg
    · exact absurd h1 ((n8 c' q' g κ' h2 hg).1 c q κ)
    · exact absurd h2 ((n8 c q g κ h1 hg).1 c' q' κ')
    · exact (n8 c q g κ h1 hg).2 c' q' κ' h2
  case gen => intro i hi; exact List.mem_append_left _ (hG.gen i hi)
  case subjA =>
    intro f hf i hi
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨h1, h2⟩ := hG.subjA f hf i hi; exact ⟨List.mem_append_left _ h1, h2⟩
    · have := nS f hf i hi; exact ⟨List.mem_append_right _ this, zsNG i this⟩
  case uniq =>
    intro f hf f' hf' i h1 h2
    rcases List.mem_append.1 hf with hf | hf <;> rcases List.mem_append.1 hf' with hf' | hf'
    · exact hG.uniq f hf f' hf' i h1 h2
    · exact absurd (hG.subjA f hf i h1).1 (hz i (nS f' hf' i h2))
    · exact absurd (hG.subjA f' hf' i h2).1 (hz i (nS f hf i h1))
    · exact nU f hf f' hf' i h1 h2
  case sealR =>
    intro r o hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h⟩ := hG.sealR r o hm; exact ⟨q, m, s, sub _ h⟩
    · obtain ⟨q, m, s, h⟩ := n2 r o hm; exact ⟨q, m, s, sub _ h⟩
  case userR =>
    intro f hf hu
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨q, m, s, h⟩ := hG.userR f hf hu; exact ⟨q, m, s, sub _ h⟩
    · rw [n3 f hf] at hu; cases hu
  case opM =>
    intro o q code hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hG.opM o q code hm
    · exact (n4 o q code hm).1
  case opR =>
    intro o q code hm h hh
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h⟩ := hG.opR o q code hm h hh; exact ⟨q, m, s, sub _ h⟩
    · obtain ⟨q, m, s, h⟩ := (n4 o q code hm).2.1 h hh; exact ⟨q, m, s, sub _ h⟩
  case opS =>
    intro o q code hm e he
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, m, s, h, h2⟩ := hG.opS o q code hm e he; exact ⟨q, m, s, sub _ h, h2⟩
    · obtain ⟨q, m, s, h, h2⟩ := (n4 o q code hm).2.2 e he; exact ⟨q, m, s, sub _ h, h2⟩
  case guardM =>
    intro c q g code hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hG.guardM c q g code hm
    · exact (n5 c q g code hm).1
  case consent =>
    intro c q g code hm
    have lift : ((g = SELF ∧ ∀ h ∈ scope L code, ∃ m s, Fact.rel h q m s ∈ F) ∨
        (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ F ∧ ∀ h ∈ scope L code, h ∈ H)) →
        ((g = SELF ∧ ∀ h ∈ scope L code, ∃ m s, Fact.rel h q m s ∈ F ++ new) ∨
        (g ≠ SELF ∧ ∃ a H k b0 b1 rev, Fact.grant g a q H k b0 b1 rev ∈ F ++ new ∧
          ∀ h ∈ scope L code, h ∈ H)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩)
      · exact Or.inl ⟨h1, fun h hh => let ⟨m, s, e⟩ := h2 h hh; ⟨m, s, sub _ e⟩⟩
      · exact Or.inr ⟨h1, a, H, k, b0, b1, rev, sub _ h2, h3⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact lift (hG.consent c q g code hm)
    · exact lift (n5 c q g code hm).2
  case liveA =>
    intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    rcases List.mem_append.1 hf with hf | hf
    · exact List.mem_append_left _ (hG.liveA i (mem_live.2 ⟨f, hf, hi⟩))
    · exact n7 f hf i hi
  case ent =>
    intro f hf hu v hv
    rcases List.mem_append.1 hf with hf | hf
    · have hva : v ∈ alloc := hG.liveA v (mem_live.2 ⟨f, hf, vals_sub_idents hv⟩)
      rcases hG.ent f hf hu v hv with ⟨q, m, s, h⟩ | ⟨hg, ho⟩
      · exact Or.inl ⟨q, m, s, sub _ h⟩
      · refine Or.inr ⟨hg, fun f' hf' he => ?_⟩
        rcases List.mem_append.1 hf' with hf' | hf'
        · exact ho f' hf' he
        · exact hz v (nS f' hf' v he) hva
    · rw [n3 f hf] at hu; cases hu

/-! ### Filtering facts -/

theorem good_filter {L : Logic Fm Qm} {F : List (Fact Fm Qm)} {alloc : List Nat}
    {keep : Fact Fm Qm → Bool} (hG : Good L F alloc)
    (krel : ∀ r q m s, keep (.rel r q m s) = true)
    (kgrant : ∀ c q g code a b H k b0 b1 rev, keep (.guard c q g code) = true →
      Fact.grant g a b H k b0 b1 rev ∈ F → keep (.grant g a b H k b0 b1 rev) = true) :
    Good L (F.filter keep) alloc := by
  have memF : ∀ f, f ∈ F.filter keep ↔ f ∈ F ∧ keep f = true := fun f => List.mem_filter
  have sub : ∀ f, f ∈ F.filter keep → f ∈ F := fun f h => ((memF f).1 h).1
  have relE : ∀ r q m s, Fact.rel r q m s ∈ F.filter keep ↔ Fact.rel r q m s ∈ F := by
    intro r q m s; rw [memF]; exact ⟨fun h => h.1, fun h => ⟨h, krel r q m s⟩⟩
  refine ⟨hG.gen, ?_, hG.uniq.of_sub sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun c q g κ c' q' κ' h1 h2 hg => hG.gpg c q g κ c' q' κ' (sub _ h1) (sub _ h2) hg⟩
  · intro f hf i hi; exact hG.subjA f (sub _ hf) i hi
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
  · intro o q code hm e he
    obtain ⟨q, m, s, h, h2⟩ := hG.opS o q code (sub _ hm) e he
    exact ⟨q, m, s, (relE _ _ _ _).2 h, h2⟩
  · intro c q g code hm; exact hG.guardM c q g code (sub _ hm)
  · intro c q g code hm
    obtain ⟨hm, hk⟩ := (memF _).1 hm
    rcases hG.consent c q g code hm with ⟨h1, h2⟩ | ⟨h1, a, H, k, b0, b1, rev, h2, h3⟩
    · exact Or.inl ⟨h1, fun h hh => let ⟨m, s, e⟩ := h2 h hh; ⟨m, s, (relE _ _ _ _).2 e⟩⟩
    · exact Or.inr ⟨h1, a, H, k, b0, b1, rev,
        (memF _).2 ⟨h2, kgrant c q g code a q H k b0 b1 rev hk h2⟩, h3⟩
  · intro i hi
    obtain ⟨f, hf, hi⟩ := mem_live.1 hi
    exact hG.liveA i (mem_live.2 ⟨f, sub _ hf, hi⟩)
  · intro f hf hu v hv
    rcases hG.ent f (sub _ hf) hu v hv with ⟨q, m, s, h⟩ | ⟨hg, ho⟩
    · exact Or.inl ⟨q, m, s, (relE _ _ _ _).2 h⟩
    · exact Or.inr ⟨hg, fun f' hf' => ho f' (sub _ hf')⟩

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

end Quintessence.C43
