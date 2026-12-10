import Quintessence.C3.Identity

/-!
# C-3 composition: scoping, installation check, Π0, removal, brick, freeze

Status: **Machine-checked theorems** (generic in the logic and programs) plus
**machine-checked counterexamples** (concrete instances, by `decide`).

Clauses (quoted from C-3):
* §2.3: "A constraint is evaluated on a commit iff the commit's delta touches
  `scope(c)`, or the commit installs `c`."
* §2.3 Installation (i), (ii) (quoted in `Core.lean`).
* §2.3 Consequences: "**No constraint can block its own removal.** A removal
  commit touches only meta heads. No user constraint can name them, because `⊥`
  grants no veto. So only Π0 decides removals." / "**No store-wide brick.** A
  constraint blocks only commits that touch its scope, and every head in its
  scope has an owner who consented." / "R1-X8's literal instance is blocked at
  installation."
* §2.3: "What remains is a *consented freeze*".
* §5: "**Inductiveness [IA].** Every state constraint holds in every reachable
  state after its installation. It holds at installation by (ii), and is
  preserved by step 5 or by the frame property." (LT3-3)
* §5: "**Sovereignty [IA].** The owner of V can always remove every constraint
  that names V and was installed under a revocable veto, in one Π0-checked
  commit that no user constraint can block." (LT3-2)
* §6: "no party without K's veto grant can make any `P_K` invocation fail".

Results:
* `MetaInv_reachable`: no user constraint ever names a meta head; no one owns a
  meta head.
* `removal_admitted` (generic, every state satisfying `MetaInv`): an installer's
  removal of its own constraints is always admitted. **Confirmed.**
* `no_store_wide_brick` + `fresh_head_unconstrained`: in every reachable state
  any principal can register a fresh head, and no installed constraint names
  it. So R1-T1's store-wide brick cannot occur. **Confirmed.**
* `violation_scoped`, `install_requires_consent`: a rejection by a constraint
  needs the commit to touch its scope; installation needs ownership or a veto
  grant on every scope head. **Confirmed.**
* `IndInv_reachable` (LT3-3) **under the hypothesis that constraints are local**
  (their truth depends only on facts whose heads are in their scope);
  `jointly_unsat_never_installed` then blocks R1-X8's literal instance in every
  reachable state. **Confirmed, conditionally.**
* `domain_dependence_breaks_frame`: if `L` quantifies over the active domain (as
  FO/FPC over a finite structure does), a third party *without* any veto grant
  falsifies an installed state constraint by a commit outside its scope, and
  then makes the owner's next invocation fail. This **refutes LT3-3, Th-K and
  the §6 guarantee as stated**: C-3 must restrict `L`'s constraints to
  scope-local (domain-independent, relativised) formulas. **Under-specified.**
* `R1_T1_replay`: the R1-T1 pair is rejected at installation (both orders, and
  together). `consented_freeze`: a consented freeze exists, is confined to the
  owner's head, and is removable by the owner in one commit.
* `orphaned_veto`: if the owner revokes the veto grant *before* removing the
  grantee's constraint, the constraint can no longer be removed by the owner
  and keeps vetoing the owner's commits. This **refutes §5 Sovereignty as
  stated** (it holds only if removal precedes, or accompanies, revocation).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C3

variable {P G : Type} [DecidableEq P] [DecidableEq G]

/-! ## Helper lemmas -/

theorem firstViolation_eq_none_of {L : Lang P G} {F : List (Fact P G)} {ctx Δ}
    (h : ∀ c q, Fact.guard c q ∈ F → touches L c Δ = false) :
    firstViolation L F ctx Δ = none := by
  unfold firstViolation
  rw [List.findSome?_eq_none_iff]
  intro f hf
  cases f with
  | guard c q => simp [h c q hf]
  | _ => rfl

theorem firstViolation_some {L : Lang P G} {F : List (Fact P G)} {ctx Δ} {c : G}
    (h : firstViolation L F ctx Δ = some c) :
    ∃ q, Fact.guard c q ∈ F ∧ touches L c Δ = true ∧ L.holds c ctx = false := by
  unfold firstViolation at h
  obtain ⟨f, hf, hfc⟩ := List.exists_of_findSome?_eq_some h
  cases f with
  | guard c' q =>
    simp only at hfc
    split at hfc
    · rename_i hc
      cases hfc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨q, hf, hc.1, hc.2⟩
    · cases hfc
  | _ => cases hfc

theorem granted_owner {F : List (Fact P G)} {k : Right} {p h : Nat}
    (hg : granted F k p h = true) : ∃ o, Fact.rel h o ∈ F := by
  unfold granted at hg
  rw [List.any_eq_true] at hg
  obtain ⟨f, _, hm⟩ := hg
  cases f with
  | grant o g r k' rev =>
    simp only [Bool.and_eq_true] at hm
    exact ⟨o, by simpa [owns] using hm.2⟩
  | _ => cases hm

theorem le_foldr_max : ∀ (l : List Nat) x, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max ys x h) (Nat.le_max_right _ _)

/-- A fresh identity: one more than the largest allocated. -/
def freshId (alloc : List Nat) : Nat := alloc.foldr max 0 + 1

theorem freshId_not_mem (alloc : List Nat) : freshId alloc ∉ alloc := by
  intro h
  have := le_foldr_max alloc _ h
  simp [freshId] at this; omega

/-! ## The meta invariant -/

/-- Invariant: meta heads are allocated; every owned head is allocated and
non-meta; every installed constraint names only allocated non-meta heads. -/
structure MetaInv (C : Core P G) (σ : State P G) : Prop where
  metaAlloc : ∀ h, h < 5 → h ∈ σ.alloc
  rel : ∀ r q, Fact.rel r q ∈ σ.F → r ∈ σ.alloc ∧ isMeta r = false
  guard : ∀ c q, Fact.guard c q ∈ σ.F → ∀ h ∈ C.L.scope c, h ∈ σ.alloc ∧ isMeta h = false

theorem MetaInv_genesis (C : Core P G) : MetaInv C (genesis : State P G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    simp only [genesis, REL, OP, GUARD, GRANT, NAME, List.mem_cons, List.mem_nil_iff]
    omega
  · intro r q h; simp [genesis] at h
  · intro c q h; simp [genesis] at h

theorem Step.metaInv {C : Core P G} {σ σ' : State P G} (hs : Step C σ σ')
    (hI : MetaInv C σ) : MetaInv C σ' := by
  cases hs with
  | inv p o args w zs h =>
    obtain ⟨_, _, del, ins, _, hw, _, _, rfl⟩ := invoke_ok h
    refine ⟨fun h hh => List.mem_append_left _ (hI.metaAlloc h hh), ?_, ?_⟩
    · intro r q hm
      rcases mem_applyΔ.mp hm with ⟨hm, _⟩ | hm
      · have := hI.rel r q hm; exact ⟨List.mem_append_left _ this.1, this.2⟩
      · have := (hw _ (List.mem_append_right _ hm)).2
        simp [Fact.head, isMeta, REL] at this
    · intro c q hm h hh
      rcases mem_applyΔ.mp hm with ⟨hm, _⟩ | hm
      · have := hI.guard c q hm h hh; exact ⟨List.mem_append_left _ this.1, this.2⟩
      · have := (hw _ (List.mem_append_right _ hm)).2
        simp [Fact.head, isMeta, GUARD] at this
  | mc p del ins zs h =>
    obtain ⟨_, ⟨_, hz⟩, hins, _, _, _, _, rfl⟩ := metaCommit_ok h
    have hrel : ∀ r q, Fact.rel r q ∈ applyΔ σ.F del ins →
        r ∈ σ.alloc ++ zs ∧ isMeta r = false := by
      intro r q hm
      rcases mem_applyΔ.mp hm with ⟨hm, _⟩ | hm
      · have := hI.rel r q hm; exact ⟨List.mem_append_left _ this.1, this.2⟩
      · have hk := hins _ hm
        simp only [insOK, Bool.and_eq_true, decide_eq_true_eq] at hk
        refine ⟨List.mem_append_right _ hk.2, ?_⟩
        have hnot := hz r hk.2
        simp only [isMeta, decide_eq_false_iff_not]
        intro hlt; exact hnot (hI.metaAlloc r hlt)
    refine ⟨fun h hh => List.mem_append_left _ (hI.metaAlloc h hh), hrel, ?_⟩
    intro c q hm h hh
    rcases mem_applyΔ.mp hm with ⟨hm, _⟩ | hm
    · have := hI.guard c q hm h hh; exact ⟨List.mem_append_left _ this.1, this.2⟩
    · have hk := hins _ hm
      simp only [insOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hk
      obtain ⟨hnm, ho⟩ := hk.2 h hh
      refine ⟨?_, hnm⟩
      rcases ho with ho | ho
      · exact (hrel h p (by simpa [owns] using ho)).1
      · obtain ⟨o, ho⟩ := granted_owner ho
        exact (hrel h o ho).1

theorem Steps.metaInv {C : Core P G} {σ σ' : State P G} (hs : Steps C σ σ')
    (hI : MetaInv C σ) : MetaInv C σ' := by
  induction hs with
  | refl => exact hI
  | tail _ h ih => exact h.metaInv ih

theorem MetaInv_reachable {C : Core P G} {σ : State P G} (h : Reachable C σ) :
    MetaInv C σ :=
  h.metaInv (MetaInv_genesis C)

/-- No installed constraint is ever evaluated on a commit that touches only meta
heads. -/
theorem meta_untouched {C : Core P G} {σ : State P G} (hI : MetaInv C σ)
    (Δ : List (Fact P G)) (hΔ : ∀ f ∈ Δ, isMeta f.head = true) :
    ∀ c q, Fact.guard c q ∈ σ.F → touches C.L c Δ = false := by
  intro c q hm
  unfold touches
  rw [Bool.eq_false_iff]
  intro ht
  rw [List.any_eq_true] at ht
  obtain ⟨f, hf, hfs⟩ := ht
  have h1 := (hI.guard c q hm f.head (by simpa using hfs)).2
  rw [hΔ f hf] at h1; cases h1

/-! ## LT3-2: removal is never blocked; no store-wide brick -/

/-- **Theorem (no constraint can block its own removal).** In every state
satisfying `MetaInv` (in particular every reachable state), whatever the logic,
the programs and the installed constraints (even jointly unsatisfiable ones),
principal `p`'s commit deleting any list of `GUARD` facts installed by `p` is
admitted. -/
theorem removal_admitted (C : Core P G) {σ : State P G} (hI : MetaInv C σ) (p : Nat)
    (gs : List G) :
    metaCommit C σ p (gs.map fun c => (Fact.guard c p : Fact P G)) [] [] =
      .ok ⟨applyΔ σ.F (gs.map fun c => (Fact.guard c p : Fact P G)) [], σ.alloc ++ []⟩ := by
  have hmeta : ∀ f ∈ (gs.map fun c => (Fact.guard c p : Fact P G)) ++ [], isMeta f.head = true := by
    intro f hf
    simp only [List.append_nil, List.mem_map] at hf
    obtain ⟨c, _, rfl⟩ := hf
    rfl
  have hv := firstViolation_eq_none_of (L := C.L) (F := σ.F)
    (ctx := ⟨σ.F, applyΔ σ.F (gs.map fun c => (Fact.guard c p : Fact P G)) [],
      gs.map fun c => (Fact.guard c p : Fact P G), [], p, none⟩)
    (meta_untouched hI _ hmeta)
  unfold metaCommit
  have h1 : ((gs.map fun c => (Fact.guard c p : Fact P G)) ++ []).all (fun f => isMeta f.head) = true :=
    List.all_eq_true.mpr hmeta
  have h3 : ((gs.map fun c => (Fact.guard c p : Fact P G)).all (delOK C σ.F p)) = true := by
    rw [List.all_eq_true]
    intro f hf
    simp only [List.mem_map] at hf
    obtain ⟨c, _, rfl⟩ := hf
    simp [delOK]
  simp only [h1, h3, hv, Bool.not_true, Bool.false_eq_true, ite_false, freshB,
    List.all_nil, Bool.true_and, Bool.and_true, List.length_nil, decide_true,
    List.nodup_nil, noForgeOK, Bool.not_true, Bool.and_false, firstInstallFail,
    List.findSome?_nil]

/-- **Theorem (no store-wide brick).** In every state satisfying `MetaInv`, every
principal can register a fresh head (an admitted, state-changing commit). -/
theorem no_store_wide_brick (C : Core P G) {σ : State P G} (hI : MetaInv C σ) (p : Nat) :
    ∃ σ', Step C σ σ' ∧ σ' ≠ σ := by
  let z := freshId σ.alloc
  have hz : z ∉ σ.alloc := freshId_not_mem σ.alloc
  have hv := firstViolation_eq_none_of (L := C.L) (F := σ.F)
    (ctx := ⟨σ.F, applyΔ σ.F [] [.rel z p], [], [.rel z p], p, none⟩)
    (Δ := [] ++ [Fact.rel z p]) (meta_untouched hI _ (by intro f hf; simp at hf; subst hf; rfl))
  have hok : metaCommit C σ p [] [.rel z p] [z] = .ok ⟨applyΔ σ.F [] [.rel z p], σ.alloc ++ [z]⟩ := by
    unfold metaCommit
    simp only [List.nil_append, List.all_cons, List.all_nil, Bool.and_true, freshB,
      List.length_cons, List.length_nil, decide_true, Bool.true_and, insOK,
      List.mem_singleton, List.all_nil, delOK, noForgeOK, Fact.idents, List.mem_append]
    simp only [List.nil_append] at hv
    simp [hz, isMeta, Fact.head, REL, hv, firstInstallFail, List.nodup_cons]
  refine ⟨_, .mc _ _ _ _ hok, ?_⟩
  intro he
  have : Fact.rel z p ∈ σ.F := by
    rw [← he]; exact mem_applyΔ.mpr (Or.inr (by simp))
  exact hz (hI.rel z p this).1

/-- **Theorem.** No installed constraint names a head that is not yet allocated;
in particular a freshly registered head is constrained by nothing already
installed. -/
theorem fresh_head_unconstrained {C : Core P G} {σ : State P G} (hI : MetaInv C σ)
    {z : Nat} (hz : z ∉ σ.alloc) : ∀ c q, Fact.guard c q ∈ σ.F → z ∉ C.L.scope c :=
  fun c q hm hs => hz (hI.guard c q hm z hs).1

/-! ## Scoping and consent -/

/-- **Theorem (scoped rejection).** An invocation rejected by `violation c` was
rejected by a constraint installed in the pre-state whose scope meets the heads
the program wrote. -/
theorem violation_scoped {C : Core P G} {σ : State P G} {p o args w zs} {c : G}
    (h : invoke C σ p o args w zs = .violation c) :
    ∃ q del ins, Fact.guard c q ∈ σ.F ∧ C.progs.run o σ.F args w zs = .ok del ins ∧
      touches C.L c (del ++ ins) = true := by
  unfold invoke at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  rename_i del ins hrun
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i c' hv
    cases h
    obtain ⟨q, hm, ht, _⟩ := firstViolation_some hv
    exact ⟨q, del, ins, hm, hrun, ht⟩
  · cases h

/-- **Theorem (installation needs consent).** An admitted commit that installs
`GUARD(c, q)` has `q` = the committing principal, and every head in `scope(c)` is
a non-meta head owned by `q` or on which an owner granted `q` a veto. -/
theorem install_requires_consent {C : Core P G} {σ σ' : State P G} {p del ins zs}
    (h : metaCommit C σ p del ins zs = .ok σ') {c : G} {q : Nat}
    (hc : Fact.guard c q ∈ ins) :
    q = p ∧ ∀ h ∈ C.L.scope c, isMeta h = false ∧
      (owns (applyΔ σ.F del ins) p h = true ∨ granted (applyΔ σ.F del ins) .veto p h = true) := by
  obtain ⟨_, _, hins, _⟩ := metaCommit_ok h
  have hk := hins _ hc
  simp only [insOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hk
  exact ⟨hk.1, hk.2⟩

/-! ## LT3-3: inductiveness, under locality -/

/-- A constraint is **local** (a state constraint whose truth depends only on the
post-state facts whose heads are in its scope). -/
def Local (L : Lang P G) (c : G) : Prop :=
  ∀ ctx ctx' : Ctx P G, (∀ f, f.head ∈ L.scope c → (f ∈ ctx.post ↔ f ∈ ctx'.post)) →
    L.holds c ctx = L.holds c ctx'

def idCtx (F : List (Fact P G)) (q : Nat) : Ctx P G := ⟨F, F, [], [], q, none⟩

/-- LT3-3's invariant: every installed local constraint holds now. -/
def IndInv (C : Core P G) (σ : State P G) : Prop :=
  ∀ c q, Fact.guard c q ∈ σ.F → Local C.L c → C.L.holds c (idCtx σ.F q) = true

theorem untouched_agree {L : Lang P G} {c : G} {F del ins : List (Fact P G)}
    (ht : touches L c (del ++ ins) = false) :
    ∀ f, f.head ∈ L.scope c → (f ∈ applyΔ F del ins ↔ f ∈ F) := by
  intro f hf
  unfold touches at ht
  rw [Bool.eq_false_iff] at ht
  have hn : ∀ g ∈ del ++ ins, g.head ∉ L.scope c := by
    intro g hg hs; exact ht (List.any_eq_true.mpr ⟨g, hg, by simpa using hs⟩)
  constructor
  · intro hm
    rcases mem_applyΔ.mp hm with ⟨hm, _⟩ | hm
    · exact hm
    · exact absurd hf (hn f (List.mem_append_right _ hm))
  · intro hm
    exact mem_applyΔ.mpr (Or.inl ⟨hm, fun hd => hn f (List.mem_append_left _ hd) hf⟩)

theorem Step.indInv {C : Core P G} {σ σ' : State P G} (hs : Step C σ σ')
    (hM : MetaInv C σ) (hI : IndInv C σ) : IndInv C σ' := by
  cases hs with
  | inv p o args w zs h =>
    obtain ⟨_, _, del, ins, _, hw, _, hc, rfl⟩ := invoke_ok h
    intro c q hm hl
    rcases mem_applyΔ.mp hm with ⟨hm, _⟩ | hm
    · cases ht : touches C.L c (del ++ ins)
      · rw [hl _ (idCtx σ.F q) (fun f hf => untouched_agree ht f hf)]
        exact hI c q hm hl
      · rw [← hl ⟨σ.F, applyΔ σ.F del ins, del, ins, p, some o⟩ (idCtx (applyΔ σ.F del ins) q)
          (fun _ _ => Iff.rfl)]
        exact hc c q hm ht
    · have := (hw _ (List.mem_append_right _ hm)).2
      simp [Fact.head, isMeta, GUARD] at this
  | mc p del ins zs h =>
    obtain ⟨hmeta, _, hins, _, _, _, hinst, rfl⟩ := metaCommit_ok h
    intro c q hm hl
    rcases mem_applyΔ.mp hm with ⟨hm, _⟩ | hm
    · have ht := meta_untouched hM _ hmeta c q hm
      rw [hl _ (idCtx σ.F q) (fun f hf => untouched_agree ht f hf)]
      exact hI c q hm hl
    · have hq : q = p := by
        have hk := hins _ hm
        simp only [insOK, Bool.and_eq_true, decide_eq_true_eq] at hk
        exact hk.1
      subst hq
      exact hinst c q hm

/-- **Theorem (LT3-3, conditional on locality).** In every reachable state, every
installed local constraint holds. -/
theorem IndInv_reachable {C : Core P G} {σ : State P G} (h : Reachable C σ) :
    MetaInv C σ ∧ IndInv C σ := by
  induction h with
  | refl => exact ⟨MetaInv_genesis C, fun c q hm => by simp [genesis] at hm⟩
  | tail _ hs ih => exact ⟨hs.metaInv ih.1, hs.indInv ih.1 ih.2⟩

/-- **Corollary (R1-X8 blocked, conditional on locality).** Two local constraints
that are jointly unsatisfiable are never both installed in a reachable state. -/
theorem jointly_unsat_never_installed {C : Core P G} {σ : State P G} (h : Reachable C σ)
    {c1 c2 : G} (hl1 : Local C.L c1) (hl2 : Local C.L c2)
    (hj : ∀ ctx, ¬ (C.L.holds c1 ctx = true ∧ C.L.holds c2 ctx = true)) {q1 q2 : Nat} :
    ¬ (Fact.guard c1 q1 ∈ σ.F ∧ Fact.guard c2 q2 ∈ σ.F) := by
  intro ⟨h1, h2⟩
  have hI := (IndInv_reachable h).2
  have a := hI c1 q1 h1 hl1
  have b := hI c2 q2 h2 hl2
  rw [hl2 (idCtx σ.F q2) (idCtx σ.F q1) (fun _ _ => Iff.rfl)] at b
  exact hj _ ⟨a, b⟩

/-! ## Concrete instances -/

namespace Inst

/-- Programs: `put r` inserts `r(args)`; `mint r` mints one identity `z` and
inserts `r(id z)`. -/
inductive CP where
  | put (r : Nat)
  | mint (r : Nat)
  deriving DecidableEq, Repr

/-- Constraints:
* `noPost r`: `← post r(…)`;
* `mustPost r a`: `← ¬ post r(atom a)`;
* `countLe r n`, `countGe r n`: `#r ≤ n`, `#r ≥ n`;
* `allIds r`: "every identity occurring as an argument in the state is an
  `r`-node", i.e. `∀x ∈ adom. r(x)` with active-domain quantification. -/
inductive CG where
  | noPost (r : Nat)
  | mustPost (r a : Nat)
  | countLe (r n : Nat)
  | countGe (r n : Nat)
  | allIds (r : Nat)
  deriving DecidableEq, Repr

def cnt (r : Nat) (F : List (Fact CP CG)) : Nat := (F.filter fun f => decide (f.head = r)).length

def holds : CG → Ctx CP CG → Bool
  | .noPost r, x => cnt r x.post == 0
  | .mustPost r a, x => decide (Fact.user r [.atom a] ∈ x.post)
  | .countLe r n, x => decide (cnt r x.post ≤ n)
  | .countGe r n, x => decide (n ≤ cnt r x.post)
  | .allIds r, x => x.post.all fun f => match f with
      | .user _ args => (args.filterMap Val.ident?).all fun i => decide (Fact.user r [.id i] ∈ x.post)
      | _ => true

def scope : CG → List Nat
  | .noPost r | .mustPost r _ | .countLe r _ | .countGe r _ | .allIds r => [r]

def progs : Progs CP CG where
  writes
    | .put r | .mint r => [r]
  bound _ := 4
  nmint
    | .put _, _, _, _ => 0
    | .mint _, _, _, _ => 1
  run
    | .put r, _, args, _, _ => .ok [] [.user r args]
    | .mint r, _, _, _, zs => .ok [] (zs.map fun z => .user r [.id z])

/-- The instance (forgery check on, to show the results do not depend on it). -/
def C : Core CP CG := ⟨⟨holds, scope⟩, progs, true⟩

/-! ### R1-T1 replayed -/

/-- Principal 1 registers head 5, installs `put 5` and `noPost 5`. -/
def σA : State CP CG := ⟨[.rel 5 1, .op (.put 5) 1, .guard (.noPost 5) 1], [0, 1, 2, 3, 4, 5]⟩

theorem stepA : metaCommit C genesis 1 [] [.rel 5 1, .op (.put 5) 1, .guard (.noPost 5) 1] [5]
    = .ok σA := by decide

/-- **R1-T1 replay.** (a) After `noPost 5`, installing `mustPost 5 5` is rejected
at installation; (b) installing both in one commit from genesis is rejected;
(c) installing `mustPost 5 5` first (with `5(5)` present) and then `noPost 5`
is rejected at the second installation; (d) the installed guard can be removed. -/
theorem R1_T1_replay :
    metaCommit C σA 1 [] [.guard (.mustPost 5 5) 1] [] = .violation (.mustPost 5 5) ∧
    metaCommit C genesis 1 [] [.rel 5 1, .guard (.noPost 5) 1, .guard (.mustPost 5 5) 1] [5]
      = .violation (.mustPost 5 5) ∧
    metaCommit C ⟨[.rel 5 1, .op (.put 5) 1, .user 5 [.atom 5], .guard (.mustPost 5 5) 1],
        [0, 1, 2, 3, 4, 5]⟩ 1 [] [.guard (.noPost 5) 1] [] = .violation (.noPost 5) ∧
    metaCommit C σA 1 [.guard (.noPost 5) 1] [] [] = .ok ⟨[.rel 5 1, .op (.put 5) 1], [0, 1, 2, 3, 4, 5]⟩ := by
  decide

/-! ### Consented freeze -/

/-- Head 5 holds one fact; owner 1 installs `#5 ≤ 1` and `#5 ≥ 1`. -/
def σF : State CP CG :=
  ⟨[.rel 5 1, .op (.put 5) 1, .user 5 [.atom 0], .guard (.countLe 5 1) 1, .guard (.countGe 5 1) 1],
    [0, 1, 2, 3, 4, 5]⟩

/-- **Consented freeze.** Both constraints install (each holds at installation),
after which every insertion into head 5 by any principal is rejected, while
commits on other heads (a fresh head 6 registered by principal 2) are admitted,
and the owner removes both constraints in one admitted commit. -/
theorem consented_freeze :
    metaCommit C ⟨[.rel 5 1, .op (.put 5) 1, .user 5 [.atom 0]], [0, 1, 2, 3, 4, 5]⟩ 1 []
      [.guard (.countLe 5 1) 1, .guard (.countGe 5 1) 1] [] = .ok σF ∧
    invoke C σF 1 (.put 5) [.atom 1] [] [] = .violation (.countLe 5 1) ∧
    invoke C σF 2 (.put 5) [.atom 1] [] [] = .violation (.countLe 5 1) ∧
    metaCommit C σF 2 [] [.rel 6 2, .op (.put 6) 2] [6] =
      .ok ⟨σF.F ++ [.rel 6 2, .op (.put 6) 2], [0, 1, 2, 3, 4, 5, 6]⟩ ∧
    invoke C ⟨σF.F ++ [.rel 6 2, .op (.put 6) 2], [0, 1, 2, 3, 4, 5, 6]⟩ 2 (.put 6) [.atom 1] [] []
      = .ok ⟨σF.F ++ [.rel 6 2, .op (.put 6) 2, .user 6 [.atom 1]], [0, 1, 2, 3, 4, 5, 6]⟩ ∧
    metaCommit C σF 1 [.guard (.countLe 5 1) 1, .guard (.countGe 5 1) 1] [] [] =
      .ok ⟨[.rel 5 1, .op (.put 5) 1, .user 5 [.atom 0]], [0, 1, 2, 3, 4, 5]⟩ := by
  decide

/-! ### Orphaned veto (refutes §5 Sovereignty as stated) -/

/-- Owner 1 of head 5 has granted principal 2 a *revocable* veto on 5; principal 2
has installed `noPost 5`. -/
def σV : State CP CG :=
  ⟨[.rel 5 1, .op (.put 5) 1, .grant 1 2 5 .veto true, .guard (.noPost 5) 2],
    [0, 1, 2, 3, 4, 5]⟩

/-- The same after the owner revoked (deleted) the grant. -/
def σV' : State CP CG := ⟨[.rel 5 1, .op (.put 5) 1, .guard (.noPost 5) 2], [0, 1, 2, 3, 4, 5]⟩

theorem σV_reachable : Reachable C σV := by
  have s1 : metaCommit C genesis 1 [] [.rel 5 1, .op (.put 5) 1, .grant 1 2 5 .veto true] [5] =
      .ok ⟨[.rel 5 1, .op (.put 5) 1, .grant 1 2 5 .veto true], [0, 1, 2, 3, 4, 5]⟩ := by decide
  have s2 : metaCommit C ⟨[.rel 5 1, .op (.put 5) 1, .grant 1 2 5 .veto true], [0, 1, 2, 3, 4, 5]⟩
      2 [] [.guard (.noPost 5) 2] [] = .ok σV := by decide
  exact .tail (.tail (.refl _) (.mc _ _ _ _ s1)) (.mc _ _ _ _ s2)

/-- **Orphaned veto.** (a) From σV the owner can remove the grantee's guard
(sovereignty holds while the grant exists), also together with revoking the
grant; (b) but if the owner first revokes the grant (an admitted commit), then
in the resulting reachable state σV' the owner's removal of the guard is
`unauthorized`, and the guard keeps rejecting the owner's own invocations on
head 5. Only the grantee can now remove it. -/
theorem orphaned_veto :
    metaCommit C σV 1 [.guard (.noPost 5) 2] [] [] =
      .ok ⟨[.rel 5 1, .op (.put 5) 1, .grant 1 2 5 .veto true], [0, 1, 2, 3, 4, 5]⟩ ∧
    metaCommit C σV 1 [.guard (.noPost 5) 2, .grant 1 2 5 .veto true] [] [] =
      .ok ⟨[.rel 5 1, .op (.put 5) 1], [0, 1, 2, 3, 4, 5]⟩ ∧
    metaCommit C σV 1 [.grant 1 2 5 .veto true] [] [] = .ok σV' ∧
    metaCommit C σV' 1 [.guard (.noPost 5) 2] [] [] = .unauthorized ∧
    invoke C σV' 1 (.put 5) [.atom 0] [] [] = .violation (.noPost 5) ∧
    metaCommit C σV' 2 [.guard (.noPost 5) 2] [] [] =
      .ok ⟨[.rel 5 1, .op (.put 5) 1], [0, 1, 2, 3, 4, 5]⟩ := by
  decide

theorem σV'_reachable : Reachable C σV' := by
  exact .tail σV_reachable (.mc _ _ _ _ (by decide :
    metaCommit C σV 1 [.grant 1 2 5 .veto true] [] [] = .ok σV'))

/-! ### Domain dependence (refutes LT3-3 / Th-K / §6 without locality) -/

/-- Owner 1 has head 5 with `put 5` and the constraint `allIds 5`; principal 2 has
head 6 with `mint 6`. No veto grants exist. -/
def σD : State CP CG :=
  ⟨[.rel 5 1, .op (.put 5) 1, .guard (.allIds 5) 1, .rel 6 2, .op (.mint 6) 2],
    [0, 1, 2, 3, 4, 5, 6]⟩

def σD' : State CP CG :=
  ⟨σD.F ++ [.user 6 [.id 7]], [0, 1, 2, 3, 4, 5, 6, 7]⟩

theorem σD_reachable : Reachable C σD := by
  have s1 : metaCommit C genesis 1 [] [.rel 5 1, .op (.put 5) 1, .guard (.allIds 5) 1] [5] =
      .ok ⟨[.rel 5 1, .op (.put 5) 1, .guard (.allIds 5) 1], [0, 1, 2, 3, 4, 5]⟩ := by decide
  have s2 : metaCommit C ⟨[.rel 5 1, .op (.put 5) 1, .guard (.allIds 5) 1], [0, 1, 2, 3, 4, 5]⟩
      2 [] [.rel 6 2, .op (.mint 6) 2] [6] = .ok σD := by decide
  exact .tail (.tail (.refl _) (.mc _ _ _ _ s1)) (.mc _ _ _ _ s2)

/-- **Theorem (domain dependence breaks the frame property).** In a reachable
state where owner 1's constraint `allIds 5` holds and no veto has been granted,
principal 2's invocation of its own program on its own head 6 is admitted (the
constraint is out of scope and not evaluated); afterwards the installed
constraint is false, and owner 1's next invocation on head 5 is rejected by it.
So: (i) LT3-3 fails for `allIds 5`; (ii) a party without a veto grant has made a
`P_K` invocation fail (§6, Th-K). `allIds` is not `Local`. -/
theorem domain_dependence_breaks_frame :
    Reachable C σD ∧
    holds (.allIds 5) (idCtx σD.F 1) = true ∧
    invoke C σD 2 (.mint 6) [] [] [7] = .ok σD' ∧
    holds (.allIds 5) (idCtx σD'.F 1) = false ∧
    invoke C σD 1 (.put 5) [.atom 3] [] [] = .ok ⟨σD.F ++ [.user 5 [.atom 3]], σD.alloc⟩ ∧
    invoke C σD' 1 (.put 5) [.atom 3] [] [] = .violation (.allIds 5) ∧
    ¬ Local C.L (.allIds 5) := by
  refine ⟨σD_reachable, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro hl
  have := hl (idCtx σD.F 1) (idCtx σD'.F 1) (by
    intro f hf
    simp only [C, scope, List.mem_singleton] at hf
    simp only [idCtx, σD', List.mem_append, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · subst h; simp [Fact.head] at hf)
  exact absurd this (by decide)

theorem cnt_zero_iff (r : Nat) (l : List (Fact CP CG)) :
    (cnt r l == 0) = true ↔ ∀ f ∈ l, f.head ≠ r := by
  simp [cnt, List.filter_eq_nil_iff]

/-- The R1-T1 constraints are local. -/
theorem noPost_local (r : Nat) : Local C.L (.noPost r) := by
  intro x x' h
  have hs : ∀ f : Fact CP CG, f.head = r → (f ∈ x.post ↔ f ∈ x'.post) :=
    fun f hf => h f (by simp [C, scope, hf])
  show holds (.noPost r) x = holds (.noPost r) x'
  simp only [holds]
  rw [Bool.eq_iff_iff, cnt_zero_iff, cnt_zero_iff]
  constructor
  · intro a f hf he; exact a f ((hs f he).mpr hf) he
  · intro a f hf he; exact a f ((hs f he).mp hf) he

theorem mustPost_local (r a : Nat) : Local C.L (.mustPost r a) := by
  intro x x' h
  show holds (.mustPost r a) x = holds (.mustPost r a) x'
  simp only [holds]
  rw [decide_eq_decide]
  exact h (.user r [.atom a]) (by simp [C, scope, Fact.head])

/-- **Corollary (R1-T1 cannot be reached in this instance).** In no reachable
state are `noPost r` and `mustPost r a` both installed, whoever installed them. -/
theorem R1_T1_unreachable {σ : State CP CG} (h : Reachable C σ) (r a q1 q2 : Nat) :
    ¬ (Fact.guard (.noPost r) q1 ∈ σ.F ∧ Fact.guard (.mustPost r a) q2 ∈ σ.F) :=
  jointly_unsat_never_installed h (noPost_local r) (mustPost_local r a) (by
    intro x ⟨h1, h2⟩
    change holds (.noPost r) x = true at h1
    change holds (.mustPost r a) x = true at h2
    simp only [holds, decide_eq_true_eq] at h2
    exact (cnt_zero_iff r x.post).mp h1 _ h2 rfl)

end Inst

end Quintessence.C3
