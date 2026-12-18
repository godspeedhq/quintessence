import Quintessence.C5.InvokeEq

/-!
# RC-11 (meta-commit half) and reachability under renaming; RC-20's reachability part

Status: **Machine-checked** (phase 4). Spec: `foundations/candidates/C-5.4.md` FS-6 (unchanged
from C-4.12 except the code type, Δ3), §3.3 RC-11 ("invocation set-extensionality and
equivariance; reachability under renaming", C-4.12 names `C413.EquivE.reachable_renE`,
`C43.EquivMeta.metaCommitP_ren`), RC-20 (Th-G: G1b needs `π·σ` reachable whenever σ is).

The proof is generic in the logic, as `InvokeEq.LRen` is. Meta-commits read more of the logic
than an invocation does (FS-5.2's static checks `codeOK`, the guard-vocabulary tests of MO5): a
renaming `R : LRen L π` is **meta-compatible** (`LRen.MetaOK`) when `refsQ` commutes with π and
`arity`, `outSorts`, `progOK`, `progOKQ`, `cvocab`, `stateC` are invariant under `rF`/`rQ`.

* `LRen.applyOp_ren` — MO1–MO10, each authorisation test, H1, H2 and `codeOK`, commute with π;
* `LRen.metaCommitP_ren` — **MC-T2c for meta-commits, exact form**: for every injective π fixing
  `Gen`, `metaCommitP L (π·σ) p (π·ops) (π·M) = π·(metaCommitP L σ p ops M)` (every result:
  `ok` with post-state and mint list, `unauthorized`, `install`, `inadmissible`);
* `LRen.step_ren`, `LRen.steps_ren`, `LRen.reachable_ren` — **reachability under renaming**: if σ
  is reachable then π·σ is reachable, for every injective π fixing `Gen` (`genesis` is fixed:
  `st_genesis`). π need not be onto;
* L₅ instance: `metaOK_L5` (every `H`, every renaming-invariant cost; the 𝓛0 tests, including
  C-5.4's let-variable test `letOK`, read no Ident), `reachable_ren_L5E` (with `cost₅ = E₅^{64}`,
  **no hypothesis**), `steps_ren_L5E`.

RC-20 needs exactly `reachable_ren_L5E`: π is a permutation of Ident fixing `Gen` (the
initial-state Idents, FS-2), and the conclusion is stated for C-5's L₅ machine with E₅.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq Mode Kind GrantP cellsV cellsT renLL
  genesisIds SELF REL OP SEAL GUARD GRANT NAME PH isMetaHead storable)

theorem fresh_ren5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (alloc zs : List Nat) :
    fresh (alloc.map π) (zs.map π) = fresh alloc zs := by
  unfold fresh
  simp only [C43.nodup_map_inj hπ, List.all_map, Function.comp_def, C43.mem_map_inj hπ]

theorem fresh_ren51 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (alloc : List Nat) (a : Nat) :
    fresh (alloc.map π) [π a] = fresh alloc [a] := fresh_ren5 hπ alloc [a]

/-! ## Placeholders (generic in the logic) -/

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

def MetaOpP.ren5 (rF : Fm → Fm) (rC : Code Fm Qm → Code Fm Qm) (π : Nat → Nat) :
    MetaOpP Fm Qm → MetaOpP Fm Qm
  | .register sorts mode => .register sorts mode
  | .installOp code => .installOp (rC code)
  | .seal r o => .seal (r.ren π) (o.ren π)
  | .unseal r o => .unseal (r.ren π) (o.ren π)
  | .installGuard code g => .installGuard (rF code) (g.ren π)
  | .removeGuard c => .removeGuard (c.ren π)
  | .grant b H kind b0 b1 rev => .grant b (H.map (PH.ren π)) kind b0 b1 rev
  | .revoke g => .revoke (g.ren π)
  | .name s r => .name s (r.ren π)
  | .unname s => .unname s
  | .installOpS code sub => .installOpS (rC code) (sub.map fun e => (π e.1, e.2.ren π))
  | .installGuardS code sub g => .installGuardS (rF code) (sub.map fun e => (π e.1, e.2.ren π)) (g.ren π)

theorem PH.res_ren5 (π : Nat → Nat) (prev : List (List Nat)) (x : PH) :
    PH.res (prev.map (List.map π)) (PH.ren π x) = (PH.res prev x).map π := by
  cases x with
  | lit x => rfl
  | ph i j =>
    simp only [PH.res, PH.ren, List.getElem?_map]
    cases prev[i]? with
    | none => rfl
    | some l => simp [List.getElem?_map]

theorem mapM_res_ren5 (π : Nat → Nat) (prev : List (List Nat)) : ∀ H : List PH,
    (H.map (PH.ren π)).mapM (PH.res (prev.map (List.map π))) = (H.mapM (PH.res prev)).map (List.map π)
  | [] => rfl
  | x :: H => by
    simp only [List.map_cons, List.mapM_cons, PH.res_ren5, mapM_res_ren5 π prev H]
    cases PH.res prev x <;> cases H.mapM (PH.res prev) <;> rfl

theorem PH.lits_ren5 (π : Nat → Nat) (x : PH) : (PH.ren π x).lits = x.lits.map π := by cases x <;> rfl

/-! ### Slot substitution under an injective renaming (phase 9, spec issue 32) -/

theorem lookup_ren5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (x : Nat) :
    ∀ rs : List (Nat × Nat), (rs.map fun e => (π e.1, π e.2)).lookup (π x) = (rs.lookup x).map π
  | [] => rfl
  | (k, v) :: rs => by
    by_cases h : x = k
    · subst h; simp [List.lookup]
    · have h' : π x ≠ π k := fun e => h (hπ _ _ e)
      have ih := lookup_ren5 hπ x rs
      have hb1 : (π x == π k) = false := by simp [h']
      have hb2 : (x == k) = false := by simp [h]
      simp only [List.map_cons, List.lookup, hb1, hb2]
      exact ih

theorem substF5_ren {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (rs : List (Nat × Nat)) (x : Nat) :
    π (substF5 rs x) = substF5 (rs.map fun e => (π e.1, π e.2)) (π x) := by
  unfold substF5; rw [lookup_ren5 hπ x rs]; cases rs.lookup x <;> rfl

theorem resSub5_ren (π : Nat → Nat) (prev : List (List Nat)) : ∀ sub : List (Nat × PH),
    resSub5 (prev.map (List.map π)) (sub.map fun e => (π e.1, e.2.ren π)) =
      (resSub5 prev sub).map (List.map fun e => (π e.1, π e.2))
  | [] => rfl
  | (k, x) :: sub => by
    simp only [resSub5, List.map_cons, List.mapM_cons, PH.res_ren5] at *
    have ih := resSub5_ren π prev sub
    simp only [resSub5] at ih
    rw [ih]
    cases PH.res prev x <;> cases sub.mapM (fun e => (e.2.res prev).map (fun y => (e.1, y))) <;> rfl

theorem subKeys5_ren (π : Nat → Nat) (sub : List (Nat × PH)) :
    subKeys5 (sub.map fun e => (π e.1, e.2.ren π)) = (subKeys5 sub).map π := by
  simp [subKeys5, List.map_map, Function.comp_def]

theorem subLits5_ren (π : Nat → Nat) (sub : List (Nat × PH)) :
    subLits5 (sub.map fun e => (π e.1, e.2.ren π)) = (subLits5 sub).map π := by
  simp [subLits5, List.flatMap_map, List.map_flatMap, PH.lits_ren5]

theorem filter_keys_ren5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (l K : List Nat) :
    (l.map π).filter (fun x => !decide (x ∈ K.map π)) = (l.filter fun x => !decide (x ∈ K)).map π := by
  rw [List.filter_map]; congr 1; apply List.filter_congr; intro x _
  simp only [Function.comp_apply, C43.mem_map_inj hπ]

namespace LRen
variable {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π)

/-- What FS-6 reads of the logic beyond `LRen`: `refsQ` commutes with π, and the static tests
(FS-5.2 `progOK`, `progOKQ`, `outSorts`, `arity`; MO5's `cvocab`, `stateC`) read no Ident. -/
structure MetaOK : Prop where
  refsQ : ∀ q, L.refsQ (R.rQ q) = (L.refsQ q).map (Ref.ren π)
  arity : ∀ q, L.arity (R.rQ q) = L.arity q
  outSorts : ∀ asig q, L.outSorts asig (R.rQ q) = L.outSorts asig q
  progOK : ∀ asig nW ars b φ, L.progOK asig nW ars b (R.rF φ) = L.progOK asig nW ars b φ
  progOKQ : ∀ asig nW ars b q, L.progOKQ asig nW ars b (R.rQ q) = L.progOKQ asig nW ars b q
  cvocab : ∀ φ, L.cvocab (R.rF φ) = L.cvocab φ
  stateC : ∀ φ, L.stateC (R.rF φ) = L.stateC φ
  /-- Phase 9 (spec issue 32): FS-6 item 37's slot substitution (`Logic5.renF`/`renQ`) is the
  renaming's own action at π, composes, and reads only the Idents of its argument. -/
  rF_eq : ∀ φ, R.rF φ = L.renF π φ
  rQ_eq : ∀ q, R.rQ q = L.renQ π q
  renF_comp : ∀ f g φ, L.renF g (L.renF f φ) = L.renF (g ∘ f) φ
  renQ_comp : ∀ f g q, L.renQ g (L.renQ f q) = L.renQ (g ∘ f) q
  renF_congr : ∀ f g φ, (∀ x ∈ L.idents φ, f x = g x) → L.renF f φ = L.renF g φ
  renQ_congr : ∀ f g q, (∀ x ∈ L.identsQ q, f x = g x) → L.renQ f q = L.renQ g q

/-- π on a resolved meta-operation (every Ident argument, minted or not). -/
def mop : MetaOp Fm Qm → MetaOp Fm Qm
  | .register rs sorts mode => .register (rs.map π) sorts mode
  | .installOp o code => .installOp (π o) (R.code code)
  | .seal r o => .seal (π r) (π o)
  | .unseal r o => .unseal (π r) (π o)
  | .installGuard c κ g => .installGuard (π c) (R.rF κ) (π g)
  | .removeGuard c => .removeGuard (π c)
  | .grant g b H kind b0 b1 rev => .grant (π g) b (H.map π) kind b0 b1 rev
  | .revoke g => .revoke (π g)
  | .name s r => .name s (π r)
  | .unname s => .unname s

/-- π on a meta-operation with placeholders. -/
def mopP : MetaOpP Fm Qm → MetaOpP Fm Qm := MetaOpP.ren5 R.rF R.code π

/-- π on a working copy. -/
def ws (w : WS Fm Qm) : WS Fm Qm := ⟨w.F.map R.fact, w.alloc.map π, w.regc.map π, w.newGuards.map R.Gg⟩

/-- π on a meta-commit result. `install(I)` carries operation indices, which π fixes (phase 8,
spec issue 31; before the repair this clause was `.install C => .install (C.map π)`). -/
def mres : MRes Fm Qm → MRes Fm Qm
  | .ok σ M => .ok (R.st σ) (M.map π)
  | r => r

section Lookup
variable (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem relOf_ren (F : List (Fact Fm Qm)) (i : Nat) : relOf (F.map R.fact) (π i) = relOf F i := by
  unfold relOf
  rw [List.filterMap_map]
  congr 2; funext f
  cases f <;> simp [fact, C43.pinj hπ]

theorem owns_ren (F : List (Fact Fm Qm)) (p r : Nat) : owns (F.map R.fact) p (π r) = owns F p r := by
  unfold owns; rw [R.relOf_ren hπ]

theorem hasMode_ren (F : List (Fact Fm Qm)) (r : Nat) (m : Mode) :
    hasMode (F.map R.fact) (π r) m = hasMode F r m := by
  unfold hasMode; rw [R.relOf_ren hπ]

theorem sortsOf_ren (F : List (Fact Fm Qm)) (r : Nat) : sortsOf (F.map R.fact) (π r) = sortsOf F r := by
  unfold sortsOf; rw [R.relOf_ren hπ]

theorem registered_ren (F : List (Fact Fm Qm)) (r : Nat) :
    registered (F.map R.fact) (π r) = registered F r := by
  unfold registered; rw [R.relOf_ren hπ]

theorem guardOf_ren (F : List (Fact Fm Qm)) (i : Nat) :
    guardOf (F.map R.fact) (π i) = (guardOf F i).map (fun e => (e.1, π e.2.1, R.rF e.2.2)) := by
  unfold guardOf
  rw [← uniq?_map (fun a b h => by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only [Prod.mk.injEq] at h
    rw [h.1, hπ _ _ h.2.1, R.injF _ _ h.2.2])]
  rw [List.filterMap_map, List.map_filterMap]
  congr 2; funext f
  cases f <;> simp [fact, C43.pinj hπ, apply_ite]

theorem guardUnder_ren (F : List (Fact Fm Qm)) (g : Nat) :
    guardUnder (F.map R.fact) (π g) = guardUnder F g := by
  unfold guardUnder
  rw [List.any_map]; congr 1; funext f
  cases f <;> simp [fact, C43.pinj hπ]

end Lookup

section Ops
variable (hM : R.MetaOK) (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ hG

theorem H1_ren (F : List (Fact Fm Qm)) (ids m : List Nat) :
    H1 L (F.map R.fact) (ids.map π) (m.map π) = H1 L F ids m := by
  unfold H1
  rw [R.live_ren hG]
  simp only [List.all_map, Function.comp_def, C43.mem_map_inj hπ, C43.mem_gen_ren hG hπ]

omit hG in
theorem H2_ren (F : List (Fact Fm Qm)) (hs : List Nat) : H2 (F.map R.fact) (hs.map π) = H2 F hs := by
  unfold H2
  simp only [List.all_map, Function.comp_def, R.registered_ren hπ]

omit hπ hG in
include hM in
theorem allRefs_ren (c : Code Fm Qm) : Code.allRefs L (R.code c) = (Code.allRefs L c).map (Ref.ren π) := by
  simp [Code.allRefs, code, List.map_flatMap, List.flatMap_map, R.refs, hM.refsQ, Function.comp_def]

omit hG in
theorem refsIn_ren (rs : List Ref) (H : List Nat) :
    refsIn (rs.map (Ref.ren π)) (H.map π) = refsIn rs H := by
  unfold refsIn
  rw [List.all_map]; congr 1; funext r
  cases r <;> simp only [Function.comp_apply, Ref.ren, C43.mem_map_inj hπ]

omit hπ hG in
include hM in
theorem heads_ren (c : Code Fm Qm) : Code.heads L (R.code c) = (Code.heads L c).map π := by
  have e : (Ref.head ∘ Ref.ren π) = π ∘ Ref.head := by funext r; cases r <;> rfl
  simp only [Code.heads, R.allRefs_ren hM, List.map_map, List.map_append, e]
  rfl

include hM in
theorem codeOK_ren (F : List (Fact Fm Qm)) (c : Code Fm Qm) :
    codeOK L (F.map R.fact) (R.code c) = codeOK L F c := by
  unfold codeOK
  rw [R.allRefs_ren hM, show (R.code c).Rd = c.Rd.map π from rfl, refsIn_ren hπ]
  have hars : (R.code c).N.map L.arity = c.N.map L.arity := by
    simp [code, List.map_map, Function.comp_def, hM.arity]
  rw [hars]
  have hDI : ((R.code c).Dl ++ (R.code c).In) =
      (c.Dl ++ c.In).map (fun e => (π e.1, R.rQ e.2)) := by simp [code]
  rw [hDI]
  simp only [code, List.all_map, Function.comp_def, C43.mem_map_inj hπ, C43.isMetaHead_ren hG hπ,
    R.registered_ren hπ, R.sortsOf_ren hπ, List.map_map, hM.progOK, hM.progOKQ, hM.outSorts]
  congr 3
  · rw [show (fun x : Nat × Qm => (π x.1, R.rQ x.2).1) = π ∘ Prod.fst from rfl, ← List.map_map]
    simp only [C43.nodup_map_inj hπ]
  · rw [show (fun x : Nat × Qm => (π x.1, R.rQ x.2).1) = π ∘ Prod.fst from rfl, ← List.map_map]
    simp only [C43.nodup_map_inj hπ]

omit hG in
theorem addF_ren (F : List (Fact Fm Qm)) (f : Fact Fm Qm) :
    addF (F.map R.fact) (R.fact f) = (addF F f).map R.fact := by
  unfold addF
  by_cases h : f ∈ F
  · rw [if_pos ((R.mem_fact_iff hπ).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((R.mem_fact_iff hπ).1 h')), if_neg h, List.map_append]; rfl

include hM in
theorem guardAuth_ren (p : Nat) (w : WS Fm Qm) (κ : Fm) (g : Nat) :
    guardAuth L p (R.ws w) (R.rF κ) (π g) = guardAuth L p w κ g := by
  unfold guardAuth
  simp only [ws, R.scope_ren hπ hG, hM.cvocab, hM.stateC, List.all_map, Function.comp_def,
    C43.isMetaHead_ren hG hπ, R.owns_ren hπ, R.hasMode_ren hπ, C43.mem_map_inj hπ, R.grantOf_ren hπ,
    R.guardUnder_ren hπ, List.map_eq_nil_iff]
  have hs : decide (π g = SELF) = decide (g = SELF) := decide_eq_decide.2 (C43.self_ren hG hπ g)
  have hs' : decide (π g ≠ SELF) = decide (g ≠ SELF) := decide_eq_decide.2 (not_congr (C43.self_ren hG hπ g))
  rw [hs, hs']
  cases grantOf w.F g <;> simp [C43.GrantP.ren, C43.mem_map_inj hπ]

theorem removeAuth_ren (p : Nat) (F : List (Fact Fm Qm)) (q g : Nat) (κ : Fm) :
    removeAuth L p (F.map R.fact) q (π g) (R.rF κ) = removeAuth L p F q g κ := by
  unfold removeAuth
  simp only [R.scope_ren hπ hG, List.all_map, List.any_map, Function.comp_def, R.hasMode_ren hπ,
    R.owns_ren hπ, R.grantOf_ren hπ]
  have hs : decide (π g = SELF) = decide (g = SELF) := decide_eq_decide.2 (C43.self_ren hG hπ g)
  have hs' : decide (π g ≠ SELF) = decide (g ≠ SELF) := decide_eq_decide.2 (not_congr (C43.self_ren hG hπ g))
  rw [hs, hs']
  cases grantOf F g <;> simp [C43.GrantP.ren, C43.mem_map_inj hπ]

theorem H1_fact (F : List (Fact Fm Qm)) (f : Fact Fm Qm) (m : List Nat) :
    H1 L (F.map R.fact) ((R.fact f).idents L) (m.map π) = H1 L F (f.idents L) m := by
  rw [R.factIdents_ren hG, R.H1_ren hπ hG]

omit hG in
theorem ne_ren (f g : Fact Fm Qm) : decide (R.fact f ≠ R.fact g) = decide (f ≠ g) :=
  decide_eq_decide.2 (not_congr ⟨R.fact_inj hπ _ _, fun h => h ▸ rfl⟩)

omit hπ hG in
theorem any_ren_of {P : Fact Fm Qm → Bool} (F : List (Fact Fm Qm)) (hP : ∀ f, P (R.fact f) = P f) :
    (F.map R.fact).any P = F.any P := by
  rw [List.any_map]; congr 1; funext f; exact hP f

include hM in
/-- **MO1–MO10 commute with π** (FS-6, every authorisation test, H1, H2, FS-5.2). -/
theorem applyOp_ren (p : Nat) (w : WS Fm Qm) (op : MetaOp Fm Qm) :
    applyOp L p (R.ws w) (R.mop op) = (applyOp L p w op).map R.ws := by
  cases op with
  | register rs sorts mode =>
    simp only [applyOp, mop, ws, fresh_ren5 hπ, List.length_map, ne_eq, List.map_eq_nil_iff]
    split <;> rename_i h <;> simp [h, ws, List.zip_map_left, List.map_map, Function.comp_def, fact]
  | installOp o code =>
    have h1 := R.H1_fact hπ hG w.F (.op o p code) [o]
    simp only [fact] at h1
    simp only [applyOp, mop, ws, fresh_ren51 hπ, R.codeOK_ren hM hπ hG, R.heads_ren hM,
      R.H2_ren hπ, List.map_cons, List.map_nil] at h1 ⊢
    simp only [h1]
    split <;> rename_i h <;> simp [h, ws, fact]
  | «seal» r o =>
    have h1 := R.H1_fact hπ hG w.F (.seal r o) []
    simp only [fact, List.map_nil] at h1
    simp only [applyOp, mop, ws, R.owns_ren hπ, R.hasMode_ren hπ, C43.mem_map_inj hπ, h1]
    rw [R.findOp_ren hπ]
    cases findOp w.F o with
    | none => simp
    | some cd =>
      simp only [Option.map_some, LRen.code, C43.mem_map_inj hπ]
      split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none,
        Bool.false_eq_true, Option.some.injEq, ws, WS.mk.injEq]
      exact ⟨R.addF_ren hπ w.F (.seal r o), trivial, trivial, trivial⟩
  | «unseal» r o =>
    simp only [applyOp, mop, ws, R.owns_ren hπ, R.hasMode_ren hπ]
    split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none,
      Bool.false_eq_true, Option.some.injEq, ws, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    exact C43.filter_map_comm (p' := fun f => decide (f ≠ Fact.seal (π r) (π o)))
      (p := fun f => decide (f ≠ Fact.seal r o)) (fun f => R.ne_ren hπ f (.seal r o)) _
  | installGuard c κ g =>
    have h1 := R.H1_fact hπ hG w.F (.guard c p g κ) [c]
    simp only [fact, List.map_cons, List.map_nil] at h1
    simp only [applyOp, mop, ws, fresh_ren51 hπ, R.scope_ren hπ hG, R.H2_ren hπ, List.map_cons,
      List.map_nil, h1]
    rw [show (⟨w.F.map R.fact, w.alloc.map π, w.regc.map π, w.newGuards.map R.Gg⟩ : WS Fm Qm) = R.ws w from rfl,
      R.guardAuth_ren hM hπ hG]
    split <;> rename_i h <;> simp [h, ws, fact, Gg]
  | removeGuard c =>
    simp only [applyOp, mop, ws]
    rw [R.guardOf_ren hπ]
    cases guardOf w.F c with
    | none => rfl
    | some e =>
      obtain ⟨q, g, κ⟩ := e
      simp only [Option.map_some, R.removeAuth_ren hπ hG]
      split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none,
        Bool.false_eq_true, Option.some.injEq, ws, WS.mk.injEq]
      refine ⟨?_, trivial, trivial, trivial⟩
      exact C43.filter_map_comm (p' := fun f => decide (f ≠ Fact.guard (π c) q (π g) (R.rF κ)))
        (p := fun f => decide (f ≠ Fact.guard c q g κ)) (fun f => R.ne_ren hπ f (.guard c q g κ)) _
  | grant g b H kind b0 b1 rev =>
    have h1 := R.H1_fact hπ hG w.F (.grant g p b H kind b0 b1 rev) [g]
    simp only [fact, List.map_cons, List.map_nil] at h1
    simp only [applyOp, mop, ws, fresh_ren51 hπ, ne_eq, List.map_eq_nil_iff, List.all_map,
      Function.comp_def, R.owns_ren hπ, R.hasMode_ren hπ, C43.mem_map_inj hπ, R.H2_ren hπ,
      List.map_cons, List.map_nil] at h1 ⊢
    simp only [h1]
    split <;> rename_i h <;> simp [h, ws, fact]
  | revoke g =>
    have hgo : grantOf (R.ws w).F (π g) = (grantOf w.F g).map (C43.GrantP.ren π) := R.grantOf_ren hπ w.F g
    simp only [applyOp, mop, hgo]
    cases grantOf w.F g with
    | none => rfl
    | some e =>
      simp only [Option.map_some, C43.GrantP.ren]
      split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none,
        Bool.false_eq_true, Option.some.injEq, ws, WS.mk.injEq]
      refine ⟨?_, trivial, trivial, trivial⟩
      apply C43.filter_map_comm; intro f; cases f <;> simp [fact, C43.pinj hπ]
  | name s r =>
    have h1 := R.H1_fact hπ hG w.F (.name p s r) []
    simp only [fact, List.map_nil] at h1
    simp only [applyOp, mop, ws, R.owns_ren hπ, h1]
    rw [R.any_ren_of _ (fun f => by cases f <;> rfl)]
    split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none,
      Bool.false_eq_true, Option.some.injEq, ws, WS.mk.injEq]
    exact ⟨by simp [fact], trivial, trivial, trivial⟩
  | unname s =>
    simp only [applyOp, mop]
    rw [show ∀ P : Fact Fm Qm → Bool, (∀ f, P (R.fact f) = P f) → (R.ws w).F.any P = w.F.any P from
      fun P hP => R.any_ren_of w.F hP]
    rotate_left
    · intro f; cases f <;> rfl
    split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none,
      Bool.false_eq_true, Option.some.injEq, ws, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    apply C43.filter_map_comm; intro f; cases f <;> rfl

end Ops

section Commit
variable (hM : R.MetaOK) (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hM hπ hG

theorem applyOps_ren (p : Nat) : ∀ (ops : List (MetaOp Fm Qm)) (w : WS Fm Qm) (i : Nat),
    applyOps L p (R.ws w) (ops.map R.mop) i = (applyOps L p w ops i).map R.ws
  | [], w, i => rfl
  | op :: ops, w, i => by
    simp only [List.map_cons, applyOps, R.applyOp_ren hM hπ hG]
    cases applyOp L p w op with
    | none => rfl
    | some w' => exact applyOps_ren p ops w' (i + 1)

omit hM in
theorem installFails_ren (p : Nat) (w : WS Fm Qm) :
    installFails L p (R.ws w) = (installFails L p w).map π := by
  have hm : ∀ c g κ, (Fact.guard (π c) p (π g) (R.rF κ) ∈ w.F.map R.fact) ↔ Fact.guard c p g κ ∈ w.F :=
    fun c g κ => R.mem_fact_iff hπ (f := Fact.guard c p g κ)
  have he : ∀ κ, L.eval (R.rF κ) (idS (w.F.map R.fact)) (metaParams p) = L.eval κ (idS w.F) (metaParams p) :=
    fun κ => R.eval κ (idS w.F) (idS (w.F.map R.fact)) (metaParams p) (fun r => R.conS_ren hπ w.F w.F [] [] r)
  show dedup (((w.newGuards.map R.Gg).filter (fun e => decide (Fact.guard e.1 p e.2.1 e.2.2 ∈ w.F.map R.fact) &&
    !L.eval e.2.2 (idS (w.F.map R.fact)) (metaParams p))).map Prod.fst) = _
  unfold installFails
  rw [C43.filter_map_comm (p := fun e => decide (Fact.guard e.1 p e.2.1 e.2.2 ∈ w.F) &&
    !L.eval e.2.2 (idS w.F) (metaParams p)) (fun e => by simp only [Gg, hm, he]), List.map_map,
    show (Prod.fst ∘ R.Gg) = π ∘ Prod.fst from rfl, ← List.map_map, C43.dedup_map hπ]

omit hM hG in
/-- **`I` is invariant under renaming** (operation indices carry no Ident). -/
theorem guardIdx_ren (C : List Nat) : ∀ (i : Nat) (ops : List (MetaOp Fm Qm)),
    guardIdx (C.map π) i (ops.map R.mop) = guardIdx C i ops
  | _, [] => rfl
  | i, op :: ops => by
    have ih := guardIdx_ren C (i + 1) ops
    cases op <;> simp only [List.map_cons, mop, guardIdx, ih]
    rename_i c _ _
    have : π c ∈ C.map π ↔ c ∈ C := by
      simp only [List.mem_map]
      exact ⟨fun ⟨a, ha, he⟩ => hπ a c he ▸ ha, fun h => ⟨c, h, rfl⟩⟩
    by_cases hc : c ∈ C
    · simp [hc, this.2 hc]
    · simp [hc, mt this.1 hc]

omit hM hπ hG in
theorem mints_ren (op : MetaOp Fm Qm) : (R.mop op).mints = op.mints.map π := by
  cases op <;> rfl

omit hM hG in
theorem admissibleM_ren (alloc : List Nat) (ops : List (MetaOp Fm Qm)) :
    admissibleM (alloc.map π) (ops.map R.mop) = admissibleM alloc ops := by
  unfold admissibleM
  rw [List.flatMap_map]
  simp only [R.mints_ren]
  rw [← List.map_flatMap, fresh_ren5 hπ]

theorem metaCommit_ren (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    metaCommit L (R.st σ) p (ops.map R.mop) = R.mres (metaCommit L σ p ops) := by
  have h0 : (⟨(R.st σ).F, (R.st σ).alloc, [], []⟩ : WS Fm Qm) = R.ws ⟨σ.F, σ.alloc, [], []⟩ := rfl
  unfold metaCommit
  rw [h0, R.applyOps_ren hM hπ hG, show (R.st σ).alloc = σ.alloc.map π from rfl, R.admissibleM_ren hπ]
  cases admissibleM σ.alloc ops
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
    | error i => rfl
    | ok w =>
      simp only [Except.map, R.installFails_ren hπ hG, R.guardIdx_ren hπ, ne_eq]
      split
      · rfl
      · simp only [mres, st, ws, List.flatMap_map, R.mints_ren, List.map_flatMap]

omit hπ hG in
/-- Slot substitution commutes with the renaming (FS-6 item 37 under π). -/
theorem renF_comm {f g : Nat → Nat} (hfg : ∀ x, π (f x) = g (π x)) (φ : Fm) :
    R.rF (L.renF f φ) = L.renF g (R.rF φ) := by
  rw [hM.rF_eq, hM.rF_eq, hM.renF_comp, hM.renF_comp]
  congr 1; funext x; exact hfg x

omit hπ hG in
theorem renQ_comm {f g : Nat → Nat} (hfg : ∀ x, π (f x) = g (π x)) (q : Qm) :
    R.rQ (L.renQ f q) = L.renQ g (R.rQ q) := by
  rw [hM.rQ_eq, hM.rQ_eq, hM.renQ_comp, hM.renQ_comp]
  congr 1; funext x; exact hfg x

omit hπ hG in
theorem code_subst_ren {f g : Nat → Nat} (hfg : ∀ x, π (f x) = g (π x)) (c : Code Fm Qm) :
    R.code (Code.subst L f c) = Code.subst L g (R.code c) := by
  obtain ⟨A, W, Rd, Ws, β, G, N, Dl, In, Out⟩ := c
  simp only [Code.subst, code, List.map_map, Function.comp_def, hfg, R.renF_comm hM hfg, R.renQ_comm hM hfg]

omit hG in
theorem resolveOne_ren (prev : List (List Nat)) (mine : List Nat) (op : MetaOpP Fm Qm) :
    resolveOne L (prev.map (List.map π)) (mine.map π) (R.mopP op) = (resolveOne L prev mine op).map R.mop := by
  cases op with
  | register sorts mode => rfl
  | installOp code => rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl
  | «seal» r o =>
    simp only [resolveOne, mopP, MetaOpP.ren5, PH.res_ren5]
    cases PH.res prev r <;> cases PH.res prev o <;> rfl
  | «unseal» r o =>
    simp only [resolveOne, mopP, MetaOpP.ren5, PH.res_ren5]
    cases PH.res prev r <;> cases PH.res prev o <;> rfl
  | installGuard code g =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, mopP, MetaOpP.ren5, List.map_cons, List.map_nil, PH.res_ren5]
      cases PH.res prev g <;> rfl
    · rfl
  | removeGuard c =>
    simp only [resolveOne, mopP, MetaOpP.ren5, PH.res_ren5]; cases PH.res prev c <;> rfl
  | grant b H kind b0 b1 rev =>
    rcases mine with _ | ⟨a, _ | ⟨b', t⟩⟩
    · rfl
    · simp only [resolveOne, mopP, MetaOpP.ren5, List.map_cons, List.map_nil, mapM_res_ren5]
      cases H.mapM (PH.res prev) <;> rfl
    · rfl
  | revoke g => simp only [resolveOne, mopP, MetaOpP.ren5, PH.res_ren5]; cases PH.res prev g <;> rfl
  | name s r => simp only [resolveOne, mopP, MetaOpP.ren5, PH.res_ren5]; cases PH.res prev r <;> rfl
  | unname s => rfl
  | installOpS code sub =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, mopP, MetaOpP.ren5, List.map_cons, List.map_nil, resSub5_ren]
      cases resSub5 prev sub with
      | none => rfl
      | some rs =>
        simp only [Option.map_some, mop, R.code_subst_ren hM (substF5_ren hπ rs)]
    · rfl
  | installGuardS code sub g =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, mopP, MetaOpP.ren5, List.map_cons, List.map_nil, resSub5_ren, PH.res_ren5]
      cases resSub5 prev sub with
      | none => rfl
      | some rs =>
        cases PH.res prev g with
        | none => rfl
        | some g' => simp only [Option.map_some, Option.bind_some, mop, R.renF_comm hM (substF5_ren hπ rs)]
    · rfl

omit hM hπ hG in
theorem nMints_ren (op : MetaOpP Fm Qm) : (R.mopP op).nMints = op.nMints := by
  cases op <;> rfl

omit hG in
theorem resolveGo_ren : ∀ (ops : List (MetaOpP Fm Qm)) (prev : List (List Nat)) (i : Nat) (M : List Nat),
    resolveGo L (prev.map (List.map π)) i (ops.map R.mopP) (M.map π) =
      (resolveGo L prev i ops M).map (List.map R.mop)
  | [], _, _, _ => rfl
  | op :: ops, prev, i, M => by
    simp only [List.map_cons, resolveGo, R.nMints_ren, ← List.map_take, ← List.map_drop, R.resolveOne_ren hM hπ]
    cases resolveOne L prev (M.take op.nMints) op with
    | none => rfl
    | some op' =>
      simp only [Option.map_some]
      rw [show prev.map (List.map π) ++ [(M.take op.nMints).map π] =
          (prev ++ [M.take op.nMints]).map (List.map π) by simp, resolveGo_ren ops]
      cases resolveGo L (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) <;> rfl

omit hG in
theorem resolveP_ren (ops : List (MetaOpP Fm Qm)) (M : List Nat) :
    resolveP L (ops.map R.mopP) (M.map π) = (resolveP L ops M).map (List.map R.mop) :=
  R.resolveGo_ren hM hπ ops [] 0 M

omit hM hG in
theorem litIdents_ren (op : MetaOpP Fm Qm) : (R.mopP op).litIdents L = (op.litIdents L).map π := by
  cases op with
  | installOpS code sub =>
    simp only [mopP, MetaOpP.ren5, MetaOpP.litIdents, R.codeIdents_ren, subKeys5_ren, subLits5_ren,
      filter_keys_ren5 hπ, List.map_append]
  | installGuardS code sub g =>
    simp only [mopP, MetaOpP.ren5, MetaOpP.litIdents, R.idents, subKeys5_ren, subLits5_ren, PH.lits_ren5,
      filter_keys_ren5 hπ, List.map_append]
  | _ => simp [mopP, MetaOpP.ren5, MetaOpP.litIdents, PH.lits_ren5, R.codeIdents_ren, R.idents,
    List.flatMap_map, List.map_flatMap]

omit hM hG in
theorem litsP_ren (ops : List (MetaOpP Fm Qm)) : litsP L (ops.map R.mopP) = (litsP L ops).map π := by
  unfold litsP
  rw [List.flatMap_map]; simp only [R.litIdents_ren hπ]; rw [← List.map_flatMap]

omit hM in
theorem admissibleMP_ren (σ : State Fm Qm) (ops : List (MetaOpP Fm Qm)) (M : List Nat) :
    admissibleMP L (R.st σ) (ops.map R.mopP) (M.map π) = admissibleMP L σ ops M := by
  unfold admissibleMP
  rw [R.litsP_ren hπ, R.admissible_ren hπ hG, List.length_map, List.map_map]
  simp only [Function.comp_def, R.nMints_ren]

/-- **MC-T2c for meta-commits (RC-11, meta half), exact form**, for any logic with a
meta-compatible renaming. -/
theorem metaCommitP_ren (σ : State Fm Qm) (p : Nat) (ops : List (MetaOpP Fm Qm)) (M : List Nat) :
    metaCommitP L (R.st σ) p (ops.map R.mopP) (M.map π) = R.mres (metaCommitP L σ p ops M) := by
  unfold metaCommitP
  rw [R.admissibleMP_ren hπ hG, R.resolveP_ren hM hπ]
  cases admissibleMP L σ ops M
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases resolveP L ops M with
    | error i => rfl
    | ok ops' => exact R.metaCommit_ren hM hπ hG σ p ops'

/-- A meta-commit step `σ → σ′` gives a meta-commit step `π·σ → π·σ′`. -/
theorem stepMC_ren {σ σ' : State Fm Qm} (p : Nat) (ops : List (MetaOpP Fm Qm)) (M : List Nat)
    (h : metaCommitP L σ p ops M = .ok σ' M) : Step L (R.st σ) (R.st σ') := by
  refine .mc p (ops.map R.mopP) (M.map π) ?_
  rw [R.metaCommitP_ren hM hπ hG, h]; rfl

/-- **Every step commutes with π** (FS-6 and FS-7). -/
theorem step_ren {σ σ' : State Fm Qm} (h : Step L σ σ') : Step L (R.st σ) (R.st σ') := by
  cases h with
  | inv p o args w zf Z outs h => exact R.stepInv_ren hπ hG p o args w zf Z outs h
  | mc p ops M h => exact R.stepMC_ren hM hπ hG p ops M h

theorem steps_ren {σ σ' : State Fm Qm} (h : Steps L σ σ') : Steps L (R.st σ) (R.st σ') := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (R.step_ren hM hπ hG s)

omit hM hπ in
theorem st_genesis : R.st (genesis : State Fm Qm) = genesis := by
  show (⟨[], genesisIds.map π⟩ : State Fm Qm) = ⟨[], genesisIds⟩
  congr 1
  exact (List.map_congr_left (fun i hi => hG i hi)).trans (List.map_id' _)

/-- **RC-11: reachability under renaming.** If σ is reachable, so is π·σ, for every injective π
fixing `Gen` (π need not be onto). -/
theorem reachable_ren {σ : State Fm Qm} (h : Reachable L σ) : Reachable L (R.st σ) := by
  have := R.steps_ren hM hπ hG h
  rwa [R.st_genesis hG] at this

end Commit

end LRen

/-! ## The L₅ instance: every 𝓛0 test reads no Ident -/

/-! ### L₅ renaming reads only Idents (phase 9: `MetaOK.renF_congr`) -/

section Congr5
variable {f g : Nat → Nat}

theorem Val.ren_congr5 {v : Val} (h : ∀ i ∈ v.ident?.toList, f i = g i) : v.ren f = v.ren g := by
  cases v <;> simp_all [Val.ren, Val.ident?]

theorem Term.ren_congr5 (t : Term) (h : ∀ v ∈ t.consts, v.ren f = v.ren g) : Term.ren f t = Term.ren g t := by
  induction t <;> simp_all [Term.ren, Term.consts]

theorem Terms.ren_congr5 {ts : List Term} (h : ∀ v ∈ Terms.consts ts, v.ren f = v.ren g) :
    ts.map (Term.ren f) = ts.map (Term.ren g) :=
  List.map_congr_left fun t ht => Term.ren_congr5 t fun v hv => h v (List.mem_flatMap.2 ⟨t, ht, hv⟩)

theorem Terms.ren_congr5' {ts : List Term} (h : ∀ v ∈ Terms.consts ts, v.ren f = v.ren g) :
    ∀ t ∈ ts, Term.ren f t = Term.ren g t :=
  fun t ht => Term.ren_congr5 t fun v hv => h v (List.mem_flatMap.2 ⟨t, ht, hv⟩)

theorem Formula.ren_congr5 (φ : Formula) (hr : ∀ r ∈ φ.refs, r.ren f = r.ren g)
    (hc : ∀ v ∈ φ.consts, v.ren f = v.ren g) : Formula.ren f φ = Formula.ren g φ := by
  induction φ <;> simp_all [Formula.ren, Formula.refs, Formula.consts, Terms.consts, List.mem_append,
    List.mem_flatMap]
  all_goals (repeat' apply And.intro)
  all_goals (try intro t ht)
  all_goals (apply Term.ren_congr5; intro v hv
             first | (apply hc <;> simp [hv]) | (apply hc <;> assumption) | (apply hc; exact ⟨_, ht, hv⟩)
                   | (apply hc; simp [hv, ht]) | (apply hc; exact Or.inr ⟨_, ht, hv⟩) | (apply hc; exact Or.inl ⟨_, ht, hv⟩) | (apply hc; exact Or.inr (Or.inl ⟨_, ht, hv⟩)) | (apply hc; exact Or.inr (Or.inr ⟨_, ht, hv⟩)))

theorem Ref.ren_congr5 {r : Ref} (h : f r.head = g r.head) : r.ren f = r.ren g := by
  cases r <;> simp_all [Ref.ren, Ref.head]

theorem Formula.ren_congrI5 (φ : Formula) (h : ∀ i ∈ Formula.idents φ, f i = g i) :
    Formula.ren f φ = Formula.ren g φ :=
  Formula.ren_congr5 φ (fun r hr => Ref.ren_congr5 (h _ (List.mem_append_left _ (List.mem_map_of_mem hr))))
    (fun v hv => Val.ren_congr5 fun i hi => h i (List.mem_append_right _
      (List.mem_filterMap.2 ⟨v, hv, by simpa using hi⟩)))

theorem Query.ren_congrI5 (q : Query) (h : ∀ i ∈ Query.idents q, f i = g i) :
    Query.ren f q = Query.ren g q := by
  obtain ⟨xs, out, φ⟩ := q
  have hφ : Formula.ren f φ = Formula.ren g φ :=
    Formula.ren_congr5 φ (fun r hr => Ref.ren_congr5 (h _ (List.mem_append_left _ (List.mem_map_of_mem hr))))
      (fun v hv => Val.ren_congr5 fun i hi => h i (List.mem_append_right _
        (List.mem_filterMap.2 ⟨v, List.mem_append_left _ hv, by simpa using hi⟩)))
  have ho : out.map (Term.ren f) = out.map (Term.ren g) :=
    Terms.ren_congr5 fun v hv => Val.ren_congr5 fun i hi => h i (List.mem_append_right _
      (List.mem_filterMap.2 ⟨v, List.mem_append_right _ hv, by simpa using hi⟩))
  simp only [Query.ren, hφ, ho]

end Congr5

section L5Syn
variable {π : Nat → Nat}

@[simp] theorem Term.mintAr_ren5 (t : Term) : (Term.ren π t).mintAr = t.mintAr := by
  induction t <;> simp_all [Term.ren, Term.mintAr]

@[simp] theorem Terms.mintAr_ren5 (ts : List Term) : Terms.mintAr (ts.map (Term.ren π)) = Terms.mintAr ts := by
  simp [Terms.mintAr, List.flatMap_map]

@[simp] theorem Formula.mintAr_ren5 (φ : Formula) : (Formula.ren π φ).mintAr = φ.mintAr := by
  induction φ <;> simp_all [Formula.ren, Formula.mintAr]

@[simp] theorem Formula.argRelAr_ren5 (φ : Formula) : (Formula.ren π φ).argRelAr = φ.argRelAr := by
  induction φ <;> simp_all [Formula.ren, Formula.argRelAr]

@[simp] theorem Formula.binders_ren5 (φ : Formula) : (Formula.ren π φ).binders = φ.binders := by
  induction φ <;> simp_all [Formula.ren, Formula.binders]

@[simp] theorem Formula.letSorts_ren5 (φ : Formula) : (Formula.ren π φ).letSorts = φ.letSorts := by
  induction φ <;> simp_all [Formula.ren, Formula.letSorts]

theorem Formula.letOK_ren5 (φ : Formula) : ∀ sc, (Formula.ren π φ).letOK sc = φ.letOK sc := by
  induction φ <;> intro sc <;> simp_all [Formula.ren, Formula.letOK]

theorem Term.sortOf_ren5 (xs : List (Nat × Srt)) (asig : List ASrt) (t : Term) :
    (Term.ren π t).sortOf xs asig = t.sortOf xs asig := by
  cases t with
  | const v => show (v.ren π).srt? = v.srt?; cases v <;> rfl
  | _ => rfl

theorem mapM_sortOf_ren5 (xs : List (Nat × Srt)) (asig : List ASrt) :
    ∀ ts : List Term, (ts.map (Term.ren π)).mapM (Term.sortOf xs asig) = ts.mapM (Term.sortOf xs asig)
  | [] => rfl
  | t :: ts => by simp [List.mapM_cons, Term.sortOf_ren5, mapM_sortOf_ren5 xs asig ts]

theorem Query.outSorts_ren5 (asig : List ASrt) (q : Query) :
    Query.outSorts asig (Query.ren π q) = Query.outSorts asig q := by
  simp only [Query.outSorts, Query.ren, Formula.letSorts_ren5, mapM_sortOf_ren5]

theorem Formula.progOK_ren5 (asig : List ASrt) (nW : Nat) (ars : List Nat) (b : Bool) (φ : Formula) :
    Formula.progOK asig nW ars b (Formula.ren π φ) = Formula.progOK asig nW ars b φ := by
  simp [Formula.progOK, Formula.letOK_ren5]

theorem Query.progOK_ren5 (asig : List ASrt) (nW : Nat) (ars : List Nat) (b : Bool) (q : Query) :
    Query.progOK asig nW ars b (Query.ren π q) = Query.progOK asig nW ars b q := by
  simp [Query.progOK, Query.ren, Formula.progOK_ren5, Formula.letOK_ren5, Terms.args_ren]

theorem Formula.stateC_ren5 (φ : Formula) : (Formula.ren π φ).stateC = φ.stateC := by
  unfold Formula.stateC
  rw [Formula.refs_ren, List.all_map, Formula.usesPrin_ren, Formula.usesInvk_ren]
  congr 2
  show φ.refs.all (isPost ∘ Ref.ren π) = φ.refs.all isPost
  congr 1; funext r; cases r <;> rfl

end L5Syn

/-- **L₅ is meta-compatible** under every injective π, every `H`, every renaming-invariant cost. -/
theorem metaOK_L5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
    (c : Formula → Struct → Params → Nat)
    (hc : ∀ φ (S S' : Struct) (P : Params), (∀ r, S' (r.ren π) = renLL π (S r)) →
      c (Formula.ren π φ) S' (P.ren π) = c φ S P) : (renL5 hπ H c hc).MetaOK where
  refsQ q := Formula.refs_ren q.φ
  arity q := by simp [renL5, L5, Query.ren]
  outSorts asig q := Query.outSorts_ren5 asig q
  progOK asig nW ars b φ := Formula.progOK_ren5 asig nW ars b φ
  progOKQ asig nW ars b q := Query.progOK_ren5 asig nW ars b q
  cvocab φ := by simp [renL5, L5, Formula.letOK_ren5]
  stateC φ := Formula.stateC_ren5 φ
  rF_eq φ := rfl
  rQ_eq q := rfl
  renF_comp f g φ := Formula.ren_comp5 f g φ
  renQ_comp f g q := Query.ren_comp5 f g q
  renF_congr f g φ h := Formula.ren_congrI5 φ h
  renQ_congr f g q h := Query.ren_congrI5 q h

theorem metaOK_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str) :
    (renL5E hπ H).MetaOK := metaOK_L5 hπ H _ _

/-- **RC-11 (meta half) on C-5's L₅ machine with E₅, every `H`, no hypothesis.** -/
theorem metaCommitP_ren_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
    (hG : ∀ i ∈ genesisIds, π i = i) (H : Str → Str) (σ : State Formula Query) (p : Nat)
    (ops : List (MetaOpP Formula Query)) (M : List Nat) :
    metaCommitP (L5 H (cost5 H)) ((renL5E hπ H).st σ) p (ops.map (renL5E hπ H).mopP) (M.map π) =
      (renL5E hπ H).mres (metaCommitP (L5 H (cost5 H)) σ p ops M) :=
  (renL5E hπ H).metaCommitP_ren (metaOK_L5E hπ H) hπ hG σ p ops M

theorem steps_ren_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (H : Str → Str) {σ σ' : State Formula Query} (h : Steps (L5 H (cost5 H)) σ σ') :
    Steps (L5 H (cost5 H)) ((renL5E hπ H).st σ) ((renL5E hπ H).st σ') :=
  (renL5E hπ H).steps_ren (metaOK_L5E hπ H) hπ hG h

/-- **RC-11 / RC-20: reachability under renaming on C-5's L₅ machine with E₅.** For every
injective π fixing the initial-state Idents `Gen` (in particular every permutation of Ident fixing
`Gen`, as Th-G quantifies), every `H`: if σ is reachable, π·σ is reachable. -/
theorem reachable_ren_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)
    (hG : ∀ i ∈ genesisIds, π i = i) (H : Str → Str) {σ : State Formula Query}
    (h : Reachable (L5 H (cost5 H)) σ) : Reachable (L5 H (cost5 H)) ((renL5E hπ H).st σ) :=
  (renL5E hπ H).reachable_ren (metaOK_L5E hπ H) hπ hG h

end Quintessence.C5
