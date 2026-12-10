import Quintessence.C43.EquivInvoke

/-!
# MC-T2c for meta-commits: `metaCommitP` commutes with Ident renamings (exactly)

Status: **Machine-checked.** For every injective π fixing `Gen`, every state σ,
every batch `ops` (written with placeholders) and every mint list `M`:

`metaCommitP L0 (π·σ) p (π·ops) (π·M) = π·(metaCommitP L0 σ p ops M)`

(`metaCommitP_ren`), as an equality of results. `CoreEquivariantMeta` (MC-T2c for
meta-commits, as stated in `Equivariance.lean`) follows (`coreEquivariantMeta`).

The proof goes operation by operation (`applyOp_ren`: MO1–MO10, each
authorisation test, H1, H2, FS-5.2 `codeOK`), through `applyOps`, the
installation check (`installFails_ren`), admissibility (`admissibleMP_ren`) and
placeholder resolution (`resolveP_ren`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

/-- π on a resolved meta-operation (every Ident argument, minted or not). -/
def MetaOp.ren (π : Nat → Nat) : MetaOp Formula Query → MetaOp Formula Query
  | .register rs sorts mode => .register (rs.map π) sorts mode
  | .installOp o code => .installOp (π o) (Code.ren π code)
  | .seal r o => .seal (π r) (π o)
  | .unseal r o => .unseal (π r) (π o)
  | .installGuard c code g => .installGuard (π c) (Formula.ren π code) (π g)
  | .removeGuard c => .removeGuard (π c)
  | .grant g b H kind b0 b1 rev => .grant (π g) b (H.map π) kind b0 b1 rev
  | .revoke g => .revoke (π g)
  | .name s r => .name s (π r)
  | .unname s => .unname s

/-- π on a working copy. -/
def WS.ren (π : Nat → Nat) (ws : WS Formula Query) : WS Formula Query :=
  ⟨ws.F.map (Fact.ren π), ws.alloc.map π, ws.regc.map π, ws.newGuards.map (Gg π)⟩

theorem MResEquiv.refl : ∀ r : MRes Formula Query, MResEquiv r r
  | .ok _ _ => ⟨SetEq.refl _, SetEq.refl _, rfl⟩
  | .unauthorized _ => rfl
  | .install _ => SetEq.refl _
  | .inadmissible => trivial

section Ops
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ

theorem fresh_ren (alloc zs : List Nat) : fresh (alloc.map π) (zs.map π) = fresh alloc zs := by
  unfold fresh
  simp only [nodup_map_inj hπ, List.all_map, Function.comp_def, mem_mapπ_iff hπ]

include hG

theorem H1_ren (F : List FactL) (ids m : List Nat) :
    H1 L0 (F.map (Fact.ren π)) (ids.map π) (m.map π) = H1 L0 F ids m := by
  unfold H1
  rw [live_ren hG]
  simp only [List.all_map, Function.comp_def, mem_mapπ_iff hπ, mem_gen_ren hG hπ]

omit hG in
theorem H2_ren (F : List FactL) (hs : List Nat) : H2 (F.map (Fact.ren π)) (hs.map π) = H2 F hs := by
  unfold H2
  simp only [List.all_map, Function.comp_def, registered_ren hπ]

omit hπ hG in
theorem allRefs_ren (c : Code Formula Query) :
    Code.allRefs L0 (Code.ren π c) = (Code.allRefs L0 c).map (Ref.ren π) := by
  simp [Code.allRefs, Code.ren, List.map_flatMap, List.flatMap_map, Query.ren]

omit hπ hG in
theorem refsIn_ren (rs : List Ref) (H : List Nat) (hπ : ∀ a b, π a = π b → a = b) :
    refsIn (rs.map (Ref.ren π)) (H.map π) = refsIn rs H := by
  unfold refsIn
  rw [List.all_map]; congr 1; funext r
  cases r <;> simp only [Function.comp_apply, Ref.ren, mem_mapπ_iff hπ]

omit hπ hG in
theorem heads_ren (c : Code Formula Query) : Code.heads L0 (Code.ren π c) = (Code.heads L0 c).map π := by
  simp [Code.heads, allRefs_ren, List.map_map, Function.comp_def]
  simp [Code.ren]

omit hπ hG in
theorem mapM_sortOf_ren (xs : List (Nat × Srt)) (asig : List Srt) :
    ∀ ts : List Term, (ts.map (Term.ren π)).mapM (Term.sortOf xs asig) = ts.mapM (Term.sortOf xs asig)
  | [] => rfl
  | t :: ts => by simp [List.mapM_cons, mapM_sortOf_ren xs asig ts]

omit hπ hG in
theorem outSorts_ren (asig : List Srt) (q : Query) : Query.outSorts asig (Query.ren π q) = Query.outSorts asig q := by
  simp only [Query.outSorts, Query.ren, mapM_sortOf_ren]

omit hπ hG in
theorem progOK_ren (nA nW : Nat) (ars : List Nat) (b : Bool) (φ : Formula) :
    Formula.progOK nA nW ars b (Formula.ren π φ) = Formula.progOK nA nW ars b φ := by
  simp [Formula.progOK]

omit hπ hG in
theorem progOKQ_ren (nA nW : Nat) (ars : List Nat) (b : Bool) (q : Query) :
    Query.progOK nA nW ars b (Query.ren π q) = Query.progOK nA nW ars b q := by
  simp [Query.progOK, Query.ren, progOK_ren]

theorem codeOK_ren (F : List FactL) (c : Code Formula Query) :
    codeOK L0 (F.map (Fact.ren π)) (Code.ren π c) = codeOK L0 F c := by
  unfold codeOK
  rw [allRefs_ren, show (Code.ren π c).Rd = c.Rd.map π from rfl, refsIn_ren _ _ hπ]
  have hars : (Code.ren π c).N.map L0.arity = c.N.map L0.arity := by
    simp [Code.ren, List.map_map, Function.comp_def, Query.ren, L0]
  rw [hars]
  have hDI : ((Code.ren π c).Dl ++ (Code.ren π c).In) =
      (c.Dl ++ c.In).map (fun e => (π e.1, Query.ren π e.2)) := by simp [Code.ren]
  rw [hDI]
  simp only [Code.ren, List.all_map, Function.comp_def, mem_mapπ_iff hπ, isMetaHead_ren hG hπ,
    registered_ren hπ, sortsOf_ren hπ, List.map_map]
  simp only [show L0.progOK = Formula.progOK from rfl, show L0.progOKQ = Query.progOK from rfl,
    show L0.outSorts = Query.outSorts from rfl, progOK_ren, progOKQ_ren, outSorts_ren]
  congr 3
  · rw [show (fun x : Nat × Query => (π x.1, Query.ren π x.2).1) = π ∘ Prod.fst from rfl, ← List.map_map]
    simp only [nodup_map_inj hπ]
  · rw [show (fun x : Nat × Query => (π x.1, Query.ren π x.2).1) = π ∘ Prod.fst from rfl, ← List.map_map]
    simp only [nodup_map_inj hπ]

omit hG in
theorem addF_ren (F : List FactL) (f : FactL) : addF (F.map (Fact.ren π)) (Fact.ren π f) = (addF F f).map (Fact.ren π) := by
  unfold addF
  by_cases h : f ∈ F
  · rw [if_pos ((mem_ren_iff hπ).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((mem_ren_iff hπ).1 h')), if_neg h, List.map_append]; rfl

omit hπ hG in
theorem cvocab_ren (κ : Formula) : L0.cvocab (Formula.ren π κ) = L0.cvocab κ := by
  simp [L0]

omit hπ hG in
theorem stateC_ren (κ : Formula) : L0.stateC (Formula.ren π κ) = L0.stateC κ := by
  show Formula.stateC _ = Formula.stateC _
  unfold Formula.stateC
  rw [Formula.refs_ren, List.all_map, Formula.usesPrin_ren, Formula.usesInvk_ren]
  congr 1; congr 1
  show κ.refs.all (isPost ∘ Ref.ren π) = κ.refs.all isPost
  congr 1; funext r; cases r <;> rfl

theorem guardAuth_ren (p : Nat) (ws : WS Formula Query) (κ : Formula) (g : Nat) :
    guardAuth L0 p (WS.ren π ws) (Formula.ren π κ) (π g) = guardAuth L0 p ws κ g := by
  unfold guardAuth
  simp only [WS.ren, scope_ren hπ hG, cvocab_ren, stateC_ren, List.all_map, Function.comp_def,
    isMetaHead_ren hG hπ, owns_ren hπ, hasMode_ren hπ, mem_mapπ_iff hπ, grantOf_ren hπ, guardUnder_ren hπ,
    List.map_eq_nil_iff]
  have hs : decide (π g = SELF) = decide (g = SELF) := decide_eq_decide.2 (self_ren hG hπ g)
  have hs' : decide (π g ≠ SELF) = decide (g ≠ SELF) := decide_eq_decide.2 (not_congr (self_ren hG hπ g))
  rw [hs, hs']
  cases grantOf ws.F g <;> simp [GrantP.ren, mem_mapπ_iff hπ]

theorem removeAuth_ren (p : Nat) (F : List FactL) (q g : Nat) (κ : Formula) :
    removeAuth L0 p (F.map (Fact.ren π)) q (π g) (Formula.ren π κ) = removeAuth L0 p F q g κ := by
  unfold removeAuth
  simp only [scope_ren hπ hG, List.all_map, List.any_map, Function.comp_def, hasMode_ren hπ, owns_ren hπ,
    grantOf_ren hπ]
  have hs : decide (π g = SELF) = decide (g = SELF) := decide_eq_decide.2 (self_ren hG hπ g)
  have hs' : decide (π g ≠ SELF) = decide (g ≠ SELF) := decide_eq_decide.2 (not_congr (self_ren hG hπ g))
  rw [hs, hs']
  cases grantOf F g <;> simp [GrantP.ren, mem_mapπ_iff hπ]

end Ops

section Apply
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ hG

theorem H1_fact (F : List FactL) (f : FactL) (m : List Nat) :
    H1 L0 (F.map (Fact.ren π)) (Fact.idents L0 (Fact.ren π f)) (m.map π) = H1 L0 F (Fact.idents L0 f) m := by
  rw [Fact.idents_ren hG, H1_ren hπ hG]

theorem guardAuth_ren' (p : Nat) (ws : WS Formula Query) (κ : Formula) (g : Nat) :
    guardAuth L0 p ⟨ws.F.map (Fact.ren π), ws.alloc.map π, ws.regc.map π, ws.newGuards.map (Gg π)⟩
      (Formula.ren π κ) (π g) = guardAuth L0 p ws κ g :=
  guardAuth_ren hπ hG p ws κ g

omit hG in
theorem fresh_ren1 (alloc : List Nat) (a : Nat) : fresh (alloc.map π) [π a] = fresh alloc [a] :=
  fresh_ren hπ alloc [a]

omit hG in
theorem ne_ren (f g : FactL) : decide (Fact.ren π f ≠ Fact.ren π g) = decide (f ≠ g) :=
  decide_eq_decide.2 (not_congr ⟨Fact.ren_inj hπ _ _, fun h => h ▸ rfl⟩)

omit hG in
theorem any_ren_of {P : FactL → Bool} (F : List FactL) (hP : ∀ f, P (Fact.ren π f) = P f) :
    (F.map (Fact.ren π)).any P = F.any P := by
  rw [List.any_map]; congr 1; funext f; exact hP f

theorem applyOp_ren (p : Nat) (ws : WS Formula Query) (op : MetaOp Formula Query) :
    applyOp L0 p (WS.ren π ws) (MetaOp.ren π op) = (applyOp L0 p ws op).map (WS.ren π) := by
  cases op with
  | register rs sorts mode =>
    simp only [applyOp, MetaOp.ren, WS.ren, fresh_ren hπ, List.length_map, ne_eq, List.map_eq_nil_iff]
    split <;> rename_i h <;> simp [h, WS.ren, List.zip_map_left, List.map_map, Function.comp_def, Fact.ren]
  | installOp o code =>
    have h1 : H1 L0 (ws.F.map (Fact.ren π)) (Fact.idents L0 (Fact.op (π o) p (Code.ren π code))) [π o] =
        H1 L0 ws.F (Fact.idents L0 (Fact.op o p code)) [o] := H1_fact hπ hG ws.F (.op o p code) [o]
    simp only [applyOp, MetaOp.ren, WS.ren, fresh_ren1 hπ, codeOK_ren hπ hG, heads_ren, H2_ren hπ, h1]
    split <;> rename_i h <;> simp [h, WS.ren, Fact.ren]
  | «seal» r o =>
    have h1 : H1 L0 (ws.F.map (Fact.ren π)) (Fact.idents L0 (Fact.seal (π r) (π o) : FactL)) [] =
        H1 L0 ws.F (Fact.idents L0 (Fact.seal r o : FactL)) [] := H1_fact hπ hG ws.F (.seal r o) []
    simp only [applyOp, MetaOp.ren, WS.ren, owns_ren hπ, hasMode_ren hπ, mem_mapπ_iff hπ, h1]
    rw [findOp_ren hπ]
    cases findOp ws.F o with
    | none => simp
    | some code =>
      simp only [Option.map_some, Code.ren, mem_mapπ_iff hπ]
      split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none, Bool.false_eq_true, Option.some.injEq, WS.ren, WS.mk.injEq]
      exact ⟨addF_ren hπ ws.F (.seal r o), trivial, trivial, trivial⟩
  | «unseal» r o =>
    simp only [applyOp, MetaOp.ren, WS.ren, owns_ren hπ, hasMode_ren hπ]
    split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none, Bool.false_eq_true, Option.some.injEq, WS.ren, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    exact filter_map_comm (p' := fun f => decide (f ≠ Fact.seal (π r) (π o))) (p := fun f => decide (f ≠ Fact.seal r o))
      (fun f => ne_ren hπ f (.seal r o)) _
  | installGuard c κ g =>
    have h1 : H1 L0 (ws.F.map (Fact.ren π)) (Fact.idents L0 (Fact.guard (π c) p (π g) (Formula.ren π κ))) [π c] =
        H1 L0 ws.F (Fact.idents L0 (Fact.guard c p g κ)) [c] := H1_fact hπ hG ws.F (.guard c p g κ) [c]
    simp only [applyOp, MetaOp.ren, WS.ren, fresh_ren1 hπ, guardAuth_ren' hπ hG, scope_ren hπ hG, H2_ren hπ, h1]
    split <;> rename_i h <;> simp [h, WS.ren, Fact.ren, Gg]
  | removeGuard c =>
    simp only [applyOp, MetaOp.ren, WS.ren]
    rw [guardOf_ren hπ]
    cases guardOf ws.F c with
    | none => rfl
    | some e =>
      obtain ⟨q, g, κ⟩ := e
      simp only [Option.map_some, removeAuth_ren hπ hG]
      split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none, Bool.false_eq_true, Option.some.injEq, WS.ren, WS.mk.injEq]
      refine ⟨?_, trivial, trivial, trivial⟩
      exact filter_map_comm (p' := fun f => decide (f ≠ Fact.guard (π c) q (π g) (Formula.ren π κ)))
        (p := fun f => decide (f ≠ Fact.guard c q g κ)) (fun f => ne_ren hπ f (.guard c q g κ)) _
  | grant g b H kind b0 b1 rev =>
    have h1 : H1 L0 (ws.F.map (Fact.ren π)) (Fact.idents L0 (Fact.grant (π g) p b (H.map π) kind b0 b1 rev)) [π g] =
        H1 L0 ws.F (Fact.idents L0 (Fact.grant g p b H kind b0 b1 rev)) [g] :=
      H1_fact hπ hG ws.F (.grant g p b H kind b0 b1 rev) [g]
    simp only [applyOp, MetaOp.ren, WS.ren, fresh_ren1 hπ, ne_eq, List.map_eq_nil_iff, List.all_map,
      Function.comp_def, owns_ren hπ, hasMode_ren hπ, mem_mapπ_iff hπ, H2_ren hπ, h1]
    split <;> rename_i h <;> simp [h, WS.ren, Fact.ren]
  | revoke g =>
    have hgo : grantOf (WS.ren π ws).F (π g) = (grantOf ws.F g).map (GrantP.ren π) := grantOf_ren hπ ws.F g
    simp only [applyOp, MetaOp.ren, hgo]
    cases grantOf ws.F g with
    | none => rfl
    | some e =>
      simp only [Option.map_some, GrantP.ren]
      split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none, Bool.false_eq_true, Option.some.injEq, WS.ren, WS.mk.injEq]
      refine ⟨?_, trivial, trivial, trivial⟩
      apply filter_map_comm; intro f; cases f <;> simp [Fact.ren, pinj hπ]
  | name s r =>
    have h1 : H1 L0 (ws.F.map (Fact.ren π)) (Fact.idents L0 (Fact.name p s (π r) : FactL)) [] =
        H1 L0 ws.F (Fact.idents L0 (Fact.name p s r : FactL)) [] := H1_fact hπ hG ws.F (.name p s r) []
    simp only [applyOp, MetaOp.ren, WS.ren, owns_ren hπ, h1]
    rw [any_ren_of hπ _ (fun f => by cases f <;> rfl)]
    split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none, Bool.false_eq_true, Option.some.injEq, WS.ren, WS.mk.injEq]
    exact ⟨by simp [Fact.ren], trivial, trivial, trivial⟩
  | unname s =>
    simp only [applyOp, MetaOp.ren]
    rw [show ∀ P : FactL → Bool, (∀ f, P (Fact.ren π f) = P f) → (WS.ren π ws).F.any P = ws.F.any P from
      fun P hP => any_ren_of hπ ws.F hP]
    rotate_left
    · intro f; cases f <;> rfl
    split <;> rename_i h <;> simp only [h, ↓reduceIte, Option.map_some, Option.map_none, Bool.false_eq_true, Option.some.injEq, WS.ren, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    apply filter_map_comm; intro f; cases f <;> rfl

end Apply

section Commit
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ hG

theorem applyOps_ren (p : Nat) : ∀ (ops : List (MetaOp Formula Query)) (ws : WS Formula Query) (i : Nat),
    applyOps L0 p (WS.ren π ws) (ops.map (MetaOp.ren π)) i = (applyOps L0 p ws ops i).map (WS.ren π)
  | [], ws, i => rfl
  | op :: ops, ws, i => by
    simp only [List.map_cons, applyOps, applyOp_ren hπ hG]
    cases applyOp L0 p ws op with
    | none => rfl
    | some ws' => exact applyOps_ren p ops ws' (i + 1)

theorem installFails_ren (p : Nat) (ws : WS Formula Query) :
    installFails L0 p (WS.ren π ws) = (installFails L0 p ws).map π := by
  have hm : ∀ c g κ, (Fact.guard (π c) p (π g) (Formula.ren π κ) ∈ ws.F.map (Fact.ren π)) ↔
      Fact.guard c p g κ ∈ ws.F := fun c g κ => mem_ren_iff hπ (f := Fact.guard c p g κ)
  have he : ∀ κ, L0.eval (Formula.ren π κ) (idS (ws.F.map (Fact.ren π))) (metaParams p) =
      L0.eval κ (idS ws.F) (metaParams p) := fun κ => (eval_ren hπ (idS_ren hπ ws.F) κ (metaParams p)).1
  show dedup (((ws.newGuards.map (Gg π)).filter (fun e => decide (Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F.map (Fact.ren π)) &&
    !L0.eval e.2.2 (idS (ws.F.map (Fact.ren π))) (metaParams p))).map Prod.fst) = _
  unfold installFails
  rw [filter_map_comm (p := fun e => decide (Fact.guard e.1 p e.2.1 e.2.2 ∈ ws.F) &&
    !L0.eval e.2.2 (idS ws.F) (metaParams p)) (fun e => by simp only [Gg, hm, he]), List.map_map,
    show (Prod.fst ∘ Gg π) = π ∘ Prod.fst from rfl, ← List.map_map, dedup_map hπ]

omit hG in
theorem mints_ren (op : MetaOp Formula Query) : (MetaOp.ren π op).mints = op.mints.map π := by
  cases op <;> rfl

omit hG in
theorem admissibleM_ren (alloc : List Nat) (ops : List (MetaOp Formula Query)) :
    admissibleM (alloc.map π) (ops.map (MetaOp.ren π)) = admissibleM alloc ops := by
  unfold admissibleM
  rw [List.flatMap_map]
  simp only [mints_ren hπ]
  rw [← List.map_flatMap, fresh_ren hπ]

theorem metaCommit_ren (σ : StL) (p : Nat) (ops : List (MetaOp Formula Query)) :
    metaCommit L0 (State.ren π σ) p (ops.map (MetaOp.ren π)) = MRes.ren π (metaCommit L0 σ p ops) := by
  have h0 : (⟨(State.ren π σ).F, (State.ren π σ).alloc, [], []⟩ : WS Formula Query) =
      WS.ren π ⟨σ.F, σ.alloc, [], []⟩ := rfl
  unfold metaCommit
  rw [h0, applyOps_ren hπ hG, show (State.ren π σ).alloc = σ.alloc.map π from rfl, admissibleM_ren hπ]
  cases admissibleM σ.alloc ops
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases applyOps L0 p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
    | error i => rfl
    | ok ws =>
      simp only [Except.map, installFails_ren hπ hG, ne_eq, List.map_eq_nil_iff]
      split
      · rfl
      · simp only [MRes.ren, State.ren, WS.ren, List.flatMap_map, mints_ren hπ, List.map_flatMap]

/-! ### Placeholders -/

omit hπ hG in
theorem PH.res_ren (prev : List (List Nat)) (x : PH) :
    PH.res (prev.map (List.map π)) (PH.ren π x) = (PH.res prev x).map π := by
  cases x with
  | lit x => rfl
  | ph i j =>
    simp only [PH.res, PH.ren, List.getElem?_map]
    cases prev[i]? with
    | none => rfl
    | some l => simp [List.getElem?_map]

omit hπ hG in
theorem mapM_res_ren (prev : List (List Nat)) : ∀ H : List PH,
    (H.map (PH.ren π)).mapM (PH.res (prev.map (List.map π))) = (H.mapM (PH.res prev)).map (List.map π)
  | [] => rfl
  | x :: H => by
    simp only [List.map_cons, List.mapM_cons, PH.res_ren, mapM_res_ren prev H]
    cases PH.res prev x <;> cases H.mapM (PH.res prev) <;> rfl

omit hπ hG in
theorem resolveOne_ren (prev : List (List Nat)) (mine : List Nat) (op : MetaOpP Formula Query) :
    resolveOne (prev.map (List.map π)) (mine.map π) (MetaOpP.ren π op) = (resolveOne prev mine op).map (MetaOp.ren π) := by
  cases op with
  | register sorts mode => rfl
  | installOp code => rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl
  | «seal» r o =>
    simp only [resolveOne, MetaOpP.ren, PH.res_ren]
    cases PH.res prev r <;> cases PH.res prev o <;> rfl
  | «unseal» r o =>
    simp only [resolveOne, MetaOpP.ren, PH.res_ren]
    cases PH.res prev r <;> cases PH.res prev o <;> rfl
  | installGuard code g =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, MetaOpP.ren, List.map_cons, List.map_nil, PH.res_ren]
      cases PH.res prev g <;> rfl
    · rfl
  | removeGuard c =>
    simp only [resolveOne, MetaOpP.ren, PH.res_ren]; cases PH.res prev c <;> rfl
  | grant b H kind b0 b1 rev =>
    rcases mine with _ | ⟨a, _ | ⟨b', t⟩⟩
    · rfl
    · simp only [resolveOne, MetaOpP.ren, List.map_cons, List.map_nil, mapM_res_ren]
      cases H.mapM (PH.res prev) <;> rfl
    · rfl
  | revoke g => simp only [resolveOne, MetaOpP.ren, PH.res_ren]; cases PH.res prev g <;> rfl
  | name s r => simp only [resolveOne, MetaOpP.ren, PH.res_ren]; cases PH.res prev r <;> rfl
  | unname s => rfl

omit hπ hG in
theorem nMints_ren (op : MetaOpP Formula Query) : (MetaOpP.ren π op).nMints = op.nMints := by
  cases op <;> rfl

omit hπ hG in
theorem resolveGo_ren : ∀ (ops : List (MetaOpP Formula Query)) (prev : List (List Nat)) (i : Nat) (M : List Nat),
    resolveGo (prev.map (List.map π)) i (ops.map (MetaOpP.ren π)) (M.map π) =
      (resolveGo prev i ops M).map (List.map (MetaOp.ren π))
  | [], _, _, _ => rfl
  | op :: ops, prev, i, M => by
    simp only [List.map_cons, resolveGo, nMints_ren, ← List.map_take, ← List.map_drop, resolveOne_ren]
    cases resolveOne prev (M.take op.nMints) op with
    | none => rfl
    | some op' =>
      simp only [Option.map_some]
      rw [show prev.map (List.map π) ++ [(M.take op.nMints).map π] = (prev ++ [M.take op.nMints]).map (List.map π)
        by simp, resolveGo_ren ops]
      cases resolveGo (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) <;> rfl

omit hπ hG in
theorem resolveP_ren (ops : List (MetaOpP Formula Query)) (M : List Nat) :
    resolveP (ops.map (MetaOpP.ren π)) (M.map π) = (resolveP ops M).map (List.map (MetaOp.ren π)) :=
  resolveGo_ren ops [] 0 M

omit hπ hG in
theorem PH.lits_ren (x : PH) : (PH.ren π x).lits = x.lits.map π := by cases x <;> rfl

omit hπ hG in
theorem litIdents_ren (op : MetaOpP Formula Query) :
    (MetaOpP.ren π op).litIdents L0 = (op.litIdents L0).map π := by
  cases op <;> simp [MetaOpP.ren, MetaOpP.litIdents, PH.lits_ren, Code.idents_ren, Formula.idents_ren,
    List.flatMap_map, List.map_flatMap]

omit hπ hG in
theorem litsP_ren (ops : List (MetaOpP Formula Query)) :
    litsP L0 (ops.map (MetaOpP.ren π)) = (litsP L0 ops).map π := by
  unfold litsP
  rw [List.flatMap_map]; simp only [litIdents_ren]; rw [← List.map_flatMap]

theorem admissibleMP_ren (σ : StL) (ops : List (MetaOpP Formula Query)) (M : List Nat) :
    admissibleMP L0 (State.ren π σ) (ops.map (MetaOpP.ren π)) (M.map π) = admissibleMP L0 σ ops M := by
  unfold admissibleMP
  rw [litsP_ren, admissible_ren hπ hG, List.length_map, List.map_map]
  simp only [Function.comp_def, nMints_ren]

/-- **MC-T2c for meta-commits, exact form.** -/
theorem metaCommitP_ren (σ : StL) (p : Nat) (ops : List (MetaOpP Formula Query)) (M : List Nat) :
    metaCommitP L0 (State.ren π σ) p (ops.map (MetaOpP.ren π)) (M.map π) = MRes.ren π (metaCommitP L0 σ p ops M) := by
  unfold metaCommitP
  rw [admissibleMP_ren hπ hG, resolveP_ren]
  cases admissibleMP L0 σ ops M
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases resolveP ops M with
    | error i => rfl
    | ok ops' => exact metaCommit_ren hπ hG σ p ops'

end Commit

/-- **MC-T2c (meta-commits), as stated in `Equivariance.lean`: proved.** -/
theorem coreEquivariantMeta : CoreEquivariantMeta := by
  intro π hP σ p ops M
  rw [metaCommitP_ren hP.1 hP.2.2]
  exact MResEquiv.refl _

end Quintessence.C43
