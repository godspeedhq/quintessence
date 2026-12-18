import Quintessence.C5.Cost5Gen
import Quintessence.C43.EquivFacts

/-!
# RC-11 (invocation half): C-5's `invoke` commutes with Ident renamings, step by step

Status: **Machine-checked** (phase 3). Spec: `foundations/candidates/C-5.4.md` FS-7 (Δ4), §3.3
RC-11 ("invocation set-extensionality and equivariance; reachability under renaming"), RC-10
(determinism / mint renaming), RC-20 (G1b needs `π·σ` reachable). C-4.12 analogue:
`C43/EquivInvoke.lean` (`invoke_ren`, MC-T2c invocations), whose proof structure is re-run here.

The proof is **generic in the logic** (as `InvokeUp.Emb` is): `LRen L π` packages what the core
needs from a logic under an injective π — formula and query renamings `rF`, `rQ` (injective), and
`eval`, `cost`, `evalQ`, `refs`, `idents`, `identsQ` commuting with π on structures related
exactly (`S′(π·r) = π·S(r)`) and parameters `π̄′ = π·π̄` (`Rel` arguments renamed inside).

* `LRen.invoke_ren` — **step-by-step `invoke` equivariance (exact)**: for every injective π fixing
  `Gen`, every state σ, principal `p`, operation `o`, argument list (atoms and `Rel` values),
  witness list and allocator choices `zf`, `zf′` with `zf′(π·e) = π(zf e)` on the step-6 mint
  requests, `invoke L (π·σ) p (π o) (π·args) (π·w) zf′ = π·(invoke L σ p o args w zf)`: every
  label, the post-state, `Z`, the outputs; steps 1–10 each shown (`*_ren` lemmas);
* `LRen.stepInv_ren` — an invocation step `σ → σ′` gives an invocation step `π·σ → π·σ′`
  (the choice `zf′ := π ∘ zf ∘ π⁻¹` built with a left inverse, so π need not be onto);
* `renL5` — the L₅ instance, for every `H` and every cost `c` that is renaming-invariant;
  `renL5E` with `c := E₅^{64}` (`cost5`) **with no hypothesis** (by `Cost5Gen.cost5_generic`);
  `invoke_ren_L5E`, `stepInv_ren_L5E` the headline instances.

**Not covered:** meta-commits (FS-6; C-4.12's `EquivMeta`), so **reachability of π·σ** (RC-11's
second half, needed by RC-20) is still open; RC-10's mint-renaming lemma is not ported.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq Mode Kind GrantP cellsV cellsT renLL
  genesisIds SELF REL OP SEAL GUARD GRANT NAME)

/-! ## Renamings of the syntax of L₅ (composition, injectivity, idents) -/

theorem Term.ren_comp5 (f g : Nat → Nat) (t : Term) : Term.ren g (Term.ren f t) = Term.ren (g ∘ f) t := by
  induction t <;> simp_all [Term.ren, C43.Val.ren_comp]

theorem Formula.ren_comp5 (f g : Nat → Nat) (φ : Formula) :
    Formula.ren g (Formula.ren f φ) = Formula.ren (g ∘ f) φ := by
  induction φ <;> simp_all [Formula.ren, C43.Ref.ren_comp, Term.ren_comp5, List.map_map, Function.comp_def]

theorem Query.ren_comp5 (f g : Nat → Nat) (q : Query) : Query.ren g (Query.ren f q) = Query.ren (g ∘ f) q := by
  cases q; simp [Query.ren, Formula.ren_comp5, Term.ren_comp5, List.map_map, Function.comp_def]

theorem Formula.ren_inj5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) :
    ∀ a b, Formula.ren π a = Formula.ren π b → a = b :=
  C43.inj_of_linv (g := Formula.ren (C43.linv π)) fun x => by
    rw [Formula.ren_comp5, C43.linv_comp hπ, Formula.ren_id5]

theorem Query.ren_inj5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) :
    ∀ a b, Query.ren π a = Query.ren π b → a = b :=
  C43.inj_of_linv (g := Query.ren (C43.linv π)) fun x => by
    rw [Query.ren_comp5, C43.linv_comp hπ, Query.ren_id5]

theorem Formula.idents_ren5 (π : Nat → Nat) (φ : Formula) :
    Formula.idents (Formula.ren π φ) = (Formula.idents φ).map π := by
  simp [Formula.idents, List.map_map, Function.comp_def, C43.filterMap_ident_ren]

theorem Query.idents_ren5 (π : Nat → Nat) (q : Query) :
    Query.idents (Query.ren π q) = (Query.idents q).map π := by
  simp [Query.idents, Query.ren, List.map_map, Function.comp_def, C43.filterMap_ident_ren]

/-! ## What the core needs from a logic under a renaming -/

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- A renaming π of a C-5 core logic: formula/query renamings commuting with every logic
operation the FS-7 step reads, on exactly related structures and `π̄′ = π·π̄`. -/
structure LRen (L : Logic5 Fm Qm) (π : Nat → Nat) where
  rF : Fm → Fm
  rQ : Qm → Qm
  injF : ∀ a b, rF a = rF b → a = b
  injQ : ∀ a b, rQ a = rQ b → a = b
  eval : ∀ φ (S S' : Struct) (P : Params), (∀ r, S' (r.ren π) = renLL π (S r)) →
    L.eval (rF φ) S' (P.ren π) = L.eval φ S P
  cost : ∀ φ (S S' : Struct) (P : Params), (∀ r, S' (r.ren π) = renLL π (S r)) →
    L.cost (rF φ) S' (P.ren π) = L.cost φ S P
  evalQ : ∀ q (S S' : Struct) (P : Params), (∀ r, S' (r.ren π) = renLL π (S r)) →
    L.evalQ (rQ q) S' (P.ren π) = renLL π (L.evalQ q S P)
  refs : ∀ φ, L.refs (rF φ) = (L.refs φ).map (Ref.ren π)
  idents : ∀ φ, L.idents (rF φ) = (L.idents φ).map π
  identsQ : ∀ q, L.identsQ (rQ q) = (L.identsQ q).map π

/-- `π·w`. -/
def wren5 (π : Nat → Nat) (w : List (Nat × List Val)) : List (Nat × List Val) :=
  w.map (fun e => (e.1, e.2.map (Val.ren π)))

/-- π on a mint request `(j, t̄)`. -/
def Tg5 (π : Nat → Nat) (e : Nat × List Val) : Nat × List Val := (e.1, e.2.map (Val.ren π))

/-- π on a mint triple `(j, t̄, z)`. -/
def Zg5 (π : Nat → Nat) (e : Nat × List Val × Nat) : Nat × List Val × Nat :=
  (e.1, e.2.1.map (Val.ren π), π e.2.2)

/-! ## FS-7 decomposed into step functions (as `C43/Dependence.lean`) -/

section Dep
variable (L : Logic5 Fm Qm) (code : Code Fm Qm) (p o : Nat) (args : List AVal)
  (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

def P0of : Params := ⟨args, w, [], .prin p, none⟩
def Tof (F : List (Fact Fm Qm)) : List (Nat × List Val) :=
  mintReqs L code.N (progS F code.Rd) (P0of p args w)
def Zof (F : List (Fact Fm Qm)) : List (Nat × List Val × Nat) :=
  (Tof L code p args w F).map fun e => (e.1, e.2, zf e)
def zsOf (F : List (Fact Fm Qm)) : List Nat := (Zof L code p args w zf F).map (fun e => e.2.2)
def P1of (F : List (Fact Fm Qm)) : Params := { P0of p args w with minted := Zof L code p args w zf F }
def delOf (F : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  deltaFacts L code code.Dl (progS F code.Rd) (P1of L code p args w zf F)
def insOf (F : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  deltaFacts L code code.In (progS F code.Rd) (P1of L code p args w zf F)
def FpOf (F : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  applyΔ F (delOf L code p args w zf F) (insOf L code p args w zf F)
def dmOf (F : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  F.filter (fun f => decide (f ∉ FpOf L code p args w zf F))
def dpOf (F : List (Fact Fm Qm)) : List (Fact Fm Qm) :=
  (FpOf L code p args w zf F).filter (fun f => decide (f ∉ F))
def HOf (F : List (Fact Fm Qm)) : List Nat :=
  dedup ((dmOf L code p args w zf F ++ dpOf L code p args w zf F).map Fact.head |>.filter
    (fun h => !sealedBy F h o))
def IOf (F : List (Fact Fm Qm)) : List Nat :=
  dedup (((dpOf L code p args w zf F).flatMap Fact.vals).filter
    (fun i => decide (i ∉ liveRd code.Rd F) && decide (i ∉ zsOf L code p args w zf F)))
def BOf (F : List (Fact Fm Qm)) : List Nat :=
  vetoB L F (FpOf L code p args w zf F) (dmOf L code p args w zf F) (dpOf L code p args w zf F) p o
def VOf (F : List (Fact Fm Qm)) : List Nat :=
  vetoV L F (FpOf L code p args w zf F) (dmOf L code p args w zf F) (dpOf L code p args w zf F) p o
def outsOf (F : List (Fact Fm Qm)) : List (List (List Val)) :=
  code.Out.map fun q => L.evalQ q (progS (FpOf L code p args w zf F) code.Rd) (P1of L code p args w zf F)

end Dep

def core9 (wsh tb allA : Bool) (ff : Option Str) (fr : Bool) (H I B V : List Nat) (F' : List (Fact Fm Qm))
    (alloc : List Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))) : Res Fm Qm :=
  if !wsh then .malformed
  else if tb then .tooLarge
  else if !allA then .forged
  else match ff with
  | some l => .fail l
  | none =>
  if !fr then .inadmissible
  else if H ≠ [] then .sealed H
  else if I ≠ [] then .dead I
  else if B ≠ [] ∨ V ≠ [] then .veto B V
  else .ok ⟨F', alloc⟩ Z outs

theorem invoke_core (L : Logic5 Fm Qm) (code : Code Fm Qm) (p o : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (σ : State Fm Qm)
    (hop : findOp σ.F o = some code) :
    invoke L σ p o args w zf =
      core9 (wellShaped code args w) (tooBig code σ.F args w)
        ((argIdents args w).all (fun i => decide (i ∈ σ.alloc)))
        (firstFail L code.G (progS σ.F code.Rd) (P0of p args w))
        (admissible L σ (litsI o args w) (zsOf L code p args w zf σ.F))
        (HOf L code p o args w zf σ.F) (IOf L code p args w zf σ.F)
        (BOf L code p o args w zf σ.F) (VOf L code p o args w zf σ.F)
        (FpOf L code p args w zf σ.F) (σ.alloc ++ zsOf L code p args w zf σ.F)
        (Zof L code p args w zf σ.F) (outsOf L code p args w zf σ.F) := by
  unfold invoke
  rw [hop]
  rfl

namespace LRen
variable {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π)

/-! ## Renaming code, facts, states, results -/

def code (c : Code Fm Qm) : Code Fm Qm :=
  ⟨c.Asig, c.W.map π, c.Rd.map π, c.Wsig, c.β, c.G.map (fun g => (g.1, R.rF g.2)), c.N.map R.rQ,
    c.Dl.map (fun d => (π d.1, R.rQ d.2)), c.In.map (fun d => (π d.1, R.rQ d.2)), c.Out.map R.rQ⟩

def fact : Fact Fm Qm → Fact Fm Qm
  | .user h vs => .user (π h) (vs.map (Val.ren π))
  | .rel r p m s => .rel (π r) p m s
  | .op o p c => .op (π o) p (R.code c)
  | .seal r o => .seal (π r) (π o)
  | .guard c p g κ => .guard (π c) p (π g) (R.rF κ)
  | .grant g a b H k b0 b1 rev => .grant (π g) a b (H.map π) k b0 b1 rev
  | .name p s r => .name p s (π r)

/-- `π·σ`. -/
def st (σ : State Fm Qm) : State Fm Qm := ⟨σ.F.map R.fact, σ.alloc.map π⟩

/-- `π·res`. -/
def res : Res Fm Qm → Res Fm Qm
  | .ok σ Z outs => .ok (R.st σ) (Z.map (Zg5 π)) (outs.map (renLL π))
  | .sealed H => .sealed (H.map π)
  | .dead I => .dead (I.map π)
  | .veto B V => .veto (B.map π) (V.map π)
  | r => r

section Facts
variable (hπ : ∀ a b, π a = π b → a = b)
include hπ

theorem code_inj : ∀ c d, R.code c = R.code d → c = d := by
  intro c d h
  have pF : ∀ a b : Str × Fm, (a.1, R.rF a.2) = (b.1, R.rF b.2) → a = b := fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (R.injF _ _ h.2)
  have pQ : ∀ a b : Nat × Qm, (π a.1, R.rQ a.2) = (π b.1, R.rQ b.2) → a = b := fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (hπ _ _ h.1) (R.injQ _ _ h.2)
  cases c; cases d
  simp only [code, Code.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, map_inj_list hπ _ _ h2, map_inj_list hπ _ _ h3, h4, h5, map_inj_list pF _ _ h6,
    map_inj_list R.injQ _ _ h7, map_inj_list pQ _ _ h8, map_inj_list pQ _ _ h9, map_inj_list R.injQ _ _ h10⟩

theorem fact_inj : ∀ a b, R.fact a = R.fact b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [fact, reduceCtorEq, Fact.user.injEq, Fact.rel.injEq, Fact.op.injEq,
    Fact.seal.injEq, Fact.guard.injEq, Fact.grant.injEq, Fact.name.injEq] at h ⊢
  all_goals first
    | exact ⟨hπ _ _ h.1, map_inj_list (C43.ren_inj hπ) _ _ h.2⟩
    | exact ⟨hπ _ _ h.1, h.2⟩
    | exact ⟨hπ _ _ h.1, h.2.1, R.code_inj hπ _ _ h.2.2⟩
    | exact ⟨hπ _ _ h.1, hπ _ _ h.2⟩
    | exact ⟨hπ _ _ h.1, h.2.1, hπ _ _ h.2.2.1, R.injF _ _ h.2.2.2⟩
    | exact ⟨hπ _ _ h.1, h.2.1, h.2.2.1, map_inj_list hπ _ _ h.2.2.2.1, h.2.2.2.2⟩
    | exact ⟨h.1, h.2.1, hπ _ _ h.2.2⟩

theorem mem_fact_iff {F : List (Fact Fm Qm)} {f : Fact Fm Qm} : R.fact f ∈ F.map R.fact ↔ f ∈ F :=
  C43.mem_map_inj (R.fact_inj hπ)

theorem mem_mapπ {l : List Nat} {i : Nat} : π i ∈ l.map π ↔ i ∈ l := C43.mem_map_inj hπ

theorem rows_ren (F : List (Fact Fm Qm)) (h : Nat) :
    rows (F.map R.fact) (π h) = renLL π (rows F h) := by
  unfold rows renLL
  rw [List.filterMap_map, List.map_filterMap]
  congr 1; funext f
  cases f <;> simp [fact, C43.pinj hπ, apply_ite]

theorem progS_ren (F : List (Fact Fm Qm)) (Rd : List Nat) (r : Ref) :
    progS (F.map R.fact) (Rd.map π) (r.ren π) = renLL π (progS F Rd r) := by
  cases r with
  | pre h => by_cases hh : h ∈ Rd <;> simp [progS, Ref.ren, hh, C43.mem_map_inj hπ, R.rows_ren hπ, renLL]
  | _ => rfl

theorem conS_ren (F F' dm dp : List (Fact Fm Qm)) (r : Ref) :
    conS (F.map R.fact) (F'.map R.fact) (dm.map R.fact) (dp.map R.fact) (r.ren π) =
      renLL π (conS F F' dm dp r) := by
  cases r <;> simp [conS, Ref.ren, R.rows_ren hπ]

theorem opOf_ren (F : List (Fact Fm Qm)) (i : Nat) :
    opOf (F.map R.fact) (π i) = (opOf F i).map (fun e => (e.1, R.code e.2)) := by
  unfold opOf
  rw [← uniq?_map (fun a b h => by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    simp only [Prod.mk.injEq] at h
    rw [h.1, R.code_inj hπ _ _ h.2])]
  rw [List.filterMap_map, List.map_filterMap]
  congr 2; funext f
  cases f <;> simp [fact, C43.pinj hπ, apply_ite]

theorem findOp_ren (F : List (Fact Fm Qm)) (o : Nat) :
    findOp (F.map R.fact) (π o) = (findOp F o).map R.code := by
  unfold findOp; rw [R.opOf_ren hπ]; cases opOf F o <;> rfl

theorem grantOf_ren (F : List (Fact Fm Qm)) (i : Nat) :
    grantOf (F.map R.fact) (π i) = (grantOf F i).map (C43.GrantP.ren π) := by
  unfold grantOf
  rw [← uniq?_map (fun a b h => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
    simp only [C43.GrantP.ren, GrantP.mk.injEq] at h
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
    rw [e1, e2, map_inj_list hπ _ _ e3, e4, e5, e6, e7])]
  rw [List.filterMap_map, List.map_filterMap]
  congr 2; funext f
  cases f <;> simp [fact, C43.pinj hπ, apply_ite, C43.GrantP.ren]

theorem fuel_ren (F : List (Fact Fm Qm)) (g δ : Nat) : fuel (F.map R.fact) (π g) δ = fuel F g δ := by
  unfold fuel; rw [R.grantOf_ren hπ]; cases grantOf F g <;> rfl

theorem sealedBy_ren (F : List (Fact Fm Qm)) (h o : Nat) :
    sealedBy (F.map R.fact) (π h) (π o) = sealedBy F h o := by
  unfold sealedBy
  exact decide_eq_decide.2 (R.mem_fact_iff hπ (f := Fact.seal h o))

omit hπ in
theorem vals_ren (f : Fact Fm Qm) : (R.fact f).vals = f.vals.map π := by
  cases f <;> simp [fact, Fact.vals, C43.filterMap_ident_ren]

end Facts

section FactsG
variable (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)

include hG in
theorem head_ren (f : Fact Fm Qm) : (R.fact f).head = π f.head := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := C43.gen_fix hG
  cases f <;> simp [fact, Fact.head, g1, g2, g3, g4, g5, g6]

include hπ hG in
theorem liveRd_ren (Rd : List Nat) (F : List (Fact Fm Qm)) :
    liveRd (Rd.map π) (F.map R.fact) = (liveRd Rd F).map π := by
  unfold liveRd
  rw [C43.filter_map_comm (p := fun f => f.isUser && decide (f.head ∈ Rd)) (fun f => by
    simp only [R.head_ren hG, C43.mem_map_inj hπ]; cases f <;> rfl)]
  simp [List.flatMap_map, List.map_flatMap, R.vals_ren]

theorem codeIdents_ren (c : Code Fm Qm) : (R.code c).idents L = (c.idents L).map π := by
  simp [Code.idents, code, R.idents, R.identsQ, List.map_flatMap, List.flatMap_map, Function.comp_def]

include hG in
theorem factIdents_ren (f : Fact Fm Qm) : (R.fact f).idents L = (f.idents L).map π := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := C43.gen_fix hG
  cases f <;> simp [fact, Fact.idents, g1, g2, g3, g4, g5, g6, R.codeIdents_ren, R.idents,
    C43.filterMap_ident_ren]

include hG in
theorem live_ren (F : List (Fact Fm Qm)) : live L (F.map R.fact) = (live L F).map π := by
  simp [live, List.flatMap_map, List.map_flatMap, R.factIdents_ren hG]

include hπ hG in
theorem admissible_ren (σ : State Fm Qm) (ls zs : List Nat) :
    admissible L (R.st σ) (ls.map π) (zs.map π) = admissible L σ ls zs := by
  unfold admissible fresh st
  simp only
  rw [R.live_ren hG, ← List.map_append, ← List.map_append]
  simp only [C43.nodup_map_inj hπ, List.all_map, Function.comp_def, C43.mem_map_inj hπ]

end FactsG

/-! ## Steps 2–4: shape, size, forgery -/

theorem matches_ren (s : ASrt) (a : AVal) : (a.ren π).matches s = a.matches s := by
  cases s <;> cases a <;> simp [AVal.ren, AVal.matches, renLL, List.all_map, Function.comp_def]

theorem sortsMatch_ren (ss : List Srt) (vs : List Val) :
    sortsMatch ss (vs.map (Val.ren π)) = sortsMatch ss vs := by
  simp [sortsMatch, List.map_map, Function.comp_def]

theorem wellShaped_ren (c : Code Fm Qm) (args : List AVal) (w : List (Nat × List Val)) :
    wellShaped (R.code c) (args.map (AVal.ren π)) (wren5 π w) = wellShaped c args w := by
  simp only [wellShaped, code, wren5, List.length_map, List.zip_map_right, List.all_map,
    Function.comp_def, Prod.map, id, matches_ren, sortsMatch_ren]

section Size
variable (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ

theorem cellsA_ren (u : Nat) (a : AVal) : cellsA u (a.ren π) = cellsA u a := by
  cases a with
  | atom v => simp [AVal.ren, cellsA]
  | rel R0 =>
    simp only [AVal.ren, cellsA, renLL]
    rw [C43.dedup_map (C43.renL_inj hπ), List.map_map]
    congr 2
    apply List.map_congr_left; intro t _; exact C43.cellsT_ren u t

theorem argCells_ren (args : List AVal) : argCells (args.map (AVal.ren π)) = argCells args := by
  simp only [argCells, List.map_map, Function.comp_def, cellsA_ren hπ]

theorem wCells_ren (w : List (Nat × List Val)) : wCells (wren5 π w) = wCells w := by
  unfold wCells wren5
  have hT : ∀ a b : Nat × List Val, (a.1, a.2.map (Val.ren π)) = (b.1, b.2.map (Val.ren π)) → a = b := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (C43.renL_inj hπ _ _ h.2)
  rw [C43.dedup_map hT]
  simp [List.map_map, Function.comp_def, C43.cellsT_ren]

include hG in
theorem rdCells_ren (F : List (Fact Fm Qm)) (Rd : List Nat) :
    rdCells (F.map R.fact) (Rd.map π) = rdCells F Rd := by
  unfold rdCells
  rw [C43.filter_map_comm (p := fun f => f.isUser && decide (f.head ∈ Rd)) (fun f => by
    simp only [R.head_ren hG, C43.mem_map_inj hπ]; cases f <;> rfl)]
  rw [C43.dedup_map (R.fact_inj hπ), List.map_map]
  congr 1; apply List.map_congr_left; intro f _; cases f <;> simp [fact, C43.cellsT_ren]

include hG in
theorem tooBig_ren (c : Code Fm Qm) (F : List (Fact Fm Qm)) (args : List AVal) (w : List (Nat × List Val)) :
    tooBig (R.code c) (F.map R.fact) (args.map (AVal.ren π)) (wren5 π w) = tooBig c F args w := by
  simp only [tooBig, code, argCells_ren hπ, R.rdCells_ren hπ hG, wCells_ren hπ]

theorem avIdents_ren (a : AVal) : (a.ren π).idents = a.idents.map π := by
  cases a with
  | atom v => cases v <;> rfl
  | rel R0 =>
    simp only [AVal.ren, AVal.idents, renLL]
    rw [← List.map_flatten, C43.filterMap_ident_ren]

theorem argIdents_ren (args : List AVal) (w : List (Nat × List Val)) :
    argIdents (args.map (AVal.ren π)) (wren5 π w) = (argIdents args w).map π := by
  unfold argIdents
  have hw : (wren5 π w).flatMap Prod.snd = (w.flatMap Prod.snd).map (Val.ren π) := by
    simp [wren5, List.flatMap_map, List.map_flatMap]
  rw [hw, C43.filterMap_ident_ren, List.map_append, List.flatMap_map, List.map_flatMap]
  simp only [avIdents_ren hπ]

theorem allA_ren (args : List AVal) (w : List (Nat × List Val)) (alloc : List Nat) :
    (argIdents (args.map (AVal.ren π)) (wren5 π w)).all (fun i => decide (i ∈ alloc.map π)) =
      (argIdents args w).all (fun i => decide (i ∈ alloc)) := by
  rw [argIdents_ren hπ, List.all_map]; congr 1; funext i
  simp only [Function.comp_apply, C43.mem_map_inj hπ]

theorem litsI_ren (o : Nat) (args : List AVal) (w : List (Nat × List Val)) :
    litsI (π o) (args.map (AVal.ren π)) (wren5 π w) = (litsI o args w).map π := by
  simp [litsI, argIdents_ren hπ]

end Size

/-! ## Steps 5–10 -/

theorem P0_ren (p : Nat) (args : List AVal) (w : List (Nat × List Val)) :
    P0of p (args.map (AVal.ren π)) (wren5 π w) = (P0of p args w).ren π := rfl

theorem firstFail_ren (G : List (Str × Fm)) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r))
    (P : Params) :
    firstFail L (G.map (fun e => (e.1, R.rF e.2))) S' (P.ren π) = firstFail L G S P := by
  unfold firstFail
  rw [List.findSome?_map]
  congr 1; funext e
  show (if L.eval (R.rF e.2) S' (P.ren π) then none else some e.1) = (if L.eval e.2 S P then none else some e.1)
  rw [R.eval e.2 S S' P hS]

section Steps
variable (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
include hπ

theorem Tg5_inj : ∀ a b, Tg5 π a = Tg5 π b → a = b := by
  intro a b h
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [Tg5, Prod.mk.injEq] at h
  rw [h.1, C43.renL_inj hπ _ _ h.2]

theorem mintReqs_ren (N : List Qm) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r)) (P : Params) :
    mintReqs L (N.map R.rQ) S' (P.ren π) = (mintReqs L N S P).map (Tg5 π) := by
  unfold mintReqs
  have : ((N.map R.rQ).zipIdx.map fun e => (L.evalQ e.1 S' (P.ren π)).map fun t => (e.2, t)) =
      (N.zipIdx.map fun e => (L.evalQ e.1 S P).map fun t => (e.2, t)).map (List.map (Tg5 π)) := by
    rw [List.zipIdx_map, List.map_map, List.map_map]
    apply List.map_congr_left; intro e _
    simp [R.evalQ _ S S' P hS, renLL, Tg5, List.map_map, Function.comp_def]
  rw [this, ← List.map_flatten, C43.dedup_map (Tg5_inj hπ)]

theorem Tof_ren (c : Code Fm Qm) (p : Nat) (args : List AVal) (w : List (Nat × List Val))
    (F : List (Fact Fm Qm)) :
    Tof L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) (F.map R.fact) = (Tof L c p args w F).map (Tg5 π) := by
  unfold Tof
  rw [P0_ren]
  exact R.mintReqs_ren hπ c.N (R.progS_ren hπ F c.Rd) _

variable (c : Code Fm Qm) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
  (zf zf' : Nat × List Val → Nat) (F : List (Fact Fm Qm))

theorem Zof_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    Zof L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (Zof L c p args w zf F).map (Zg5 π) := by
  unfold Zof
  rw [R.Tof_ren hπ, List.map_map, List.map_map]
  apply List.map_congr_left; intro e he
  have := hz e he
  simp only [Tg5] at this
  simp only [Function.comp, Zg5, Tg5, this]

theorem zsOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    zsOf L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (zsOf L c p args w zf F).map π := by
  unfold zsOf; rw [R.Zof_ren hπ c p args w zf zf' F hz]; simp [List.map_map, Zg5, Function.comp_def]

theorem P1of_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    P1of L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (P1of L c p args w zf F).ren π := by
  unfold P1of; rw [R.Zof_ren hπ c p args w zf zf' F hz]; rfl

omit p o args w zf zf' F in
theorem deltaFacts_ren (E : List (Nat × Qm)) {S S' : Struct} (hS : ∀ r, S' (r.ren π) = renLL π (S r))
    (P : Params) :
    deltaFacts L (R.code c) (E.map (fun e => (π e.1, R.rQ e.2))) S' (P.ren π) =
      (deltaFacts L c E S P).map R.fact := by
  unfold deltaFacts
  rw [C43.filter_map_comm (p := fun e => decide (e.1 ∈ c.W) && decide (e.1 ∈ c.Rd)) (fun e => by
    simp only [code, C43.mem_map_inj hπ])]
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext e
  simp [R.evalQ _ S S' P hS, renLL, fact, List.map_map, Function.comp_def]

theorem delOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    delOf L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (delOf L c p args w zf F).map R.fact := by
  unfold delOf
  rw [R.P1of_ren hπ c p args w zf zf' F hz]
  exact R.deltaFacts_ren hπ c c.Dl (R.progS_ren hπ F c.Rd) _

theorem insOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    insOf L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (insOf L c p args w zf F).map R.fact := by
  unfold insOf
  rw [R.P1of_ren hπ c p args w zf zf' F hz]
  exact R.deltaFacts_ren hπ c c.In (R.progS_ren hπ F c.Rd) _

omit c p o args w zf zf' F in
theorem applyΔ_ren (F del ins : List (Fact Fm Qm)) :
    applyΔ (F.map R.fact) (del.map R.fact) (ins.map R.fact) = (applyΔ F del ins).map R.fact := by
  unfold applyΔ
  rw [List.map_append]
  congr 1
  · exact C43.filter_map_comm (p := fun f => decide (f ∉ del) || decide (f ∈ ins))
      (fun f => by simp only [R.mem_fact_iff hπ]) F
  · rw [C43.filter_map_comm (p := fun f => decide (f ∉ F)) (fun f => by simp only [R.mem_fact_iff hπ]),
      C43.dedup_map (R.fact_inj hπ)]

theorem FpOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    FpOf L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (FpOf L c p args w zf F).map R.fact := by
  unfold FpOf
  rw [R.delOf_ren hπ c p args w zf zf' F hz, R.insOf_ren hπ c p args w zf zf' F hz, R.applyΔ_ren hπ]

theorem dmOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    dmOf L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (dmOf L c p args w zf F).map R.fact := by
  unfold dmOf
  rw [R.FpOf_ren hπ c p args w zf zf' F hz]
  exact C43.filter_map_comm (p := fun f => decide (f ∉ FpOf L c p args w zf F))
    (fun f => by simp only [R.mem_fact_iff hπ]) F

theorem dpOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    dpOf L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (dpOf L c p args w zf F).map R.fact := by
  unfold dpOf
  rw [R.FpOf_ren hπ c p args w zf zf' F hz]
  exact C43.filter_map_comm (p := fun f => decide (f ∉ F)) (fun f => by simp only [R.mem_fact_iff hπ]) _

include hG

theorem HOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    HOf L (R.code c) p (π o) (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (HOf L c p o args w zf F).map π := by
  unfold HOf
  rw [R.dmOf_ren hπ c p args w zf zf' F hz, R.dpOf_ren hπ c p args w zf zf' F hz, ← List.map_append,
    List.map_map]
  have : (Fact.head ∘ R.fact) = π ∘ Fact.head := by funext f; exact R.head_ren hG f
  rw [this, ← List.map_map, C43.filter_map_comm (p := fun h => !sealedBy F h o) (fun h => by
    simp only [R.sealedBy_ren hπ]), C43.dedup_map hπ]

theorem IOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    IOf L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (IOf L c p args w zf F).map π := by
  unfold IOf
  rw [R.dpOf_ren hπ c p args w zf zf' F hz, R.zsOf_ren hπ c p args w zf zf' F hz, List.flatMap_map]
  simp only [R.vals_ren]
  rw [← List.map_flatMap, show (R.code c).Rd = c.Rd.map π from rfl, R.liveRd_ren hπ hG,
    C43.filter_map_comm (p := fun i => decide (i ∉ liveRd c.Rd F) && decide (i ∉ zsOf L c p args w zf F))
      (fun i => by simp only [C43.mem_map_inj hπ]), C43.dedup_map hπ]

omit c p o args w zf zf' F in
theorem scope_ren (κ : Fm) : scope L (R.rF κ) = (scope L κ).map π := by
  simp [scope, R.refs, List.map_map, Function.comp_def]

omit c p o args w zf zf' F in
theorem touches_ren (sc : List Nat) (Δ : List (Fact Fm Qm)) :
    touches (sc.map π) (Δ.map R.fact) = touches sc Δ := by
  unfold touches; rw [List.any_map]; congr 1; funext f
  simp only [Function.comp_apply, R.head_ren hG, C43.mem_map_inj hπ]

/-- π on a triggered guard `(c, g, κ)`. -/
def Gg (e : Nat × Nat × Fm) : Nat × Nat × Fm := (π e.1, π e.2.1, R.rF e.2.2)

omit c p o args w zf zf' F in
theorem trig_ren (F dm dp : List (Fact Fm Qm)) :
    trig L (F.map R.fact) (dm.map R.fact) (dp.map R.fact) = (trig L F dm dp).map R.Gg := by
  unfold trig
  rw [List.filterMap_map, List.map_filterMap]
  congr 1; funext f
  cases f with
  | guard c q g κ =>
    simp only [Function.comp_apply, fact]
    rw [R.scope_ren hπ hG, ← List.map_append, R.touches_ren hπ hG]
    cases touches (scope L κ) (dm ++ dp) <;> rfl
  | _ => rfl

omit c p o args w zf zf' F in
theorem deltaC_ren (sc : List Nat) (dm dp : List (Fact Fm Qm)) :
    deltaC (sc.map π) (dm.map R.fact) (dp.map R.fact) = deltaC sc dm dp := by
  unfold deltaC
  rw [← List.map_append, C43.filter_map_comm (p := fun f => decide (f.head ∈ sc)) (fun f => by
    simp only [R.head_ren hG, C43.mem_map_inj hπ]), C43.dedup_map (R.fact_inj hπ), List.length_map]

theorem conParams_ren (p o : Nat) : conParams p (π o) = (conParams p o).ren π := rfl

omit c p o args w zf zf' F in
theorem budgetHit_ren (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm) :
    budgetHit L (F.map R.fact) (F'.map R.fact) (dm.map R.fact) (dp.map R.fact) p (π o) (π g) (R.rF κ) =
      budgetHit L F F' dm dp p o g κ := by
  unfold budgetHit
  rw [R.scope_ren hπ hG, R.deltaC_ren hπ hG, R.fuel_ren hπ, conParams_ren hπ hG,
    R.cost κ _ _ _ (R.conS_ren hπ F F' dm dp)]
  congr 1
  exact decide_eq_decide.2 (not_congr (C43.self_ren hG hπ g))

omit c p o args w zf zf' F in
theorem violHit_ren (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm) :
    violHit L (F.map R.fact) (F'.map R.fact) (dm.map R.fact) (dp.map R.fact) p (π o) (π g) (R.rF κ) =
      violHit L F F' dm dp p o g κ := by
  unfold violHit
  rw [R.budgetHit_ren hπ hG, conParams_ren hπ hG, R.eval κ _ _ _ (R.conS_ren hπ F F' dm dp)]

omit c p o args w zf zf' F in
theorem vetoB_ren (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) :
    vetoB L (F.map R.fact) (F'.map R.fact) (dm.map R.fact) (dp.map R.fact) p (π o) =
      (vetoB L F F' dm dp p o).map π := by
  unfold vetoB
  rw [R.trig_ren hπ hG, C43.filter_map_comm (p := fun e => budgetHit L F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact R.budgetHit_ren hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ R.Gg) = π ∘ Prod.fst from rfl, ← List.map_map, C43.dedup_map hπ]

omit c p o args w zf zf' F in
theorem vetoV_ren (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) :
    vetoV L (F.map R.fact) (F'.map R.fact) (dm.map R.fact) (dp.map R.fact) p (π o) =
      (vetoV L F F' dm dp p o).map π := by
  unfold vetoV
  rw [R.trig_ren hπ hG, C43.filter_map_comm (p := fun e => violHit L F F' dm dp p o e.2.1 e.2.2) (fun e => by
    simp only [Gg]; exact R.violHit_ren hπ hG F F' dm dp p o e.2.1 e.2.2), List.map_map]
  rw [show (Prod.fst ∘ R.Gg) = π ∘ Prod.fst from rfl, ← List.map_map, C43.dedup_map hπ]

theorem BOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    BOf L (R.code c) p (π o) (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (BOf L c p o args w zf F).map π := by
  unfold BOf
  rw [R.FpOf_ren hπ c p args w zf zf' F hz, R.dmOf_ren hπ c p args w zf zf' F hz,
    R.dpOf_ren hπ c p args w zf zf' F hz, R.vetoB_ren hπ hG]

theorem VOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    VOf L (R.code c) p (π o) (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (VOf L c p o args w zf F).map π := by
  unfold VOf
  rw [R.FpOf_ren hπ c p args w zf zf' F hz, R.dmOf_ren hπ c p args w zf zf' F hz,
    R.dpOf_ren hπ c p args w zf zf' F hz, R.vetoV_ren hπ hG]

omit hG in
theorem outsOf_ren (hz : ∀ e ∈ Tof L c p args w F, zf' (Tg5 π e) = π (zf e)) :
    outsOf L (R.code c) p (args.map (AVal.ren π)) (wren5 π w) zf' (F.map R.fact) =
      (outsOf L c p args w zf F).map (renLL π) := by
  unfold outsOf
  rw [R.FpOf_ren hπ c p args w zf zf' F hz, R.P1of_ren hπ c p args w zf zf' F hz]
  simp only [code, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro q _
  exact R.evalQ q _ _ _ (R.progS_ren hπ _ c.Rd)

end Steps

theorem core9_ren (wsh tb allA : Bool) (ff : Option Str) (fr : Bool) (H I B V : List Nat)
    (F' : List (Fact Fm Qm)) (alloc : List Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))) :
    core9 wsh tb allA ff fr (H.map π) (I.map π) (B.map π) (V.map π) (F'.map R.fact) (alloc.map π)
        (Z.map (Zg5 π)) (outs.map (renLL π)) =
      R.res (core9 wsh tb allA ff fr H I B V F' alloc Z outs) := by
  unfold core9
  cases wsh <;> cases tb <;> cases allA <;> cases ff <;> cases fr <;> simp [res] <;>
    by_cases hH : H = [] <;> by_cases hI : I = [] <;> by_cases hB : B = [] <;> by_cases hV : V = [] <;>
    simp [hH, hI, hB, hV, res, st]

/-- **RC-11, invocation half: FS-7 commutes with Ident renamings, exactly.** For every injective
π fixing `Gen`, the invocation renamed by π at π·σ, with an allocator choice `zf′` agreeing with
`π ∘ zf` on the renamed step-6 mint requests, returns π applied to the original result (every
label; post-state, `Z` and outputs for `ok`). `Rel` arguments are renamed inside their tuples. -/
theorem invoke_ren (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (σ : State Fm Qm) (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf zf' : Nat × List Val → Nat)
    (hz : ∀ c, findOp σ.F o = some c → ∀ e ∈ Tof L c p args w σ.F, zf' (Tg5 π e) = π (zf e)) :
    invoke L (R.st σ) p (π o) (args.map (AVal.ren π)) (wren5 π w) zf' = R.res (invoke L σ p o args w zf) := by
  cases hop : findOp σ.F o with
  | none =>
    have h' : findOp (R.st σ).F (π o) = none := by
      simp only [st]; rw [R.findOp_ren hπ, hop]; rfl
    unfold invoke; rw [h', hop]; rfl
  | some c =>
    have hz' := hz c hop
    have h' : findOp (R.st σ).F (π o) = some (R.code c) := by
      simp only [st]; rw [R.findOp_ren hπ, hop]; rfl
    rw [invoke_core L c p o args w zf σ hop, invoke_core L _ p _ _ _ zf' _ h']
    have hA : (argIdents (args.map (AVal.ren π)) (wren5 π w)).all (fun i => decide (i ∈ (R.st σ).alloc)) =
        (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) := allA_ren hπ args w σ.alloc
    rw [hA, show (R.st σ).F = σ.F.map R.fact from rfl]
    rw [R.wellShaped_ren, R.tooBig_ren hπ hG, P0_ren,
      show (R.code c).G = c.G.map (fun e => (e.1, R.rF e.2)) from rfl,
      show (R.code c).Rd = c.Rd.map π from rfl,
      R.firstFail_ren c.G (R.progS_ren hπ σ.F c.Rd), litsI_ren hπ,
      R.zsOf_ren hπ c p args w zf zf' σ.F hz', R.admissible_ren hπ hG,
      R.HOf_ren hπ hG c p o args w zf zf' σ.F hz', R.IOf_ren hπ hG c p args w zf zf' σ.F hz',
      R.BOf_ren hπ hG c p o args w zf zf' σ.F hz', R.VOf_ren hπ hG c p o args w zf zf' σ.F hz',
      R.FpOf_ren hπ c p args w zf zf' σ.F hz', R.Zof_ren hπ c p args w zf zf' σ.F hz',
      R.outsOf_ren hπ c p args w zf zf' σ.F hz',
      show (R.st σ).alloc ++ (zsOf L c p args w zf σ.F).map π =
        (σ.alloc ++ zsOf L c p args w zf σ.F).map π by simp [st], R.core9_ren]

/-- **An invocation step commutes with π**: if `σ → σ′` by an invocation, then `π·σ → π·σ′` by the
renamed invocation, with the allocator choice `zf′ := π ∘ zf ∘ π⁻¹` (a left inverse of π, so π
need not be onto). -/
theorem stepInv_ren (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    {σ σ' : State Fm Qm} (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
    (h : invoke L σ p o args w zf = .ok σ' Z outs) : Step L (R.st σ) (R.st σ') := by
  let zf' : Nat × List Val → Nat := fun e => π (zf (Tg5 (C43.linv π) e))
  have hz : ∀ c, findOp σ.F o = some c → ∀ e ∈ Tof L c p args w σ.F, zf' (Tg5 π e) = π (zf e) := by
    intro c _ e _
    show π (zf (Tg5 (C43.linv π) (Tg5 π e))) = π (zf e)
    congr 2
    obtain ⟨e1, e2⟩ := e
    simp only [Tg5, List.map_map]
    have : (Val.ren (C43.linv π) ∘ Val.ren π) = id := by
      funext v; rw [Function.comp_apply, C43.Val.ren_comp, C43.linv_comp hπ, C43.Val.ren_id]; rfl
    rw [this, List.map_id]
  refine .inv p (π o) (args.map (AVal.ren π)) (wren5 π w) zf' (Z.map (Zg5 π)) (outs.map (renLL π)) ?_
  rw [R.invoke_ren hπ hG σ p o args w zf zf' hz, h]
  rfl

end LRen

/-! ## The L₅ instance -/

/-- `L5 H c` under π, for every `H` and every renaming-invariant cost `c`. -/
def renL5 {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str)
    (c : Formula → Struct → Params → Nat)
    (hc : ∀ φ (S S' : Struct) (P : Params), (∀ r, S' (r.ren π) = renLL π (S r)) →
      c (Formula.ren π φ) S' (P.ren π) = c φ S P) : LRen (L5 H c) π where
  rF := Formula.ren π
  rQ := Query.ren π
  injF := Formula.ren_inj5 hπ
  injQ := Query.ren_inj5 hπ
  eval φ S S' P hS := eval_generic hπ H φ (fun r _ => hS r) P
  cost := hc
  evalQ q S S' P hS := evalQ_generic hπ H q (fun r _ => hS r) P
  refs φ := Formula.refs_ren φ
  idents φ := Formula.idents_ren5 π φ
  identsQ q := Query.idents_ren5 π q

/-- `L5 H E₅^{64}` under π: no hypothesis (E₅ is renaming-invariant, `Cost5Gen.cost5_generic`). -/
def renL5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (H : Str → Str) : LRen (L5 H (cost5 H)) π :=
  renL5 hπ H (cost5 H) (fun φ S S' P hS =>
    cost5_generic hπ H φ (PRelS.ofRen hπ P) (fun r _ => by rw [hS r]; exact SetEq.refl _))

/-- **RC-11 (invocation half) on C-5's L₅ machine with E₅, every `H`.** -/
theorem invoke_ren_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (H : Str → Str) (σ : State Formula Query) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf zf' : Nat × List Val → Nat)
    (hz : ∀ c, findOp σ.F o = some c → ∀ e ∈ Tof (L5 H (cost5 H)) c p args w σ.F, zf' (Tg5 π e) = π (zf e)) :
    invoke (L5 H (cost5 H)) ((renL5E hπ H).st σ) p (π o) (args.map (AVal.ren π)) (wren5 π w) zf' =
      (renL5E hπ H).res (invoke (L5 H (cost5 H)) σ p o args w zf) :=
  (renL5E hπ H).invoke_ren hπ hG σ p o args w zf zf' hz

theorem stepInv_ren_L5E {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) (hG : ∀ i ∈ genesisIds, π i = i)
    (H : Str → Str) {σ σ' : State Formula Query} (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
    (h : invoke (L5 H (cost5 H)) σ p o args w zf = .ok σ' Z outs) :
    Step (L5 H (cost5 H)) ((renL5E hπ H).st σ) ((renL5E hπ H).st σ') :=
  (renL5E hπ H).stepInv_ren hπ hG p o args w zf Z outs h

end Quintessence.C5
