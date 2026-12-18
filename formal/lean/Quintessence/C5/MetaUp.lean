import Quintessence.C5.Cost5

/-!
# NO-13 / M-4: meta-commit conservativity — C-5's FS-6 embeds C-4.12's (L0E)

Status: **Machine-checked** (phase 4). Spec: `foundations/candidates/C-5.4.md` §3.5 NO-13
("for atom-only meta-commits, C-5's FS-6 step embeds C-4.12's: the embedding of `codeOK`'s
`asrtOK`/`progOK` tests and of `MetaOpP`'s `Code`"), §1.0M M-4, Lean issue 12; §3.1(d).

Mirrors `InvokeUp.lean` (invocations). An embedding `e : Emb L L′` is **meta-compatible**
(`Emb.MetaOK`) when the FS-5.2 / MO5 tests of `L′` on embedded syntax, with the argument
signature `Asig.map ASrt.atom`, are those of `L` with `|Asig|`: `progOK`, `progOKQ`, `outSorts`,
`arity`, `refsQ`, `cvocab`, `stateC`.

* `Emb.codeOK_up` — FS-5.2 on an embedded code is C-4.12's (`asrtOK` on atom sorts is
  `storable`; the signature test on atom-only formulas is C-4.12's index-range test);
* `Emb.applyOp_up` — MO1–MO10 on embedded working copies;
* `Emb.metaCommitP_up` — **C-5's `metaCommitP` on an embedded state and embedded operations is
  the embedding of C-4.12's**, every result, every mint list `M`. Phase 8: C-4.12's side is
  `metaCommitP45` (C43's placeholder resolution, then `C45.metaCommit5`, the `install(I)` label);
  before the repair of spec issue 31 it was `C43.metaCommitP` (C-4.4's `install(C′)` label), which
  agreed with the then-defective C5 label. `metaCommitP45_ok`: both admit the same steps;
* `Emb.stepMC_up`, `Emb.step_up_any`, `Emb.steps_up`, `Emb.reachable_up` — with `Emb.step_up`
  (invocations, phase 2), **every C-4.12 step is a C-5 step between embedded states**, so every
  C-4.12-reachable state embeds to a C-5-reachable state;
* L0E instance: `metaOK_L0E` (every `H`, every cost), `metaCommitP_up_L0E5` and
  `reachable_up_L0E5` with `cost₅ = E₅^{64}`, **no hypothesis**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq Mode Kind GrantP genesisIds PH storable isMetaHead SELF)

variable {Fm Qm Fm' Qm' : Type} [DecidableEq Fm] [DecidableEq Qm] [DecidableEq Fm'] [DecidableEq Qm']

/-- Split the `if` of both sides of a C-5 / C-4.12 equation whose conditions agree up to
unfolding, discarding the mismatched branches. -/
theorem bool_mismatch {a b : Bool} (h1 : a = true) (h2 : ¬ b = true) (h : a = b) : False := h2 (h ▸ h1)

/-- Split both `if`s of a C-5 / C-4.12 equation whose conditions agree up to unfolding; close
the matching `else` branch and the two mismatched branches. -/
macro "ifboth" : tactic =>
  `(tactic| (split <;> rename_i c1 <;> (try (split <;> rename_i c2 <;> first | (exact absurd c1 c2) | (exact absurd c2 c1) | skip)) <;> (try (first | rw [if_pos c1] | rw [if_neg c1])) <;> first | rfl | skip))

/-- As `ifboth`, when the conditions differ inside one lambda (closed by `congr`/`funext`/`cases`). -/
macro "ifbothN" : tactic =>
  `(tactic| (split <;> rename_i c1 <;> (try (split <;> rename_i c2 <;> first | (exact (bool_mismatch c1 c2 (by congr; funext x; cases x <;> rfl)).elim) | (exact (bool_mismatch c2 c1 (by congr; funext x; cases x <;> rfl)).elim) | skip)) <;> first | rfl | skip))

/-- **C-4.12's FS-6 with placeholders, for a logic `L`**: `C43.metaCommitP` with the C-4.5 S1
install label, i.e. `C45.metaCommit5` after resolution (for `L0` with `MetaOpR` this is
`C49.metaCommitRL`'s shape). Phase 8: the conservativity target since the C5 model's label was
repaired to operation indices (spec issue 31). -/
def metaCommitP45 (L : C43.Logic Fm Qm) (σ : C43.State Fm Qm) (p : Nat) (ops : List (C43.MetaOpP Fm Qm))
    (M : List Nat) : C43.MRes Fm Qm :=
  if !C43.admissibleMP L σ ops M then .inadmissible else
  match C43.resolveP ops M with
  | .error i => .unauthorized i
  | .ok ops' => Quintessence.C45.metaCommit5 L σ p ops'

/-- `metaCommitP45` admits exactly what `C43.metaCommitP` admits (same post-state, same mints). -/
theorem metaCommitP45_ok {L : C43.Logic Fm Qm} {σ σ' : C43.State Fm Qm} {p : Nat}
    {ops : List (C43.MetaOpP Fm Qm)} {M M' : List Nat} :
    metaCommitP45 L σ p ops M = .ok σ' M' ↔ C43.metaCommitP L σ p ops M = .ok σ' M' := by
  unfold metaCommitP45 C43.metaCommitP
  cases C43.admissibleMP L σ ops M
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases C43.resolveP ops M with
    | error i => simp
    | ok ops' => show Quintessence.C45.metaCommit5 L σ p ops' = _ ↔ _
                 rw [Quintessence.C45.metaCommit5_eq]; exact Quintessence.C45.liftIdx_ok

namespace Emb
variable {L : C43.Logic Fm Qm} {L' : Logic5 Fm' Qm'} (e : Emb L L')

/-- What FS-6 reads of the logics beyond `Emb`. -/
structure MetaOK : Prop where
  refsQ : ∀ q, L'.refsQ (e.uQ q) = L.refsQ q
  arity : ∀ q, L'.arity (e.uQ q) = L.arity q
  outSorts : ∀ (asig : List Srt) q, L'.outSorts (asig.map ASrt.atom) (e.uQ q) = L.outSorts asig q
  progOK : ∀ (asig : List Srt) nW ars b φ, L'.progOK (asig.map ASrt.atom) nW ars b (e.uF φ) = L.progOK asig.length nW ars b φ
  progOKQ : ∀ (asig : List Srt) nW ars b q, L'.progOKQ (asig.map ASrt.atom) nW ars b (e.uQ q) = L.progOKQ asig.length nW ars b q
  cvocab : ∀ φ, L'.cvocab (e.uF φ) = L.cvocab φ
  stateC : ∀ φ, L'.stateC (e.uF φ) = L.stateC φ

def mopUp : C43.MetaOp Fm Qm → MetaOp Fm' Qm'
  | .register rs sorts mode => .register rs sorts mode
  | .installOp o code => .installOp o (e.codeUp code)
  | .seal r o => .seal r o
  | .unseal r o => .unseal r o
  | .installGuard c κ g => .installGuard c (e.uF κ) g
  | .removeGuard c => .removeGuard c
  | .grant g b H kind b0 b1 rev => .grant g b H kind b0 b1 rev
  | .revoke g => .revoke g
  | .name s r => .name s r
  | .unname s => .unname s

def mopPUp : C43.MetaOpP Fm Qm → MetaOpP Fm' Qm'
  | .register sorts mode => .register sorts mode
  | .installOp code => .installOp (e.codeUp code)
  | .seal r o => .seal r o
  | .unseal r o => .unseal r o
  | .installGuard κ g => .installGuard (e.uF κ) g
  | .removeGuard c => .removeGuard c
  | .grant b H kind b0 b1 rev => .grant b H kind b0 b1 rev
  | .revoke g => .revoke g
  | .name s r => .name s r
  | .unname s => .unname s

def ngUp (x : Nat × Nat × Fm) : Nat × Nat × Fm' := (x.1, x.2.1, e.uF x.2.2)

def wsUp (w : C43.WS Fm Qm) : WS Fm' Qm' := ⟨w.F.map e.factUp, w.alloc, w.regc, w.newGuards.map e.ngUp⟩

def mresUp : C43.MRes Fm Qm → MRes Fm' Qm'
  | .ok σ M => .ok (e.stUp σ) M
  | .unauthorized i => .unauthorized i
  | .install C => .install C
  | .inadmissible => .inadmissible

/-! ## Reading the state -/

theorem relOf_up (F : List (C43.Fact Fm Qm)) (i : Nat) : relOf (F.map e.factUp) i = C43.relOf F i := by
  unfold relOf C43.relOf
  rw [List.filterMap_map]
  apply congrArg
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> rfl

theorem owns_up (F : List (C43.Fact Fm Qm)) (p r : Nat) : owns (F.map e.factUp) p r = C43.owns F p r := by
  unfold owns C43.owns; rw [e.relOf_up]; cases C43.relOf F r <;> rfl

theorem hasMode_up (F : List (C43.Fact Fm Qm)) (r : Nat) (m : Mode) :
    hasMode (F.map e.factUp) r m = C43.hasMode F r m := by
  unfold hasMode C43.hasMode; rw [e.relOf_up]; cases C43.relOf F r <;> rfl

theorem sortsOf_up (F : List (C43.Fact Fm Qm)) (r : Nat) : sortsOf (F.map e.factUp) r = C43.sortsOf F r := by
  unfold sortsOf C43.sortsOf; rw [e.relOf_up]

theorem registered_up (F : List (C43.Fact Fm Qm)) (r : Nat) :
    registered (F.map e.factUp) r = C43.registered F r := by
  unfold registered C43.registered; rw [e.relOf_up]

theorem guardOf_up (F : List (C43.Fact Fm Qm)) (i : Nat) :
    guardOf (F.map e.factUp) i = (C43.guardOf F i).map e.ngUp := by
  have hi : ∀ a b : Nat × Nat × Fm, e.ngUp a = e.ngUp b → a = b := by
    intro a b h
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only [ngUp, Prod.mk.injEq] at h
    rw [h.1, h.2.1, e.injF _ _ h.2.2]
  unfold guardOf C43.guardOf
  rw [List.filterMap_map, ← uniq?_map hi, List.map_filterMap]
  apply congrArg
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f with
  | guard c p g κ => by_cases hh : c = i <;> simp [factUp, hh, ngUp]
  | _ => rfl

theorem guardUnder_up (F : List (C43.Fact Fm Qm)) (g : Nat) :
    guardUnder (F.map e.factUp) g = C43.guardUnder F g := by
  unfold guardUnder C43.guardUnder
  rw [List.any_map]; congr 1; funext f; cases f <;> rfl

theorem H1_up (F : List (C43.Fact Fm Qm)) (ids m : List Nat) :
    H1 L' (F.map e.factUp) ids m = C43.H1 L F ids m := by
  unfold H1 C43.H1; rw [e.live_up]

theorem H2_up (F : List (C43.Fact Fm Qm)) (hs : List Nat) : H2 (F.map e.factUp) hs = C43.H2 F hs := by
  unfold H2 C43.H2; congr 1; funext h; exact e.registered_up F h

theorem factIdents_up (f : C43.Fact Fm Qm) : (e.factUp f).idents L' = f.idents L := by
  cases f <;> simp [Fact.idents, C43.Fact.idents, factUp, e.codeIdents_up, e.idents]

theorem fresh_up (a z : List Nat) : fresh a z = C43.fresh a z := rfl
theorem refsIn_up (rs : List Ref) (H : List Nat) : refsIn rs H = C43.refsIn rs H := rfl

theorem addF_up (F : List (C43.Fact Fm Qm)) (f : C43.Fact Fm Qm) :
    addF (F.map e.factUp) (e.factUp f) = (C43.addF F f).map e.factUp := by
  unfold addF C43.addF
  by_cases h : f ∈ F
  · rw [if_pos (e.memUp.2 h), if_pos h]
  · rw [if_neg (fun h' => h (e.memUp.1 h')), if_neg h, List.map_append]; rfl

theorem ne_up (f g : C43.Fact Fm Qm) : decide (e.factUp f ≠ e.factUp g) = decide (f ≠ g) :=
  decide_eq_decide.2 (not_congr ⟨e.factUp_inj _ _, fun h => h ▸ rfl⟩)

section Meta
variable (hM : e.MetaOK)
include hM

theorem allRefs_up (c : C43.Code Fm Qm) : Code.allRefs L' (e.codeUp c) = C43.Code.allRefs L c := by
  simp [Code.allRefs, C43.Code.allRefs, codeUp, List.flatMap_map, e.refs, hM.refsQ, Function.comp_def]

theorem heads_up (c : C43.Code Fm Qm) : Code.heads L' (e.codeUp c) = C43.Code.heads L c := by
  simp only [Code.heads, C43.Code.heads, e.allRefs_up hM, codeUp_W, codeUp_Rd]

theorem codeOK_up (F : List (C43.Fact Fm Qm)) (c : C43.Code Fm Qm) :
    codeOK L' (F.map e.factUp) (e.codeUp c) = C43.codeOK L F c := by
  unfold codeOK C43.codeOK
  have hars : (e.codeUp c).N.map L'.arity = c.N.map L.arity := by
    simp [codeUp, List.map_map, Function.comp_def, hM.arity]
  have hDI : ((e.codeUp c).Dl ++ (e.codeUp c).In) = (c.Dl ++ c.In).map (fun d => (d.1, e.uQ d.2)) := by
    simp [codeUp]
  rw [hars, hDI, e.allRefs_up hM]
  simp only [codeUp, List.all_map, Function.comp_def, e.registered_up, e.sortsOf_up, List.map_map,
    hM.progOK, hM.progOKQ, hM.outSorts, refsIn_up, asrtOK]
  rfl

theorem guardAuth_up (p : Nat) (w : C43.WS Fm Qm) (κ : Fm) (g : Nat) :
    guardAuth L' p (e.wsUp w) (e.uF κ) g = C43.guardAuth L p w κ g := by
  unfold guardAuth C43.guardAuth
  simp only [wsUp, e.scope_up, hM.cvocab, hM.stateC, e.owns_up, e.hasMode_up, e.grantOf_up, e.guardUnder_up]
  cases C43.grantOf w.F g <;> rfl

omit hM in
theorem removeAuth_up (p : Nat) (F : List (C43.Fact Fm Qm)) (q g : Nat) (κ : Fm) :
    removeAuth L' p (F.map e.factUp) q g (e.uF κ) = C43.removeAuth L p F q g κ := by
  unfold removeAuth C43.removeAuth
  simp only [e.scope_up, e.hasMode_up, e.owns_up, e.grantOf_up]
  cases C43.grantOf F g <;> rfl

/-- **MO1–MO10 on embedded working copies are C-4.12's.** -/
theorem applyOp_up (p : Nat) (w : C43.WS Fm Qm) (op : C43.MetaOp Fm Qm) :
    applyOp L' p (e.wsUp w) (e.mopUp op) = (C43.applyOp L p w op).map e.wsUp := by
  have hname : ∀ s : Str, (fun f : C43.Fact Fm Qm => (match e.factUp f with
      | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false)) =
      (fun f => match f with
      | .name p' s' _ => decide (p' = p) && decide (s' = s) | _ => false) := by
    intro s; funext f; cases f <;> rfl
  cases op with
  | register rs sorts mode =>
    simp only [applyOp, C43.applyOp, mopUp, wsUp, fresh_up, apply_ite (Option.map e.wsUp), Option.map_none,
      Option.map_some]
    ifboth <;> (clear hname; simp_all [wsUp, List.map_map, Function.comp_def, factUp]) <;>
      (rename_i c; exact fun x hx y hy => c.2 x hx y hy)
  | installOp o code =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.op o p (e.codeUp code) : Fact Fm' Qm').idents L') [o] =
        C43.H1 L w.F ((C43.Fact.op o p code).idents L) [o] := by
      rw [show (Fact.op o p (e.codeUp code) : Fact Fm' Qm') = e.factUp (.op o p code) from rfl,
        e.factIdents_up, e.H1_up]
    simp only [applyOp, C43.applyOp, mopUp, wsUp, fresh_up, e.codeOK_up hM, e.heads_up hM, e.H2_up, h1,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth
    simp [wsUp, factUp]
  | «seal» r o =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.seal r o : Fact Fm' Qm').idents L') [] =
        C43.H1 L w.F ((C43.Fact.seal r o : C43.Fact Fm Qm).idents L) [] := by
      rw [show (Fact.seal r o : Fact Fm' Qm') = e.factUp (.seal r o) from rfl, e.factIdents_up, e.H1_up]
    simp only [applyOp, C43.applyOp, mopUp, wsUp, e.owns_up, e.hasMode_up, e.findOp_up, h1]
    cases C43.findOp w.F o with
    | none => simp
    | some cd =>
      simp only [Option.map_some, codeUp_W, apply_ite (Option.map e.wsUp), Option.map_none]
      ifboth
      simp only [Option.some.injEq, wsUp, WS.mk.injEq]
      exact ⟨e.addF_up w.F (.seal r o), trivial, trivial, trivial⟩
  | «unseal» r o =>
    simp only [applyOp, C43.applyOp, mopUp, wsUp, e.owns_up, e.hasMode_up, apply_ite (Option.map e.wsUp),
      Option.map_none, Option.map_some]
    ifboth
    simp only [Option.some.injEq, wsUp, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    exact C43.filter_map_comm (p' := fun f => decide (f ≠ Fact.seal r o))
      (p := fun f => decide (f ≠ C43.Fact.seal r o)) (fun f => e.ne_up f (.seal r o)) _
  | installGuard c κ g =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.guard c p g (e.uF κ) : Fact Fm' Qm').idents L') [c] =
        C43.H1 L w.F ((C43.Fact.guard c p g κ).idents L) [c] := by
      rw [show (Fact.guard c p g (e.uF κ) : Fact Fm' Qm') = e.factUp (.guard c p g κ) from rfl,
        e.factIdents_up, e.H1_up]
    have hg := e.guardAuth_up hM p w κ g
    simp only [wsUp] at hg
    simp only [applyOp, C43.applyOp, mopUp, wsUp, fresh_up, hg, e.scope_up, e.H2_up, h1,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth
    simp [wsUp, factUp, ngUp]
  | removeGuard c =>
    simp only [applyOp, C43.applyOp, mopUp, wsUp]
    rw [e.guardOf_up]
    cases C43.guardOf w.F c with
    | none => rfl
    | some x =>
      obtain ⟨q, g, κ⟩ := x
      simp only [Option.map_some, ngUp, e.removeAuth_up, apply_ite (Option.map e.wsUp), Option.map_none]
      ifboth
      simp only [Option.some.injEq, wsUp, WS.mk.injEq]
      refine ⟨?_, trivial, trivial, trivial⟩
      exact C43.filter_map_comm (p' := fun f => decide (f ≠ Fact.guard c q g (e.uF κ)))
        (p := fun f => decide (f ≠ C43.Fact.guard c q g κ)) (fun f => e.ne_up f (.guard c q g κ)) _
  | grant g b H kind b0 b1 rev =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.grant g p b H kind b0 b1 rev : Fact Fm' Qm').idents L') [g] =
        C43.H1 L w.F ((C43.Fact.grant g p b H kind b0 b1 rev : C43.Fact Fm Qm).idents L) [g] := by
      rw [show (Fact.grant g p b H kind b0 b1 rev : Fact Fm' Qm') = e.factUp (.grant g p b H kind b0 b1 rev)
        from rfl, e.factIdents_up, e.H1_up]
    simp only [applyOp, C43.applyOp, mopUp, wsUp, fresh_up, e.owns_up, e.hasMode_up, e.H2_up, h1,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth
    simp [wsUp, factUp]
  | revoke g =>
    simp only [applyOp, C43.applyOp, mopUp, wsUp, e.grantOf_up]
    cases C43.grantOf w.F g with
    | none => rfl
    | some x =>
    simp only [apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth
    simp only [Option.some.injEq, wsUp, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    apply C43.filter_map_comm; intro f; cases f <;> rfl
  | name s r =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.name p s r : Fact Fm' Qm').idents L') [] =
        C43.H1 L w.F ((C43.Fact.name p s r : C43.Fact Fm Qm).idents L) [] := by
      rw [show (Fact.name p s r : Fact Fm' Qm') = e.factUp (.name p s r) from rfl, e.factIdents_up, e.H1_up]
    simp only [applyOp, C43.applyOp, mopUp, wsUp, e.owns_up, h1, List.any_map, Function.comp_def,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifbothN
    simp only [Option.some.injEq, wsUp, WS.mk.injEq]
    exact ⟨by simp [factUp], trivial, trivial, trivial⟩
  | unname s =>
    simp only [applyOp, C43.applyOp, mopUp, wsUp, List.any_map, Function.comp_def,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifbothN
    simp only [Option.some.injEq, wsUp, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    apply C43.filter_map_comm; intro f; cases f <;> rfl

theorem applyOps_up (p : Nat) : ∀ (ops : List (C43.MetaOp Fm Qm)) (w : C43.WS Fm Qm) (i : Nat),
    applyOps L' p (e.wsUp w) (ops.map e.mopUp) i = (C43.applyOps L p w ops i).map e.wsUp
  | [], w, i => rfl
  | op :: ops, w, i => by
    simp only [List.map_cons, applyOps, C43.applyOps, e.applyOp_up hM]
    cases C43.applyOp L p w op with
    | none => rfl
    | some w' => exact applyOps_up p ops w' (i + 1)

omit hM in
theorem metaParams_up (p : Nat) : metaParams p = Params.up (C43.metaParams p) := rfl

omit hM in
theorem installFails_up (p : Nat) (w : C43.WS Fm Qm) :
    installFails L' p (e.wsUp w) = C43.installFails L p w := by
  unfold installFails C43.installFails
  have hS : idS (w.F.map e.factUp) = C43.idS w.F := e.conS_up w.F w.F [] []
  simp only [wsUp, hS, metaParams_up, List.filter_map, List.map_map]
  congr 2
  · congr 1; funext x
    simp only [Function.comp_apply, ngUp, e.eval]
    congr 1
    exact decide_eq_decide.2 (e.memUp (f := C43.Fact.guard x.1 p x.2.1 x.2.2))

omit hM in
theorem mints_up (op : C43.MetaOp Fm Qm) : (e.mopUp op).mints = op.mints := by cases op <;> rfl

omit hM in
theorem guardIdx_up (C : List Nat) : ∀ (i : Nat) (ops : List (C43.MetaOp Fm Qm)),
    guardIdx C i (ops.map e.mopUp) = Quintessence.C45.guardIdx C i ops
  | _, [] => rfl
  | i, op :: ops => by
    cases op <;> simp only [List.map_cons, mopUp, guardIdx, Quintessence.C45.guardIdx, guardIdx_up C (i + 1) ops]

/-- C-5's FS-6 on embedded data is the embedding of C-4.12's (C-4.5 S1 label, `C45.metaCommit5`).
Phase 8: the right-hand side was `C43.metaCommit` (C-4.4 label) before the repair of issue 31. -/
theorem metaCommit_up (σ : C43.State Fm Qm) (p : Nat) (ops : List (C43.MetaOp Fm Qm)) :
    metaCommit L' (e.stUp σ) p (ops.map e.mopUp) = e.mresUp (Quintessence.C45.metaCommit5 L σ p ops) := by
  have h0 : (⟨(e.stUp σ).F, (e.stUp σ).alloc, [], []⟩ : WS Fm' Qm') = e.wsUp ⟨σ.F, σ.alloc, [], []⟩ := rfl
  have hadm : admissibleM σ.alloc (ops.map e.mopUp) = C43.admissibleM σ.alloc ops := by
    unfold admissibleM C43.admissibleM
    rw [List.flatMap_map]; simp only [e.mints_up]; rfl
  unfold metaCommit Quintessence.C45.metaCommit5
  rw [h0, e.applyOps_up hM, stUp_alloc, hadm]
  cases C43.admissibleM σ.alloc ops
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases C43.applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
    | error i => rfl
    | ok w =>
      simp only [Except.map, e.installFails_up, e.guardIdx_up]
      split
      · rfl
      · simp only [mresUp, stUp, wsUp, List.flatMap_map, e.mints_up]

omit hM in
theorem resolveOne_up (prev : List (List Nat)) (mine : List Nat) (op : C43.MetaOpP Fm Qm) :
    resolveOne L' prev mine (e.mopPUp op) = (C43.resolveOne prev mine op).map e.mopUp := by
  cases op with
  | register sorts mode => rfl
  | installOp code => rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl
  | «seal» r o =>
    simp only [resolveOne, C43.resolveOne, mopPUp]
    cases PH.res prev r <;> cases PH.res prev o <;> rfl
  | «unseal» r o =>
    simp only [resolveOne, C43.resolveOne, mopPUp]
    cases PH.res prev r <;> cases PH.res prev o <;> rfl
  | installGuard code g =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, C43.resolveOne, mopPUp]; cases PH.res prev g <;> rfl
    · rfl
  | removeGuard c => simp only [resolveOne, C43.resolveOne, mopPUp]; cases PH.res prev c <;> rfl
  | grant b H kind b0 b1 rev =>
    rcases mine with _ | ⟨a, _ | ⟨b', t⟩⟩
    · rfl
    · simp only [resolveOne, C43.resolveOne, mopPUp]; cases H.mapM (PH.res prev) <;> rfl
    · rfl
  | revoke g => simp only [resolveOne, C43.resolveOne, mopPUp]; cases PH.res prev g <;> rfl
  | name s r => simp only [resolveOne, C43.resolveOne, mopPUp]; cases PH.res prev r <;> rfl
  | unname s => rfl

omit hM in
theorem nMints_up (op : C43.MetaOpP Fm Qm) : (e.mopPUp op).nMints = op.nMints := by cases op <;> rfl

omit hM in
theorem resolveGo_up : ∀ (ops : List (C43.MetaOpP Fm Qm)) (prev : List (List Nat)) (i : Nat) (M : List Nat),
    resolveGo L' prev i (ops.map e.mopPUp) M = (C43.resolveGo prev i ops M).map (List.map e.mopUp)
  | [], _, _, _ => rfl
  | op :: ops, prev, i, M => by
    simp only [List.map_cons, resolveGo, C43.resolveGo, e.nMints_up, e.resolveOne_up]
    cases C43.resolveOne prev (M.take op.nMints) op with
    | none => rfl
    | some op' =>
      simp only [Option.map_some]
      rw [resolveGo_up ops]
      cases C43.resolveGo (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) <;> rfl

omit hM in
theorem litsP_up (ops : List (C43.MetaOpP Fm Qm)) : litsP L' (ops.map e.mopPUp) = C43.litsP L ops := by
  unfold litsP C43.litsP
  rw [List.flatMap_map]
  congr 1; funext op
  cases op <;> simp [mopPUp, MetaOpP.litIdents, C43.MetaOpP.litIdents, e.codeIdents_up, e.idents]

/-- **NO-13: meta-commit conservativity.** C-5's FS-6 on an embedded C-4.12 state with embedded
operations is the embedding of C-4.12's FS-6: same result label, post-state (as the image of
C-4.12's), mint list, failing-guard set, for every allocator mint list `M`. -/
theorem metaCommitP_up (σ : C43.State Fm Qm) (p : Nat) (ops : List (C43.MetaOpP Fm Qm)) (M : List Nat) :
    metaCommitP L' (e.stUp σ) p (ops.map e.mopPUp) M = e.mresUp (metaCommitP45 L σ p ops M) := by
  unfold metaCommitP metaCommitP45
  have hadm : admissibleMP L' (e.stUp σ) (ops.map e.mopPUp) M = C43.admissibleMP L σ ops M := by
    unfold admissibleMP C43.admissibleMP
    rw [e.litsP_up, e.admissible_up, List.map_map]
    simp only [Function.comp_def, e.nMints_up]
  have hres : resolveP L' (ops.map e.mopPUp) M = (C43.resolveP ops M).map (List.map e.mopUp) :=
    e.resolveGo_up ops [] 0 M
  rw [hadm, hres]
  cases C43.admissibleMP L σ ops M
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases C43.resolveP ops M with
    | error i => rfl
    | ok ops' => exact e.metaCommit_up hM σ p ops'

theorem stepMC_up {σ σ' : C43.State Fm Qm} (p : Nat) (ops : List (C43.MetaOpP Fm Qm)) (M : List Nat)
    (h : C43.metaCommitP L σ p ops M = .ok σ' M) : Step L' (e.stUp σ) (e.stUp σ') :=
  .mc p (ops.map e.mopPUp) M (by rw [e.metaCommitP_up hM, metaCommitP45_ok.2 h]; rfl)

/-- **Every C-4.12 step is a C-5 step between the embedded states** (invocations and meta-commits). -/
theorem step_up_any {σ σ' : C43.State Fm Qm} (h : C43.Step L σ σ') : Step L' (e.stUp σ) (e.stUp σ') := by
  cases h with
  | inv p o args w zf Z outs h => exact e.step_up p o args w zf Z outs h
  | mc p ops M h => exact e.stepMC_up hM p ops M h

theorem steps_up {σ σ' : C43.State Fm Qm} (h : C43.Steps L σ σ') : Steps L' (e.stUp σ) (e.stUp σ') := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (e.step_up_any hM s)

/-- **Reachability embeds**: every C-4.12-reachable state embeds to a C-5-reachable state. -/
theorem reachable_up {σ : C43.State Fm Qm} (h : C43.Reachable L σ) : Reachable L' (e.stUp σ) :=
  e.steps_up hM h

end Meta

end Emb

/-! ## The L0E instance -/

section L0EInst

@[simp] theorem Term.mintAr_up (t : C43.Term) : (Term.up t).mintAr = t.mintAr := by
  induction t <;> simp_all [Term.up, Term.mintAr, C43.Term.mintAr]

@[simp] theorem Terms.mintAr_up (ts : List C43.Term) : Terms.mintAr (ts.map Term.up) = C43.Terms.mintAr ts := by
  simp [Terms.mintAr, C43.Terms.mintAr, List.flatMap_map]

@[simp] theorem Formula.mintAr_up (φ : C43.Formula) : (Formula.up φ).mintAr = φ.mintAr := by
  induction φ <;> simp_all [Formula.up, Formula.mintAr, C43.Formula.mintAr]

@[simp] theorem Formula.argRelAr_up (φ : C43.Formula) : (Formula.up φ).argRelAr = [] := by
  induction φ <;> simp_all [Formula.up, Formula.argRelAr]

@[simp] theorem Formula.letOK_up (φ : C43.Formula) : ∀ sc, (Formula.up φ).letOK sc = true := by
  induction φ <;> intro sc <;> simp_all [Formula.up, Formula.letOK]

@[simp] theorem Formula.letSorts_up (φ : C43.Formula) : (Formula.up φ).letSorts = [] := by
  cases φ <;> rfl

theorem sigOK_atoms (asig : List Srt) (as : List Nat) :
    sigOK (asig.map ASrt.atom) as [] = as.all (· < asig.length) := by
  unfold sigOK
  simp only [List.all_nil, Bool.and_true]
  congr 1; funext i
  rw [List.getElem?_map]
  cases h : asig[i]? with
  | none => simp only [Option.map_none]; rw [List.getElem?_eq_none_iff] at h; simp; omega
  | some s => simp only [Option.map_some]; rw [List.getElem?_eq_some_iff] at h; obtain ⟨hl, _⟩ := h; simp [hl]

theorem Term.sortOf_up (xs : List (Nat × Srt)) (asig : List Srt) (t : C43.Term) :
    (Term.up t).sortOf xs (asig.map ASrt.atom) = C43.Term.sortOf xs asig t := by
  cases t with
  | arg i =>
    simp only [Term.up, Term.sortOf, C43.Term.sortOf, List.getElem?_map]
    cases asig[i]? <;> rfl
  | _ => rfl

theorem mapM_sortOf_up (xs : List (Nat × Srt)) (asig : List Srt) :
    ∀ ts : List C43.Term, (ts.map Term.up).mapM (Term.sortOf xs (asig.map ASrt.atom)) =
      ts.mapM (C43.Term.sortOf xs asig)
  | [] => rfl
  | t :: ts => by simp [List.mapM_cons, Term.sortOf_up, mapM_sortOf_up xs asig ts]

theorem metaOK_L0E (H : Str → Str) (cost5 : Formula → Struct → Params → Nat)
    (hcost : ∀ φ S P, cost5 (Formula.up φ) S (Params.up P) = C412.L0E.cost φ S P) :
    (embL0E H cost5 hcost).MetaOK where
  refsQ q := Formula.refs_up q.φ
  arity q := by simp [embL0E, L5, Query.up]; rfl
  outSorts asig q := by
    show Query.outSorts (asig.map ASrt.atom) (Query.up q) = C43.Query.outSorts asig q
    simp only [Query.outSorts, C43.Query.outSorts, Query.up, Formula.letSorts_up, List.append_nil,
      mapM_sortOf_up]
  progOK asig nW ars b φ := by
    show Formula.progOK (asig.map ASrt.atom) nW ars b (Formula.up φ) = C43.Formula.progOK asig.length nW ars b φ
    simp [Formula.progOK, C43.Formula.progOK, sigOK_atoms, Formula.args_up, Formula.wits_up,
      Formula.usesInvk_up]
  progOKQ asig nW ars b q := by
    show Query.progOK (asig.map ASrt.atom) nW ars b (Query.up q) = C43.Query.progOK asig.length nW ars b q
    simp [Query.progOK, C43.Query.progOK, Formula.progOK, C43.Formula.progOK, Query.up, sigOK_atoms,
      Formula.args_up, Formula.wits_up, Formula.usesInvk_up, Terms.args_up]
  cvocab φ := by
    show ((Formula.up φ).args.isEmpty && (Formula.up φ).argRels.isEmpty && (Formula.up φ).mints.isEmpty &&
      (Formula.up φ).wits.isEmpty && (Formula.up φ).letOK []) = (φ.args.isEmpty && φ.mints.isEmpty && φ.wits.isEmpty)
    simp [Formula.args_up, Formula.argRels_up, Formula.mints_up, Formula.wits_up, Formula.letOK_up]
  stateC φ := by
    show Formula.stateC (Formula.up φ) = C43.Formula.stateC φ
    simp only [Formula.stateC, C43.Formula.stateC, Formula.refs_up, Formula.usesPrin_up, Formula.usesInvk_up]
    rfl

/-- **NO-13 on L0E with `cost₅ = E₅^{64}`, every `H`, no hypothesis.** -/
theorem metaCommitP_up_L0E5 (H : Str → Str) (σ : C43.State C43.Formula C43.Query) (p : Nat)
    (ops : List (C43.MetaOpP C43.Formula C43.Query)) (M : List Nat) :
    metaCommitP (L5 H (cost5 H)) ((embL0E H (cost5 H) (cost5_up H)).stUp σ) p
        (ops.map (embL0E H (cost5 H) (cost5_up H)).mopPUp) M =
      (embL0E H (cost5 H) (cost5_up H)).mresUp (metaCommitP45 C412.L0E σ p ops M) :=
  (embL0E H (cost5 H) (cost5_up H)).metaCommitP_up (metaOK_L0E H _ _) σ p ops M

/-- **Conservativity for every step**: a C-4.12 (L0E) reachable state embeds to a C-5 reachable
state of `L5 H E₅^{64}`. -/
theorem reachable_up_L0E5 (H : Str → Str) {σ : C43.State C43.Formula C43.Query}
    (h : C43.Reachable C412.L0E σ) :
    Reachable (L5 H (cost5 H)) ((embL0E H (cost5 H) (cost5_up H)).stUp σ) :=
  (embL0E H (cost5 H) (cost5_up H)).reachable_up (metaOK_L0E H _ _) h

end L0EInst

end Quintessence.C5
