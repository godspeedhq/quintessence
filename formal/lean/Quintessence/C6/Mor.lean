import Quintessence.C5.MetaUp

/-!
# C-6.2 M6-3: morphisms between C-5 core logics, and conservativity of the C-5 core under them

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.2.md` (draft 2) M6-3 ("Core6 = the
C-5 core over L₆/E₆, no other change"), freeze condition C6-1.

C-6.2 changes no clause of the C-5 core (`C5/Core.lean`): Core6 is that core run over the logic
`L6 H E₆`. So conservativity of Core6 over C-5 is an instance of a **generic** fact: the core is
natural in the logic. A `Mor L L′` between two `Logic5` structures maps formulas and queries
injectively and preserves **every field the core reads**: `eval`, `cost`, `evalQ` (on every
parameter tuple, `Rel` arguments included), `refs`, `refsQ`, `idents`, `identsQ`, `arity`,
`outSorts`, `progOK`, `progOKQ`, `cvocab`, `stateC`, and commutes with Ident substitution
(`renF`, `renQ`). Then, for **every** state, every argument list (atoms and `Rel` values) and
every allocator choice:

* `Mor.invoke_up` — `invoke L′ (stUp σ) p o args w zf = resUp (invoke L σ p o args w zf)`;
* `Mor.applyOp_up`, `Mor.metaCommit_up`, `Mor.resolveOne_up` (placeholders inside codes and
  constraints included), **`Mor.metaCommitP_up`** — FS-6 on mapped data is the map of FS-6, for
  every mint list `M`;
* `Mor.step_up`, `Mor.steps_up`, **`Mor.reachable_up`** — every step of the source machine is a
  step of the target machine between mapped states.

The proofs follow `C5/InvokeUp.lean` and `C5/MetaUp.lean` (whose source side is C-4.12's core);
here both sides are the same core, so `Asig` and parameters are carried unchanged.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq Mode Kind GrantP genesisIds PH storable
  isMetaHead SELF cellsV cellsT)
open Quintessence.C5

variable {Fm Qm Fm' Qm' : Type} [DecidableEq Fm] [DecidableEq Qm] [DecidableEq Fm'] [DecidableEq Qm']

/-- A morphism of C-5 core logics: everything the core reads is preserved. -/
structure Mor (L : Logic5 Fm Qm) (L' : Logic5 Fm' Qm') where
  uF : Fm → Fm'
  uQ : Qm → Qm'
  injF : ∀ a b, uF a = uF b → a = b
  injQ : ∀ a b, uQ a = uQ b → a = b
  eval : ∀ φ S P, L'.eval (uF φ) S P = L.eval φ S P
  cost : ∀ φ S P, L'.cost (uF φ) S P = L.cost φ S P
  evalQ : ∀ q S P, L'.evalQ (uQ q) S P = L.evalQ q S P
  refs : ∀ φ, L'.refs (uF φ) = L.refs φ
  refsQ : ∀ q, L'.refsQ (uQ q) = L.refsQ q
  idents : ∀ φ, L'.idents (uF φ) = L.idents φ
  identsQ : ∀ q, L'.identsQ (uQ q) = L.identsQ q
  arity : ∀ q, L'.arity (uQ q) = L.arity q
  outSorts : ∀ asig q, L'.outSorts asig (uQ q) = L.outSorts asig q
  progOK : ∀ asig nW ars b φ, L'.progOK asig nW ars b (uF φ) = L.progOK asig nW ars b φ
  progOKQ : ∀ asig nW ars b q, L'.progOKQ asig nW ars b (uQ q) = L.progOKQ asig nW ars b q
  cvocab : ∀ φ, L'.cvocab (uF φ) = L.cvocab φ
  stateC : ∀ φ, L'.stateC (uF φ) = L.stateC φ
  renF : ∀ f φ, L'.renF f (uF φ) = uF (L.renF f φ)
  renQ : ∀ f q, L'.renQ f (uQ q) = uQ (L.renQ f q)

namespace Mor
variable {L : Logic5 Fm Qm} {L' : Logic5 Fm' Qm'} (e : Mor L L')

def codeUp (c : Code Fm Qm) : Code Fm' Qm' :=
  ⟨c.Asig, c.W, c.Rd, c.Wsig, c.β, c.G.map (fun g => (g.1, e.uF g.2)), c.N.map e.uQ,
    c.Dl.map (fun d => (d.1, e.uQ d.2)), c.In.map (fun d => (d.1, e.uQ d.2)), c.Out.map e.uQ⟩

def factUp : Fact Fm Qm → Fact Fm' Qm'
  | .user h vs => .user h vs
  | .rel r p m ss => .rel r p m ss
  | .op o p c => .op o p (e.codeUp c)
  | .seal r o => .seal r o
  | .guard c p g κ => .guard c p g (e.uF κ)
  | .grant g a b H k b0 b1 rev => .grant g a b H k b0 b1 rev
  | .name p s r => .name p s r

abbrev stUp (σ : State Fm Qm) : State Fm' Qm' := ⟨σ.F.map e.factUp, σ.alloc⟩

def resUp : Res Fm Qm → Res Fm' Qm'
  | .ok σ Z outs => .ok (e.stUp σ) Z outs
  | .unknown => .unknown
  | .malformed => .malformed
  | .tooLarge => .tooLarge
  | .forged => .forged
  | .fail l => .fail l
  | .inadmissible => .inadmissible
  | .sealed H => .sealed H
  | .dead I => .dead I
  | .veto B V => .veto B V

@[simp] theorem codeUp_Asig (c : Code Fm Qm) : (e.codeUp c).Asig = c.Asig := rfl
@[simp] theorem codeUp_W (c : Code Fm Qm) : (e.codeUp c).W = c.W := rfl
@[simp] theorem codeUp_Rd (c : Code Fm Qm) : (e.codeUp c).Rd = c.Rd := rfl
@[simp] theorem codeUp_Wsig (c : Code Fm Qm) : (e.codeUp c).Wsig = c.Wsig := rfl
@[simp] theorem codeUp_β (c : Code Fm Qm) : (e.codeUp c).β = c.β := rfl
@[simp] theorem codeUp_Dl (c : Code Fm Qm) : (e.codeUp c).Dl = c.Dl.map (fun d => (d.1, e.uQ d.2)) := rfl
@[simp] theorem codeUp_In (c : Code Fm Qm) : (e.codeUp c).In = c.In.map (fun d => (d.1, e.uQ d.2)) := rfl
@[simp] theorem stUp_F (σ : State Fm Qm) : (e.stUp σ).F = σ.F.map e.factUp := rfl
@[simp] theorem stUp_alloc (σ : State Fm Qm) : (e.stUp σ).alloc = σ.alloc := rfl

/-! ## Injectivity -/

theorem pairF_inj : ∀ a b : Str × Fm, (a.1, e.uF a.2) = (b.1, e.uF b.2) → a = b := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (e.injF _ _ h.2)

theorem pairQ_inj : ∀ a b : Nat × Qm, (a.1, e.uQ a.2) = (b.1, e.uQ b.2) → a = b := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (e.injQ _ _ h.2)

theorem codeUp_inj : ∀ c d, e.codeUp c = e.codeUp d → c = d := by
  intro c d h
  cases c; cases d
  simp only [codeUp, Code.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have e6 := map_inj_list e.pairF_inj _ _ h6
  have e7 := map_inj_list e.injQ _ _ h7
  have e8 := map_inj_list e.pairQ_inj _ _ h8
  have e9 := map_inj_list e.pairQ_inj _ _ h9
  have e10 := map_inj_list e.injQ _ _ h10
  subst h1 h2 h3 h4 h5 e6 e7 e8 e9 e10
  rfl

theorem factUp_inj : ∀ f g, e.factUp f = e.factUp g → f = g := by
  intro f g h
  cases f <;> cases g <;> simp only [factUp, Fact.user.injEq, Fact.rel.injEq, Fact.op.injEq,
    Fact.seal.injEq, Fact.guard.injEq, Fact.grant.injEq, Fact.name.injEq, reduceCtorEq] at h
  all_goals first
    | (obtain ⟨h1, h2⟩ := h; subst h1 h2; rfl)
    | (obtain ⟨h1, h2, h3, h4⟩ := h; subst h1 h2 h3 h4; rfl)
    | (obtain ⟨h1, h2, h3⟩ := h; rw [h1, h2, e.codeUp_inj _ _ h3])
    | (obtain ⟨h1, h2, h3, h4⟩ := h; rw [h1, h2, h3, e.injF _ _ h4])
    | (obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; subst h1 h2 h3 h4 h5 h6 h7 h8; rfl)
    | (obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; rfl)

theorem memUp {f : Fact Fm Qm} {F : List (Fact Fm Qm)} : e.factUp f ∈ F.map e.factUp ↔ f ∈ F :=
  C43.mem_map_inj e.factUp_inj

@[simp] theorem head_up (f : Fact Fm Qm) : (e.factUp f).head = f.head := by cases f <;> rfl
@[simp] theorem isUser_up (f : Fact Fm Qm) : (e.factUp f).isUser = f.isUser := by cases f <;> rfl
@[simp] theorem vals_up (f : Fact Fm Qm) : (e.factUp f).vals = f.vals := by cases f <;> rfl

theorem head_up_fun : Fact.head ∘ e.factUp = Fact.head := by funext f; exact e.head_up f
theorem vals_up_fun : Fact.vals ∘ e.factUp = Fact.vals := by funext f; exact e.vals_up f

/-! ## Reading the state -/

theorem opOf_up (F : List (Fact Fm Qm)) (i : Nat) :
    opOf (F.map e.factUp) i = (opOf F i).map (fun x => (x.1, e.codeUp x.2)) := by
  have hi : ∀ a b : Nat × Code Fm Qm, (a.1, e.codeUp a.2) = (b.1, e.codeUp b.2) → a = b := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (e.codeUp_inj _ _ h.2)
  unfold opOf
  rw [List.filterMap_map, ← uniq?_map hi, List.map_filterMap]
  apply congrArg
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> simp only [Function.comp_apply, factUp, Option.map_none]
  rename_i o p c
  by_cases hh : o = i <;> simp [hh]

theorem findOp_up (F : List (Fact Fm Qm)) (o : Nat) :
    findOp (F.map e.factUp) o = (findOp F o).map e.codeUp := by
  unfold findOp
  rw [e.opOf_up]
  cases opOf F o <;> rfl

theorem grantOf_up (F : List (Fact Fm Qm)) (i : Nat) : grantOf (F.map e.factUp) i = grantOf F i := by
  unfold grantOf
  rw [List.filterMap_map]
  apply congrArg
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> rfl

theorem fuel_up (F : List (Fact Fm Qm)) (g δ : Nat) : fuel (F.map e.factUp) g δ = fuel F g δ := by
  unfold fuel; rw [e.grantOf_up]

theorem rows_up (F : List (Fact Fm Qm)) (h : Nat) : rows (F.map e.factUp) h = rows F h := by
  unfold rows
  rw [List.filterMap_map]
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> rfl

theorem progS_up (F : List (Fact Fm Qm)) (Rd : List Nat) : progS (F.map e.factUp) Rd = progS F Rd := by
  funext r
  cases r <;> simp [progS, e.rows_up]

theorem conS_up (F F' dm dp : List (Fact Fm Qm)) :
    conS (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) = conS F F' dm dp := by
  funext r
  cases r <;> simp [conS, e.rows_up]

theorem sealedBy_up (F : List (Fact Fm Qm)) (h o : Nat) :
    sealedBy (F.map e.factUp) h o = sealedBy F h o := by
  unfold sealedBy
  exact decide_eq_decide.2 (e.memUp (f := .seal h o))

theorem liveRd_up (X : List Nat) (F : List (Fact Fm Qm)) : liveRd X (F.map e.factUp) = liveRd X F := by
  unfold liveRd
  rw [List.filter_map, List.flatMap_map]
  have hp : ((fun f : Fact Fm' Qm' => f.isUser && decide (f.head ∈ X)) ∘ e.factUp) =
      (fun f => f.isUser && decide (f.head ∈ X)) := by
    funext f; simp
  rw [hp]
  simp only [vals_up]

theorem codeIdents_up (c : Code Fm Qm) : (e.codeUp c).idents L' = c.idents L := by
  simp [Code.idents, codeUp, List.flatMap_map, Function.comp_def, e.idents, e.identsQ]

theorem factIdents_up (f : Fact Fm Qm) : (e.factUp f).idents L' = f.idents L := by
  cases f <;> simp [Fact.idents, factUp, e.codeIdents_up, e.idents]

theorem live_up (F : List (Fact Fm Qm)) : live L' (F.map e.factUp) = live L F := by
  unfold live
  rw [List.flatMap_map]
  apply congrArg (fun g => List.flatMap g F)
  funext f
  exact e.factIdents_up f

theorem admissible_up (σ : State Fm Qm) (ls zs : List Nat) :
    admissible L' (e.stUp σ) ls zs = admissible L σ ls zs := by
  unfold admissible
  rw [stUp_F, stUp_alloc, e.live_up]

/-! ## FS-7 -/

theorem wellShaped_up (c : Code Fm Qm) (args : List AVal) (w : List (Nat × List Val)) :
    wellShaped (e.codeUp c) args w = wellShaped c args w := rfl

theorem rdCells_up (F : List (Fact Fm Qm)) (Rd : List Nat) : rdCells (F.map e.factUp) Rd = rdCells F Rd := by
  unfold rdCells
  rw [List.filter_map]
  have hp : ((fun f : Fact Fm' Qm' => f.isUser && decide (f.head ∈ Rd)) ∘ e.factUp) =
      (fun f => f.isUser && decide (f.head ∈ Rd)) := by
    funext f; simp
  rw [hp, C43.dedup_map e.factUp_inj, List.map_map]
  congr 2
  funext f
  cases f <;> rfl

theorem tooBig_up (c : Code Fm Qm) (F : List (Fact Fm Qm)) (args : List AVal) (w : List (Nat × List Val)) :
    tooBig (e.codeUp c) (F.map e.factUp) args w = tooBig c F args w := by
  unfold tooBig
  rw [e.rdCells_up]
  rfl

theorem firstFail_up (c : Code Fm Qm) (S : Struct) (P : Params) :
    firstFail L' (e.codeUp c).G S P = firstFail L c.G S P := by
  unfold firstFail
  simp only [codeUp, List.findSome?_map]
  apply congrArg (fun g => List.findSome? g c.G)
  funext g
  simp [e.eval]

theorem mintReqs_up (c : Code Fm Qm) (S : Struct) (P : Params) :
    mintReqs L' (e.codeUp c).N S P = mintReqs L c.N S P := by
  unfold mintReqs
  simp only [codeUp, List.zipIdx_map, List.map_map]
  congr 3
  funext x
  simp [e.evalQ]

theorem deltaFacts_up (c : Code Fm Qm) (E : List (Nat × Qm)) (S : Struct) (P : Params) :
    deltaFacts L' (e.codeUp c) (E.map (fun d => (d.1, e.uQ d.2))) S P =
      (deltaFacts L c E S P).map e.factUp := by
  unfold deltaFacts
  rw [List.filter_map, List.flatMap_map, List.map_flatMap]
  congr 1
  · funext d
    simp [e.evalQ, List.map_map, Function.comp_def, factUp]

theorem applyΔ_up (F del ins : List (Fact Fm Qm)) :
    applyΔ (F.map e.factUp) (del.map e.factUp) (ins.map e.factUp) = (applyΔ F del ins).map e.factUp := by
  unfold applyΔ
  rw [List.map_append, filter_notMem_map e.factUp_inj, C43.dedup_map e.factUp_inj, List.filter_map]
  have hp : ((fun f : Fact Fm' Qm' => decide (f ∉ del.map e.factUp) || decide (f ∈ ins.map e.factUp)) ∘ e.factUp) =
      (fun f => decide (f ∉ del) || decide (f ∈ ins)) := by
    funext f; simp only [Function.comp_apply, e.memUp]
  rw [hp]

theorem scope_up (κ : Fm) : scope L' (e.uF κ) = scope L κ := by
  unfold scope; rw [e.refs]

theorem touches_up (sc : List Nat) (Δ : List (Fact Fm Qm)) :
    touches sc (Δ.map e.factUp) = touches sc Δ := by
  unfold touches
  rw [List.any_map]
  apply congrArg (fun g => List.any Δ g)
  funext f; simp

theorem deltaC_up (sc : List Nat) (dm dp : List (Fact Fm Qm)) :
    deltaC sc (dm.map e.factUp) (dp.map e.factUp) = deltaC sc dm dp := by
  unfold deltaC
  rw [← List.map_append, List.filter_map, C43.dedup_map e.factUp_inj, List.length_map]
  congr 3
  funext f; simp

theorem trig_up (F dm dp : List (Fact Fm Qm)) :
    trig L' (F.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) =
      (trig L F dm dp).map (fun x => (x.1, x.2.1, e.uF x.2.2)) := by
  unfold trig
  rw [List.filterMap_map, List.map_filterMap]
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> simp only [Function.comp_apply, factUp, Option.map_none]
  rename_i c p g κ
  rw [← List.map_append, e.scope_up, e.touches_up]
  split <;> rfl

theorem budgetHit_up (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm) :
    budgetHit L' (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) p o g (e.uF κ) =
      budgetHit L F F' dm dp p o g κ := by
  unfold budgetHit
  rw [e.fuel_up, e.scope_up, e.deltaC_up, e.conS_up, e.cost]

theorem violHit_up (F F' dm dp : List (Fact Fm Qm)) (p o g : Nat) (κ : Fm) :
    violHit L' (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) p o g (e.uF κ) =
      violHit L F F' dm dp p o g κ := by
  unfold violHit
  rw [e.budgetHit_up, e.conS_up, e.eval]

theorem vetoB_up (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) :
    vetoB L' (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) p o =
      vetoB L F F' dm dp p o := by
  unfold vetoB
  rw [e.trig_up, filter_map_comp _ _ _ _ _ _ (fun x => e.budgetHit_up F F' dm dp p o x.2.1 x.2.2) (fun x => rfl)]

theorem vetoV_up (F F' dm dp : List (Fact Fm Qm)) (p o : Nat) :
    vetoV L' (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) p o =
      vetoV L F F' dm dp p o := by
  unfold vetoV
  rw [e.trig_up, filter_map_comp _ _ _ _ _ _ (fun x => e.violHit_up F F' dm dp p o x.2.1 x.2.2) (fun x => rfl)]

theorem outs_up' (c : Code Fm Qm) (S : Struct) (P : Params) :
    (e.codeUp c).Out.map (fun q => L'.evalQ q S P) = c.Out.map (fun q => L.evalQ q S P) := by
  simp [codeUp, List.map_map, Function.comp_def, e.evalQ]

/-- **Invoke-level naturality.** For every morphism `e : L → L′`, every state, every argument list
(atoms and `Rel` values) and every allocator choice, the core's `invoke` over `L′` on the mapped
state is the map of `invoke` over `L`: same label, post-state, `Z` and outputs. -/
theorem invoke_up (σ : State Fm Qm) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    invoke L' (e.stUp σ) p o args w zf = e.resUp (invoke L σ p o args w zf) := by
  unfold invoke
  rw [stUp_F, e.findOp_up]
  cases findOp σ.F o with
  | none => rfl
  | some code =>
    simp only [Option.map_some, e.wellShaped_up, e.tooBig_up, stUp_alloc, codeUp_Rd,
      e.progS_up, e.firstFail_up]
    cases wellShaped code args w <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false,
      Bool.false_eq_true, reduceIte]
    · rfl
    cases tooBig code σ.F args w
    case true => rfl
    simp only [if_true, if_false, Bool.false_eq_true, reduceIte]
    cases (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) <;>
      simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true, reduceIte]
    · rfl
    cases firstFail L code.G (progS σ.F code.Rd) ⟨args, w, [], .prin p, none⟩ with
    | some l => rfl
    | none =>
      simp only [e.mintReqs_up, e.admissible_up]
      cases admissible L σ (litsI o args w) (List.map (fun x : Nat × List Val × Nat => x.2.2)
          (List.map (fun x : Nat × List Val => (x.1, x.2, zf x))
            (mintReqs L code.N (progS σ.F code.Rd) ⟨args, w, [], .prin p, none⟩))) <;>
        simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true, reduceIte]
      · rfl
      simp only [codeUp_Dl, codeUp_In, e.deltaFacts_up, e.applyΔ_up, filter_notMem_map e.factUp_inj,
        ← List.map_append, List.map_map, e.head_up_fun, e.sealedBy_up, List.flatMap_map, e.vals_up_fun,
        e.vals_up, e.head_up, e.liveRd_up, e.vetoB_up, e.vetoV_up, e.progS_up]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      · simp only [resUp, stUp, List.map_map, e.outs_up']

/-! ## FS-6 -/

def mopUp : MetaOp Fm Qm → MetaOp Fm' Qm'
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

def mopPUp : MetaOpP Fm Qm → MetaOpP Fm' Qm'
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
  | .installOpS code sub => .installOpS (e.codeUp code) sub
  | .installGuardS κ sub g => .installGuardS (e.uF κ) sub g

def ngUp (x : Nat × Nat × Fm) : Nat × Nat × Fm' := (x.1, x.2.1, e.uF x.2.2)

def wsUp (w : WS Fm Qm) : WS Fm' Qm' := ⟨w.F.map e.factUp, w.alloc, w.regc, w.newGuards.map e.ngUp⟩

def mresUp : MRes Fm Qm → MRes Fm' Qm'
  | .ok σ M => .ok (e.stUp σ) M
  | .unauthorized i => .unauthorized i
  | .install C => .install C
  | .inadmissible => .inadmissible

theorem relOf_up (F : List (Fact Fm Qm)) (i : Nat) : relOf (F.map e.factUp) i = relOf F i := by
  unfold relOf
  rw [List.filterMap_map]
  apply congrArg
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> rfl

theorem owns_up (F : List (Fact Fm Qm)) (p r : Nat) : owns (F.map e.factUp) p r = owns F p r := by
  unfold owns; rw [e.relOf_up]

theorem hasMode_up (F : List (Fact Fm Qm)) (r : Nat) (m : Mode) :
    hasMode (F.map e.factUp) r m = hasMode F r m := by
  unfold hasMode; rw [e.relOf_up]

theorem sortsOf_up (F : List (Fact Fm Qm)) (r : Nat) : sortsOf (F.map e.factUp) r = sortsOf F r := by
  unfold sortsOf; rw [e.relOf_up]

theorem registered_up (F : List (Fact Fm Qm)) (r : Nat) :
    registered (F.map e.factUp) r = registered F r := by
  unfold registered; rw [e.relOf_up]

theorem guardOf_up (F : List (Fact Fm Qm)) (i : Nat) :
    guardOf (F.map e.factUp) i = (guardOf F i).map e.ngUp := by
  have hi : ∀ a b : Nat × Nat × Fm, e.ngUp a = e.ngUp b → a = b := by
    intro a b h
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only [ngUp, Prod.mk.injEq] at h
    rw [h.1, h.2.1, e.injF _ _ h.2.2]
  unfold guardOf
  rw [List.filterMap_map, ← uniq?_map hi, List.map_filterMap]
  apply congrArg
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f with
  | guard c p g κ => by_cases hh : c = i <;> simp [factUp, hh, ngUp]
  | _ => rfl

theorem guardUnder_up (F : List (Fact Fm Qm)) (g : Nat) :
    guardUnder (F.map e.factUp) g = guardUnder F g := by
  unfold guardUnder
  rw [List.any_map]; congr 1; funext f; cases f <;> rfl

theorem H1_up (F : List (Fact Fm Qm)) (ids m : List Nat) :
    H1 L' (F.map e.factUp) ids m = H1 L F ids m := by
  unfold H1; rw [e.live_up]

theorem H2_up (F : List (Fact Fm Qm)) (hs : List Nat) : H2 (F.map e.factUp) hs = H2 F hs := by
  unfold H2; congr 1; funext h; exact e.registered_up F h

theorem addF_up (F : List (Fact Fm Qm)) (f : Fact Fm Qm) :
    addF (F.map e.factUp) (e.factUp f) = (addF F f).map e.factUp := by
  unfold addF
  by_cases h : f ∈ F
  · rw [if_pos (e.memUp.2 h), if_pos h]
  · rw [if_neg (fun h' => h (e.memUp.1 h')), if_neg h, List.map_append]; rfl

theorem ne_up (f g : Fact Fm Qm) : decide (e.factUp f ≠ e.factUp g) = decide (f ≠ g) :=
  decide_eq_decide.2 (not_congr ⟨e.factUp_inj _ _, fun h => h ▸ rfl⟩)

theorem allRefs_up (c : Code Fm Qm) : Code.allRefs L' (e.codeUp c) = Code.allRefs L c := by
  simp [Code.allRefs, codeUp, List.flatMap_map, e.refs, e.refsQ, Function.comp_def]

theorem heads_up (c : Code Fm Qm) : Code.heads L' (e.codeUp c) = Code.heads L c := by
  simp only [Code.heads, e.allRefs_up, codeUp_W, codeUp_Rd]

theorem codeOK_up (F : List (Fact Fm Qm)) (c : Code Fm Qm) :
    codeOK L' (F.map e.factUp) (e.codeUp c) = codeOK L F c := by
  unfold codeOK
  have hars : (e.codeUp c).N.map L'.arity = c.N.map L.arity := by
    simp [codeUp, List.map_map, Function.comp_def, e.arity]
  have hDI : ((e.codeUp c).Dl ++ (e.codeUp c).In) = (c.Dl ++ c.In).map (fun d => (d.1, e.uQ d.2)) := by
    simp [codeUp]
  rw [hars, hDI, e.allRefs_up]
  simp only [codeUp, List.all_map, Function.comp_def, e.registered_up, e.sortsOf_up, List.map_map,
    e.progOK, e.progOKQ, e.outSorts, Bool.and_assoc]
  rfl

theorem guardAuth_up (p : Nat) (w : WS Fm Qm) (κ : Fm) (g : Nat) :
    guardAuth L' p (e.wsUp w) (e.uF κ) g = guardAuth L p w κ g := by
  unfold guardAuth
  simp only [wsUp, e.scope_up, e.cvocab, e.stateC, e.owns_up, e.hasMode_up, e.grantOf_up, e.guardUnder_up]
  cases grantOf w.F g <;> rfl

theorem removeAuth_up (p : Nat) (F : List (Fact Fm Qm)) (q g : Nat) (κ : Fm) :
    removeAuth L' p (F.map e.factUp) q g (e.uF κ) = removeAuth L p F q g κ := by
  unfold removeAuth
  simp only [e.scope_up, e.hasMode_up, e.owns_up, e.grantOf_up]

/-- **MO1–MO10 on mapped working copies are the map of the source's.** -/
theorem applyOp_up (p : Nat) (w : WS Fm Qm) (op : MetaOp Fm Qm) :
    applyOp L' p (e.wsUp w) (e.mopUp op) = (applyOp L p w op).map e.wsUp := by
  cases op with
  | register rs sorts mode =>
    simp only [applyOp, mopUp, wsUp, apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth <;> simp_all [wsUp, List.map_map, Function.comp_def, factUp] <;>
      (rename_i c; exact c.2)
  | installOp o code =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.op o p (e.codeUp code) : Fact Fm' Qm').idents L') [o] =
        H1 L w.F ((Fact.op o p code).idents L) [o] := by
      rw [show (Fact.op o p (e.codeUp code) : Fact Fm' Qm') = e.factUp (.op o p code) from rfl,
        e.factIdents_up, e.H1_up]
    simp only [applyOp, mopUp, wsUp, e.codeOK_up, e.heads_up, e.H2_up, h1,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth
    simp [wsUp, factUp]
  | «seal» r o =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.seal r o : Fact Fm' Qm').idents L') [] =
        H1 L w.F ((Fact.seal r o : Fact Fm Qm).idents L) [] := by
      rw [show (Fact.seal r o : Fact Fm' Qm') = e.factUp (.seal r o) from rfl, e.factIdents_up, e.H1_up]
    simp only [applyOp, mopUp, wsUp, e.owns_up, e.hasMode_up, e.findOp_up, h1]
    cases findOp w.F o with
    | none => simp
    | some cd =>
      simp only [Option.map_some, codeUp_W, apply_ite (Option.map e.wsUp), Option.map_none]
      ifboth
      simp only [Option.some.injEq, wsUp, WS.mk.injEq]
      exact ⟨e.addF_up w.F (.seal r o), trivial, trivial, trivial⟩
  | «unseal» r o =>
    simp only [applyOp, mopUp, wsUp, e.owns_up, e.hasMode_up, apply_ite (Option.map e.wsUp),
      Option.map_none, Option.map_some]
    ifboth
    simp only [Option.some.injEq, wsUp, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    exact C43.filter_map_comm (p' := fun f => decide (f ≠ Fact.seal r o))
      (p := fun f => decide (f ≠ Fact.seal r o)) (fun f => e.ne_up f (.seal r o)) _
  | installGuard c κ g =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.guard c p g (e.uF κ) : Fact Fm' Qm').idents L') [c] =
        H1 L w.F ((Fact.guard c p g κ).idents L) [c] := by
      rw [show (Fact.guard c p g (e.uF κ) : Fact Fm' Qm') = e.factUp (.guard c p g κ) from rfl,
        e.factIdents_up, e.H1_up]
    have hg := e.guardAuth_up p w κ g
    simp only [wsUp] at hg
    simp only [applyOp, mopUp, wsUp, hg, e.scope_up, e.H2_up, h1,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth
    simp [wsUp, factUp, ngUp]
  | removeGuard c =>
    simp only [applyOp, mopUp, wsUp]
    rw [e.guardOf_up]
    cases guardOf w.F c with
    | none => rfl
    | some x =>
      obtain ⟨q, g, κ⟩ := x
      simp only [Option.map_some, ngUp, e.removeAuth_up, apply_ite (Option.map e.wsUp), Option.map_none]
      ifboth
      simp only [Option.some.injEq, wsUp, WS.mk.injEq]
      refine ⟨?_, trivial, trivial, trivial⟩
      exact C43.filter_map_comm (p' := fun f => decide (f ≠ Fact.guard c q g (e.uF κ)))
        (p := fun f => decide (f ≠ Fact.guard c q g κ)) (fun f => e.ne_up f (.guard c q g κ)) _
  | grant g b H kind b0 b1 rev =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.grant g p b H kind b0 b1 rev : Fact Fm' Qm').idents L') [g] =
        H1 L w.F ((Fact.grant g p b H kind b0 b1 rev : Fact Fm Qm).idents L) [g] := by
      rw [show (Fact.grant g p b H kind b0 b1 rev : Fact Fm' Qm') = e.factUp (.grant g p b H kind b0 b1 rev)
        from rfl, e.factIdents_up, e.H1_up]
    simp only [applyOp, mopUp, wsUp, e.owns_up, e.hasMode_up, e.H2_up, h1,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth
    simp [wsUp, factUp]
  | revoke g =>
    simp only [applyOp, mopUp, wsUp, e.grantOf_up]
    cases grantOf w.F g with
    | none => rfl
    | some x =>
    simp only [apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifboth
    simp only [Option.some.injEq, wsUp, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    apply C43.filter_map_comm; intro f; cases f <;> rfl
  | name s r =>
    have h1 : H1 L' (w.F.map e.factUp) ((Fact.name p s r : Fact Fm' Qm').idents L') [] =
        H1 L w.F ((Fact.name p s r : Fact Fm Qm).idents L) [] := by
      rw [show (Fact.name p s r : Fact Fm' Qm') = e.factUp (.name p s r) from rfl, e.factIdents_up, e.H1_up]
    simp only [applyOp, mopUp, wsUp, e.owns_up, h1, List.any_map, Function.comp_def,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifbothN
    simp only [Option.some.injEq, wsUp, WS.mk.injEq]
    exact ⟨by simp [factUp], trivial, trivial, trivial⟩
  | unname s =>
    simp only [applyOp, mopUp, wsUp, List.any_map, Function.comp_def,
      apply_ite (Option.map e.wsUp), Option.map_none, Option.map_some]
    ifbothN
    simp only [Option.some.injEq, wsUp, WS.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial⟩
    apply C43.filter_map_comm; intro f; cases f <;> rfl

theorem applyOps_up (p : Nat) : ∀ (ops : List (MetaOp Fm Qm)) (w : WS Fm Qm) (i : Nat),
    applyOps L' p (e.wsUp w) (ops.map e.mopUp) i = (applyOps L p w ops i).map e.wsUp
  | [], w, i => rfl
  | op :: ops, w, i => by
    simp only [List.map_cons, applyOps, e.applyOp_up]
    cases applyOp L p w op with
    | none => rfl
    | some w' => exact applyOps_up p ops w' (i + 1)

theorem installFails_up (p : Nat) (w : WS Fm Qm) :
    installFails L' p (e.wsUp w) = installFails L p w := by
  unfold installFails
  have hS : idS (w.F.map e.factUp) = idS w.F := e.conS_up w.F w.F [] []
  simp only [wsUp, hS, List.filter_map, List.map_map]
  congr 2
  · congr 1; funext x
    simp only [Function.comp_apply, ngUp, e.eval]
    congr 1
    exact decide_eq_decide.2 (e.memUp (f := Fact.guard x.1 p x.2.1 x.2.2))

theorem mints_up (op : MetaOp Fm Qm) : (e.mopUp op).mints = op.mints := by cases op <;> rfl

theorem guardIdx_up (C : List Nat) : ∀ (i : Nat) (ops : List (MetaOp Fm Qm)),
    guardIdx C i (ops.map e.mopUp) = guardIdx C i ops
  | _, [] => rfl
  | i, op :: ops => by
    cases op <;> simp only [List.map_cons, mopUp, guardIdx, guardIdx_up C (i + 1) ops]

theorem metaCommit_up (σ : State Fm Qm) (p : Nat) (ops : List (MetaOp Fm Qm)) :
    metaCommit L' (e.stUp σ) p (ops.map e.mopUp) = e.mresUp (metaCommit L σ p ops) := by
  have h0 : (⟨(e.stUp σ).F, (e.stUp σ).alloc, [], []⟩ : WS Fm' Qm') = e.wsUp ⟨σ.F, σ.alloc, [], []⟩ := rfl
  have hadm : admissibleM σ.alloc (ops.map e.mopUp) = admissibleM σ.alloc ops := by
    unfold admissibleM
    rw [List.flatMap_map]; simp only [e.mints_up]
  unfold metaCommit
  rw [h0, e.applyOps_up, stUp_alloc, hadm]
  cases admissibleM σ.alloc ops
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases applyOps L p ⟨σ.F, σ.alloc, [], []⟩ ops 0 with
    | error i => rfl
    | ok w =>
      simp only [Except.map, e.installFails_up, e.guardIdx_up]
      split
      · rfl
      · simp only [mresUp, stUp, wsUp, List.flatMap_map, e.mints_up]

theorem codeSubst_up (f : Nat → Nat) (c : Code Fm Qm) :
    Code.subst L' f (e.codeUp c) = e.codeUp (Code.subst L f c) := by
  simp [Code.subst, codeUp, List.map_map, Function.comp_def, e.renF, e.renQ]

theorem resolveOne_up (prev : List (List Nat)) (mine : List Nat) (op : MetaOpP Fm Qm) :
    resolveOne L' prev mine (e.mopPUp op) = (resolveOne L prev mine op).map e.mopUp := by
  cases op with
  | register sorts mode => rfl
  | installOp code => rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl
  | «seal» r o =>
    simp only [resolveOne, mopPUp]
    cases PH.res prev r <;> cases PH.res prev o <;> rfl
  | «unseal» r o =>
    simp only [resolveOne, mopPUp]
    cases PH.res prev r <;> cases PH.res prev o <;> rfl
  | installGuard code g =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, mopPUp]; cases PH.res prev g <;> rfl
    · rfl
  | removeGuard c => simp only [resolveOne, mopPUp]; cases PH.res prev c <;> rfl
  | grant b H kind b0 b1 rev =>
    rcases mine with _ | ⟨a, _ | ⟨b', t⟩⟩
    · rfl
    · simp only [resolveOne, mopPUp]; cases H.mapM (PH.res prev) <;> rfl
    · rfl
  | revoke g => simp only [resolveOne, mopPUp]; cases PH.res prev g <;> rfl
  | name s r => simp only [resolveOne, mopPUp]; cases PH.res prev r <;> rfl
  | unname s => rfl
  | installOpS code sub =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, mopPUp]
      cases resSub5 prev sub with
      | none => rfl
      | some rs => simp [mopUp, e.codeSubst_up]
    · rfl
  | installGuardS κ sub g =>
    rcases mine with _ | ⟨a, _ | ⟨b, t⟩⟩
    · rfl
    · simp only [resolveOne, mopPUp]
      cases resSub5 prev sub with
      | none => rfl
      | some rs =>
        cases PH.res prev g <;> simp [mopUp, e.renF]
    · rfl

theorem nMints_up (op : MetaOpP Fm Qm) : (e.mopPUp op).nMints = op.nMints := by cases op <;> rfl

theorem resolveGo_up : ∀ (ops : List (MetaOpP Fm Qm)) (prev : List (List Nat)) (i : Nat) (M : List Nat),
    resolveGo L' prev i (ops.map e.mopPUp) M = (resolveGo L prev i ops M).map (List.map e.mopUp)
  | [], _, _, _ => rfl
  | op :: ops, prev, i, M => by
    simp only [List.map_cons, resolveGo, e.nMints_up, e.resolveOne_up]
    cases resolveOne L prev (M.take op.nMints) op with
    | none => rfl
    | some op' =>
      simp only [Option.map_some]
      rw [resolveGo_up ops]
      cases resolveGo L (prev ++ [M.take op.nMints]) (i + 1) ops (M.drop op.nMints) <;> rfl

theorem litsP_up (ops : List (MetaOpP Fm Qm)) : litsP L' (ops.map e.mopPUp) = litsP L ops := by
  unfold litsP
  rw [List.flatMap_map]
  congr 1; funext op
  cases op <;> simp [mopPUp, MetaOpP.litIdents, e.codeIdents_up, e.idents]

/-- **Meta-commit naturality.** FS-6 over `L′` on a mapped state and mapped operations
(placeholders inside codes and constraints included) is the map of FS-6 over `L`: same label
(`install(I)` indices included), post-state, mint list, for every `M`. -/
theorem metaCommitP_up (σ : State Fm Qm) (p : Nat) (ops : List (MetaOpP Fm Qm)) (M : List Nat) :
    metaCommitP L' (e.stUp σ) p (ops.map e.mopPUp) M = e.mresUp (metaCommitP L σ p ops M) := by
  unfold metaCommitP
  have hadm : admissibleMP L' (e.stUp σ) (ops.map e.mopPUp) M = admissibleMP L σ ops M := by
    unfold admissibleMP
    rw [e.litsP_up, e.admissible_up, List.map_map]
    simp only [Function.comp_def, e.nMints_up]
  have hres : resolveP L' (ops.map e.mopPUp) M = (resolveP L ops M).map (List.map e.mopUp) :=
    e.resolveGo_up ops [] 0 M
  rw [hadm, hres]
  cases admissibleMP L σ ops M
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases resolveP L ops M with
    | error i => rfl
    | ok ops' => exact e.metaCommit_up σ p ops'

/-! ## Steps and reachability -/

theorem step_up {σ σ' : State Fm Qm} (h : Step L σ σ') : Step L' (e.stUp σ) (e.stUp σ') := by
  cases h with
  | inv p o args w zf Z outs h => exact .inv p o args w zf Z outs (by rw [e.invoke_up, h]; rfl)
  | mc p ops M h => exact .mc p (ops.map e.mopPUp) M (by rw [e.metaCommitP_up, h]; rfl)

theorem steps_up {σ σ' : State Fm Qm} (h : Steps L σ σ') : Steps L' (e.stUp σ) (e.stUp σ') := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact .tail ih (e.step_up s)

/-- **Reachability is preserved.** -/
theorem reachable_up {σ : State Fm Qm} (h : Reachable L σ) : Reachable L' (e.stUp σ) :=
  e.steps_up h

end Mor

end Quintessence.C6
