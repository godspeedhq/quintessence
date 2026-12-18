import Quintessence.C5.Conservative
import Quintessence.C5.Core

/-!
# Invoke-level conservativity: C-5's `invoke` embeds C-4.12's (L0E) machine

Status: **Machine-checked** (phase 2), with the cost of the L₅ instance as a hypothesis (discharged by E₅ in
`Cost5.invoke_up_L0E5`; meta-commits: `MetaUp.lean`). Spec: C-5.4 Δ0–Δ4 (FS-7 with `Rel` arguments), §3.1(a)
("for atom-only templates the left-hand sides do not change").

C-5's core (`C5.Core`) is `C43.Core` copied clause by clause with `Rel` arguments. Here:

* `Emb L L′` — an **embedding** of a C-4.12 core logic `L` into a C-5 core logic `L′`: maps
  `uF`, `uQ` on formulas and queries, injective, preserving `eval`, `cost`, `evalQ` (on
  `Params.up`: every argument an atom), `refs` and `idents`;
* `Emb.codeUp`, `Emb.factUp`, `Emb.stUp`, `Emb.resUp` — the induced maps on codes (`Asig`
  becomes a list of atom sorts), facts, states and results;
* `Emb.invoke_up` — **for every embedding, C-5's `invoke` on an embedded state, with every
  argument an atom, is the embedding of C-4.12's `invoke`**: same outcome label, same
  post-state (as the image of C-4.12's), same mint list `Z`, same outputs, for every allocator
  choice `zf`;
* `Emb.step_up` — an invocation step of C-4.12 is an invocation step of C-5
  between the embedded states (meta-commits are not covered here);
* `embL0E` — the embedding of **L0E** (`C412.L0E`, C-4.12's evaluator with the corrected TC
  clause and its cost `costC`) into `L5 H cost₅`, for every `H` and every `cost₅` that agrees
  with `costC` on embedded formulas (`hcost`); `invoke_up_L0E` is the instance.

`hcost` is exactly the cost half of conservativity: once E₅ is ported with its conservativity
on old formulas (target 4), `cost₅ := E₅` discharges it.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq Mode Kind GrantP cellsV cellsT)

theorem map_inj_list {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ l1 l2 : List α, l1.map f = l2.map f → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b h.1, map_inj_list hf l1 l2 h.2]

theorem uniq?_map {α β : Type} [DecidableEq α] [DecidableEq β] {h : α → β}
    (hh : ∀ a b, h a = h b → a = b) (l : List α) : uniq? (l.map h) = (uniq? l).map h := by
  unfold uniq?
  rw [C43.dedup_map hh]
  generalize dedup l = d
  cases d with
  | nil => rfl
  | cons a t => cases t <;> rfl

theorem filter_notMem_map {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) (l m : List α) :
    (l.map f).filter (fun x => decide (x ∉ m.map f)) = (l.filter (fun x => decide (x ∉ m))).map f := by
  rw [List.filter_map]
  congr 2
  funext x
  simp only [Function.comp_apply, C43.mem_map_inj hf]

theorem filter_map_comp {α β γ : Type} (l : List α) (g : α → β) (p' : β → Bool) (p : α → Bool)
    (k' : β → γ) (k : α → γ) (hp : ∀ a, p' (g a) = p a) (hk : ∀ a, k' (g a) = k a) :
    ((l.map g).filter p').map k' = (l.filter p).map k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons, hp]
    cases p a <;> simp [ih, hk]

variable {Fm Qm Fm' Qm' : Type} [DecidableEq Fm] [DecidableEq Qm] [DecidableEq Fm'] [DecidableEq Qm']

/-- An embedding of a C-4.12 core logic into a C-5 core logic. -/
structure Emb (L : C43.Logic Fm Qm) (L' : Logic5 Fm' Qm') where
  uF : Fm → Fm'
  uQ : Qm → Qm'
  injF : ∀ a b, uF a = uF b → a = b
  injQ : ∀ a b, uQ a = uQ b → a = b
  eval : ∀ φ S P, L'.eval (uF φ) S (Params.up P) = L.eval φ S P
  cost : ∀ φ S P, L'.cost (uF φ) S (Params.up P) = L.cost φ S P
  evalQ : ∀ q S P, L'.evalQ (uQ q) S (Params.up P) = L.evalQ q S P
  refs : ∀ φ, L'.refs (uF φ) = L.refs φ
  idents : ∀ φ, L'.idents (uF φ) = L.idents φ
  identsQ : ∀ q, L'.identsQ (uQ q) = L.identsQ q

namespace Emb
variable {L : C43.Logic Fm Qm} {L' : Logic5 Fm' Qm'} (e : Emb L L')

def codeUp (c : C43.Code Fm Qm) : Code Fm' Qm' :=
  ⟨c.Asig.map ASrt.atom, c.W, c.Rd, c.Wsig, c.β, c.G.map (fun g => (g.1, e.uF g.2)), c.N.map e.uQ,
    c.Dl.map (fun d => (d.1, e.uQ d.2)), c.In.map (fun d => (d.1, e.uQ d.2)), c.Out.map e.uQ⟩

def factUp : C43.Fact Fm Qm → Fact Fm' Qm'
  | .user h vs => .user h vs
  | .rel r p m ss => .rel r p m ss
  | .op o p c => .op o p (e.codeUp c)
  | .seal r o => .seal r o
  | .guard c p g κ => .guard c p g (e.uF κ)
  | .grant g a b H k b0 b1 rev => .grant g a b H k b0 b1 rev
  | .name p s r => .name p s r

abbrev stUp (σ : C43.State Fm Qm) : State Fm' Qm' := ⟨σ.F.map e.factUp, σ.alloc⟩

def resUp : C43.Res Fm Qm → Res Fm' Qm'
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

@[simp] theorem codeUp_W (c : C43.Code Fm Qm) : (e.codeUp c).W = c.W := rfl
@[simp] theorem codeUp_Rd (c : C43.Code Fm Qm) : (e.codeUp c).Rd = c.Rd := rfl
@[simp] theorem codeUp_β (c : C43.Code Fm Qm) : (e.codeUp c).β = c.β := rfl
@[simp] theorem codeUp_Dl (c : C43.Code Fm Qm) : (e.codeUp c).Dl = c.Dl.map (fun d => (d.1, e.uQ d.2)) := rfl
@[simp] theorem codeUp_In (c : C43.Code Fm Qm) : (e.codeUp c).In = c.In.map (fun d => (d.1, e.uQ d.2)) := rfl
@[simp] theorem stUp_F (σ : C43.State Fm Qm) : (e.stUp σ).F = σ.F.map e.factUp := rfl
@[simp] theorem stUp_alloc (σ : C43.State Fm Qm) : (e.stUp σ).alloc = σ.alloc := rfl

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
  have e1 := map_inj_list (f := ASrt.atom) (fun a b h => by cases h; rfl) _ _ h1
  have e6 := map_inj_list e.pairF_inj _ _ h6
  have e7 := map_inj_list e.injQ _ _ h7
  have e8 := map_inj_list e.pairQ_inj _ _ h8
  have e9 := map_inj_list e.pairQ_inj _ _ h9
  have e10 := map_inj_list e.injQ _ _ h10
  subst e1 h2 h3 h4 h5 e6 e7 e8 e9 e10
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

theorem memUp {f : C43.Fact Fm Qm} {F : List (C43.Fact Fm Qm)} : e.factUp f ∈ F.map e.factUp ↔ f ∈ F :=
  C43.mem_map_inj e.factUp_inj

@[simp] theorem head_up (f : C43.Fact Fm Qm) : (e.factUp f).head = f.head := by cases f <;> rfl
@[simp] theorem isUser_up (f : C43.Fact Fm Qm) : (e.factUp f).isUser = f.isUser := by cases f <;> rfl
@[simp] theorem vals_up (f : C43.Fact Fm Qm) : (e.factUp f).vals = f.vals := by cases f <;> rfl

theorem head_up_fun : Fact.head ∘ e.factUp = C43.Fact.head := by funext f; exact e.head_up f
theorem vals_up_fun : Fact.vals ∘ e.factUp = C43.Fact.vals := by funext f; exact e.vals_up f

/-! ## Reading the state -/

theorem opOf_up (F : List (C43.Fact Fm Qm)) (i : Nat) :
    opOf (F.map e.factUp) i = (C43.opOf F i).map (fun x => (x.1, e.codeUp x.2)) := by
  have hi : ∀ a b : Nat × C43.Code Fm Qm, (a.1, e.codeUp a.2) = (b.1, e.codeUp b.2) → a = b := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (e.codeUp_inj _ _ h.2)
  unfold opOf C43.opOf
  rw [List.filterMap_map, ← uniq?_map hi, List.map_filterMap]
  apply congrArg
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> simp only [Function.comp_apply, factUp, Option.map_none]
  rename_i o p c
  by_cases hh : o = i <;> simp [hh]

theorem findOp_up (F : List (C43.Fact Fm Qm)) (o : Nat) :
    findOp (F.map e.factUp) o = (C43.findOp F o).map e.codeUp := by
  unfold findOp C43.findOp
  rw [e.opOf_up]
  cases C43.opOf F o <;> rfl

theorem grantOf_up (F : List (C43.Fact Fm Qm)) (i : Nat) : grantOf (F.map e.factUp) i = C43.grantOf F i := by
  unfold grantOf C43.grantOf
  rw [List.filterMap_map]
  apply congrArg
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> rfl

theorem fuel_up (F : List (C43.Fact Fm Qm)) (g δ : Nat) : fuel (F.map e.factUp) g δ = C43.fuel F g δ := by
  unfold fuel C43.fuel; rw [e.grantOf_up]
  cases C43.grantOf F g <;> rfl

theorem rows_up (F : List (C43.Fact Fm Qm)) (h : Nat) : rows (F.map e.factUp) h = C43.rows F h := by
  unfold rows C43.rows
  rw [List.filterMap_map]
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> rfl

theorem progS_up (F : List (C43.Fact Fm Qm)) (Rd : List Nat) : progS (F.map e.factUp) Rd = C43.progS F Rd := by
  funext r
  cases r <;> simp [progS, C43.progS, e.rows_up]

theorem conS_up (F F' dm dp : List (C43.Fact Fm Qm)) :
    conS (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) = C43.conS F F' dm dp := by
  funext r
  cases r <;> simp [conS, C43.conS, e.rows_up]

theorem sealedBy_up (F : List (C43.Fact Fm Qm)) (h o : Nat) :
    sealedBy (F.map e.factUp) h o = C43.sealedBy F h o := by
  unfold sealedBy C43.sealedBy
  exact decide_eq_decide.2 (e.memUp (f := .seal h o))

theorem liveRd_up (X : List Nat) (F : List (C43.Fact Fm Qm)) : liveRd X (F.map e.factUp) = C43.liveRd X F := by
  unfold liveRd C43.liveRd
  rw [List.filter_map, List.flatMap_map]
  have hp : ((fun f : Fact Fm' Qm' => f.isUser && decide (f.head ∈ X)) ∘ e.factUp) =
      (fun f => f.isUser && decide (f.head ∈ X)) := by
    funext f; simp
  rw [hp]
  simp only [vals_up]

theorem codeIdents_up (c : C43.Code Fm Qm) : (e.codeUp c).idents L' = c.idents L := by
  simp [Code.idents, C43.Code.idents, codeUp, List.flatMap_map, Function.comp_def, e.idents, e.identsQ]

theorem live_up (F : List (C43.Fact Fm Qm)) : live L' (F.map e.factUp) = C43.live L F := by
  unfold live C43.live
  rw [List.flatMap_map]
  apply congrArg (fun g => List.flatMap g F)
  funext f
  cases f <;> simp [Fact.idents, C43.Fact.idents, factUp, e.codeIdents_up, e.idents]

theorem admissible_up (σ : C43.State Fm Qm) (ls zs : List Nat) :
    admissible L' (e.stUp σ) ls zs = C43.admissible L σ ls zs := by
  unfold admissible C43.admissible
  rw [stUp_F, stUp_alloc, e.live_up]
  rfl

/-! ## FS-7 steps 2–4 -/

theorem sorts_zip (ss : List Srt) (vs : List Val) :
    (decide ((vs.map AVal.atom).length = (ss.map ASrt.atom).length) &&
      ((ss.map ASrt.atom).zip (vs.map AVal.atom)).all (fun e => e.2.matches e.1)) = C43.sortsMatch ss vs := by
  induction ss generalizing vs with
  | nil => cases vs <;> simp [C43.sortsMatch]
  | cons s ss ih =>
    cases vs with
    | nil => simp [C43.sortsMatch]
    | cons v vs =>
      have ih' := ih vs
      unfold C43.sortsMatch at ih' ⊢
      have hm : AVal.matches (.atom s) (.atom v) = decide (v.srt? = some s) := rfl
      simp only [List.map_cons, List.length_cons, List.zip_cons_cons, List.all_cons, hm,
        List.cons.injEq, Bool.decide_and, Nat.add_right_cancel_iff]
      rw [← ih']
      cases decide (v.srt? = some s) <;> simp

theorem wellShaped_up (c : C43.Code Fm Qm) (args : List Val) (w : List (Nat × List Val)) :
    wellShaped (e.codeUp c) (args.map AVal.atom) w = C43.wellShaped c args w := by
  unfold wellShaped C43.wellShaped
  rw [← sorts_zip]
  rfl

theorem argCells_up (args : List Val) : argCells (args.map AVal.atom) = cellsT 64 args := by
  simp [argCells, cellsT, cellsA, List.map_map, Function.comp_def]

theorem rdCells_up (F : List (C43.Fact Fm Qm)) (Rd : List Nat) : rdCells (F.map e.factUp) Rd = C43.rdCells F Rd := by
  unfold rdCells C43.rdCells
  rw [List.filter_map]
  have hp : ((fun f : Fact Fm' Qm' => f.isUser && decide (f.head ∈ Rd)) ∘ e.factUp) =
      (fun f => f.isUser && decide (f.head ∈ Rd)) := by
    funext f; simp
  rw [hp, C43.dedup_map e.factUp_inj, List.map_map]
  congr 2
  funext f
  cases f <;> rfl

theorem tooBig_up (c : C43.Code Fm Qm) (F : List (C43.Fact Fm Qm)) (args : List Val) (w : List (Nat × List Val)) :
    tooBig (e.codeUp c) (F.map e.factUp) (args.map AVal.atom) w = C43.tooBig c F args w := by
  unfold tooBig C43.tooBig
  rw [argCells_up, e.rdCells_up]
  rfl

theorem argIdents_up (args : List Val) (w : List (Nat × List Val)) :
    argIdents (args.map AVal.atom) w = C43.argIdents args w := by
  unfold argIdents C43.argIdents
  rw [List.filterMap_append]
  congr 1
  induction args with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, AVal.idents, ih]
    cases Val.ident? v <;> rfl

theorem litsI_up (o : Nat) (args : List Val) (w : List (Nat × List Val)) :
    litsI o (args.map AVal.atom) w = C43.litsI o args w := by
  unfold litsI C43.litsI; rw [argIdents_up]

/-! ## Steps 5–10 -/

theorem firstFail_up (c : C43.Code Fm Qm) (S : Struct) (P : C43.Params) :
    firstFail L' (e.codeUp c).G S (Params.up P) = C43.firstFail L c.G S P := by
  unfold firstFail C43.firstFail
  simp only [codeUp, List.findSome?_map]
  apply congrArg (fun g => List.findSome? g c.G)
  funext g
  simp [e.eval]

theorem mintReqs_up (c : C43.Code Fm Qm) (S : Struct) (P : C43.Params) :
    mintReqs L' (e.codeUp c).N S (Params.up P) = C43.mintReqs L c.N S P := by
  unfold mintReqs C43.mintReqs
  simp only [codeUp, List.zipIdx_map, List.map_map]
  congr 3
  funext x
  simp [e.evalQ]

theorem deltaFacts_up (c : C43.Code Fm Qm) (E : List (Nat × Qm)) (S : Struct) (P : C43.Params) :
    deltaFacts L' (e.codeUp c) (E.map (fun d => (d.1, e.uQ d.2))) S (Params.up P) =
      (C43.deltaFacts L c E S P).map e.factUp := by
  unfold deltaFacts C43.deltaFacts
  rw [List.filter_map, List.flatMap_map, List.map_flatMap]
  congr 1
  · funext d
    simp [e.evalQ, List.map_map, Function.comp_def, factUp]

theorem applyΔ_up (F del ins : List (C43.Fact Fm Qm)) :
    applyΔ (F.map e.factUp) (del.map e.factUp) (ins.map e.factUp) = (C43.applyΔ F del ins).map e.factUp := by
  unfold applyΔ C43.applyΔ
  rw [List.map_append, filter_notMem_map e.factUp_inj, C43.dedup_map e.factUp_inj, List.filter_map]
  have hp : ((fun f : Fact Fm' Qm' => decide (f ∉ del.map e.factUp) || decide (f ∈ ins.map e.factUp)) ∘ e.factUp) =
      (fun f => decide (f ∉ del) || decide (f ∈ ins)) := by
    funext f; simp only [Function.comp_apply, e.memUp]
  rw [hp]

theorem scope_up (κ : Fm) : scope L' (e.uF κ) = C43.scope L κ := by
  unfold scope C43.scope; rw [e.refs]

theorem touches_up (sc : List Nat) (Δ : List (C43.Fact Fm Qm)) :
    touches sc (Δ.map e.factUp) = C43.touches sc Δ := by
  unfold touches C43.touches
  rw [List.any_map]
  apply congrArg (fun g => List.any Δ g)
  funext f; simp

theorem deltaC_up (sc : List Nat) (dm dp : List (C43.Fact Fm Qm)) :
    deltaC sc (dm.map e.factUp) (dp.map e.factUp) = C43.deltaC sc dm dp := by
  unfold deltaC C43.deltaC
  rw [← List.map_append, List.filter_map, C43.dedup_map e.factUp_inj, List.length_map]
  congr 3
  funext f; simp

theorem conParams_up (p o : Nat) : conParams p o = Params.up (C43.conParams p o) := rfl

theorem trig_up (F dm dp : List (C43.Fact Fm Qm)) :
    trig L' (F.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) =
      (C43.trig L F dm dp).map (fun x => (x.1, x.2.1, e.uF x.2.2)) := by
  unfold trig C43.trig
  rw [List.filterMap_map, List.map_filterMap]
  apply congrArg (fun g => List.filterMap g F)
  funext f
  cases f <;> simp only [Function.comp_apply, factUp, Option.map_none]
  rename_i c p g κ
  rw [← List.map_append, e.scope_up, e.touches_up]
  split <;> rfl

theorem budgetHit_up (F F' dm dp : List (C43.Fact Fm Qm)) (p o g : Nat) (κ : Fm) :
    budgetHit L' (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) p o g (e.uF κ) =
      C43.budgetHit L F F' dm dp p o g κ := by
  unfold budgetHit C43.budgetHit
  rw [e.fuel_up, e.scope_up, e.deltaC_up, e.conS_up, conParams_up, e.cost]

theorem violHit_up (F F' dm dp : List (C43.Fact Fm Qm)) (p o g : Nat) (κ : Fm) :
    violHit L' (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) p o g (e.uF κ) =
      C43.violHit L F F' dm dp p o g κ := by
  unfold violHit C43.violHit
  rw [e.budgetHit_up, e.conS_up, conParams_up, e.eval]

theorem vetoB_up (F F' dm dp : List (C43.Fact Fm Qm)) (p o : Nat) :
    vetoB L' (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) p o =
      C43.vetoB L F F' dm dp p o := by
  unfold vetoB C43.vetoB
  rw [e.trig_up, filter_map_comp _ _ _ _ _ _ (fun x => e.budgetHit_up F F' dm dp p o x.2.1 x.2.2) (fun x => rfl)]

theorem vetoV_up (F F' dm dp : List (C43.Fact Fm Qm)) (p o : Nat) :
    vetoV L' (F.map e.factUp) (F'.map e.factUp) (dm.map e.factUp) (dp.map e.factUp) p o =
      C43.vetoV L F F' dm dp p o := by
  unfold vetoV C43.vetoV
  rw [e.trig_up, filter_map_comp _ _ _ _ _ _ (fun x => e.violHit_up F F' dm dp p o x.2.1 x.2.2) (fun x => rfl)]

theorem outs_up (c : C43.Code Fm Qm) (F : List (C43.Fact Fm Qm)) (P : C43.Params) :
    (e.codeUp c).Out.map (fun q => L'.evalQ q (progS (F.map e.factUp) c.Rd) (Params.up P)) =
      c.Out.map (fun q => L.evalQ q (C43.progS F c.Rd) P) := by
  simp [codeUp, List.map_map, Function.comp_def, e.progS_up, e.evalQ]

theorem outs_up' (c : C43.Code Fm Qm) (S : Struct) (P : C43.Params) :
    (e.codeUp c).Out.map (fun q => L'.evalQ q S (Params.up P)) = c.Out.map (fun q => L.evalQ q S P) := by
  simp [codeUp, List.map_map, Function.comp_def, e.evalQ]

theorem params_up (args : List Val) (w : List (Nat × List Val)) (Z : List (Nat × List Val × Nat))
    (pr : Val) (iv : Option Nat) :
    (⟨args.map AVal.atom, w, Z, pr, iv⟩ : Params) = Params.up ⟨args, w, Z, pr, iv⟩ := rfl

/-! ## The invocation -/

/-- **Invoke-level conservativity.** For every embedding `e : L ↪ L′`, every state σ of the
C-4.12 machine, every atom argument list and every allocator choice, C-5's `invoke` on the
embedded state is the embedding of C-4.12's `invoke`: same label, same post-state, same `Z`,
same outputs. -/
theorem invoke_up (σ : C43.State Fm Qm) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    invoke L' (e.stUp σ) p o (args.map AVal.atom) w zf = e.resUp (C43.invoke L σ p o args w zf) := by
  unfold invoke C43.invoke
  rw [stUp_F, e.findOp_up]
  cases C43.findOp σ.F o with
  | none => rfl
  | some code =>
    simp only [Option.map_some, e.wellShaped_up, e.tooBig_up, argIdents_up, stUp_alloc, codeUp_Rd,
      e.progS_up, params_up, e.firstFail_up]
    cases C43.wellShaped code args w <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false,
      Bool.false_eq_true, reduceIte]
    · rfl
    cases C43.tooBig code σ.F args w
    case true => rfl
    simp only [if_true, if_false, Bool.false_eq_true, reduceIte]
    cases (C43.argIdents args w).all (fun i => decide (i ∈ σ.alloc)) <;>
      simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true, reduceIte]
    · rfl
    cases C43.firstFail L code.G (C43.progS σ.F code.Rd) ⟨args, w, [], .prin p, none⟩ with
    | some l => rfl
    | none =>
      simp only [e.mintReqs_up, e.admissible_up, litsI_up]
      cases C43.admissible L σ (C43.litsI o args w) (List.map (fun x : Nat × List Val × Nat => x.2.2)
          (List.map (fun x : Nat × List Val => (x.1, x.2, zf x))
            (C43.mintReqs L code.N (C43.progS σ.F code.Rd) ⟨args, w, [], .prin p, none⟩))) <;>
        simp only [Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true, reduceIte]
      · rfl
      simp only [codeUp_Dl, codeUp_In, e.deltaFacts_up, e.applyΔ_up, filter_notMem_map e.factUp_inj,
        ← List.map_append, List.map_map, e.head_up_fun, e.sealedBy_up, List.flatMap_map, e.vals_up_fun, e.vals_up, e.head_up,
        e.liveRd_up, e.vetoB_up, e.vetoV_up, e.progS_up]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      · simp only [resUp, stUp, List.map_map, e.outs_up']

/-- An invocation step of the C-4.12 machine is an invocation step of the C-5 machine. -/
theorem step_up {σ σ' : C43.State Fm Qm} (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val)))
    (h : C43.invoke L σ p o args w zf = .ok σ' Z outs) : Step L' (e.stUp σ) (e.stUp σ') :=
  .inv p o (args.map AVal.atom) w zf Z outs (by rw [e.invoke_up, h]; rfl)

end Emb

/-! ## The L0E instance -/

def Term.dn : Term → C43.Term
  | .var x => .var x
  | .const v => .const v
  | .arg i => .arg i
  | .mint j xs => .mint j xs
  | .principal => .principal
  | .add a b => .add (Term.dn a) (Term.dn b)
  | .sub a b => .sub (Term.dn a) (Term.dn b)
  | .len a => .len (Term.dn a)
  | _ => .var 0

def Formula.dn : Formula → C43.Formula
  | .rel r ts => .rel r (ts.map Term.dn)
  | .wit j ts => .wit j (ts.map Term.dn)
  | .xrel X ts => .xrel X (ts.map Term.dn)
  | .eq a b => .eq (Term.dn a) (Term.dn b)
  | .lt a b => .lt (Term.dn a) (Term.dn b)
  | .invk o => .invk o
  | .invkBot => .invkBot
  | .neg φ => .neg (Formula.dn φ)
  | .conj φ ψ => .conj (Formula.dn φ) (Formula.dn ψ)
  | .disj φ ψ => .disj (Formula.dn φ) (Formula.dn ψ)
  | .ex x s φ => .ex x s (Formula.dn φ)
  | .all x s φ => .all x s (Formula.dn φ)
  | .ifp X xs φ ts => .ifp X xs (Formula.dn φ) (ts.map Term.dn)
  | .tc xs ys φ ss ts => .tc xs ys (Formula.dn φ) (ss.map Term.dn) (ts.map Term.dn)
  | .count t xs φ => .count (Term.dn t) xs (Formula.dn φ)
  | .sum t xs u φ => .sum (Term.dn t) xs (Term.dn u) (Formula.dn φ)
  | _ => .invkBot

theorem Term.dn_up (t : C43.Term) : Term.dn (Term.up t) = t := by
  induction t <;> simp_all [Term.up, Term.dn]

theorem Term.dn_up_fun : Term.dn ∘ Term.up = id := funext Term.dn_up

theorem Formula.dn_up (φ : C43.Formula) : Formula.dn (Formula.up φ) = φ := by
  induction φ <;> simp_all [Formula.up, Formula.dn, List.map_map, Term.dn_up_fun, Term.dn_up]

theorem Formula.up_inj (a b : C43.Formula) (h : Formula.up a = Formula.up b) : a = b := by
  rw [← Formula.dn_up a, h, Formula.dn_up]

theorem Query.up_inj (a b : C43.Query) (h : Query.up a = Query.up b) : a = b := by
  cases a; cases b
  simp only [Query.up, Query.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e2 : _ = _ := map_inj_list (f := Term.up) (fun x y hxy => by
    rw [← Term.dn_up x, hxy, Term.dn_up]) _ _ h2
  rw [h1, e2, Formula.up_inj _ _ h3]

/-- The embedding of L0E into `L5 H cost₅`, given that `cost₅` agrees with L0E's cost on
embedded formulas. -/
def embL0E (H : Str → Str) (cost5 : Formula → Struct → Params → Nat)
    (hcost : ∀ φ S P, cost5 (Formula.up φ) S (Params.up P) = C412.L0E.cost φ S P) :
    Emb C412.L0E (L5 H cost5) where
  uF := Formula.up
  uQ := Query.up
  injF := Formula.up_inj
  injQ := Query.up_inj
  eval := eval_up_L0E H
  cost := hcost
  evalQ := evalQ_up_L0E H
  refs := Formula.refs_up
  idents φ := by
    show Formula.idents (Formula.up φ) = C43.Formula.idents φ
    simp [Formula.idents, C43.Formula.idents, Formula.refs_up, Formula.consts_up]
  identsQ q := by
    show Query.idents (Query.up q) = C43.Query.idents q
    simp [Query.idents, C43.Query.idents, Query.up, Formula.refs_up, Formula.consts_up, Terms.consts_up]

/-- **Invoke-level conservativity for L0E**: on an embedded C-4.12 state, with atom arguments,
C-5's `invoke` over `L5 H cost₅` is C-4.12's `invoke` over L0E, for every `H`, for every
allocator choice, provided `cost₅` agrees with `costC` on C-4.12 formulas. -/
theorem invoke_up_L0E (H : Str → Str) (cost5 : Formula → Struct → Params → Nat)
    (hcost : ∀ φ S P, cost5 (Formula.up φ) S (Params.up P) = C412.L0E.cost φ S P)
    (σ : C43.State C43.Formula C43.Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    invoke (L5 H cost5) ((embL0E H cost5 hcost).stUp σ) p o (args.map AVal.atom) w zf =
      (embL0E H cost5 hcost).resUp (C43.invoke C412.L0E σ p o args w zf) :=
  (embL0E H cost5 hcost).invoke_up σ p o args w zf

end Quintessence.C5
