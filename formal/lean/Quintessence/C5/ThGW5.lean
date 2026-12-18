import Quintessence.C5.ThNV
import Quintessence.C5.FrozenCor5

/-!
# RC-20 / RC-19: FS-14's full per-template body (A1(ii), T2) and an operation-carrying witness

Status: **Machine-checked** (phase 10). Spec: `foundations/candidates/C-5.4.md` FS-14 (A0–A5, T1,
T2), FS-13 (`Σ_S`), §3.3 RC-19, RC-20. C-4.12 originals: `C43/Phase2/Framework.lean` (`A1.defined`,
`T2`, `plainS`, `postS`, `Tmpl.etaF`).

* `TmplOp5.A1ii_5` (A1(ii): `α(θ, σ) ∈ Σ_S` on every K-reachable state) and `TmplOp5.T2_5`
  (T2: each `I ∈ Inv_S`, translated along η and into the logic by `up`, is enforced by a `self`
  guard of `p_K` at σ₀, state or transition form; `plainS5`, `postS5`, `etaF5` as C-4.12's);
* `AccKFull5` — FS-14's per-template body **with** A1(ii) and T2 (`κ ≠ opaque → T1 ∧ T2`);
  `AccKFull5.toAccK5`, so `thG_op5`, `thnv_core5`, … apply (`thG_op5_full`, `thnv_core5_full`);
* the witness: spec `RegF id` (one register, `step: Reg(v) ↦ Reg(v)`, observer `get`), template
  `Kid` (script: one MO2 installing the empty program `code0` under a minted Ident `τ(step)`;
  α constant `init`; observer query `{() ↦ 0}`, decoder `single`; κ = opaque, τ = frozen,
  ν = strict, Γ = genesis); `invoke_code0` (the empty program succeeds on `[]`/`[]`, is malformed
  otherwise, at every state where it is found), `findOp_Kid` (found at every K-reachable state:
  Inv-UNIQ + OP permanence);
* **`accKFull5_Kid`** — `AccKFull5` (hence `AccK5`) for **every allocator of FS-0's class**
  `Adm5`, on L₅/E₅, every `H`;
* **`thG_op_nonvacuous5`** — every hypothesis of the Th-G operation half `thG_op5_L5E` discharged
  (allocator `Alloc05`, θ = [[7]], π = (7 5000)), the invocation of `τ(step)` succeeds at σ₀, and
  π moves σ₀;
* **`thnv_nonvacuous5`** — the hypothesis `hacc` of `thnv_core5_L5E` discharged (`f = id`),
  so Th-NV's conclusion holds for every allocator of the class.

**Limits (honest status).** The witness is degenerate: α is state-independent (κ = opaque, so T1
is not required) and `f = id`, so the orbit is constant. A witness with a state-carrying
register (a frozen head written by a sealed program, A2 against every foreign commit, any `f`)
is RC-23-sized and remains open.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds Mode SELF)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec SEq Outcome prinOK Kap Nu RegF RegOp RegOb REGR orbI)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## A1(ii) and T2 on C-5's machine -/

/-- FS-4.5's plain structure `F|·` on `pre` references. -/
def plainS5 (F : List (Fact Fm Qm)) : Struct
  | .pre h => rows F h
  | _ => []

/-- FS-4.5 `S_F`: `h^post ↦ F|h`. -/
def postS5 (F : List (Fact Fm Qm)) : Struct
  | .post h => rows F h
  | _ => []

def p05 : Params := ⟨[], [], [], .prin 0, none⟩

namespace TmplOp5
variable {S : Spec} (K : TmplOp5 Fm Qm S)

/-- η on heads (relation indices outside τ_S unchanged), C-4.12 `Tmpl.etaF`. -/
def etaF5 (θ : Theta5) : Nat → Nat := fun r => if r ∈ S.rels then K.eta θ r else r

/-- **A1(ii)**: α is defined (a member of `Σ_S`) on every K-reachable state. -/
def A1ii_5 (θ : Theta5) (reach : State Fm Qm → Prop) : Prop :=
  ∀ σ, reach σ → S.Sigma (K.alpha θ σ)

/-- **T2** on C-5's machine. `up` translates `Inv_S`'s sentences (C-4.12 L0 formulas) into the
logic (for L₅: `Formula.up`, `Conservative.lean`). -/
def T2_5 (L : Logic5 Fm Qm) (up : C43.Formula → Fm) (θ : Theta5) (σ₀ : State Fm Qm) : Prop :=
  ∀ I ∈ S.inv, ∃ c κ, Fact.guard c K.pK SELF κ ∈ σ₀.F ∧ (∀ h ∈ scope L κ, h ∈ K.VK θ) ∧
    (∀ h ∈ scope L (up (C43.Formula.ren (K.etaF5 θ) I)), h ∈ scope L κ) ∧
    ((L.stateC κ = true ∧ ∀ F : List (Fact Fm Qm), L.eval κ (postS5 F) p05 = true →
        L.eval (up (C43.Formula.ren (K.etaF5 θ) I)) (plainS5 F) p05 = true) ∨
     (∀ (F F' : List (Fact Fm Qm)) p o, L.eval (up (C43.Formula.ren (K.etaF5 θ) I)) (plainS5 F) p05 = true →
        L.eval κ (conS F F' (F.filter (fun f : Fact Fm Qm => decide (f ∉ F'))) (F'.filter (fun f : Fact Fm Qm => decide (f ∉ F))))
          (conParams p o) = true →
        L.eval (up (C43.Formula.ren (K.etaF5 θ) I)) (plainS5 F') p05 = true))

end TmplOp5

/-- **FS-14's per-template body on C-5's machine, complete** (A0–A5, A1(ii), T1, T2). -/
def AccKFull5 {S : Spec} (L : Logic5 Fm Qm) (RF : RenFam L) (up : C43.Formula → Fm)
    (Adm : Alloc5 Fm Qm → Prop) (allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop)
    (τ : Mode) (κ : Kap) (ν : Nu) (Γ : State Fm Qm) (K : TmplOp5 Fm Qm S) : Prop :=
  ∀ A, Adm A → ∃ θ σ₀, instantiate5 L Γ K.toTmpl5 A = some (θ, σ₀) ∧
    K.A0_5 θ Γ σ₀ τ ν ∧
    K.A1_5 RF θ Γ (KReach5 L A (allowed A θ) σ₀) ∧
    K.A1ii_5 θ (KReach5 L A (allowed A θ) σ₀) ∧
    K.A2_5 L θ A (allowed A θ) (KReach5 L A (allowed A θ) σ₀) ∧
    K.A3_5 L θ ν (KReach5 L A (allowed A θ) σ₀) ∧
    A4_5 L K.toTmpl5 θ (KReach5 L A (allowed A θ) σ₀) ∧
    K.A5_5 L θ A (allowed A θ) (KReach5 L A (allowed A θ) σ₀) ∧
    (κ ≠ .opaque → K.T1_5 θ (KReach5 L A (allowed A θ) σ₀) ∧ K.T2_5 L up θ σ₀) ∧
    (κ = .strict → SetEq (K.VK θ) (K.VS θ))

theorem AccKFull5.toAccK5 {S : Spec} {L : Logic5 Fm Qm} {RF : RenFam L} {up : C43.Formula → Fm}
    {Adm : Alloc5 Fm Qm → Prop} {allowed : Alloc5 Fm Qm → Theta5 → State Fm Qm → Commit5 Fm Qm → Prop}
    {τ : Mode} {κ : Kap} {ν : Nu} {Γ : State Fm Qm} {K : TmplOp5 Fm Qm S}
    (h : AccKFull5 L RF up Adm allowed τ κ ν Γ K) : AccK5 L RF Adm allowed τ κ ν Γ K := by
  intro A hA
  obtain ⟨θ, σ₀, h0, a0, a1, -, a2, a3, a4, a5, t, s⟩ := h A hA
  exact ⟨θ, σ₀, h0, a0, a1, a2, a3, a4, a5, fun hk => (t hk).1, s⟩

/-- Th-G operation half under the complete body (on L₅/E₅). -/
theorem thG_op5_full {S : Spec} (H : Str → Str) {π ρ : Nat → Nat} (hρπ : ∀ i, ρ (π i) = i)
    (hπρ : ∀ i, π (ρ i) = i) {κk : Kap} {Γ : State Formula Query} {K : TmplOp5 Formula Query S}
    (hK : AccKFull5 (L5 H (cost5 H)) (rfL5E H) Formula.up (Adm5 (L5 H (cost5 H))) frozen5 .frozen κk .strict Γ K)
    {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A) {θ : Theta5} {σ₀ : State Formula Query}
    (hIn : instantiate5 (L5 H (cost5 H)) Γ K.toTmpl5 A = some (θ, σ₀))
    {σ : State Formula Query} (hσ : KReach5 (L5 H (cost5 H)) A (frozen5 A θ) σ₀ σ)
    (hfix : ∀ i ∈ Γ.alloc ++ genesisIds, π i = i) (hΓ : (renL5E (inj_of_linv5 hρπ) H).st Γ = Γ)
    (hF : KFix5 (renL5E (inj_of_linv5 hρπ) H) K.toTmpl5)
    (o : S.Op) (hτ : K.tau (thetaRen5 π θ) o = π (K.tau θ o)) (arg : List Val)
    (hin : K.inp o (arg.map (Val.ren π)) = (K.inp o arg).map (AVal.ren π))
    (hs : sortsMatch (S.argS o) arg = true) (ha : ∀ i ∈ arg.filterMap Val.ident?, i ∈ σ.alloc)
    (p : Nat) (hp : prinOK S o arg p) (hex : ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) :
    SEq (K.alpha (thetaRen5 π θ) ((renL5E (inj_of_linv5 hρπ) H).st σ)) (SSt.ren π (K.alpha θ σ)) ∧
    ∃ s₁ r₁ s₂ r₂, S.ops o (K.alpha θ σ) arg (.ok s₁ r₁) ∧
      S.ops o (K.alpha (thetaRen5 π θ) ((renL5E (inj_of_linv5 hρπ) H).st σ)) (arg.map (Val.ren π)) (.ok s₂ r₂) ∧
      SEq s₂ (SSt.ren π s₁) ∧ OutEq r₂ (SOut.ren π r₁) :=
  thG_op5_L5E H hρπ hπρ hK.toAccK5 hA hIn hσ hfix hΓ hF o hτ arg hin hs ha p hp hex

/-! ## The empty program -/

/-- The empty program: no arguments, no reads or writes, no guards, mints, deltas or outputs. -/
def code0 : Code Formula Query := ⟨[], [], [], [], (0, 0, 0), [], [], [], [], []⟩

/-- At any state where `o` names `code0`, invoking it on `[]`/`[]` succeeds with no change, and any
other argument or witness list is malformed (every logic, every choice `zf`). -/
theorem invoke_code0 {L : Logic5 Formula Query} {σ : State Formula Query} {p o : Nat}
    (h : findOp σ.F o = some code0) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    invoke L σ p o args w zf = if args = [] ∧ w = [] then .ok σ [] [] else .malformed := by
  unfold invoke; rw [h]
  have hdm : σ.F.filter (fun f => !decide (f ∈ σ.F)) = [] :=
    List.filter_eq_nil_iff.2 (fun a ha => by simp [ha])
  have hd1 : dedup ([] : List Nat) = [] := rfl
  have htrig : trig L σ.F [] [] = [] := by
    unfold trig; rw [List.filterMap_eq_nil_iff]; intro f _; cases f <;> simp [touches]
  have hft : σ.F.filter (fun _ => true) = σ.F := List.filter_eq_self.2 (fun _ _ => rfl)
  rcases args with _ | ⟨a, args⟩ <;> rcases w with _ | ⟨e, w⟩
  · simp [hdm, hd1, hft, wellShaped, code0, tooBig, wCells, argIdents, firstFail, mintReqs, admissible, fresh,
      deltaFacts, applyΔ, vetoB, vetoV, htrig]
  · simp [wellShaped, code0]
  · simp [wellShaped, code0]
  · simp [wellShaped, code0]

/-! ## The witness `Kid` for `RegF id` -/

def q0 : Query := ⟨[], [.const (.int 0)], .eq (.const (.int 0)) (.const (.int 0))⟩

theorem evalQ_q0 (H : Str → Str) (S : Struct) (P : Params) : evalQ H q0 S P = [[.int 0]] := by
  rfl

def tau0 (θ : Theta5) : Nat := θ.flatten.headD 0

/-- The realisation map: an invocation of `τ(step)[θ]` realises `step` on its atom arguments. -/
def rz0 (θ : Theta5) : Commit5 Formula Query → Option (RegOp × List Val)
  | .inv _ o args _ => if o = tau0 θ then some (.step, args.map AVal.atomOr) else none
  | .mc _ _ => none

def Kid : TmplOp5 Formula Query (RegF id) where
  script := [fun _ => .mc 1 [.installOp code0]]
  VK := fun _ => []
  alpha := fun _ _ => (RegF id).init
  Q := fun _ _ => q0
  inpQ := fun _ _ => []
  decQ := fun _ => .single
  pK := 1
  tau := fun θ _ => tau0 θ
  inp := fun _ arg => arg.map AVal.atom
  WK := fun _ _ _ _ => []
  rz := fun θ _ κ => rz0 θ κ
  decO := fun _ => .unit
  lam := fun _ _ _ => False
  LamW := fun _ => False
  VS := fun _ => []
  eta := fun _ r => r

def σK (m : Nat) : State Formula Query := ⟨[Fact.op m 1 code0], genesisIds ++ [m]⟩

theorem ren_init (π : Nat → Nat) : SSt.ren π (RegF id).init = (RegF id).init := by
  funext r
  simp only [SSt.ren, RegF]
  split <;> rfl

theorem regOps_init : (RegF id).ops .step (RegF id).init [] (.ok (RegF id).init .unit) := by
  exact ⟨rfl, fun v hv => ⟨(RegF id).init, rfl, fun t => hv t, fun r _ => SetEq.refl _⟩⟩

/-- The script's one meta-commit succeeds at genesis for every admissible choice. -/
theorem kid_mc_ok (H : Str → Str) (M : List Nat)
    (hM : admissibleMP (L5 H (cost5 H)) (genesis : State Formula Query) [MetaOpP.installOp code0] M = true) :
    ∃ m, M = [m] ∧ metaCommitP (L5 H (cost5 H)) genesis 1 [MetaOpP.installOp code0] M = .ok (σK m) [m] := by
  have hM' := hM
  unfold admissibleMP at hM'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hM'
  obtain ⟨hf, hl⟩ := hM'
  match M, hl with
  | [m], _ =>
    refine ⟨m, rfl, ?_⟩
    have hfr : fresh genesisIds [m] = true := by
      unfold admissible at hf
      unfold fresh at hf ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true,
        List.mem_append] at hf ⊢
      exact ⟨hf.1, fun h => hf.2 (Or.inl (Or.inl h))⟩
    unfold metaCommitP
    rw [hM]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr : resolveP (L5 H (cost5 H)) [MetaOpP.installOp (Fm := Formula) (Qm := Query) code0] [m] =
        .ok [MetaOp.installOp m code0] := rfl
    rw [hr]
    unfold metaCommit
    have ha : admissibleM (genesis : State Formula Query).alloc
        [MetaOp.installOp (Fm := Formula) (Qm := Query) m code0] = true := by
      unfold admissibleM; simpa [MetaOp.mints, genesis] using hfr
    dsimp only
    rw [ha]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hap : applyOps (L5 H (cost5 H)) 1 ⟨(genesis : State Formula Query).F, (genesis : State Formula Query).alloc, [], []⟩
        [MetaOp.installOp m code0] 0 = .ok ⟨[Fact.op m 1 code0], genesisIds ++ [m], [], []⟩ := by
      simp only [applyOps, applyOp, genesis, hfr]
      simp [codeOK, H2, H1, Code.heads, Code.allRefs, Fact.idents, Code.idents, code0, live, refsIn,
        genesisIds, C43.OP]
    rw [hap]
    rfl

theorem instantiate_Kid (H : Str → Str) {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A) :
    ∃ m, instantiate5 (L5 H (cost5 H)) genesis Kid.toTmpl5 A = some ([[m]], σK m) := by
  obtain ⟨m, hm, hok⟩ := kid_mc_ok H _ (hA.1 genesis 1 [MetaOpP.installOp code0])
  refine ⟨m, ?_⟩
  show runScript5 _ A genesis [] [fun _ => .mc 1 [.installOp code0]] = _
  simp only [runScript5, runC5, hok]
  rfl

/-- `τ(step)[θ]` names `code0` at every K-reachable state (Inv-UNIQ, OP permanence). -/
theorem findOp_Kid (H : Str → Str) {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A) {m : Nat}
    (hI : instantiate5 (L5 H (cost5 H)) genesis Kid.toTmpl5 A = some ([[m]], σK m))
    {allowed : State Formula Query → Commit5 Formula Query → Prop} {σ : State Formula Query}
    (hσ : KReach5 (L5 H (cost5 H)) A allowed (σK m) σ) :
    Reachable (L5 H (cost5 H)) σ ∧ findOp σ.F m = some code0 := by
  have h0 : Reachable (L5 H (cost5 H)) (σK m) := runScript5_steps _ _ _ _ _ hI
  have hs := kreach5_steps hσ
  have hr : Reachable (L5 H (cost5 H)) σ := reachable_of_steps5 h0 hs
  refine ⟨hr, (G.findOp_iff (G.inv_uniq hr)).2 ⟨1, steps_perm_op5 hs m 1 code0 (by simp [σK])⟩⟩

theorem sortsMatch_nil {arg : List Val} (h : sortsMatch [] arg = true) : arg = [] := by
  unfold sortsMatch at h
  simpa using h

/-- **`Kid` accommodates `RegF id`: FS-14's complete body (A0–A5, A1(ii); T1/T2 not required,
κ = opaque) for every allocator of FS-0's class, on L₅/E₅, every `H`.** -/
theorem accKFull5_Kid (H : Str → Str) :
    AccKFull5 (L5 H (cost5 H)) (rfL5E H) Formula.up (Adm5 (L5 H (cost5 H))) frozen5 .frozen .opaque .strict
      genesis Kid := by
  intro A hA
  obtain ⟨m, hI⟩ := instantiate_Kid H hA
  have hτ : tau0 [[m]] = m := rfl
  refine ⟨[[m]], σK m, hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd rfl h, fun h => by cases h⟩
  · -- A0
    refine ⟨⟨id, fun a b h => h, fun b => ⟨b, rfl⟩, ?_⟩, fun h hh => by simp [Kid] at hh,
      fun h hh => by simp [Kid] at hh, fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp [Kid]⟩
    show SEq (RegF id).init (SSt.ren id (RegF id).init)
    rw [ren_init]; exact SEq.refl _
  · -- A1 (i), (iii), (iv)
    refine ⟨fun _ _ _ => SEq.refl _, fun π hπ _ _ σ => ?_, fun σ _ e he => by simp [RegF] at he⟩
    show SEq (RegF id).init (SSt.ren π (RegF id).init)
    rw [ren_init]; exact SEq.refl _
  · -- A1 (ii)
    intro σ _
    refine ⟨fun r hr => ?_, fun r hr t ht => ?_, fun I hI => by cases hI⟩
    · have hr' : r ≠ REGR := by simpa [RegF] using hr
      show (if r = REGR then _ else _) = _
      exact ite_eq_right_iff.2 (fun h => absurd h hr')
    · simp only [RegF, List.mem_singleton] at hr
      subst hr
      have ht' : t = [.int 0] := by simpa [Kid, RegF, REGR] using ht
      subst ht'; rfl
  · -- A2
    intro σ hσ κ σ' outs ms _ hrun
    have ⟨_, hfo⟩ := findOp_Kid H hA hI hσ
    refine ⟨fun _ => SEq.refl _, fun o arg hrz => ?_, fun o arg htau => ?_⟩
    · cases κ with
      | mc p ops =>
        change (none : Option (RegOp × List Val)) = some (o, arg) at hrz
        cases hrz
      | inv p o' args w =>
        simp only [Kid, rz0, hτ] at hrz
        split at hrz
        · rename_i ho
          subst ho
          cases hrz
          simp only [runC5, invoke_code0 hfo] at hrun
          by_cases hnil : args = [] ∧ w = []
          · obtain ⟨rfl, rfl⟩ := hnil
            refine ⟨by simp, (RegF id).init, .unit, regOps_init, SEq.refl _, fun _ => ?_⟩
            show OutEq SOut.unit SOut.unit
            rfl
          · simp [hnil] at hrun
        · cases hrz
    · obtain ⟨p, w, rfl⟩ := htau
      cases o
      simp [Kid, rz0, List.map_map, Function.comp_def, AVal.atomOr]
      try rfl
  · -- A3
    intro σ hσ o arg hs ha
    have ⟨_, hfo⟩ := findOp_Kid H hA hI hσ
    have harg := sortsMatch_nil hs
    subst harg
    cases o
    refine ⟨fun _ p _ zf => Or.inl ⟨σ, [], [], ?_⟩, fun ℓ hfail => ?_⟩
    · show invoke _ σ p (tau0 [[m]]) [] [] zf = _
      rw [hτ, invoke_code0 hfo]; simp
    · exfalso
      obtain ⟨-, h⟩ := hfail
      obtain ⟨s', he, -⟩ := h 0 (fun t => by simp [Kid, RegF, REGR])
      cases he
  · -- A4
    intro σ _ q arg _ _
    cases q
    show OutEq (Dec.single.runQ (evalQ H q0 _ _)) _
    rw [evalQ_q0]
    rfl
  · -- A5
    intro σ _ κ σ' outs ms _ _ e he
    simp [RegF] at he

/-- **Non-vacuity of the Th-G operation half on L₅/E₅** (RC-20): `Kid` under `Alloc05`
(θ = [[7]], σ₀ = σK 7, by `rfl`), π = (7 5000): every hypothesis of `thG_op5_full` (hence
`thG_op5_L5E`) is discharged for `step` at σ₀; the invocation of `τ(step)` succeeds there; π moves
σ₀. -/
theorem thG_op_nonvacuous5 :
    instantiate5 (L5 id (cost5 id)) genesis Kid.toTmpl5 (Alloc05 (L5 id (cost5 id))) = some ([[7]], σK 7) ∧
    (∃ s₁ r₁ s₂ r₂, (RegF id).ops .step (Kid.alpha [[7]] (σK 7)) [] (.ok s₁ r₁) ∧
      (RegF id).ops .step (Kid.alpha (thetaRen5 (swap5 7 5000) [[7]])
        ((renL5E (inj_of_linv5 (swap5_inv (a := 7) (b := 5000))) id).st (σK 7))) [] (.ok s₂ r₂) ∧
      SEq s₂ (SSt.ren (swap5 7 5000) s₁) ∧ OutEq r₂ (SOut.ren (swap5 7 5000) r₁)) ∧
    invoke (L5 id (cost5 id)) (σK 7) 1 7 [] [] (fun _ => 0) = .ok (σK 7) [] [] ∧
    (renL5E (inj_of_linv5 (swap5_inv (a := 7) (b := 5000))) id).st (σK 7) ≠ σK 7 := by
  have hrun : instantiate5 (L5 id (cost5 id)) genesis Kid.toTmpl5 (Alloc05 (L5 id (cost5 id))) =
      some ([[7]], σK 7) := by rfl
  refine ⟨hrun, ?_, ?_, by decide⟩
  · have h := thG_op5_full (S := RegF id) id (π := swap5 7 5000) (ρ := swap5 7 5000) swap5_inv swap5_inv
      (accKFull5_Kid id) (adm5_Alloc05 _) hrun .refl
      (fun i hi => swap5_gen i (by simpa [genesis] using hi)) (by decide) ?_ RegOp.step rfl [] rfl rfl
      (by simp) 1 trivial ⟨_, _, regOps_init⟩
    · exact h.2
    · refine ⟨fun c hc θ => ?_, fun θ => rfl, fun θ q => rfl, fun q arg => rfl⟩
      simp only [Kid, List.mem_singleton] at hc
      subst hc; rfl
  · exact invoke_code0 (by decide) [] [] _

/-- **Non-vacuity of Th-NV's hypothesis on L₅/E₅** (RC-19): `RegF id` is accommodated (`Kid`), so
`thnv_core5_L5E`'s conclusion holds for every allocator of FS-0's class: trajectories of every
length exist and the decoded observer answers `id^t(0)`. -/
theorem thnv_nonvacuous5 (H : Str → Str) {A : Alloc5 Formula Query}
    (hA : Adm5 (L5 H (cost5 H)) A) :
    ∃ (K : TmplOp5 Formula Query (RegF id)) (θ : Theta5) (σ₀ : State Formula Query),
      instantiate5 (L5 H (cost5 H)) genesis K.toTmpl5 A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj5 (L5 H (cost5 H)) K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj5 (L5 H (cost5 H)) K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ H (K.Q θ RegOb.get) (progS σ.F (K.VK θ))
          (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI id t))) :=
  thnv_core5_L5E H ⟨Kid, (accKFull5_Kid H).toAccK5⟩ hA

end Quintessence.C5
