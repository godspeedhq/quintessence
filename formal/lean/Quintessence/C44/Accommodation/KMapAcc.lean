import Quintessence.C44.Accommodation.KMapInv
import Quintessence.C43.Phase2.FrozenLit

/-!
# MC-T12′ `acc_kv_kmap`: `S_KV` is accommodated by `K_map` on Model-C4.4 (F-013)

Status: **Machine-checked.**

`acc_kv_kmap : Acc mrunR .frozen .strict .strict genesis SKV`, i.e.
`A^{frozen, strictly-transparent, strict}(F₄.₄, M, σ_g, S_KV)` via the template
`KMap` (§3.6 `K_map`), with every clause: the script succeeds, A0(ii)–(v), A1(i)–(iv),
A2, A3(a)–(c), A4, A5, T1, T2 (`T_KV`, transition form, obligation proved for all
finite fact sets), `V_K = V_S`, and the label maps are disjoint. It holds **for every
admissible allocator** (`∀ A, AdmAlloc A → …`).

**Allocators (R6 S10).** The conditions are first proved over the choice-free
relations: reach = `C44.Steps σ₀` (every admitted commit, any principal, any
admissible choice) and commit relation `AdmC` (`a2_core`, `a5_core`, `a1_core`,
`a3_core`, `a4_core`). Hence they hold for runs of **any** allocator:

* state-based (`Framework.Allocator`, as in `Acc`): `acc_kv_kmap`;
* history-based (FS-0: "any function from (history, commit, k)"):
  `HAllocator`, `KReachH`, `AccH`, and `acc_kv_kmap_hist`.

The general implication "∀A over state-based allocators ⇒ ∀A over history-based
ones" (`acc_alloc_history`) is **not** proved for an arbitrary template; for
`K_map` it is not needed (both are proved directly).
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.Acc

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## The template -/

/-- Script slot names (E-Slot): `Map = ⟨1,1⟩`, `put = ⟨1,2⟩`, `remove = ⟨1,3⟩`,
`T_KV = ⟨1,4⟩`. They are disjoint from the batch slot `1000` used inside the codes
(R6 S18) and from every literal of the script (`SELF`). -/
def SM : Nat := 2000
def SPUT : Nat := 2001
def SREM : Nat := 2002
def STKV : Nat := 2003
def kslots : List (Nat × Nat × Nat) := [(SM, 0, 0), (SPUT, 0, 1), (SREM, 0, 2), (STKV, 0, 3)]

def kTau : KVOp → Nat
  | .put => SPUT
  | .remove => SREM

def kQ : KVOb → Query
  | .get => qGetM SM
  | .keys => qKeysM SM

def kRz (θ : Theta) (σ : St) : Commit → Option (KVOp × List Val)
  | .inv _ o args _ => if o = instS kslots θ SPUT then some (.put, args)
      else if o = instS kslots θ SREM then some (.remove, args) else none
  | .mc .. => none

def kLam : KVOp → Nat → Res Formula Query → Prop
  | .remove, 0, r => r = .fail KMapRun.absentL
  | _, _, _ => False

/-- **§3.6 `K_map`.** -/
def KMap : Tmpl SKV where
  pK := pK
  script := [.mc pK KMapRun.script]
  slots := kslots
  VK := [SM]
  tau := kTau
  inp := fun _ a => a
  inpQ := fun _ a => a
  rz := kRz
  WK := fun _ _ _ _ => []
  Q := kQ
  decQ := fun _ => .proj 0
  decO := fun _ => .unit
  alpha := fun θ σ r => if r = MAPR then rows σ.F (instS kslots θ SM) else []
  lam := kLam
  LamW := fun r => r = .malformed
  eta := fun _ => SM
  entCol := none

def thK (m o1 o2 c : Nat) : Theta := [[some m, some o1, some o2, some c]]

theorem inst_SM (m o1 o2 c : Nat) : KMap.inst (thK m o1 o2 c) SM = m := rfl
theorem inst_SPUT (m o1 o2 c : Nat) : KMap.inst (thK m o1 o2 c) SPUT = o1 := rfl
theorem inst_SREM (m o1 o2 c : Nat) : KMap.inst (thK m o1 o2 c) SREM = o2 := rfl
theorem VK_eq (m o1 o2 c : Nat) : KMap.VKθ (thK m o1 o2 c) = [m] := rfl
theorem VS_eq (m o1 o2 c : Nat) : KMap.VS (thK m o1 o2 c) = [m] := rfl

theorem alpha_eq (m o1 o2 c : Nat) (σ : St) (r : Nat) :
    KMap.alpha (thK m o1 o2 c) σ r = if r = MAPR then rows σ.F m else [] := rfl

/-! ## The script, for every admissible allocator -/

theorem slots_ok : slotsOK kslots [] (SCommit.idents (.mc pK KMapRun.script)) = true := by decide

theorem script_ren : SCommit.ren (instS kslots []) (.mc pK KMapRun.script) = .mc pK KMapRun.script := rfl

theorem instantiate_KMap {A : Allocator} (hA : AdmAlloc A) :
    ∃ m o1 o2 c, Gd m o1 o2 c ∧ metaCommitR genesis pK KMapRun.script [m, o1, o2, c] = .ok (σ0 m o1 o2 c) [m, o1, o2, c] ∧
      instantiate mrunR genesis KMap A = some (thK m o1 o2 c, σ0 m o1 o2 c) := by
  obtain ⟨m, o1, o2, c, hM, g1, g2, g3, g4, hd, hrun⟩ := script_run (hA.1 genesis pK KMapRun.script)
  refine ⟨m, o1, o2, c, ⟨⟨g1, g2, g3, g4⟩, hd⟩, hM ▸ hrun, ?_⟩
  unfold instantiate
  simp only [KMap, runScript, slots_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, script_ren]
  show (match mrunR genesis pK KMapRun.script (A.mc genesis pK KMapRun.script) with
    | .ok σ' M => runScript mrunR A kslots σ' ([] ++ [M.map some]) []
    | _ => none) = _
  unfold mrunR
  rw [hrun, hM]
  rfl

/-! ## Choice-free admitted commits -/

/-- An admitted commit with **some** admissible choice (FS-2.8). -/
def AdmC (σ : St) : Commit → St → Outs → Prop
  | .inv p o args w, σ', outs => ∃ zf Z, invoke L0 σ p o args w zf = .ok σ' Z outs
  | .mc p ops, σ', outs => (∃ M, metaCommitR σ p ops M = .ok σ' M) ∧ outs = []

theorem admC_of_runC {A : Allocator} {σ σ' : St} {κ : Commit} {outs : Outs}
    (h : runC mrunR A σ κ = some (σ', outs)) : AdmC σ κ σ' outs := by
  cases κ with
  | inv p o args w =>
    simp only [runC] at h
    split at h
    · rename_i σ1 Z outs1 hI
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, Z, hI⟩
    · cases h
  | mc p ops =>
    simp only [runC] at h
    split at h
    · rename_i σ1 M1 hM
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, _, _, hM', _⟩ := metaCommitR_ok hM
      subst hM'
      exact ⟨⟨_, hM⟩, rfl⟩
    · cases h

theorem step_of_admC {σ σ' : St} {κ : Commit} {outs : Outs} (h : AdmC σ κ σ' outs) : Step σ σ' := by
  cases κ with
  | inv p o args w => obtain ⟨zf, Z, h⟩ := h; exact .inv p o args w zf Z outs h
  | mc p ops => obtain ⟨⟨M, h⟩, _⟩ := h; exact .mc p ops M h

theorem steps_of_kreach {A : Allocator} {τ : Mode} {p : Nat} {VK : List Nat} {σ₀ σ : St}
    (h : KReach mrunR A τ p VK σ₀ σ) : Steps σ₀ σ := by
  induction h with
  | refl => exact .refl _
  | step _ _ hr ih => exact .tail ih (step_of_admC (admC_of_runC hr))

/-! ## The conditions, over the choice-free relations -/

theorem rows_setEq {F F' : List FactL} {h : Nat} (he : ∀ t, Fact.user h t ∈ F' ↔ Fact.user h t ∈ F) :
    SetEq (rows F' h) (rows F h) := fun t => by rw [mem_rows, mem_rows]; exact he t



theorem args2 {arg : List Val} (h : sortsMatch [.str, .str] arg = true) : ∃ k v : Str, arg = [.str k, .str v] := by
  obtain ⟨a, b, rfl⟩ := kvArgs2 h
  simp [sortsMatch] at h
  obtain ⟨k, rfl⟩ := srt_str h.1
  obtain ⟨v, rfl⟩ := srt_str h.2
  exact ⟨k, v, rfl⟩

theorem args1 {arg : List Val} (h : sortsMatch [.str] arg = true) : ∃ k : Str, arg = [.str k] := by
  obtain ⟨a, rfl⟩ := kvArgs1 h
  simp [sortsMatch] at h
  obtain ⟨k, rfl⟩ := srt_str h
  exact ⟨k, rfl⟩

section Core
variable {m o1 o2 c : Nat} (hg : Gd m o1 o2 c) (hr0 : Reachable (σ0 m o1 o2 c))
include hg hr0

/-- the reach predicate: every state reachable from `σ₀` by admitted commits -/
abbrev R0 (m o1 o2 c : Nat) : St → Prop := fun σ => Steps (σ0 m o1 o2 c) σ

/-- **A2** for every admitted commit (any principal, any choice). -/
theorem a2_core : ∀ σ, R0 m o1 o2 c σ → ∀ κ σ' outs, AdmC σ κ σ' outs →
    (KMap.rz (thK m o1 o2 c) σ κ = none → SEq (KMap.alpha (thK m o1 o2 c) σ') (KMap.alpha (thK m o1 o2 c) σ)) ∧
    (∀ o arg, KMap.rz (thK m o1 o2 c) σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, SKV.ops o (KMap.alpha (thK m o1 o2 c) σ) arg (.ok s' ret) ∧ SEq s' (KMap.alpha (thK m o1 o2 c) σ') ∧
        (KMap.IsTau (thK m o1 o2 c) κ o arg → OutEq ((KMap.decO o).runO outs) ret)) ∧
    (∀ o arg, KMap.IsTau (thK m o1 o2 c) κ o arg → KMap.rz (thK m o1 o2 c) σ κ = some (o, arg)) := by
  intro σ hs κ σ' outs hκ
  obtain ⟨_, hK, _, hso⟩ := kinv hr0 hs
  have h12 : o1 ≠ o2 := hg.2.2.2.2.1
  cases κ with
  | mc p ops =>
    obtain ⟨⟨M, h⟩, _⟩ := hκ
    refine ⟨fun _ r => ?_, fun o arg h => (by cases h), fun o arg ⟨_, _, h⟩ => (by cases h)⟩
    simp only [alpha_eq]
    split
    · exact rows_setEq (meta_rows h m)
    · exact SetEq.refl _
  | inv p o args w =>
    obtain ⟨zf, Z, h⟩ := hκ
    rcases inv_effect hK hso h12 h with ⟨ho, k, v, rfl, rfl, rfl, rfl⟩ | ⟨ho, k, rfl, rfl, hp, rfl, rfl⟩ |
      ⟨n1, n2, he⟩
    · rw [ho]
      have hrz : KMap.rz (thK m o1 o2 c) σ (.inv p o1 [.str k, .str v] []) = some (.put, [.str k, .str v]) := by
        simp only [KMap, kRz]
        simp only [show instS kslots (thK m o1 o2 c) SPUT = o1 from rfl, ↓reduceIte]
        rfl
      refine ⟨fun h => (by rw [hrz] at h; cases h), fun o arg h => ?_, fun o arg ⟨p', w', h⟩ => ?_⟩
      · rw [hrz] at h; cases h
        refine ⟨(by simp [argIds, Val.ident?]), _, .unit, ⟨.str k, .str v, rfl, _, rfl, fun t => ?_, fun r hr => ?_⟩,
          SEq.refl _, fun _ => rfl⟩
        · simp only [alpha_eq, MAPR, ↓reduceIte]
          exact rows_put hK k v zf t
        · simp only [alpha_eq, hr, ↓reduceIte]; exact SetEq.refl _
      · cases o with
        | put => simp only [KMap, kTau, Commit.inv.injEq] at h; obtain ⟨_, _, rfl, _⟩ := h; exact hrz
        | remove =>
          simp only [KMap, kTau, Commit.inv.injEq, inst_SREM] at h
          exact absurd h.2.1 h12
    · rw [ho]
      have hrz : KMap.rz (thK m o1 o2 c) σ (.inv p o2 [.str k] []) = some (.remove, [.str k]) := by
        simp only [KMap, kRz]
        simp only [show instS kslots (thK m o1 o2 c) SPUT = o1 from rfl,
          show instS kslots (thK m o1 o2 c) SREM = o2 from rfl, Ne.symm h12, ↓reduceIte]
        rfl
      refine ⟨fun h => (by rw [hrz] at h; cases h), fun o arg h => ?_, fun o arg ⟨p', w', h⟩ => ?_⟩
      · rw [hrz] at h; cases h
        refine ⟨(by simp [argIds, Val.ident?]), _, .unit, ⟨.str k, rfl, Or.inr ⟨?_, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
          SEq.refl _, fun _ => rfl⟩
        · simpa [alpha_eq, MAPR] using hp
        · simp only [alpha_eq, MAPR, ↓reduceIte]
          exact rows_remove hK k zf t
        · simp only [alpha_eq, hr, ↓reduceIte]; exact SetEq.refl _
      · cases o with
        | remove => simp only [KMap, kTau, Commit.inv.injEq] at h; obtain ⟨_, _, rfl, _⟩ := h; exact hrz
        | put =>
          simp only [KMap, kTau, Commit.inv.injEq, inst_SPUT] at h
          exact absurd h.2.1.symm h12
    · have hrz : KMap.rz (thK m o1 o2 c) σ (.inv p o args w) = none := by
        simp only [KMap, kRz]
        simp only [show instS kslots (thK m o1 o2 c) SPUT = o1 from rfl,
          show instS kslots (thK m o1 o2 c) SREM = o2 from rfl, n1, n2, ↓reduceIte]
        rfl
      refine ⟨fun _ r => ?_, fun o arg h => (by rw [hrz] at h; cases h), fun o' arg ⟨p', w', h⟩ => ?_⟩
      · simp only [alpha_eq]
        split
        · exact rows_setEq he
        · exact SetEq.refl _
      · cases o' with
        | put => simp only [KMap, kTau, Commit.inv.injEq, inst_SPUT] at h; exact absurd h.2.1 n1
        | remove => simp only [KMap, kTau, Commit.inv.injEq, inst_SREM] at h; exact absurd h.2.1 n2

variable {reach : St → Prop} (hR : ∀ σ, reach σ → R0 m o1 o2 c σ)
include hR

/-- **A3** (a)–(c), for every principal and every allocator choice. -/
theorem a3_core : A3 KMap (thK m o1 o2 c) .strict reach := by
  intro σ hs o arg hsort hids
  obtain ⟨_, hK, _, _⟩ := kinv hr0 (hR σ hs)
  obtain ⟨F, alloc⟩ := σ
  cases o with
  | put =>
    obtain ⟨k, v, rfl⟩ := args2 hsort
    refine ⟨fun _ p _ zf => Or.inl ⟨_, _, _, invoke_put p k v zf F hK alloc⟩, fun ℓ h => ?_⟩
    obtain ⟨_, _, _, _, h, _⟩ := h; cases h
  | remove =>
    obtain ⟨k, rfl⟩ := args1 hsort
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ h => ?_⟩
    · obtain ⟨k', hk, h⟩ := hok
      simp only [List.cons.injEq, and_true] at hk; subst hk
      rcases h with ⟨_, h⟩ | ⟨⟨x, hx⟩, _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_remove_present p k zf F hK alloc ⟨x, by simpa [alpha_eq, MAPR] using hx⟩⟩
    · obtain ⟨k', hk, h⟩ := h
      simp only [List.cons.injEq, and_true] at hk; subst hk
      rcases h with ⟨habs, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have habs' : ¬ ∃ x, [Val.str k, x] ∈ rows F m := by simpa [alpha_eq, MAPR] using habs
        have hf : ∀ p zf, invoke L0 ⟨F, alloc⟩ p o2 [.str k] [] zf = .fail KMapRun.absentL :=
          fun p zf => invoke_remove_absent p k zf F hK alloc habs'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons e w =>
          refine Or.inr (Or.inr ?_)
          apply invoke_malformed hK.op2
          cases e' : wellShaped (codeRemoveM m) [.str k] (e :: w)
          · rfl
          · have := (shape_remove e').2; cases this
      · cases h

/-- **A4** (`get`, `keys`). -/
theorem a4_core : A4 KMap (thK m o1 o2 c) reach := by
  intro σ hs q arg hsort hids
  obtain ⟨_, hK, _, _⟩ := kinv hr0 (hR σ hs)
  cases q with
  | get =>
    obtain ⟨k, rfl⟩ := args1 hsort
    rw [show Query.ren (KMap.inst (thK m o1 o2 c)) (KMap.Q .get) = qGetM m from rfl, VK_eq]
    rw [show ∀ R, (KMap.decQ KVOb.get).runQ R = .set (dedup (R.map fun t => [t.getD 0 .bot])) from fun _ => rfl]
    rw [show SKV.obs .get (KMap.alpha (thK m o1 o2 c) σ) [.str k] = .set (kvGet (.str k) (rows σ.F m)) from rfl]
    rw [show KMap.inpQ .get [.str k] = [.str k] from rfl]
    show SetEq _ _
    intro x
    rw [mem_dedup, List.mem_map, kvGet, mem_dedup, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨v, _, hm, rfl, _⟩ := mem_qGet.1 ht
      refine ⟨[.str k, v], by simpa [progS, obsParams] using hm, ?_⟩
      simp
    · rintro ⟨t, ht, he⟩
      obtain ⟨a, b, rfl⟩ := hK.typed t ht
      simp only at he
      split at he
      · rename_i hak
        cases he
        refine ⟨[.str b], mem_qGet.2 ⟨.str b, rfl, ?_, rfl, by simp [obsParams]⟩, rfl⟩
        rw [hak] at ht
        simpa [progS, obsParams] using ht
      · cases he
  | keys =>
    have harg : arg = [] := by
      cases arg with
      | nil => rfl
      | cons a l => simp [SKV, sortsMatch] at hsort
    subst harg
    rw [show Query.ren (KMap.inst (thK m o1 o2 c)) (KMap.Q .keys) = qKeysM m from rfl, VK_eq]
    rw [show ∀ R, (KMap.decQ KVOb.keys).runQ R = .set (dedup (R.map fun t => [t.getD 0 .bot])) from fun _ => rfl]
    rw [show SKV.obs .keys (KMap.alpha (thK m o1 o2 c) σ) [] = .set (kvKeys (rows σ.F m)) from rfl]
    rw [show KMap.inpQ .keys [] = [] from rfl]
    show SetEq _ _
    intro x
    rw [mem_dedup, List.mem_map, kvKeys, mem_dedup, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, b, _, _, hm, rfl⟩ := mem_qKeys.1 ht
      exact ⟨[a, b], by simpa [progS] using hm, rfl⟩
    · rintro ⟨t, ht, he⟩
      obtain ⟨a, b, rfl⟩ := hK.typed t ht
      simp only [Option.some.injEq] at he; subst he
      exact ⟨[.str a], mem_qKeys.2 ⟨.str a, .str b, rfl, rfl, by simpa [progS] using ht, rfl⟩, rfl⟩

/-- **A1** (i)–(iv). -/
theorem a1_core : A1 KMap (thK m o1 o2 c) genesis reach where
  local_ := by
    intro σ σ' h r
    simp only [alpha_eq]
    split
    · exact h m (by simp [VK_eq])
    · exact SetEq.refl _
  defined := by
    intro σ hs
    have hf := func_inv hg hr0 (hR σ hs)
    obtain ⟨_, hK, _, _⟩ := kinv hr0 (hR σ hs)
    refine ⟨fun r hr => ?_, fun r hr t ht => ?_, fun I hI => ?_⟩
    · have : r ≠ MAPR := by simpa [SKV] using hr
      simp [alpha_eq, this]
    · have hr' : r = MAPR := by simpa [SKV] using hr
      subst hr'
      simp only [alpha_eq, ↓reduceIte] at ht
      obtain ⟨a, b, rfl⟩ := hK.typed t ht
      rfl
    · have hI' : I = invKV := by simpa [SKV] using hI
      subst hI'
      exact eval_invKV_of (h := MAPR) (fun a b b' h1 h2 => hf a b b' h1 h2)
  equiv := by
    intro π hP hfix σ r
    show SetEq (if r = MAPR then rows (σ.F.map (Fact.ren π)) (π m) else [])
      (renLL π (if r = MAPR then rows σ.F m else []))
    split
    · rw [rows_ren hP.1]; exact SetEq.refl _
    · exact SetEq.refl _
  ents := by
    intro σ _ e he
    simp [SKV] at he

/-- **T1** (head map `η(Map) = Map`; no entity column). -/
theorem t1_core : T1 KMap (thK m o1 o2 c) reach where
  inj := by rw [VS_eq]; simp
  sub := by rw [VS_eq, VK_eq]; intro h hh; exact hh
  rel := by
    intro σ _ r hr
    have hr' : r = MAPR := by simpa [SKV] using hr
    subst hr'
    show SetEq (if MAPR = MAPR then rows σ.F m else []) (rows σ.F m)
    simp only [↓reduceIte]; exact SetEq.refl _
  ent := by intro E j h; cases h
  entNeeded := by
    rintro ⟨r, hr, hs⟩
    have hr' : r = MAPR := by simpa [SKV] using hr
    subst hr'
    simp [SKV, MAPR] at hs

end Core

/-! ## A0, A5, T2, labels -/

theorem a0_kmap {m o1 o2 c : Nat} (hg : Gd m o1 o2 c) :
    A0 KMap (thK m o1 o2 c) genesis (σ0 m o1 o2 c) .frozen .strict where
  init := by
    refine ⟨id, ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩, fun r => ?_⟩
    show SetEq (if r = MAPR then rows (FK m o1 o2 c) m else []) (renLL id [])
    split <;> exact SetEq.refl _
  vk := by
    intro h hh
    rw [VK_eq] at hh
    simp only [List.mem_singleton] at hh; subst hh
    obtain ⟨⟨g1, _, _, _⟩, _⟩ := hg
    refine ⟨⟨[.str, .str], by simp [σ0, FK, KMap]⟩, by simp [σ0], ?_⟩
    simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]
    omega
  seals := by
    intro h hh o ho
    rw [VK_eq] at hh
    simp only [List.mem_singleton] at hh; subst hh
    obtain ⟨⟨g1, g2, g3, _⟩, hd⟩ := hg
    simp [σ0, FK] at ho
    rcases ho with rfl | rfl
    · refine ⟨?_, pK, codePutM h, by simp [σ0, FK]⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
    · refine ⟨?_, pK, codeRemoveM h, by simp [σ0, FK]⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
  strictG := by
    intro _ g a b H k b0 b1 rev hm
    simp [σ0, FK] at hm

theorem a5_kmap {m o1 o2 c : Nat} {A : Allocator} {reach : St → Prop} :
    A5 KMap (thK m o1 o2 c) mrunR A .frozen reach := by
  intro σ _ κ σ' outs _ _ e he
  simp [SKV] at he

theorem rows_dp {F F' : List FactL} {h : Nat} {t : List Val} :
    t ∈ rows (F'.filter (fun f => decide (f ∉ F))) h ↔ t ∈ rows F' h ∧ t ∉ rows F h := by
  rw [mem_rows, mem_rows, mem_rows, List.mem_filter, decide_eq_true_eq]

/-- **T2** for `Inv_KV`, by `T_KV` (transition form; the obligation is proved for all
finite fact sets `F`, `F′`, every principal and every `invoked`). -/
theorem t2_kmap {m o1 o2 c : Nat} : T2 KMap (thK m o1 o2 c) (σ0 m o1 o2 c) := by
  intro I hI
  have hI' : I = invKV := by simpa [SKV] using hI
  subst hI'
  have hren : Formula.ren (KMap.etaF (thK m o1 o2 c)) invKV = invKVh m := rfl
  refine ⟨c, TKVM m, by simp [σ0, FK, KMap], ?_, ?_, Or.inr ?_⟩
  · intro h hh; rw [VK_eq]; simpa [TKVM, scope, L0, Formula.refs, Ref.head] using hh
  · intro h hh; rw [hren] at hh; simpa [TKVM, invKVh, scope, L0, Formula.refs, Ref.head] using hh
  · intro F F' p o hF hT
    rw [hren] at hF ⊢
    unfold holdsPlain at hF ⊢
    apply eval_invKV_of'
    intro a b b' ha hb hb' h1 h2
    simp only [plainS] at h1 h2
    have hF' : ∀ {x y : Val}, x.srt? = some .str → y.srt? = some .str → [a, x] ∈ rows F m → [a, y] ∈ rows F m → x = y :=
      fun hx hy hx' hy' => eval_invKV_imp hF ha hx hy (by simpa [plainS] using hx') (by simpa [plainS] using hy')
    by_cases d1 : [a, b] ∈ rows F m
    · by_cases d2 : [a, b'] ∈ rows F m
      · exact hF' hb hb' d1 d2
      · exact (eval_TKV_imp hT ha hb' hb (by simpa [conS] using rows_dp.2 ⟨h2, d2⟩) (by simpa [conS] using h1)).symm
    · exact eval_TKV_imp hT ha hb hb' (by simpa [conS] using rows_dp.2 ⟨h1, d1⟩) (by simpa [conS] using h2)

theorem lam_kmap : KMap.lamDisjoint := by
  refine ⟨fun o ℓ ℓ' r hne h1 h2 => ?_, fun o ℓ r hw hl => ?_⟩
  · cases o <;> cases ℓ <;> cases ℓ' <;> simp_all [KMap, kLam]
  · cases o <;> cases ℓ <;> simp_all [KMap, kLam]

theorem strict_kmap {m o1 o2 c : Nat} : SetEq (KMap.VKθ (thK m o1 o2 c)) (KMap.VS (thK m o1 o2 c)) := by
  rw [VK_eq, VS_eq]; exact SetEq.refl _

/-! ## MC-T12′ -/

/-- **MC-T12′ (`acc_kv_kmap`)**: `A^{frozen, strictly-transparent, strict}(F₄.₄, M, σ_g, S_KV)`
via `K_map`, on Model-C4.4 (`mrunR` = `metaCommitR`), for every admissible allocator. -/
theorem acc_kv_kmap : Acc mrunR .frozen .strict .strict genesis SKV := by
  refine ⟨KMap, fun A hA => ?_⟩
  obtain ⟨m, o1, o2, c, hg, hrun, hI⟩ := instantiate_KMap hA
  have hr0 : Reachable (σ0 m o1 o2 c) := Steps.single (.mc pK _ _ hrun)
  have hsub : ∀ σ, KReach mrunR A .frozen KMap.pK (KMap.VKθ (thK m o1 o2 c)) (σ0 m o1 o2 c) σ →
      R0 m o1 o2 c σ := fun σ h => steps_of_kreach h
  refine ⟨thK m o1 o2 c, σ0 m o1 o2 c, hI, a0_kmap hg, a1_core hg hr0 hsub, ?_, a3_core hg hr0 hsub,
    a4_core hg hr0 hsub, a5_kmap, fun _ => ⟨t1_core hg hr0 hsub, t2_kmap⟩, fun _ => strict_kmap, lam_kmap⟩
  intro σ hσ κ σ' outs _ hrun'
  exact a2_core hg hr0 σ (hsub σ hσ) κ σ' outs (admC_of_runC hrun')

end Quintessence.C44.Acc
