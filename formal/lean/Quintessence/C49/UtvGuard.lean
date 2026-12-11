import Quintessence.C47.Block.ThNV
import Quintessence.C47.Block.Frozen
import Quintessence.C49.LamLabels

/-!
# MC-T11 under ν = up-to-veto: `utv_sigma0_no_granted_guard` (X7; C-4.9 obligation 6)

Status: **Machine-checked.**

F-019 reduced MC-T11 for ν = up-to-veto to `NoGrantedGuard (V_K[θ]) σ₀(A)`: no guard
installed under a grant whose `H` meets `V_K[θ]` exists right after the script. F-019 listed
three ingredients. What the proof here actually uses:

1. **a guard's `q` is its installer, and a new grant's grantor is the committer and differs
   from the grantee** — proved as a *step-tracking* fact (`applyOp_tr`, `metaCommitR5_tr`,
   `invoke_tr`, `runScript_tr`): along any run by one principal `p`, every new `GUARD` has
   `q = p`, and every new `GRANT(g, a, b, …)` has `a = p`, `b ≠ p`, `g` fresh. (MO5 inserts
   `GUARD(c, p, g, …)`; MO7 checks `b ≠ p` and mints `g`.) "The grantor owns `H`" is **not
   needed**.
2. **Inv-CONSENT** (`Good.consent`, already a Model-C4.5 invariant): a guard under `g ≠ self`
   has `GRANT(g, a, q, H, …)` with grantee `q`; with Inv-UNIQ the grant is the one named.
3. **the template side condition: every script commit is by `p_K`** (`ScriptByOwner`;
   FS-11.1 says so, `Tmpl` did not enforce it).

Plus one hypothesis the reduction had left implicit: **Γ is reachable** (`Good` at Γ: the
grant/guard facts already in Γ mention only allocated Idents, and V_K is minted fresh by A0).

* `utv_sigma0_no_granted_guard` — for every template with `ScriptByOwner`, every reachable Γ,
  every admissible allocator and every A0-conforming instantiation, `NoGrantedGuard` holds at
  `σ₀(A)`. **Proved.**
* `thnv_regFI_utv_owner` — **MC-T11(ii) for every ν**, every reachable Γ, every τ, κ, on the
  relation `AccRO` (`AccR` whose witness template has `ScriptByOwner`): trajectories of every
  length exist, and the decoding conclusion holds.
* Necessity of the side conditions (counterexamples to the *lemma* without them, in `Cex`):
  - `Cex.foreign_script_guard`: a script `[p_K registers V and grants it to 3;
    3 installs a guard under that grant]` — two commits, the second not by `p_K` — runs on
    Model-C4.5 from `σ_g`, satisfies A0's (iii) for `V_K = [V]`, and leaves a granted guard
    over `V_K`: `¬ NoGrantedGuard`. So `ScriptByOwner` cannot be dropped.
  - Γ unreachable: an ill-formed Γ may already carry a granted guard whose grant names an
    unallocated Ident that the allocator then mints for `V_K` (not mechanised; `Good` at Γ
    excludes it via `liveA`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C49

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C47.Block (NoGrantedGuard thnv_traj_exists_utv thnv_trajR RegFI acc_inv_weaken
  instantiate5_steps reachable_of_steps)
open Quintessence.C45 (AccR mrun5 metaCommitR5 metaCommitR5_ok_iff)

/-! ## Step tracking -/

/-- What a fact new in a commit by `p` (minting fresh w.r.t. `al`) satisfies. -/
def NewOK (p : Nat) (al : List Nat) : FactL → Prop
  | .guard _ q _ _ => q = p
  | .grant g a b _ _ _ _ _ => a = p ∧ b ≠ p ∧ g ∉ al
  | _ => True

/-- `σ'` arises from `σ` by commits of `p` only (as far as grants and guards are concerned). -/
def Tr (p : Nat) (F : List FactL) (al : List Nat) (F' : List FactL) (al' : List Nat) : Prop :=
  (∀ x ∈ al, x ∈ al') ∧ ∀ f ∈ F', f ∈ F ∨ NewOK p al f

theorem NewOK.mono {p : Nat} {al al' : List Nat} (h : ∀ x ∈ al, x ∈ al') {f : FactL} (hf : NewOK p al' f) :
    NewOK p al f := by
  cases f <;> simp only [NewOK] at hf ⊢ <;> try trivial
  · exact ⟨hf.1, hf.2.1, fun hg => hf.2.2 (h _ hg)⟩

theorem Tr.refl (p : Nat) (F : List FactL) (al : List Nat) : Tr p F al F al :=
  ⟨fun _ h => h, fun f h => Or.inl h⟩

theorem Tr.trans {p : Nat} {F1 F2 F3 : List FactL} {a1 a2 a3 : List Nat}
    (h1 : Tr p F1 a1 F2 a2) (h2 : Tr p F2 a2 F3 a3) : Tr p F1 a1 F3 a3 := by
  refine ⟨fun x hx => h2.1 x (h1.1 x hx), fun f hf => ?_⟩
  rcases h2.2 f hf with h | h
  · exact h1.2 f h
  · exact Or.inr (NewOK.mono h1.1 h)

theorem applyOp_tr {p : Nat} {ws ws' : WS Formula Query} {op : MetaOp Formula Query}
    (h : applyOp L0 p ws op = some ws') : Tr p ws.F ws.alloc ws'.F ws'.alloc := by
  refine ⟨fun x hx => by rw [applyOp_alloc h]; exact List.mem_append_left _ hx, fun f hf => ?_⟩
  rcases applyOp_new h f hf with h1 | h1
  · exact Or.inl h1
  · right
    cases op with
    | register rs sorts mode =>
      simp only [opFacts, List.mem_map] at h1
      obtain ⟨e, _, rfl⟩ := h1; trivial
    | installOp o code => simp only [opFacts, List.mem_singleton] at h1; subst h1; trivial
    | «seal» r o => simp only [opFacts, List.mem_singleton] at h1; subst h1; trivial
    | installGuard c code g => simp only [opFacts, List.mem_singleton] at h1; subst h1; rfl
    | grant g b H kind b0 b1 rev =>
      simp only [opFacts, List.mem_singleton] at h1; subst h1
      simp only [applyOp] at h
      split at h
      · rename_i hc
        simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil] at hc
        exact ⟨rfl, hc.1.1.1.1.2, by simpa using hc.1.1.1.1.1.2⟩
      · cases h
    | name s r => simp only [opFacts, List.mem_singleton] at h1; subst h1; trivial
    | «unseal» r o => simp [opFacts] at h1
    | removeGuard c => simp [opFacts] at h1
    | revoke g => simp [opFacts] at h1
    | unname s => simp [opFacts] at h1

theorem applyOps_tr {p : Nat} :
    ∀ (ops : List (MetaOp Formula Query)) (ws ws' : WS Formula Query) (i : Nat),
      applyOps L0 p ws ops i = .ok ws' → Tr p ws.F ws.alloc ws'.F ws'.alloc
  | [], ws, ws', i, h => by
    simp only [applyOps, Except.ok.injEq] at h; subst h; exact Tr.refl _ _ _
  | op :: ops, ws, ws', i, h => by
    simp only [applyOps] at h
    split at h
    · rename_i ws1 h1
      exact Tr.trans (applyOp_tr h1) (applyOps_tr ops ws1 ws' (i + 1) h)
    · cases h

theorem metaCommitR5_tr {σ σ' : St} {p : Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitR5 σ p ops M = .ok σ' M') : Tr p σ.F σ.alloc σ'.F σ'.alloc := by
  obtain ⟨ops', _, hmc, _, _⟩ := metaCommitR_ok (metaCommitR5_ok_iff.1 h)
  obtain ⟨ws, hap, rfl, _, _, _⟩ := metaCommit_ok hmc
  exact applyOps_tr ops' _ ws 0 hap

/-- An admitted invocation (by anyone) adds only user facts and grows `Alloc`. -/
theorem invoke_tr {σ σ' : St} {p' o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : invoke L0 σ p' o args w zf = .ok σ' Z outs) (p : Nat) : Tr p σ.F σ.alloc σ'.F σ'.alloc := by
  obtain ⟨code, del, ins, hok⟩ := invoke_ok h
  refine ⟨fun x hx => by rw [hok.halloc]; exact List.mem_append_left _ hx, fun f hf => ?_⟩
  cases hu : f.isUser
  · exact Or.inl (((Quintessence.C45.inv_meta.2.2 σ σ' p' o args w zf Z outs h) f hu).1 hf)
  · right; cases f <;> simp [Fact.isUser] at hu <;> trivial

/-- Principal of a script commit. -/
def _root_.Quintessence.C43.P2.SCommit.prin : SCommit → Nat
  | .mc p _ => p
  | .inv p .. => p

theorem _root_.Quintessence.C43.P2.SCommit.prin_ren (π : Nat → Nat) (c : SCommit) : (SCommit.ren π c).prin = c.prin := by
  cases c <;> rfl

/-- **FS-11.1 side condition**: every script commit is by `p_K`. -/
def ScriptByOwner {S : P2.Spec} (K : Tmpl S) : Prop := ∀ c ∈ K.script, c.prin = K.pK

theorem runScript_tr {A : Allocator} {slots : List (Nat × Nat × Nat)} {p : Nat} :
    ∀ (cs : List SCommit) (σ : St) (θ θ' : Theta) (σ' : St), (∀ c ∈ cs, c.prin = p) →
      runScript mrun5 A slots σ θ cs = some (θ', σ') → Tr p σ.F σ.alloc σ'.F σ'.alloc := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θ' σ' _ h
    simp only [runScript, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact Tr.refl _ _ _
  | cons c cs ih =>
    intro σ θ θ' σ' hp h
    have hc : (SCommit.ren (instS slots θ) c).prin = p := by rw [SCommit.prin_ren]; exact hp c (by simp)
    have hcs : ∀ c ∈ cs, c.prin = p := fun c' hc' => hp c' (by simp [hc'])
    simp only [runScript] at h
    split at h
    · cases h
    split at h
    · rename_i p' ops heq
      rw [heq] at hc; simp only [SCommit.prin] at hc; subst hc
      split at h
      · rename_i σ1 M1 hM
        exact Tr.trans (metaCommitR5_tr hM) (ih _ _ _ _ hcs h)
      · cases h
    · rename_i p' o args w heq
      split at h
      · rename_i σ1 Z outs hI
        exact Tr.trans (invoke_tr hI p) (ih _ _ _ _ hcs h)
      · cases h

/-! ## X7 -/

/-- **`utv_sigma0_no_granted_guard`** (X7, [IA] → [MC]). For a template whose script
commits are all by `p_K`, from a reachable Γ, at every A0-conforming `σ₀(A)`, no guard is
installed under a grant whose `H` meets `V_K[θ]`. -/
theorem utv_sigma0_no_granted_guard {S : P2.Spec} {K : Tmpl S} {Γ σ₀ : St} {θ : Theta}
    {A : Allocator} {τ : Mode} {ν : Nu} (hΓ : Quintessence.C45.Reachable Γ) (hpK : ScriptByOwner K)
    (hI : instantiate mrun5 Γ K A = some (θ, σ₀)) (h0 : A0 K θ Γ σ₀ τ ν) :
    NoGrantedGuard (K.VKθ θ) σ₀ := by
  intro c q g κ hc hg a b H k b0 b1 rev hgr h hH hV
  have hR0 : Quintessence.C45.Reachable σ₀ := reachable_of_steps hΓ (instantiate5_steps hI)
  have G0 := C44.good_of_reach (Quintessence.C45.reachable_iff_c44.1 hR0)
  have GΓ := C44.good_of_reach (Quintessence.C45.reachable_iff_c44.1 hΓ)
  have hT : Tr K.pK Γ.F Γ.alloc σ₀.F σ₀.alloc := runScript_tr K.script Γ [] θ σ₀ hpK hI
  -- the grant named by the guard is the one in hand: grantee = installer
  have hbq : b = q := by
    rcases G0.consent c q g κ hc with ⟨h1, _⟩ | ⟨_, a', H', k', b0', b1', rev', hg', _⟩
    · exact absurd h1 hg
    · have := G0.uniq _ hgr _ hg' g rfl rfl
      simp only [Fact.grant.injEq] at this
      exact this.2.2.1
  subst hbq
  have hfresh : h ∉ Γ.alloc := (h0.vk h hV).2.2
  rcases hT.2 _ hgr with hgΓ | ⟨ha, hbp, hgf⟩
  · -- the grant was already in Γ: its `H` is allocated in Γ
    exact hfresh (GΓ.liveA h (mem_live.2 ⟨_, hgΓ, by simp [Fact.idents, hH]⟩))
  · rcases hT.2 _ hc with hcΓ | hq
    · -- a guard of Γ is under a grant of Γ, whose Ident is allocated in Γ
      rcases GΓ.consent c b g κ hcΓ with ⟨h1, _⟩ | ⟨_, a', H', k', b0', b1', rev', hg', _⟩
      · exact hg h1
      · exact hgf (GΓ.subjA _ hg' g rfl).1
    · exact hbp hq

/-! ## MC-T11 for every ν -/

/-- `AccR` with the FS-11.1 side condition on the witness template. -/
def AccRO (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) : Prop :=
  ∃ K : Tmpl S, ScriptByOwner K ∧ Quintessence.C45.Acc.AccRK mr τ κ ν Γ S K

theorem accR_of_accRO {mr : MRun} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec}
    (h : AccRO mr τ κ ν Γ S) : AccR mr τ κ ν Γ S := let ⟨K, _, hK⟩ := h; ⟨K, hK⟩

/-- **MC-T11(ii) for every ν (up-to-veto included)**, every τ, κ and every reachable Γ, on
`AccRO`: for every admissible allocator, trajectories of admitted `τ(step)` invocations of
every length exist, and along every trajectory the observer decodes `orb_f(t)`. -/
theorem thnv_regFI_utv_owner {f : Int → Int} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St}
    (hΓ : Quintessence.C45.Reachable Γ) (hacc : AccRO mrun5 τ κ ν Γ (RegFI f)) {A : Allocator} (hA : AdmAlloc A) :
    ∃ (K : Tmpl (RegF f)) (θ : Theta) (σ₀ : St), instantiate mrun5 Γ K A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ (Query.ren (K.inst θ) (K.Q RegOb.get))
          (progS σ.F (K.VKθ θ)) (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K0, hpK, hK0⟩ := hacc
  -- as in `acc_inv_weaken`: `Tmpl.castInv K0 []` keeps the script and `p_K`
  let Kc := Quintessence.C47.Block.Tmpl.castInv K0 []
  have hKc : Quintessence.C45.Acc.AccRK mrun5 τ κ ν Γ (Quintessence.C47.Block.Spec.withInv (RegFI f) []) Kc := by
    intro A hA
    obtain ⟨θ, σ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK0 A hA
    exact ⟨θ, σ₀, h1, ⟨h2.init, h2.vk, h2.seals, h2.strictG⟩,
      ⟨h3.local_, fun σ hσ => Quintessence.C47.Block.sigma_withInv (fun I hI => by cases hI) (h3.defined σ hσ),
        h3.equiv, h3.ents⟩,
      h4, h5, h6, h7, fun hk => ⟨⟨(h8 hk).1.inj, (h8 hk).1.sub, (h8 hk).1.rel, (h8 hk).1.ent, (h8 hk).1.entNeeded⟩,
        fun I hI => by cases hI⟩, h9, h10⟩
  have hpKc : ScriptByOwner Kc := hpK
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hKc A hA
  have hX := utv_sigma0_no_granted_guard hΓ hpKc hI h0
  exact ⟨Kc, θ, σ₀, hI, thnv_traj_exists_utv hA h0 h2 h3 hX, thnv_trajR h0 h2 h4⟩

/-! ## The visible accommodations satisfy the side condition -/

theorem kmap_scriptByOwner : ScriptByOwner C44.Acc.KMap := by
  intro c hc; simp [C44.Acc.KMap] at hc; subst hc; rfl
theorem ktb_scriptByOwner : ScriptByOwner C44.Acc2.KTB := by
  intro c hc; simp [C44.Acc2.KTB] at hc; subst hc; rfl
theorem kgr_scriptByOwner : ScriptByOwner C44.AccGR.KGr := by
  intro c hc; simp [C44.AccGR.KGr] at hc; subst hc; rfl
theorem ktr_scriptByOwner : ScriptByOwner C44.AccTR.KTR := by
  intro c hc; simp [C44.AccTR.KTR] at hc; rcases hc with rfl | rfl <;> rfl

/-- Non-vacuity of `utv_sigma0_no_granted_guard`: it applies to `K_map` from `σ_g`, for every
admissible allocator (A0 from `accRK_kmap5`). -/
theorem kmap_noGrantedGuard {A : Allocator} (hA : AdmAlloc A) :
    ∃ θ σ₀, instantiate mrun5 genesis C44.Acc.KMap A = some (θ, σ₀) ∧ NoGrantedGuard (C44.Acc.KMap.VKθ θ) σ₀ := by
  obtain ⟨θ, σ₀, hI, h0, _⟩ := Quintessence.C45.Acc.accRK_kmap5 A hA
  exact ⟨θ, σ₀, hI, utv_sigma0_no_granted_guard Quintessence.C45.reachable_genesis kmap_scriptByOwner hI h0⟩

/-! ## Necessity of `ScriptByOwner` -/

namespace Cex

/-- `¬∃x. V^post(x)` (F-007's `emptyN`), a transition constraint over `V = 7`. -/
def gV : Formula := .neg (.ex 0 .ident (.rel (.post 7) [.var 0]))

/-- `p_K = 1` registers `V = 7` (owner mode) and grants it to principal 3. -/
def ops1 : List MetaOpR := [.base (.register [[.ident]] .owner), .base (.grant 3 [.ph 0 0] .transition 0 0 false)]

/-- Principal 3 installs a guard over `V` under that grant (FS-6 MO5 "under a grant"). -/
def ops2 : List MetaOpR := [.base (.installGuard gV (.lit 8))]

def s1 : St := ⟨[.rel 7 1 .owner [.ident], .grant 8 1 3 [7] .transition 0 0 false], genesisIds ++ [7, 8]⟩
def s2 : St := ⟨s1.F ++ [.guard 9 3 8 gV], s1.alloc ++ [9]⟩

/-- **Counterexample to the lemma without `ScriptByOwner`**: a two-commit script whose
second commit is by a principal other than `p_K` runs on Model-C4.5 from `σ_g`; `V_K = [7]`
satisfies A0 (iii) (minted by the script, owned by `p_K`, mode owner, not in `Alloc(σ_g)`);
and a guard under a grant over `V_K` exists at the resulting state. -/
theorem foreign_script_guard :
    metaCommitR5 genesis 1 ops1 [7, 8] = .ok s1 [7, 8] ∧
    metaCommitR5 s1 3 ops2 [9] = .ok s2 [9] ∧
    ((∃ s, Fact.rel 7 1 .owner s ∈ s2.F) ∧ 7 ∈ s2.alloc ∧ 7 ∉ (genesis : St).alloc) ∧
    ¬ NoGrantedGuard [7] s2 := by
  refine ⟨rfl, rfl, ⟨⟨[.ident], by simp [s2, s1]⟩, by simp [s2, s1], by decide⟩, ?_⟩
  intro h
  exact h 9 3 8 gV (by simp [s2]) (by decide) 1 3 [7] .transition 0 0 false (by simp [s2, s1]) 7
    (by simp) (by simp)

end Cex

end Quintessence.C49
