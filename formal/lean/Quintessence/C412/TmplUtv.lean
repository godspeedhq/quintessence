import Quintessence.C49.UtvGuard
import Quintessence.C49.MachineL
import Quintessence.C410.Congr
import Quintessence.C410.Machine

/-!
# C-4.12 item 28, row B-T11-utv: X7 for **every** Γ and every logic

C49's `utv_sigma0_no_granted_guard` assumed Γ reachable (it used `Good` at Γ and at σ₀).
R9 V-8 asks for the lemma at every Γ. It holds there, on every logic `L` (machine rule (b)),
so on L0C in particular, with no extra hypothesis.

The proof tracks, along the script, an invariant (`UInv`) on "bad" grants (a grant whose `H`
meets `V_K[θ]` at an Ident already allocated): every grant fact with a bad grant's Ident has
grantee ≠ `p_K`, and no guard (`g ≠ self`) sits under a bad grant's Ident. It holds vacuously at
any Γ, because A0 (iii) puts `V_K[θ]` outside `Alloc(Γ)`. FS-0's admissibility (a minted Ident
is not live at the commit's start) together with the per-operation `fresh` check does the
work `Good` at Γ did. Inside a commit a side invariant (`WInv`) records that every
`REL`/`GRANT`/`GUARD` Ident is live at the commit's start or already allocated.

* `utv_sigma0_no_granted_guardL` — every L, every Γ, every allocator, `ScriptByOwner`, A0.
* `utv_sigma0_no_granted_guardC` — the L0C instance (`C410.metaCommitR`).
* `utv_sigma0_no_granted_guard5` — the same on Model-C4.5 (`mrun5`), so C49's lemma without
  `Reachable Γ`.
* `kmapC_noGrantedGuard_anyΓ` — non-vacuity: it applies to `K_map` at every Γ the script
  runs from.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C412.Utv

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C47.Block (NoGrantedGuard)
open Quintessence.C49 (ScriptByOwner metaCommitRL runScriptL instantiateL)

variable {L : Logic Formula Query}

/-! ## Operation-level facts, for every logic -/

theorem applyOp_newL {p : Nat} {ws ws' : WS Formula Query} {op : MetaOp Formula Query}
    (h : applyOp L p ws op = some ws') : ∀ f ∈ ws'.F, f ∈ ws.F ∨ f ∈ opFacts p op := by
  intro f hf
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at h; split at h
    · cases h; rcases List.mem_append.1 hf with h | h
      · exact Or.inl h
      · exact Or.inr h
    · cases h
  | installOp o code =>
    simp only [applyOp] at h; split at h
    · cases h; rcases List.mem_append.1 hf with h | h
      · exact Or.inl h
      · exact Or.inr h
    · cases h
  | «seal» r o =>
    cases hc : findOp ws.F o with
    | none => simp [applyOp, hc] at h
    | some code =>
      simp only [applyOp, hc] at h; split at h
      · cases h; rcases mem_addF hf with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [opFacts, h])
      · cases h
  | «unseal» r o =>
    simp only [applyOp] at h; split at h
    · cases h; exact Or.inl (List.mem_filter.1 hf).1
    · cases h
  | installGuard c code g =>
    simp only [applyOp] at h; split at h
    · cases h; rcases List.mem_append.1 hf with h | h
      · exact Or.inl h
      · exact Or.inr h
    · cases h
  | removeGuard c =>
    simp only [applyOp] at h; split at h
    · split at h
      · cases h; exact Or.inl (List.mem_filter.1 hf).1
      · cases h
    · cases h
  | grant g b H kind b0 b1 rev =>
    simp only [applyOp] at h; split at h
    · cases h; rcases List.mem_append.1 hf with h | h
      · exact Or.inl h
      · exact Or.inr h
    · cases h
  | revoke g =>
    cases hc : grantOf ws.F g with
    | none => simp [applyOp, hc] at h
    | some e =>
      simp only [applyOp, hc] at h; split at h
      · cases h; exact Or.inl (List.mem_filter.1 hf).1
      · cases h
  | name s r =>
    simp only [applyOp] at h; split at h
    · cases h; rcases List.mem_append.1 hf with h | h
      · exact Or.inl h
      · exact Or.inr h
    · cases h
  | unname s =>
    simp only [applyOp] at h; split at h
    · cases h; exact Or.inl (List.mem_filter.1 hf).1
    · cases h

/-- Every operation mints only Idents outside the working allocation (its `fresh` check). -/
theorem applyOp_freshL {p : Nat} {ws ws' : WS Formula Query} {op : MetaOp Formula Query}
    (h : applyOp L p ws op = some ws') : ∀ m ∈ op.mints, m ∉ ws.alloc := by
  intro m hm
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at h; split at h
    · rename_i hc
      simp only [Bool.and_eq_true, fresh_iff] at hc
      exact hc.1.1.1.2 m hm
    · cases h
  | installOp o code =>
    simp only [MetaOp.mints, List.mem_singleton] at hm; subst hm
    simp only [applyOp] at h; split at h
    · rename_i hc
      simp only [Bool.and_eq_true, fresh_iff] at hc
      exact hc.1.1.1.2 _ (by simp)
    · cases h
  | installGuard c code g =>
    simp only [MetaOp.mints, List.mem_singleton] at hm; subst hm
    simp only [applyOp] at h; split at h
    · rename_i hc
      simp only [Bool.and_eq_true, fresh_iff] at hc
      exact hc.1.1.1.2 _ (by simp)
    · cases h
  | grant g b H kind b0 b1 rev =>
    simp only [MetaOp.mints, List.mem_singleton] at hm; subst hm
    simp only [applyOp] at h; split at h
    · rename_i hc
      simp only [Bool.and_eq_true, fresh_iff] at hc
      exact hc.1.1.1.1.1.2 _ (by simp)
    · cases h
  | _ => simp [MetaOp.mints] at hm

/-! ## The invariants -/

/-- `g` names a grant fact whose `H` meets `X` at an already-allocated Ident. -/
def Bad (X : List Nat) (F : List FactL) (al : List Nat) (g : Nat) : Prop :=
  ∃ a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ F ∧ ∃ h ∈ H, h ∈ X ∧ h ∈ al

/-- X7's invariant along a run whose meta-commits are by `p`. -/
def UInv (p : Nat) (X : List Nat) (F : List FactL) (al : List Nat) : Prop :=
  ∀ g, Bad X F al g →
    (∀ a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ F → b ≠ p) ∧
    (g ≠ SELF → ∀ c q κ, Fact.guard c q g κ ∉ F)

/-- Inside a commit started at σ: every `REL`, `GRANT` and `GUARD` Ident is live at σ or
allocated. -/
def Old (σ : St) (al : List Nat) (x : Nat) : Prop := x ∈ live L0 σ.F ∨ x ∈ al

structure WInv (σ : St) (ws : WS Formula Query) : Prop where
  rel : ∀ r q m s, Fact.rel r q m s ∈ ws.F → Old σ ws.alloc r
  grant : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ ws.F →
    Old σ ws.alloc g ∧ ∀ h ∈ H, Old σ ws.alloc h
  guard : ∀ c q g κ, Fact.guard c q g κ ∈ ws.F → g = SELF ∨ Old σ ws.alloc g

theorem Old.mono {σ : St} {al al' : List Nat} (h : ∀ x ∈ al, x ∈ al') {x : Nat} :
    Old σ al x → Old σ al' x
  | .inl h' => .inl h'
  | .inr h' => .inr (h _ h')

theorem winv_init (σ : St) : WInv σ ⟨σ.F, σ.alloc, [], []⟩ := by
  refine ⟨fun r q m s hr => .inl (mem_live.2 ⟨_, hr, by simp [Fact.idents]⟩),
    fun g a b H k b0 b1 rev hg => ⟨.inl (mem_live.2 ⟨_, hg, by simp [Fact.idents]⟩),
      fun h hh => .inl (mem_live.2 ⟨_, hg, by simp [Fact.idents, hh]⟩)⟩,
    fun c q g κ hc => .inr (.inl (mem_live.2 ⟨_, hc, by simp [Fact.idents]⟩))⟩

/-- One operation by `p` preserves both invariants, given that its mints are not live at the
commit's start. -/
theorem applyOp_uinv {σ : St} {p : Nat} {X : List Nat} {ws ws' : WS Formula Query}
    {op : MetaOp Formula Query} (hM : ∀ m ∈ op.mints, m ∉ live L0 σ.F)
    (hW : WInv σ ws) (hI : UInv p X ws.F ws.alloc) (h : applyOp L p ws op = some ws') :
    WInv σ ws' ∧ UInv p X ws'.F ws'.alloc := by
  have hal : ws'.alloc = ws.alloc ++ op.mints := applyOp_alloc h
  have hmono : ∀ x ∈ ws.alloc, x ∈ ws'.alloc := fun x hx => by rw [hal]; exact List.mem_append_left _ hx
  have hmint : ∀ m ∈ op.mints, ¬ Old σ ws.alloc m := by
    rintro m hm (h1 | h1)
    · exact hM m hm h1
    · exact applyOp_freshL h m hm h1
  have hnew := applyOp_newL h
  have hminted : ∀ m ∈ op.mints, m ∈ ws'.alloc := fun m hm => by rw [hal]; exact List.mem_append_right _ hm
  -- W
  have hW' : WInv σ ws' := by
    refine ⟨fun r q m s hr => ?_, fun g a b H k b0 b1 rev hg => ?_, fun c q g κ hc => ?_⟩
    · rcases hnew _ hr with h1 | h1
      · exact (hW.rel r q m s h1).mono hmono
      · cases op <;> simp [opFacts] at h1
        obtain ⟨r', s', hm', h2, h3⟩ := h1
        subst h2
        exact .inr (hminted _ (List.of_mem_zip hm').1)
    · rcases hnew _ hg with h1 | h1
      · exact ⟨(hW.grant _ _ _ _ _ _ _ _ h1).1.mono hmono,
          fun x hx => ((hW.grant _ _ _ _ _ _ _ _ h1).2 x hx).mono hmono⟩
      · cases op <;> simp [opFacts] at h1
        rename_i g' b' H' kind' b0' b1' rev'
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h1
        refine ⟨.inr (hminted _ (by simp [MetaOp.mints])), fun x hx => ?_⟩
        simp only [applyOp] at h; split at h
        · rename_i hc
          simp only [Bool.and_eq_true, List.all_eq_true] at hc
          obtain ⟨m, s, hr⟩ := owns_mem (hc.1.1.2 x hx).1
          exact (hW.rel _ _ _ _ hr).mono hmono
        · cases h
    · rcases hnew _ hc with h1 | h1
      · rcases hW.guard _ _ _ _ h1 with h2 | h2
        · exact .inl h2
        · exact .inr (h2.mono hmono)
      · cases op <;> simp [opFacts] at h1
        rename_i c' code' g'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
        simp only [applyOp] at h; split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          rcases (guardAuth_iff.1 hc.1.1.2).2.2.2 with ⟨hs, _⟩ | ⟨_, e, he, _⟩
          · exact .inl hs
          · exact .inr (((hW.grant _ _ _ _ _ _ _ _ (grantOf_mem he)).1).mono hmono)
        · cases h
  refine ⟨hW', ?_⟩
  rintro g ⟨a, b, H, k, b0, b1, rev, hG, x, hxH, hxX, hxal⟩
  rcases hnew _ hG with hGo | hGn
  · -- the bad grant is old: `x` is old too, hence not minted now
    have hxo : x ∈ ws.alloc := by
      rw [hal] at hxal
      rcases List.mem_append.1 hxal with h1 | h1
      · exact h1
      · exact absurd ((hW.grant _ _ _ _ _ _ _ _ hGo).2 x hxH) (hmint x h1)
    obtain ⟨hB, hGd⟩ := hI g ⟨a, b, H, k, b0, b1, rev, hGo, x, hxH, hxX, hxo⟩
    have hgOld : Old σ ws.alloc g := (hW.grant _ _ _ _ _ _ _ _ hGo).1
    refine ⟨fun a' b' H' k' b0' b1' rev' hg' => ?_, fun hs c q κ hc => ?_⟩
    · rcases hnew _ hg' with h1 | h1
      · exact hB _ _ _ _ _ _ _ h1
      · exfalso
        cases op <;> simp [opFacts] at h1
        obtain ⟨rfl, -⟩ := h1
        exact hmint _ (by simp [MetaOp.mints]) hgOld
    · rcases hnew _ hc with h1 | h1
      · exact hGd hs c q κ h1
      · cases op <;> simp [opFacts] at h1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
        simp only [applyOp] at h; split at h
        · rename_i hc'
          simp only [Bool.and_eq_true] at hc'
          rcases (guardAuth_iff.1 hc'.1.1.2).2.2.2 with ⟨hs', _⟩ | ⟨_, e, he, heb, _⟩
          · exact hs hs'
          · exact hB _ _ _ _ _ _ _ (grantOf_mem he) heb
        · cases h
  · -- the bad grant is new: minted now by `p`, to `b ≠ p`
    cases op <;> simp [opFacts] at hGn
    rename_i g' b' H' kind' b0' b1' rev'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hGn
    have hgm : g ∈ MetaOp.mints (.grant g b H k b0 b1 rev : MetaOp Formula Query) := by simp [MetaOp.mints]
    have hbp : b ≠ a := by
      simp only [applyOp] at h; split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.1.1.1.2
      · cases h
    refine ⟨fun a' b' H' k' b0' b1' rev' hg' => ?_, fun hs c q κ hc => ?_⟩
    · rcases hnew _ hg' with h1 | h1
      · exact absurd (hW.grant _ _ _ _ _ _ _ _ h1).1 (hmint g hgm)
      · simp [opFacts] at h1
        obtain ⟨-, rfl, -⟩ := h1
        exact hbp
    · rcases hnew _ hc with h1 | h1
      · rcases hW.guard _ _ _ _ h1 with h2 | h2
        · exact hs h2
        · exact hmint g hgm h2
      · simp [opFacts] at h1

theorem applyOps_uinv {σ : St} {p : Nat} {X : List Nat} :
    ∀ (ops : List (MetaOp Formula Query)) (ws ws' : WS Formula Query) (i : Nat),
      (∀ op ∈ ops, ∀ m ∈ op.mints, m ∉ live L0 σ.F) → WInv σ ws → UInv p X ws.F ws.alloc →
      applyOps L p ws ops i = .ok ws' → UInv p X ws'.F ws'.alloc
  | [], ws, ws', i, _, _, hI, h => by
    simp only [applyOps, Except.ok.injEq] at h; subst h; exact hI
  | op :: ops, ws, ws', i, hM, hW, hI, h => by
    simp only [applyOps] at h
    split at h
    · rename_i ws1 h1
      obtain ⟨hW1, hI1⟩ := applyOp_uinv (hM op (by simp)) hW hI h1
      exact applyOps_uinv ops ws1 ws' (i + 1) (fun o ho => hM o (by simp [ho])) hW1 hI1 h
    · cases h

/-- A meta-commit by `p` (on every logic) preserves `UInv p X`. -/
theorem metaCommitRL_uinv {σ σ' : St} {p : Nat} {X : List Nat} {ops : List MetaOpR} {M M' : List Nat}
    (h : metaCommitRL L σ p ops M = .ok σ' M') (hI : UInv p X σ.F σ.alloc) : UInv p X σ'.F σ'.alloc := by
  unfold metaCommitRL at h
  split at h
  · cases h
  rename_i hadm
  split at h
  · cases h
  rename_i ops' hres
  have hadm' : admissibleMR σ ops M = true := by simpa using hadm
  rw [Quintessence.C45.metaCommit5_eq] at h
  have h' := Quintessence.C45.liftIdx_ok.1 h
  obtain ⟨ws, hap, rfl, _, _, _⟩ := Quintessence.C410.metaCommit_ok_shape h'
  have hA := admissibleMR_iff.1 hadm'
  have hmints : ops'.flatMap MetaOp.mints = M := resolveGoR_mints ops [] 0 M ops' hres hA.2
  refine applyOps_uinv ops' _ ws 0 (fun op hop m hm => ?_) (winv_init σ) hI hap
  have : m ∈ M := by rw [← hmints]; exact List.mem_flatMap.2 ⟨op, hop, hm⟩
  exact (hA.1.2 m this).2.1

/-- An admitted invocation (by anyone) preserves `UInv p X`: it changes no grant or guard,
and mints only Idents not live before. -/
theorem invoke_uinv {σ σ' : St} {p p' o : Nat} {X : List Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L σ p' o args w zf = .ok σ' Z outs)
    (hI : UInv p X σ.F σ.alloc) : UInv p X σ'.F σ'.alloc := by
  obtain ⟨code, del, ins, hok⟩ := invoke_ok h
  have hgr : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ'.F ↔ Fact.grant g a b H k b0 b1 rev ∈ σ.F :=
    fun g a b H k b0 b1 rev => invoke_nonuser h rfl
  have hgd : ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F ↔ Fact.guard c q g κ ∈ σ.F :=
    fun c q g κ => invoke_nonuser h rfl
  rintro g ⟨a, b, H, k, b0, b1, rev, hG, x, hxH, hxX, hxal⟩
  have hG0 := (hgr _ _ _ _ _ _ _ _).1 hG
  have hxo : x ∈ σ.alloc := by
    rw [hok.halloc] at hxal
    rcases List.mem_append.1 hxal with h1 | h1
    · exact h1
    · exact absurd (mem_live.2 ⟨_, hG0, by simp [Fact.idents, hxH]⟩) ((admissible_iff.1 hok.hadm).2 x h1).2.1
  obtain ⟨hB, hGd⟩ := hI g ⟨a, b, H, k, b0, b1, rev, hG0, x, hxH, hxX, hxo⟩
  exact ⟨fun a' b' H' k' b0' b1' rev' hg' => hB _ _ _ _ _ _ _ ((hgr _ _ _ _ _ _ _ _).1 hg'),
    fun hs c q κ hc => hGd hs c q κ ((hgd _ _ _ _).1 hc)⟩

/-- A script whose commits are all by `p` preserves `UInv p X` (every logic). -/
theorem runScriptL_uinv {A : Allocator} {slots : List (Nat × Nat × Nat)} {p : Nat} {X : List Nat} :
    ∀ (cs : List SCommit) (σ : St) (θ θ' : Theta) (σ' : St), (∀ c ∈ cs, c.prin = p) →
      runScriptL L (metaCommitRL L) A slots σ θ cs = some (θ', σ') →
      UInv p X σ.F σ.alloc → UInv p X σ'.F σ'.alloc := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θ' σ' _ h hI
    simp only [runScriptL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact hI
  | cons c cs ih =>
    intro σ θ θ' σ' hp h hI
    have hc : (SCommit.ren (instS slots θ) c).prin = p := by rw [SCommit.prin_ren]; exact hp c (by simp)
    have hcs : ∀ c ∈ cs, c.prin = p := fun c' hc' => hp c' (by simp [hc'])
    simp only [runScriptL] at h
    split at h
    · cases h
    split at h
    · rename_i p' ops heq
      rw [heq] at hc; simp only [SCommit.prin] at hc; subst hc
      split at h
      · rename_i σ1 M1 hM
        exact ih _ _ _ _ hcs h (metaCommitRL_uinv hM hI)
      · cases h
    · rename_i p' o args w heq
      split at h
      · rename_i σ1 Z outs hIv
        exact ih _ _ _ _ hcs h (invoke_uinv hIv hI)
      · cases h

/-! ## X7 at every Γ -/

/-- **`utv_sigma0_no_granted_guardL`** (row B-T11-utv; R9 V-8). For every logic `L`, every
Γ (no reachability), every allocator, every template whose script commits are all by `p_K`,
at every A0-conforming `σ₀(A)`: no guard is installed under a grant whose `H` meets
`V_K[θ]`. Only A0 (iii) is used. -/
theorem utv_sigma0_no_granted_guardL {S : P2.Spec} {K : Tmpl S} {Γ σ₀ : St} {θ : Theta}
    {A : Allocator} {τ : Mode} {ν : Nu} (hpK : ScriptByOwner K)
    (hI : instantiateL L (metaCommitRL L) Γ K A = some (θ, σ₀)) (h0 : A0 K θ Γ σ₀ τ ν) :
    NoGrantedGuard (K.VKθ θ) σ₀ := by
  have hΓ : UInv K.pK (K.VKθ θ) Γ.F Γ.alloc := by
    rintro g ⟨a, b, H, k, b0, b1, rev, _, x, _, hxX, hxal⟩
    exact absurd hxal (h0.vk x hxX).2.2
  have h1 := runScriptL_uinv K.script Γ [] θ σ₀ hpK hI hΓ
  intro c q g κ hc hg a b H k b0 b1 rev hgr x hxH hxX
  exact (h1 g ⟨a, b, H, k, b0, b1, rev, hgr, x, hxH, hxX, (h0.vk x hxX).2.1⟩).2 hg c q κ hc

/-- The L0C instance (the faithful machine; `C410.metaCommitR`). -/
theorem utv_sigma0_no_granted_guardC {S : P2.Spec} {K : Tmpl S} {Γ σ₀ : St} {θ : Theta}
    {A : Allocator} {τ : Mode} {ν : Nu} (hpK : ScriptByOwner K)
    (hI : instantiateL Quintessence.C48.L0C Quintessence.C410.metaCommitR Γ K A = some (θ, σ₀))
    (h0 : A0 K θ Γ σ₀ τ ν) : NoGrantedGuard (K.VKθ θ) σ₀ :=
  utv_sigma0_no_granted_guardL hpK hI h0

/-- Model-C4.5 (`mrun5`): C49's `utv_sigma0_no_granted_guard` without `Reachable Γ`. -/
theorem utv_sigma0_no_granted_guard5 {S : P2.Spec} {K : Tmpl S} {Γ σ₀ : St} {θ : Theta}
    {A : Allocator} {τ : Mode} {ν : Nu} (hpK : ScriptByOwner K)
    (hI : instantiate Quintessence.C45.mrun5 Γ K A = some (θ, σ₀)) (h0 : A0 K θ Γ σ₀ τ ν) :
    NoGrantedGuard (K.VKθ θ) σ₀ :=
  utv_sigma0_no_granted_guardL (L := L0) hpK (by rw [Quintessence.C49.instantiateL_L0]; exact hI) h0

end Quintessence.C412.Utv
