import Quintessence.C5.ThNV

/-!
# RC-19 residue: MC-T11(ii) under ν = up-to-veto (owner scripts) on C-5's machine (phase 7)

Status: **Machine-checked**, every logic (`Logic5`), every Γ (no reachability), every allocator.
Spec: `foundations/candidates/C-5.4.md` §1 (k), §3.3 RC-19, RC-33 (`utv_sigma0_no_granted_guardL`).
C-4.12 originals: `C412/TmplUtv.lean` (`applyOp_newL`, `applyOp_freshL`, `UInv`, `WInv`,
`applyOp_uinv`, `metaCommitRL_uinv`, `invoke_uinv`, `runScriptL_uinv`,
`utv_sigma0_no_granted_guardL`) and `C413/ThNVE.lean` (`thnv_regFI_utv_ownerE`); the proofs are
C-4.12's, re-run on C-5's `applyOp`/`metaCommitP`/`invoke` (FS-6 unchanged; FS-7 with `Rel`
arguments changes no grant or guard).

* `ScriptByOwner5` — every script commit is by `p_K` (FS-11.1);
* **`utv_sigma0_no_granted_guard5`** — X7's no-granted-guard premise at every A0-conforming σ₀;
* **`thnv_utv_owner5`** — MC-T11(ii) for **every ν** (strict and up-to-veto), every τ, κ, Γ, owner
  scripts, every allocator of FS-0's class; `thnv_utv_owner5_L5E` (L₅/E₅).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5
open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq genesisIds Mode SELF Kind GrantP)
open Quintessence.C43.P2 (Spec OutEq Kap Nu RegF RegOp RegOb orbI)

namespace Utv


variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm] {L : Logic5 Fm Qm}

/-- The facts an operation adds. -/
def opFacts (p : Nat) : MetaOp Fm Qm → List (Fact Fm Qm)
  | .register rs sorts mode => (rs.zip sorts).map (fun e => Fact.rel e.1 p mode e.2)
  | .installOp o code => [.op o p code]
  | .seal r o => [.seal r o]
  | .installGuard c code g => [.guard c p g code]
  | .grant g b H kind b0 b1 rev => [.grant g p b H kind b0 b1 rev]
  | .name s r => [.name p s r]
  | _ => []

theorem mem_addF5 {F : List (Fact Fm Qm)} {f x : Fact Fm Qm} : x ∈ addF F f ↔ x ∈ F ∨ x = f := by
  unfold addF; split
  · rename_i hf; constructor
    · exact Or.inl
    · rintro (h | rfl); exact h; exact hf
  · simp

theorem applyOp_new5 {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ∀ f ∈ ws'.F, f ∈ ws.F ∨ f ∈ opFacts p op := by
  intro f hf
  cases op with
  | «seal» r o =>
    cases hc : findOp ws.F o with
    | none => simp [applyOp, hc] at h
    | some code =>
      simp only [applyOp, hc] at h; split at h
      · cases h; rcases mem_addF5.1 hf with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [opFacts, h])
      · cases h
  | revoke g =>
    cases hc : grantOf ws.F g with
    | none => simp [applyOp, hc] at h
    | some e =>
      simp only [applyOp, hc] at h; split at h
      · cases h; exact Or.inl (List.mem_filter.1 hf).1
      · cases h
  | removeGuard c =>
    simp only [applyOp] at h; split at h
    · split at h
      · cases h; exact Or.inl (List.mem_filter.1 hf).1
      · cases h
    · cases h
  | _ =>
    simp only [applyOp] at h; split at h
    · cases h
      first
        | (rcases List.mem_append.1 hf with h | h
           · exact Or.inl h
           · exact Or.inr h)
        | exact Or.inl (List.mem_filter.1 hf).1
    · cases h

/-- Every operation mints only Idents outside the working allocation. -/
theorem applyOp_fresh5 {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ∀ m ∈ op.mints, m ∉ ws.alloc := by
  intro m hm
  cases op with
  | register rs sorts mode =>
    simp only [applyOp] at h; split at h
    · rename_i hc
      simp only [Bool.and_eq_true, G.fresh_iff] at hc
      exact hc.1.1.1.2 m hm
    · cases h
  | installOp o code =>
    simp only [MetaOp.mints, List.mem_singleton] at hm; subst hm
    simp only [applyOp] at h; split at h
    · rename_i hc
      simp only [Bool.and_eq_true, G.fresh_iff] at hc
      exact hc.1.1.1.2 _ (by simp)
    · cases h
  | installGuard c code g =>
    simp only [MetaOp.mints, List.mem_singleton] at hm; subst hm
    simp only [applyOp] at h; split at h
    · rename_i hc
      simp only [Bool.and_eq_true, G.fresh_iff] at hc
      exact hc.1.1.1.2 _ (by simp)
    · cases h
  | grant g b H kind b0 b1 rev =>
    simp only [MetaOp.mints, List.mem_singleton] at hm; subst hm
    simp only [applyOp] at h; split at h
    · rename_i hc
      simp only [Bool.and_eq_true, G.fresh_iff] at hc
      exact hc.1.1.1.1.1.2 _ (by simp)
    · cases h
  | _ => simp [MetaOp.mints] at hm

/-! ## The invariants -/

/-- `g` names a grant fact whose `H` meets `X` at an already-allocated Ident. -/
def Bad (X : List Nat) (F : List (Fact Fm Qm)) (al : List Nat) (g : Nat) : Prop :=
  ∃ a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ F ∧ ∃ h ∈ H, h ∈ X ∧ h ∈ al

/-- X7's invariant along a run whose meta-commits are by `p`. -/
def UInv (p : Nat) (X : List Nat) (F : List (Fact Fm Qm)) (al : List Nat) : Prop :=
  ∀ g, Bad X F al g →
    (∀ a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ F → b ≠ p) ∧
    (g ≠ SELF → ∀ c q κ, Fact.guard c q g κ ∉ F)

/-- Inside a commit started at σ: every `REL`, `GRANT` and `GUARD` Ident is live at σ or
allocated. -/
def Old (L : Logic5 Fm Qm) (σ : State Fm Qm) (al : List Nat) (x : Nat) : Prop := x ∈ live L σ.F ∨ x ∈ al

structure WInv (L : Logic5 Fm Qm) (σ : State Fm Qm) (ws : WS Fm Qm) : Prop where
  rel : ∀ r q m s, Fact.rel r q m s ∈ ws.F → Old L σ ws.alloc r
  grant : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ ws.F →
    Old L σ ws.alloc g ∧ ∀ h ∈ H, Old L σ ws.alloc h
  guard : ∀ c q g κ, Fact.guard c q g κ ∈ ws.F → g = SELF ∨ Old L σ ws.alloc g

theorem Old.mono {σ : State Fm Qm} {al al' : List Nat} (h : ∀ x ∈ al, x ∈ al') {x : Nat} :
    Old L σ al x → Old L σ al' x
  | .inl h' => .inl h'
  | .inr h' => .inr (h _ h')

theorem winv_init (σ : State Fm Qm) : WInv L σ ⟨σ.F, σ.alloc, [], []⟩ := by
  refine ⟨fun r q m s hr => .inl (G.mem_live.2 ⟨_, hr, by simp [Fact.idents]⟩),
    fun g a b H k b0 b1 rev hg => ⟨.inl (G.mem_live.2 ⟨_, hg, by simp [Fact.idents]⟩),
      fun h hh => .inl (G.mem_live.2 ⟨_, hg, by simp [Fact.idents, hh]⟩)⟩,
    fun c q g κ hc => .inr (.inl (G.mem_live.2 ⟨_, hc, by simp [Fact.idents]⟩))⟩

/-- One operation by `p` preserves both invariants, given that its mints are not live at the
commit's start. -/
theorem applyOp_uinv {σ : State Fm Qm} {p : Nat} {X : List Nat} {ws ws' : WS Fm Qm}
    {op : MetaOp Fm Qm} (hM : ∀ m ∈ op.mints, m ∉ live L σ.F)
    (hW : WInv L σ ws) (hI : UInv p X ws.F ws.alloc) (h : applyOp L p ws op = some ws') :
    WInv L σ ws' ∧ UInv p X ws'.F ws'.alloc := by
  have hal : ws'.alloc = ws.alloc ++ op.mints := G.applyOp_alloc h
  have hmono : ∀ x ∈ ws.alloc, x ∈ ws'.alloc := fun x hx => by rw [hal]; exact List.mem_append_left _ hx
  have hmint : ∀ m ∈ op.mints, ¬ Old L σ ws.alloc m := by
    rintro m hm (h1 | h1)
    · exact hM m hm h1
    · exact applyOp_fresh5 h m hm h1
  have hnew := applyOp_new5 h
  have hminted : ∀ m ∈ op.mints, m ∈ ws'.alloc := fun m hm => by rw [hal]; exact List.mem_append_right _ hm
  have hW' : WInv L σ ws' := by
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
          obtain ⟨m, s, hr⟩ := G.owns_mem (hc.1.1.2 x hx).1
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
          rcases (G.guardAuth_spec hc.1.1.2).2.2.2 with ⟨hs, _⟩ | ⟨_, e, he, _⟩
          · exact .inl hs
          · exact .inr (((hW.grant _ _ _ _ _ _ _ _ (G.grantOf_mem he)).1).mono hmono)
        · cases h
  refine ⟨hW', ?_⟩
  rintro g ⟨a, b, H, k, b0, b1, rev, hG, x, hxH, hxX, hxal⟩
  rcases hnew _ hG with hGo | hGn
  · have hxo : x ∈ ws.alloc := by
      rw [hal] at hxal
      rcases List.mem_append.1 hxal with h1 | h1
      · exact h1
      · exact absurd ((hW.grant _ _ _ _ _ _ _ _ hGo).2 x hxH) (hmint x h1)
    obtain ⟨hB, hGd⟩ := hI g ⟨a, b, H, k, b0, b1, rev, hGo, x, hxH, hxX, hxo⟩
    have hgOld : Old L σ ws.alloc g := (hW.grant _ _ _ _ _ _ _ _ hGo).1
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
          rcases (G.guardAuth_spec hc'.1.1.2).2.2.2 with ⟨hs', _⟩ | ⟨_, e, he, heb, _⟩
          · exact hs hs'
          · exact hB _ _ _ _ _ _ _ (G.grantOf_mem he) heb
        · cases h
  · cases op <;> simp [opFacts] at hGn
    rename_i g' b' H' kind' b0' b1' rev'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hGn
    have hgm : g ∈ MetaOp.mints (.grant g b H k b0 b1 rev : MetaOp Fm Qm) := by simp [MetaOp.mints]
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

theorem applyOps_uinv {σ : State Fm Qm} {p : Nat} {X : List Nat} :
    ∀ (ops : List (MetaOp Fm Qm)) (ws ws' : WS Fm Qm) (i : Nat),
      (∀ op ∈ ops, ∀ m ∈ op.mints, m ∉ live L σ.F) → WInv L σ ws → UInv p X ws.F ws.alloc →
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

/-- A meta-commit by `p` preserves `UInv p X` (every logic). -/
theorem metaCommitP_uinv {σ σ' : State Fm Qm} {p : Nat} {X : List Nat} {ops : List (MetaOpP Fm Qm)}
    {M M' : List Nat} (h : metaCommitP L σ p ops M = .ok σ' M') (hI : UInv p X σ.F σ.alloc) :
    UInv p X σ'.F σ'.alloc := by
  obtain ⟨ops', hres, hmc, hMM, hadm⟩ := G.metaCommitP_ok h
  obtain ⟨ws, hap, rfl, hM', _⟩ := G.metaCommit_ok hmc
  have hA := G.admissibleMP_iff.1 hadm
  have hmints : ops'.flatMap MetaOp.mints = M := G.resolveP_mints hres hA.2
  refine applyOps_uinv ops' _ ws 0 (fun op hop m hm => ?_) (winv_init σ) hI hap
  have : m ∈ M := by rw [← hmints]; exact List.mem_flatMap.2 ⟨op, hop, hm⟩
  exact (hA.1.2 m this).2.1

/-- An admitted invocation (by anyone) preserves `UInv p X`. -/
theorem invoke_uinv {σ σ' : State Fm Qm} {p p' o : Nat} {X : List Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L σ p' o args w zf = .ok σ' Z outs)
    (hI : UInv p X σ.F σ.alloc) : UInv p X σ'.F σ'.alloc := by
  obtain ⟨code, del, ins, hok⟩ := G.invoke_ok h
  have hgr : ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ'.F ↔
      Fact.grant g a b H k b0 b1 rev ∈ σ.F :=
    fun g a b H k b0 b1 rev => G.invoke_nonuser h rfl
  have hgd : ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F ↔ Fact.guard c q g κ ∈ σ.F :=
    fun c q g κ => G.invoke_nonuser h rfl
  rintro g ⟨a, b, H, k, b0, b1, rev, hG, x, hxH, hxX, hxal⟩
  have hG0 := (hgr _ _ _ _ _ _ _ _).1 hG
  have hxo : x ∈ σ.alloc := by
    rw [hok.halloc] at hxal
    rcases List.mem_append.1 hxal with h1 | h1
    · exact h1
    · exact absurd (G.mem_live.2 ⟨_, hG0, by simp [Fact.idents, hxH]⟩) ((G.admissible_iff.1 hok.hadm).2 x h1).2.1
  obtain ⟨hB, hGd⟩ := hI g ⟨a, b, H, k, b0, b1, rev, hG0, x, hxH, hxX, hxo⟩
  exact ⟨fun a' b' H' k' b0' b1' rev' hg' => hB _ _ _ _ _ _ _ ((hgr _ _ _ _ _ _ _ _).1 hg'),
    fun hs c q κ hc => hGd hs c q κ ((hgd _ _ _ _).1 hc)⟩

/-- The principal of a commit. -/
def Commit5.prin : Commit5 Fm Qm → Nat
  | .inv p .. => p
  | .mc p _ => p

/-- A script whose commits are all by `p` preserves `UInv p X` (every logic). -/
theorem runScript5_uinv {A : Alloc5 Fm Qm} {p : Nat} {X : List Nat} :
    ∀ (cs : List (Theta5 → Commit5 Fm Qm)) (σ : State Fm Qm) (θ θ' : Theta5) (σ' : State Fm Qm),
      (∀ c ∈ cs, ∀ θ, Commit5.prin (c θ) = p) →
      runScript5 L A σ θ cs = some (θ', σ') →
      UInv p X σ.F σ.alloc → UInv p X σ'.F σ'.alloc := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θ' σ' _ h hI
    simp only [runScript5, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact hI
  | cons c cs ih =>
    intro σ θ θ' σ' hp h hI
    have hc : Commit5.prin (c θ) = p := hp c (by simp) θ
    have hcs : ∀ c ∈ cs, ∀ θ, Commit5.prin (c θ) = p := fun c' hc' => hp c' (by simp [hc'])
    simp only [runScript5] at h
    split at h
    · rename_i σ1 outs ms hrun
      refine ih _ _ _ _ hcs h ?_
      cases hk : c θ with
      | inv p' o args w =>
        rw [hk] at hrun hc; simp only [Commit5.prin] at hc; subst hc
        simp only [runC5] at hrun
        split at hrun
        · rename_i σ2 Z outs2 hIv
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, -, -⟩ := hrun
          exact invoke_uinv hIv hI
        · cases hrun
      | mc p' ops =>
        rw [hk] at hrun hc; simp only [Commit5.prin] at hc; subst hc
        simp only [runC5] at hrun
        split at hrun
        · rename_i σ2 M2 hM
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, -, -⟩ := hrun
          exact metaCommitP_uinv hM hI
        · cases hrun
    · cases h

end Utv

open Utv

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- FS-11.1's side condition: every script commit is by `p_K` (C-4.12 `ScriptByOwner`). -/
def ScriptByOwner5 {S : Spec} (K : TmplOp5 Fm Qm S) : Prop :=
  ∀ c ∈ K.script, ∀ θ, Utv.Commit5.prin (c θ) = K.pK

/-- **`utv_sigma0_no_granted_guard5`** (row B-T11-utv on C-5): for every logic, every Γ (no
reachability), every allocator, every template whose script commits are all by `p_K`, at every
A0-conforming σ₀: no guard is installed under a grant whose `H` meets `V_K[θ]`. Only A0 (iii) is
used (C-4.12 `utv_sigma0_no_granted_guardL`). -/
theorem utv_sigma0_no_granted_guard5 {L : Logic5 Fm Qm} {S : Spec} {K : TmplOp5 Fm Qm S}
    {Γ σ₀ : State Fm Qm} {θ : Theta5} {A : Alloc5 Fm Qm} {τ : Mode} {ν : Nu} (hpK : ScriptByOwner5 K)
    (hI : instantiate5 L Γ K.toTmpl5 A = some (θ, σ₀)) (h0 : K.A0_5 θ Γ σ₀ τ ν) :
    NoGrantedGuard5 (K.VK θ) σ₀ := by
  have hΓ : UInv K.pK (K.VK θ) Γ.F Γ.alloc := by
    rintro g ⟨a, b, H, k, b0, b1, rev, _, x, _, hxX, hxal⟩
    exact absurd hxal (h0.vk x hxX).2.2
  have h1 := runScript5_uinv (L := L) K.script Γ [] θ σ₀ hpK hI hΓ
  intro c q g κ hc hg a b H k b0 b1 rev hgr x hxH hxX
  exact (h1 g ⟨a, b, H, k, b0, b1, rev, hgr, x, hxH, hxX, (h0.vk x hxX).2.1⟩).2 hg c q κ hc

/-- **MC-T11(ii) for every ν on C-5's machine, any logic** (owner scripts; C-4.13
`thnv_regFI_utv_ownerE`): if `RegF f` is accommodated by an owner-script template (FS-14 body
`AccK5`, frozen run class, FS-0's class, any ν, τ, κ, Γ), then for every allocator of the class the
observer answers `f^t(0)` along every trajectory, and trajectories of every length exist. -/
theorem thnv_utv_owner5 {L : Logic5 Fm Qm} {RF : RenFam L} {f : Int → Int} {τ : Mode} {κ : Kap} {ν : Nu}
    {Γ : State Fm Qm}
    (hacc : ∃ K : TmplOp5 Fm Qm (RegF f), ScriptByOwner5 K ∧ AccK5 L RF (Adm5 L) frozen5 τ κ ν Γ K)
    {A : Alloc5 Fm Qm} (hA : Adm5 L A) :
    ∃ (K : TmplOp5 Fm Qm (RegF f)) (θ : Theta5) (σ₀ : State Fm Qm), instantiate5 L Γ K.toTmpl5 A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj5 L K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj5 L K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (L.evalQ (K.Q θ RegOb.get) (progS σ.F (K.VK θ))
          (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) := by
  obtain ⟨K, hpK, hK⟩ := hacc
  obtain ⟨θ, σ₀, hI, h0, _, h2, h3, h4, _⟩ := hK A hA
  have hX := utv_sigma0_no_granted_guard5 hpK hI h0
  exact ⟨K, θ, σ₀, hI, thnv_traj_exists5 (RF := RF) hA.2 h0 h2 h3 (fun _ => hX), thnv_traj5 h0 h2 h4⟩

/-- **MC-T11(ii), every ν, on L₅ with E₅, every `H`** (RC-19). -/
theorem thnv_utv_owner5_L5E (H : Str → Str) {f : Int → Int} {τ : Mode} {κ : Kap} {ν : Nu}
    {Γ : State Formula Query}
    (hacc : ∃ K : TmplOp5 Formula Query (RegF f), ScriptByOwner5 K ∧
      AccK5 (L5 H (cost5 H)) (rfL5E H) (Adm5 (L5 H (cost5 H))) frozen5 τ κ ν Γ K)
    {A : Alloc5 Formula Query} (hA : Adm5 (L5 H (cost5 H)) A) :
    ∃ (K : TmplOp5 Formula Query (RegF f)) (θ : Theta5) (σ₀ : State Formula Query),
      instantiate5 (L5 H (cost5 H)) Γ K.toTmpl5 A = some (θ, σ₀) ∧
      (∀ t, ∃ σ, Traj5 (L5 H (cost5 H)) K θ A RegOp.step σ₀ t σ) ∧
      ∀ t σ, Traj5 (L5 H (cost5 H)) K θ A RegOp.step σ₀ t σ →
        OutEq ((K.decQ RegOb.get).runQ (evalQ H (K.Q θ RegOb.get) (progS σ.F (K.VK θ))
          (obsParams (K.inpQ RegOb.get [])))) (.val (.int (orbI f t))) :=
  thnv_utv_owner5 hacc hA

end Quintessence.C5
