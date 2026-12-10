import Quintessence.C43.Phase2.Specs

/-!
# Phase 2 (F-011) key result K1: in Model-C4.3 no frozen head is ever sealed

Status: **Theorem** (counterexample to MC-T12′ as encoded by F-009).

In Model-C4.3 (F-009's encoding of FS-6) batch placeholders `#(i′, j)` occur only in
Ident *argument* positions (`PH`); a code is a literal, and an admissible mint list
avoids `lits(κ)`, which contains every Ident written in a code. MO3 `seal(r, o)` needs
`r ∈ W(code_o)` and, for a frozen `r`, `r ∈ regc_ws` (same batch as the MO1 that
minted `r`). So the code of `o` would have to name an Ident minted by the same batch:
impossible. Hence (`frozen_unsealed`) on every reachable state no frozen head is
sealed, every frozen head's rows are constant (`frozen_rows_const`), and (`not_acc_frozen_lit`)
no specification with a state-changing operation enabled at `init` is frozen-
accommodated with `ν = strict`; in particular `S_KV` (`not_acc_kv_lit`, MC-T12′).

The non-vacuity of the negative result rests on `admAlloc_A0`: an admissible
allocator exists (otherwise `Acc` would hold vacuously).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43.P2

open Quintessence.C43

/-! ## Resolution keeps codes literal -/

theorem resolveOne_installOp {prev : List (List Nat)} {mine : List Nat} {op : MetaOpP Formula Query}
    {o : Nat} {code : Code Formula Query} (h : resolveOne prev mine op = some (.installOp o code)) :
    op = .installOp code := by
  cases op with
  | installOp c =>
    simp only [resolveOne] at h; split at h
    · cases h; rfl
    · cases h
  | register => simp [resolveOne] at h
  | «seal» r o' => simp [resolveOne, Option.bind_eq_some_iff] at h
  | «unseal» r o' => simp [resolveOne, Option.bind_eq_some_iff] at h
  | installGuard c g =>
    simp only [resolveOne] at h; split at h
    · simp at h
    · cases h
  | removeGuard => simp [resolveOne] at h
  | grant =>
    simp only [resolveOne] at h; split at h
    · simp at h
    · cases h
  | revoke => simp [resolveOne] at h
  | name => simp [resolveOne] at h
  | unname => simp [resolveOne] at h

theorem resolveGo_installOp : ∀ (ops : List (MetaOpP Formula Query)) (prev : List (List Nat)) (i : Nat)
    (M : List Nat) (ops' : List (MetaOp Formula Query)), resolveGo prev i ops M = .ok ops' →
    ∀ o code, MetaOp.installOp o code ∈ ops' → MetaOpP.installOp code ∈ ops := by
  intro ops
  induction ops with
  | nil =>
    intro prev i M ops' h o code hm
    simp only [resolveGo, Except.ok.injEq] at h; subst h; cases hm
  | cons op ops ih =>
    intro prev i M ops' h o code hm
    simp only [resolveGo] at h
    split at h
    · cases h
    · rename_i op' hop
      split at h
      · rename_i l hl
        cases h
        rcases List.mem_cons.1 hm with he | hm
        · subst he; rw [resolveOne_installOp hop]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ _ _ _ hl o code hm)
      · cases h

/-! ## What one operation adds -/

/-- The facts an operation may insert. -/
def opFacts (p : Nat) : MetaOp Formula Query → List FactL
  | .register rs sorts mode => (rs.zip sorts).map (fun e => Fact.rel e.1 p mode e.2)
  | .installOp o code => [.op o p code]
  | .seal r o => [.seal r o]
  | .installGuard c code g => [.guard c p g code]
  | .grant g b H kind b0 b1 rev => [.grant g p b H kind b0 b1 rev]
  | .name s r => [.name p s r]
  | _ => []

theorem mem_addF {F : List FactL} {f g : FactL} (h : g ∈ addF F f) : g ∈ F ∨ g = f := by
  unfold addF at h; split at h
  · exact Or.inl h
  · rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.1 h)

theorem applyOp_new {p : Nat} {ws ws' : WS Formula Query} {op : MetaOp Formula Query}
    (h : applyOp L0 p ws op = some ws') : ∀ f ∈ ws'.F, f ∈ ws.F ∨ f ∈ opFacts p op := by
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

theorem applyOp_seal_cond {p : Nat} {ws ws' : WS Formula Query} {r o : Nat}
    (h : applyOp L0 p ws (.seal r o) = some ws') : ∃ code, findOp ws.F o = some code ∧ r ∈ code.W := by
  cases hc : findOp ws.F o with
  | none => simp [applyOp, hc] at h
  | some code =>
    refine ⟨code, rfl, ?_⟩
    simp only [applyOp, hc] at h
    split at h
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hb.1.1.2
    · cases h

/-! ## The batch invariant -/

/-- Invariant along a literal batch: new `REL`s are minted, every `SEAL`'s head and
every code's `W` is pre-allocated or a literal of the batch. -/
structure LitInv (σ : St) (M Ls : List Nat) (ws : WS Formula Query) : Prop where
  rel : ∀ r q m s, Fact.rel r q m s ∈ ws.F → Fact.rel r q m s ∈ σ.F ∨ r ∈ M
  sl : ∀ r o, Fact.seal r o ∈ ws.F → r ∈ σ.alloc ∨ r ∈ Ls
  op : ∀ o q (code : Code Formula Query), Fact.op o q code ∈ ws.F → ∀ x ∈ code.W, x ∈ σ.alloc ∨ x ∈ Ls

theorem applyOps_mem {p : Nat} {P : WS Formula Query → Prop} (ops0 : List (MetaOp Formula Query))
    (hstep : ∀ ws op ws', op ∈ ops0 → P ws → applyOp L0 p ws op = some ws' → P ws') :
    ∀ ops, (∀ op ∈ ops, op ∈ ops0) → ∀ ws i ws', P ws → applyOps L0 p ws ops i = .ok ws' → P ws' := by
  intro ops
  induction ops with
  | nil => intro _ ws i ws' hP h; cases h; exact hP
  | cons op ops ih =>
    intro hsub ws i ws' hP h
    simp only [applyOps] at h
    split at h
    · rename_i w1 h1
      exact ih (fun o ho => hsub o (List.mem_cons_of_mem _ ho)) _ _ _
        (hstep _ _ _ (hsub op List.mem_cons_self) hP h1) h
    · cases h

theorem litInv_step {σ : St} {p : Nat} {ops : List (MetaOpP Formula Query)}
    {ops' : List (MetaOp Formula Query)} {M : List Nat}
    (hres : resolveGo [] 0 ops M = .ok ops') (hM : ops'.flatMap MetaOp.mints = M) :
    ∀ ws op ws', op ∈ ops' → LitInv σ M (litsP L0 ops) ws → applyOp L0 p ws op = some ws' →
      LitInv σ M (litsP L0 ops) ws' := by
  intro ws op ws' hop hI h
  have hnew := applyOp_new h
  refine ⟨fun r q m s hm => ?_, fun r o hm => ?_, fun o q code hm x hx => ?_⟩
  · rcases hnew _ hm with hm | hm
    · exact hI.rel _ _ _ _ hm
    · right
      cases op with
      | register rs sorts mode =>
        simp only [opFacts, List.mem_map] at hm
        obtain ⟨e, he, hfe⟩ := hm
        cases hfe
        rw [← hM]
        exact List.mem_flatMap.2 ⟨_, hop, by simpa [MetaOp.mints] using (List.of_mem_zip he).1⟩
      | installOp => simp [opFacts] at hm
      | «seal» => simp [opFacts] at hm
      | installGuard => simp [opFacts] at hm
      | grant => simp [opFacts] at hm
      | name => simp [opFacts] at hm
      | «unseal» => simp [opFacts] at hm
      | removeGuard => simp [opFacts] at hm
      | revoke => simp [opFacts] at hm
      | unname => simp [opFacts] at hm
  · rcases hnew _ hm with hm | hm
    · exact hI.sl _ _ hm
    · cases op with
      | «seal» r' o' =>
        simp only [opFacts, List.mem_singleton, Fact.seal.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨code, hc, hr⟩ := applyOp_seal_cond h
        obtain ⟨q, hq⟩ := findOp_mem hc
        exact hI.op _ _ _ hq _ hr
      | register rs sorts mode =>
        simp only [opFacts, List.mem_map] at hm
        obtain ⟨e, _, hfe⟩ := hm; cases hfe
      | installOp => simp [opFacts] at hm
      | installGuard => simp [opFacts] at hm
      | grant => simp [opFacts] at hm
      | name => simp [opFacts] at hm
      | «unseal» => simp [opFacts] at hm
      | removeGuard => simp [opFacts] at hm
      | revoke => simp [opFacts] at hm
      | unname => simp [opFacts] at hm
  · rcases hnew _ hm with hm | hm
    · exact hI.op _ _ _ hm _ hx
    · right
      cases op with
      | installOp o' code' =>
        simp only [opFacts, List.mem_singleton, Fact.op.injEq] at hm
        obtain ⟨rfl, _, rfl⟩ := hm
        have hc := resolveGo_installOp ops [] 0 M ops' hres _ _ hop
        exact List.mem_flatMap.2 ⟨_, hc, by simp [MetaOpP.litIdents, Code.idents, hx]⟩
      | register rs sorts mode =>
        simp only [opFacts, List.mem_map] at hm
        obtain ⟨e, _, hfe⟩ := hm; cases hfe
      | «seal» => simp [opFacts] at hm
      | installGuard => simp [opFacts] at hm
      | grant => simp [opFacts] at hm
      | name => simp [opFacts] at hm
      | «unseal» => simp [opFacts] at hm
      | removeGuard => simp [opFacts] at hm
      | revoke => simp [opFacts] at hm
      | unname => simp [opFacts] at hm

theorem litInv_init {σ : St} (hG : Good L0 σ.F σ.alloc) (M Ls : List Nat) :
    LitInv σ M Ls ⟨σ.F, σ.alloc, [], []⟩ :=
  ⟨fun r q m s hm => Or.inl hm,
   fun r o hm => Or.inl (hG.liveA _ (mem_live.2 ⟨_, hm, by simp [Fact.idents]⟩)),
   fun o q code hm x hx => Or.inl (hG.liveA _ (mem_live.2 ⟨_, hm, by simp [Fact.idents, Code.idents, hx]⟩))⟩

/-! ## K1 -/

/-- **K1.** On every state reachable in Model-C4.3, no frozen head is sealed. -/
theorem frozen_unsealed {σ : St} (hR : Reachable L0 σ) :
    ∀ h a s o, Fact.rel h a .frozen s ∈ σ.F → Fact.seal h o ∉ σ.F := by
  unfold Reachable at hR
  induction hR with
  | refl => intro h a s o hm; cases hm
  | @tail σ σ' hS hstep ih =>
    have hG : Good L0 σ.F σ.alloc := good_reachable hS
    intro h a s o hrel hseal
    cases hstep with
    | inv p o' args w zf Z outs hI =>
      exact ih h a s o ((invoke_nonuser hI rfl).1 hrel) ((invoke_nonuser hI rfl).1 hseal)
    | mc p ops M hM =>
      have hX : StepX σ σ' := stepX_of_step (.mc p ops M hM)
      by_cases hold : Fact.rel h a .frozen s ∈ σ.F
      · exact ih h a s o hold (((inv_frozenX hG hX hold).1 o).1 hseal)
      · obtain ⟨ops', hres, hmc, _, hadm⟩ := metaCommitP_ok hM
        obtain ⟨ws, hws, rfl, hMs, _, _⟩ := metaCommit_ok hmc
        have hLI := applyOps_mem (P := LitInv σ M (litsP L0 ops)) ops'
          (litInv_step hres hMs.symm) ops' (fun _ h => h) _ 0 ws (litInv_init hG _ _) hws
        have hhM : h ∈ M := by
          rcases hLI.rel _ _ _ _ hrel with h1 | h1
          · exact absurd h1 hold
          · exact h1
        obtain ⟨_, hfr⟩ := (admissibleMP_iff.1 hadm).1
        obtain ⟨h1, _, h3⟩ := hfr h hhM
        rcases hLI.sl _ _ hseal with h4 | h4
        · exact h1 h4
        · exact h3 h4

/-- Consequence: on a reachable state, an admitted invocation leaves every frozen
head's rows unchanged. -/
theorem frozen_rows_const {σ σ' : St} (hR : Reachable L0 σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : Outs} (hI : invoke L0 σ p o args w zf = .ok σ' Z outs) {h a : Nat} {s : List Srt}
    (hf : Fact.rel h a .frozen s ∈ σ.F) : SetEq (rows σ'.F h) (rows σ.F h) := by
  intro vs
  rw [mem_rows, mem_rows]
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨_, o', _, _, _, _, _, _, hs⟩ := inv_seal (.inv p o args w zf Z outs hI)
    (f := Fact.user h vs) rfl hc
  exact frozen_unsealed hR h a s o' hf hs

/-! ## An admissible allocator exists -/

def bnd (l : List Nat) : Nat := l.foldr max 0 + 1

theorem lt_bnd : ∀ {l : List Nat} {x : Nat}, x ∈ l → x < bnd l
  | [], _, h => by cases h
  | y :: l, x, h => by
    unfold bnd at *
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := lt_bnd h; unfold bnd at this; omega

/-- The FS-7 step-6 request list `T` of an invocation (empty if `o` is not a program). -/
def reqsOf (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val)) : List (Nat × List Val) :=
  match findOp σ.F o with
  | some code => Tof code p args w σ.F
  | none => []

/-- **A₀**: mint above every allocated, live or literal Ident, in request order. -/
def Alloc0 : Allocator where
  mc := fun σ _ ops => (List.range ((ops.map MetaOpR.nMints).sum)).map
    (bnd (σ.alloc ++ live L0 σ.F ++ litsR ops) + ·)
  inv := fun σ p o args w e => bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w) + (reqsOf σ p o args w).idxOf e

theorem nodup_map_idxOf (b : Nat) {l : List (Nat × List Val)} (hl : l.Nodup) :
    (l.map (fun e => b + l.idxOf e)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hl
  intro x y hx hy hne heq
  apply hne
  have h1 : l.idxOf x = l.idxOf y := by omega
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hx),
    ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)]
  simp only [h1]

/-- **Non-vacuity of FS-14's `∀A`**: an admissible allocator exists. -/
theorem admAlloc_A0 : AdmAlloc Alloc0 := by
  refine ⟨fun σ p ops => ?_, fun σ p o args w h => ?_⟩
  · rw [admissibleMR_iff]
    refine ⟨⟨?_, fun z hz => ?_⟩, by simp [Alloc0]⟩
    · rw [Alloc0, List.Nodup, List.pairwise_map]; exact List.nodup_range.imp (fun h1 h2 => h1 (by omega))
    simp only [Alloc0, List.mem_map] at hz
    obtain ⟨n, _, rfl⟩ := hz
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := lt_bnd (l := σ.alloc ++ live L0 σ.F ++ litsR ops) (x := bnd (σ.alloc ++ live L0 σ.F ++ litsR ops) + n) (by simp only [List.mem_append]; first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h) | exact Or.inr h); omega
    · have := lt_bnd (l := σ.alloc ++ live L0 σ.F ++ litsR ops) (x := bnd (σ.alloc ++ live L0 σ.F ++ litsR ops) + n) (by simp only [List.mem_append]; first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h) | exact Or.inr h); omega
    · have := lt_bnd (l := σ.alloc ++ live L0 σ.F ++ litsR ops) (x := bnd (σ.alloc ++ live L0 σ.F ++ litsR ops) + n) (by simp only [List.mem_append]; first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h) | exact Or.inr h); omega
  · obtain ⟨code, hop, _, _, _, _, hadm⟩ := invoke_inadmissible_iff.1 h
    have hT : reqsOf σ p o args w = Tof code p args w σ.F := by simp [reqsOf, hop]
    have hz : zsOf code p args w (Alloc0.inv σ p o args w) σ.F =
        (Tof code p args w σ.F).map (fun e => bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w) +
          (Tof code p args w σ.F).idxOf e) := by
      simp only [zsOf, Zof, List.map_map, Alloc0, hT]; rfl
    have hnd : (Tof code p args w σ.F).Nodup := by
      unfold Tof mintReqs; exact nodup_dedup _
    have : admissible L0 σ (litsI o args w) (zsOf code p args w (Alloc0.inv σ p o args w) σ.F) = true := by
      rw [admissible_iff, hz]
      refine ⟨nodup_map_idxOf _ hnd, fun z hz' => ?_⟩
      simp only [List.mem_map] at hz'
      obtain ⟨e, _, rfl⟩ := hz'
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := lt_bnd (l := σ.alloc ++ live L0 σ.F ++ litsI o args w) (x := bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w) + (Tof code p args w σ.F).idxOf e) (by simp only [List.mem_append]; first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h) | exact Or.inr h); omega
      · have := lt_bnd (l := σ.alloc ++ live L0 σ.F ++ litsI o args w) (x := bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w) + (Tof code p args w σ.F).idxOf e) (by simp only [List.mem_append]; first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h) | exact Or.inr h); omega
      · have := lt_bnd (l := σ.alloc ++ live L0 σ.F ++ litsI o args w) (x := bnd (σ.alloc ++ live L0 σ.F ++ litsI o args w) + (Tof code p args w σ.F).idxOf e) (by simp only [List.mem_append]; first | exact Or.inl (Or.inl h) | exact Or.inl (Or.inr h) | exact Or.inr h); omega
    rw [this] at hadm; cases hadm

/-! ## No frozen accommodation of a changing specification in Model-C4.3 -/

theorem steps_trans {σ₁ σ₂ σ₃ : St} (h1 : Steps L0 σ₁ σ₂) (h2 : Steps L0 σ₂ σ₃) : Steps L0 σ₁ σ₃ := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact .tail ih h

/-- **Static frozen templates.** In Model-C4.3, under A0(iii), A1(i)/(ii), A2 and A3
with `ν = strict`, every operation enabled at `α(σ₀)` with Ident-free arguments has an
outcome that leaves `α(σ₀)` unchanged. -/
theorem frozen_lit_static {S : Spec} {K : Tmpl S} {A : Allocator} (hA : AdmAlloc A) {Γ : St}
    (hΓ : Reachable L0 Γ) {θ : Theta} {σ₀ : St} {ν : Nu} (hI : instantiate mrunL Γ K A = some (θ, σ₀))
    (h0 : A0 K θ Γ σ₀ .frozen ν) (h1 : A1 K θ Γ (KReach mrunL A .frozen K.pK (K.VKθ θ) σ₀))
    (h2 : A2 K θ mrunL A .frozen (KReach mrunL A .frozen K.pK (K.VKθ θ) σ₀))
    (h3 : A3 K θ .strict (KReach mrunL A .frozen K.pK (K.VKθ θ) σ₀))
    {o : S.Op} {arg : List Val} (hs : sortsMatch (S.argS o) arg = true) (hids : argIds arg = [])
    (hen : ∃ s' ret, S.ops o (K.alpha θ σ₀) arg (.ok s' ret)) {p : Nat} (hp : prinOK S o arg p) :
    ∃ s' ret, S.ops o (K.alpha θ σ₀) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ₀) := by
  have hR : Reachable L0 σ₀ :=
    steps_trans hΓ (steps_of_rtg (runScript_steps _ _ _ _ _ hI))
  have href : KReach mrunL A .frozen K.pK (K.VKθ θ) σ₀ σ₀ := .refl
  have hok := (h3 σ₀ href o arg hs (by simp [hids])).1 hen p hp
    (A.inv σ₀ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ₀ o arg))
  rcases hok with ⟨σ', Z, outs, hinv⟩ | hbad | ⟨hν, _⟩
  · have hrun : runC mrunL A σ₀ (.inv p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ₀ o arg)) =
        some (σ', outs) := by simp [runC, hinv]
    have hA2 := h2 σ₀ href (.inv p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ₀ o arg)) σ' outs trivial hrun
    have hrz := hA2.2.2 o arg ⟨p, _, rfl⟩
    obtain ⟨_, s', ret, hop, hseq, _⟩ := hA2.2.1 o arg hrz
    refine ⟨s', ret, hop, hseq.trans (h1.local_ σ' σ₀ (fun h hh => ?_))⟩
    obtain ⟨⟨s, hrel⟩, _, _⟩ := h0.vk h hh
    exact frozen_rows_const hR hinv hrel
  · exact absurd hbad (hA.2 _ _ _ _ _)
  · cases hν

/-- **MC-T12′ fails in Model-C4.3** (and so does every frozen, `ν = strict`
accommodation of a specification some of whose operations change `init`):
for every reachable Γ and every κ, `¬A^{frozen,κ,strict}(F₄.₃, M, Γ, S_KV)`. -/
theorem not_acc_kv_lit {Γ : St} (hΓ : Reachable L0 Γ) (κ : Kap) :
    ¬ Acc mrunL .frozen κ .strict Γ SKV := by
  rintro ⟨K, hK⟩
  obtain ⟨θ, σ₀, hI, h0, h1, h2, h3, _⟩ := hK Alloc0 admAlloc_A0
  have hen : ∃ s' ret, SKV.ops .put (K.alpha θ σ₀) [.str [], .str []] (.ok s' ret) :=
    ⟨_, _, kvPut_spec _ _ _⟩
  obtain ⟨s', ret, hop, hseq⟩ := frozen_lit_static admAlloc_A0 hΓ hI h0 h1 h2 h3
    (o := KVOp.put) (arg := [.str [], .str []]) rfl rfl hen (p := 0) trivial
  obtain ⟨π, _, hinit⟩ := h0.init
  obtain ⟨k, v, harg, s'', hout, hmem, _⟩ := hop
  cases harg
  cases hout
  have h1 : [Val.str [], Val.str []] ∈ s' MAPR := (hmem _).2 (Or.inr rfl)
  have h2 := (hinit MAPR _).1 ((hseq MAPR _).1 h1)
  simp [SSt.ren, SKV, renLL] at h2

end Quintessence.C43.P2
