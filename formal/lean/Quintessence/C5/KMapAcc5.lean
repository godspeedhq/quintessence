import Quintessence.C5.KMap5

/-!
# RC-23 (2/2): `K_map` accommodates `S_KV` on C-5's machine (FS-14 complete body, L₅/E₅)

Status: **Machine-checked** (phase 12). Spec: `foundations/candidates/C-5.4.md` §3.3 RC-23 (and
RC-19's "stateful witness" gap), FS-11, FS-14 (A0–A5, A1(ii), T1, T2). C-4.12 originals:
`C44/Accommodation/KMapAcc.lean`, `KMapInv.lean`, re-run on L0E by `C412/AccEKMap.lean`
(`acc_kv_kmapRE`).

* `KMapS` — `K_map` **as a syntactic template** (`STmpl5`: one meta-commit, the repaired batch
  `script5` with batch placeholders inside the codes and inside `T_KV` (issue 32), slot names
  2000–2003, `V_K = [Map]`, observers `Q_get`, `Q_keys`); `KMap5 H` its operation part
  (`τ(put)`, `τ(remove)`, `rz`, label maps);
* `mc_script5`: for **every** admissible choice `M`, C-5's `metaCommitP` of the batch at genesis
  commits with post-state `σK5 M` (via `metaCommitR_up_L0E5` from C-4.12's run);
  `instantiate_KMap5` for every allocator of FS-0's class `Adm5`;
* `kinv5`, `inv_effect5`, `func_inv5`: the run invariant over **C-5's own step relation** from
  σ₀ (every commit, every principal, every choice, `Rel` arguments and placeholder batches
  included): `KF5`, frozen `Map`, seals only by `put`/`remove`, `Inv_KV`;
* **`accKFull5_KMap`** — `AccKFull5 (L5 H E₅) … .frozen .strict .strict genesis (KMap5 H)`:
  FS-14's complete body (A0–A5, A1(ii), T1, T2 by `T_KV` in transition form, `V_K = V_S`), every
  allocator of `Adm5`, every `H`. This is a **non-degenerate, state-carrying** witness: α reads
  the frozen head's rows, A2 is proved against every foreign commit, κ = strict;
* `kmap_uniform5`: the template is `Uniform5` (`STmpl5.uniform_L5E`), so `KFix5` holds for every
  π fixing its Idents.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5.KM

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds Mode SELF mem_dedup)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec SEq Outcome SKV KVOp KVOb MAPR invKV kvGet kvKeys prinOK)

/-! ## The batch and its post-state -/

/-- `K_map`'s repaired batch (C-4.12 `KMapRun.script`) on C-5: the codes and `T_KV` carry the
batch slot `1000`, bound to the placeholder `#(0,0)` (the minted `Map`). -/
def script5 : List (MetaOpP Formula Query) :=
  [.register [[.str, .str]] .frozen,
   .installOpS (codePut5 1000) [(1000, .ph 0 0)],
   .installOpS (codeRemove5 1000) [(1000, .ph 0 0)],
   .seal (.ph 0 0) (.ph 1 0),
   .seal (.ph 0 0) (.ph 2 0),
   .installGuardS (TKV5 1000) [(1000, .ph 0 0)] (.lit SELF)]

theorem script5_up (H : Str → Str) :
    C43.P2.KMapRun.script.map (embL0E H (cost5 H) (cost5_up H)).mopRUp = script5 := rfl

def FK5 (m o1 o2 c : Nat) : List (Fact Formula Query) :=
  [.rel m C44.Acc.pK .frozen [.str, .str], .op o1 C44.Acc.pK (codePut5 m), .op o2 C44.Acc.pK (codeRemove5 m),
   .seal m o1, .seal m o2, .guard c C44.Acc.pK SELF (TKV5 m)]

/-- σ₀ for the allocator choice `[m, o₁, o₂, c]`. -/
def σK5 (m o1 o2 c : Nat) : State Formula Query := ⟨FK5 m o1 o2 c, genesisIds ++ [m, o1, o2, c]⟩

theorem σK5_up (H : Str → Str) (m o1 o2 c : Nat) :
    (embL0E H (cost5 H) (cost5_up H)).stUp (C44.Acc.σ0 m o1 o2 c) = σK5 m o1 o2 c := rfl

theorem admissible_script5 (H : Str → Str) (M : List Nat) :
    admissibleMP (LK H) genesis script5 M = C43.P2.admissibleMR C43.genesis C43.P2.KMapRun.script M := rfl

/-- C-4.12's run of the batch on its own machine L0E (as `C412.E.Acc.kmap_r0`). -/
theorem mcRL_script (m o1 o2 c : Nat)
    (hrun : C43.P2.metaCommitR C43.genesis C44.Acc.pK C43.P2.KMapRun.script [m, o1, o2, c] =
      .ok (C44.Acc.σ0 m o1 o2 c) [m, o1, o2, c]) :
    C49.metaCommitRL C412.L0E C43.genesis C44.Acc.pK C43.P2.KMapRun.script [m, o1, o2, c] =
      .ok (C44.Acc.σ0 m o1 o2 c) [m, o1, o2, c] := by
  rw [C412.E.metaCommitRL_congr (C44.Acc.resolve_script m o1 o2 c) (C48.kmap_tcAgree m o1 o2 c).1,
    C49.metaCommitRL_L0, C45.metaCommitR5_eq, hrun]
  simp only [C45.liftIdxR, C44.Acc.resolve_script, C45.liftIdx]

/-- **The batch commits on C-5 for every admissible choice.** -/
theorem mc_script5 (H : Str → Str) {M : List Nat} (hM : admissibleMP (LK H) genesis script5 M = true) :
    ∃ m o1 o2 c, M = [m, o1, o2, c] ∧ C44.Acc.Gd m o1 o2 c ∧
      metaCommitP (LK H) genesis C44.Acc.pK script5 M = .ok (σK5 m o1 o2 c) M := by
  rw [admissible_script5] at hM
  obtain ⟨m, o1, o2, c, rfl, g1, g2, g3, g4, hd, hrun⟩ := C44.Acc.script_run hM
  refine ⟨m, o1, o2, c, rfl, ⟨⟨g1, g2, g3, g4⟩, hd⟩, ?_⟩
  have h := metaCommitR_up_L0E5 H C43.genesis C44.Acc.pK C43.P2.KMapRun.script [m, o1, o2, c]
  rw [mcRL_script m o1 o2 c hrun, script5_up] at h
  exact h

/-! ## The template -/

def kslots5 : List (Nat × Nat × Nat) := [(2000, 0, 0), (2001, 0, 1), (2002, 0, 2), (2003, 0, 3)]

def kQ5 : KVOb → Query
  | .get => Query.up (C44.Acc.qGetM 2000)
  | .keys => Query.up (C44.Acc.qKeysM 2000)

def alphaK (θ : Theta5) (σ : State Formula Query) : SSt :=
  fun r => if r = MAPR then rows σ.F (instS5 kslots5 θ 2000) else []

/-- **`K_map` as a syntactic template** (FS-11). -/
def KMapS : STmpl5 Formula Query SKV where
  script := [.mc C44.Acc.pK script5]
  slots := kslots5
  VK := [2000]
  alpha := alphaK
  Q := kQ5
  decQ := fun _ => .proj 0

def kTau5 (θ : Theta5) : KVOp → Nat
  | .put => instS5 kslots5 θ 2001
  | .remove => instS5 kslots5 θ 2002

def kRz5 (θ : Theta5) : Commit5 Formula Query → Option (SKV.Op × List Val)
  | .inv _ o args _ => if o = instS5 kslots5 θ 2001 then some (KVOp.put, args.map AVal.atomOr)
      else if o = instS5 kslots5 θ 2002 then some (KVOp.remove, args.map AVal.atomOr) else none
  | .mc .. => none

def kLam5 : KVOp → Nat → Res Formula Query → Prop
  | .remove, 0, r => r = .fail C43.P2.KMapRun.absentL
  | _, _, _ => False

/-- **`K_map` on C-5** (observer part `KMapS.toTmpl5`, operation part as C-4.12's `KMap`). -/
def KMap5 (H : Str → Str) : TmplOp5 Formula Query SKV :=
  { toTmpl5 := KMapS.toTmpl5 (LK H)
    pK := C44.Acc.pK
    tau := kTau5
    inp := fun _ arg => arg.map AVal.atom
    WK := fun _ _ _ _ => []
    rz := fun θ _ κ => kRz5 θ κ
    decO := fun _ => .unit
    lam := kLam5
    LamW := fun r => r = .malformed
    VS := fun θ => [instS5 kslots5 θ 2000]
    eta := fun θ _ => instS5 kslots5 θ 2000 }

def thK5 (m o1 o2 c : Nat) : Theta5 := [[m, o1, o2, c]]

theorem kmap_uniform5 (H : Str → Str) : Uniform5 (rfL5E H) (KMapS.toTmpl5 (LK H)) :=
  STmpl5.uniform_L5E H KMapS ⟨(kQ5 .get).idents ++ (kQ5 .keys).idents, fun q x hx => by
    cases q
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx⟩

theorem script_subst5 (H : Str → Str) :
    (Commit5.mc C44.Acc.pK script5).subst (LK H) (instS5 kslots5 []) = .mc C44.Acc.pK script5 := rfl

/-- **Instantiation for every allocator of FS-0's class.** -/
theorem instantiate_KMap5 (H : Str → Str) {A : Alloc5 Formula Query} (hA : Adm5 (LK H) A) :
    ∃ m o1 o2 c, C44.Acc.Gd m o1 o2 c ∧
      instantiate5 (LK H) genesis (KMap5 H).toTmpl5 A = some (thK5 m o1 o2 c, σK5 m o1 o2 c) := by
  obtain ⟨m, o1, o2, c, hM, hg, hok⟩ := mc_script5 H (hA.1 genesis C44.Acc.pK script5)
  refine ⟨m, o1, o2, c, hg, ?_⟩
  show runScript5 (LK H) A genesis [] [fun θ => (Commit5.mc C44.Acc.pK script5).subst (LK H) (instS5 kslots5 θ)] = _
  simp only [runScript5, script_subst5, runC5, hok]
  rw [hM]
  rfl

/-! ## The run invariant over C-5's step relation -/

section Inv
variable (H : Str → Str)

theorem sorts2 {t : List Val} (h : sortsMatch [.str, .str] t = true) : ∃ a b : Str, t = [.str a, .str b] := by
  rcases t with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp [sortsMatch] at h
  obtain ⟨k, rfl⟩ := srt_str5 h.1
  obtain ⟨v, rfl⟩ := srt_str5 h.2
  exact ⟨k, v, rfl⟩

theorem sorts1 {t : List Val} (h : sortsMatch [.str] t = true) : ∃ a : Str, t = [.str a] := by
  rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [sortsMatch] at h
  obtain ⟨k, rfl⟩ := srt_str5 h
  exact ⟨k, rfl⟩

theorem rel0_5 (m o1 o2 c : Nat) : Fact.rel m C44.Acc.pK .frozen [.str, .str] ∈ (σK5 m o1 o2 c).F := by
  simp [σK5, FK5]

theorem typed5 {σ : State Formula Query} (hR : Reachable (LK H) σ) {m q : Nat}
    (hrel : Fact.rel m q .frozen [.str, .str] ∈ σ.F) : ∀ t ∈ rows σ.F m, ∃ a b, t = [Val.str a, Val.str b] := by
  intro t ht
  obtain ⟨q', mo, s, h1, h2⟩ := G.typed_reachable (qsound_L5 H (cost5 H)) hR m t (mem_rows5.1 ht)
  have e := (G.relOf_iff (G.inv_uniq hR)).2 h1
  rw [(G.relOf_iff (G.inv_uniq hR)).2 hrel] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  exact sorts2 h2

/-- **The run invariant.** -/
theorem kinv5 {m o1 o2 c : Nat} (hr0 : Reachable (LK H) (σK5 m o1 o2 c)) {σ : State Formula Query}
    (hs : Steps (LK H) (σK5 m o1 o2 c) σ) :
    Reachable (LK H) σ ∧ KF5 H m o1 o2 σ.F ∧ Fact.rel m C44.Acc.pK .frozen [.str, .str] ∈ σ.F ∧
      (∀ o, Fact.seal m o ∈ σ.F → o = o1 ∨ o = o2) := by
  obtain ⟨hR, hrel, hseal, -, -⟩ := G.frozen_steps hr0 (rel0_5 m o1 o2 c) hs
  have hU := G.inv_uniq hR
  refine ⟨hR, ⟨?_, ?_, ?_, ?_, typed5 H hR hrel, ?_⟩, hrel, ?_⟩
  · exact (G.findOp_iff hU).2 ⟨C44.Acc.pK, steps_perm_op5 hs _ _ _ (by simp [σK5, FK5])⟩
  · exact (G.findOp_iff hU).2 ⟨C44.Acc.pK, steps_perm_op5 hs _ _ _ (by simp [σK5, FK5])⟩
  · exact (hseal o1).2 (by simp [σK5, FK5])
  · exact (hseal o2).2 (by simp [σK5, FK5])
  · intro c' q g κ hm hsc
    rcases G.frozen_noninterference hr0 (rel0_5 m o1 o2 c) hs c' q g κ hm hsc with ⟨hg, h0⟩ |
      ⟨_, _, _, _, _, _, _, h0, _⟩
    · simp [σK5, FK5] at h0
      exact ⟨hg, h0.2.2.2⟩
    · simp [σK5, FK5] at h0
  · intro o ho
    have := (hseal o).1 ho
    simp [σK5, FK5] at this
    exact this

/-- **Effect of an admitted invocation** on a state satisfying the invariant. -/
theorem inv_effect5 {m o1 o2 : Nat} {σ σ' : State Formula Query} (hK : KF5 H m o1 o2 σ.F)
    (hso : ∀ o, Fact.seal m o ∈ σ.F → o = o1 ∨ o = o2) (h12 : o1 ≠ o2)
    {p o : Nat} {args : List AVal} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    {Z : List (Nat × List Val × Nat)} {outs : List (List (List Val))}
    (h : invoke (LK H) σ p o args w zf = .ok σ' Z outs) :
    (o = o1 ∧ ∃ k v, args = argsPut k v ∧ w = [] ∧
        σ' = ⟨FpOf (LK H) (codePut5 m) p (argsPut k v) [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o = o2 ∧ ∃ k, args = argsRem k ∧ w = [] ∧ (∃ x, [.str k, x] ∈ rows σ.F m) ∧
        σ' = ⟨FpOf (LK H) (codeRemove5 m) p (argsRem k) [] zf σ.F, σ.alloc ++ []⟩ ∧ outs = []) ∨
    (o ≠ o1 ∧ o ≠ o2 ∧ ∀ t, Fact.user m t ∈ σ'.F ↔ Fact.user m t ∈ σ.F) := by
  obtain ⟨F, alloc⟩ := σ
  by_cases e1 : o = o1
  · subst e1
    obtain ⟨⟨k, v, rfl⟩, rfl⟩ := shape_put5 (wellShaped_of_ok5 hK.op1 h)
    rw [invoke_put5 H p k v zf F hK alloc] at h
    injection h with h1 _ h3
    exact Or.inl ⟨rfl, k, v, rfl, rfl, h1.symm, h3.symm⟩
  by_cases e2 : o = o2
  · subst e2
    obtain ⟨⟨k, rfl⟩, rfl⟩ := shape_remove5 (wellShaped_of_ok5 hK.op2 h)
    by_cases hp : ∃ x, [.str k, x] ∈ rows F m
    · rw [invoke_remove_present5 H p k zf F hK alloc hp] at h
      injection h with h1 _ h3
      exact Or.inr (Or.inl ⟨rfl, k, rfl, rfl, hp, h1.symm, h3.symm⟩)
    · rw [invoke_remove_absent5 H p k zf F hK alloc hp] at h; cases h
  refine Or.inr (Or.inr ⟨e1, e2, fun t => ?_⟩)
  obtain ⟨code, del, ins, hI⟩ := G.invoke_ok h
  refine Classical.byContradiction fun hc => ?_
  have hmem : Fact.user m t ∈ F.filter (fun f => decide (f ∉ σ'.F)) ++ σ'.F.filter (fun f => decide (f ∉ F)) := by
    by_cases h1 : Fact.user m t ∈ F
    · have h2 : Fact.user m t ∉ σ'.F := fun h2 => hc ⟨fun _ => h1, fun _ => h2⟩
      exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
    · have h2 : Fact.user m t ∈ σ'.F := Classical.byContradiction fun h2 =>
        hc ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 h1⟩
      exact List.mem_append_right _ (List.mem_filter.2 ⟨h2, by simpa using h1⟩)
  have := hI.hsealed _ hmem
  simp only [sealedBy, decide_eq_true_eq] at this
  rcases hso o this with h | h
  · exact e1 h
  · exact e2 h

theorem rows_put5 {m o1 o2 p : Nat} {F : List (Fact Formula Query)} (hK : KF5 H m o1 o2 F) (k v : Str)
    (zf : Nat × List Val → Nat) (t : List Val) :
    t ∈ rows (FpOf (LK H) (codePut5 m) p (argsPut k v) [] zf F) m ↔
      (t ∈ rows F m ∧ t.head? ≠ some (.str k)) ∨ t = [.str k, .str v] := by
  rw [mem_rows5, mem_put5 H p k v zf F hK, mem_rows5]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · refine Or.inl ⟨h1, ?_⟩
      obtain ⟨a, b, rfl⟩ := hK.typed _ (mem_rows5.2 h1)
      intro hh
      simp at hh; subst hh
      exact h2 ⟨.str b, rfl⟩
    · simp at h; exact Or.inr h
  · rintro (⟨h1, h2⟩ | rfl)
    · refine Or.inl ⟨h1, ?_⟩
      rintro ⟨x, hx⟩
      simp at hx; subst hx; simp at h2
    · exact Or.inr rfl

theorem rows_remove5 {m o1 o2 p : Nat} {F : List (Fact Formula Query)} (hK : KF5 H m o1 o2 F) (k : Str)
    (zf : Nat × List Val → Nat) (t : List Val) :
    t ∈ rows (FpOf (LK H) (codeRemove5 m) p (argsRem k) [] zf F) m ↔ t ∈ rows F m ∧ t.head? ≠ some (.str k) := by
  rw [mem_rows5, mem_remove5 H p k zf F hK, mem_rows5]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    obtain ⟨a, b, rfl⟩ := hK.typed _ (mem_rows5.2 h1)
    intro hh
    simp at hh; subst hh
    exact h2 ⟨.str b, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨x, hx⟩
    simp at hx; subst hx; simp at h2

/-- Functional rows (`Inv_KV` on `F|m`). -/
def Fn5 (m : Nat) (F : List (Fact Formula Query)) : Prop :=
  ∀ a b b', [a, b] ∈ rows F m → [a, b'] ∈ rows F m → b = b'

/-- **`Inv_KV` on every state reachable from σ₀** (every commit of C-5's machine). -/
theorem func_inv5 {m o1 o2 c : Nat} (hg : C44.Acc.Gd m o1 o2 c) (hr0 : Reachable (LK H) (σK5 m o1 o2 c))
    {σ : State Formula Query} (hs : Steps (LK H) (σK5 m o1 o2 c) σ) : Fn5 m σ.F := by
  induction hs with
  | refl => intro a b b' h; simp [σK5, FK5, rows] at h
  | @tail σ1 σ2 hs1 st ih =>
    obtain ⟨_, hK, _, hso⟩ := kinv5 H hr0 hs1
    have h12 : o1 ≠ o2 := hg.2.2.2.2.1
    cases st with
    | inv p o args w zf Z outs h =>
      rcases inv_effect5 H hK hso h12 h with ⟨_, k, v, _, _, rfl, _⟩ | ⟨_, k, _, _, _, rfl, _⟩ | ⟨_, _, he⟩
      · intro a b b' h1 h2
        rw [rows_put5 H hK] at h1 h2
        rcases h1 with ⟨h1, n1⟩ | h1 <;> rcases h2 with ⟨h2, n2⟩ | h2
        · exact ih a b b' h1 h2
        · simp at h2; obtain ⟨rfl, rfl⟩ := h2; simp at n1
        · simp at h1; obtain ⟨rfl, rfl⟩ := h1; simp at n2
        · simp at h1 h2; rw [h1.2, h2.2]
      · intro a b b' h1 h2
        rw [rows_remove5 H hK] at h1 h2
        exact ih a b b' h1.1 h2.1
      · intro a b b' h1 h2
        exact ih a b b' (mem_rows5.2 ((he _).1 (mem_rows5.1 h1))) (mem_rows5.2 ((he _).1 (mem_rows5.1 h2)))
    | mc p ops M h =>
      intro a b b' h1 h2
      exact ih a b b' (mem_rows5.2 ((meta_user5 h _ rfl).1 (mem_rows5.1 h1)))
        (mem_rows5.2 ((meta_user5 h _ rfl).1 (mem_rows5.1 h2)))

end Inv

/-! ## FS-14's conditions -/

section Cond
variable (H : Str → Str)

theorem iS0 (m o1 o2 c : Nat) : instS5 kslots5 (thK5 m o1 o2 c) 2000 = m := rfl
theorem iS1 (m o1 o2 c : Nat) : instS5 kslots5 (thK5 m o1 o2 c) 2001 = o1 := rfl
theorem iS2 (m o1 o2 c : Nat) : instS5 kslots5 (thK5 m o1 o2 c) 2002 = o2 := rfl

theorem krz (θ : Theta5) (σ : State Formula Query) (κ : Commit5 Formula Query) :
    (KMap5 H).rz θ σ κ = kRz5 θ κ := rfl

theorem kalpha (θ : Theta5) (σ : State Formula Query) : (KMap5 H).alpha θ σ = alphaK θ σ := rfl

theorem alpha_MAPR (m o1 o2 c : Nat) (σ : State Formula Query) :
    alphaK (thK5 m o1 o2 c) σ MAPR = rows σ.F m := rfl

theorem alpha_ne (θ : Theta5) (σ : State Formula Query) {r : Nat} (hr : r ≠ MAPR) : alphaK θ σ r = [] := by
  simp only [alphaK, hr, if_false]

theorem rows_setEq5 {F F' : List (Fact Formula Query)} {h : Nat}
    (he : ∀ t, Fact.user h t ∈ F' ↔ Fact.user h t ∈ F) : SetEq (rows F' h) (rows F h) :=
  fun t => by rw [mem_rows5, mem_rows5]; exact he t

theorem runC5_inv5 {A : Alloc5 Formula Query} {σ σ' : State Formula Query} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {outs : List (List (List Val))} {ms : List Nat}
    (h : runC5 (LK H) A σ (.inv p o args w) = some (σ', outs, ms)) :
    ∃ Z, invoke (LK H) σ p o args w (A.inv σ p o args w) = .ok σ' Z outs := by
  simp only [runC5] at h
  split at h
  · rename_i σ1 Z outs1 hI
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Z, hI⟩
  · cases h

theorem runC5_mc5 {A : Alloc5 Formula Query} {σ σ' : State Formula Query} {p : Nat} {ops : List (MetaOpP Formula Query)}
    {outs : List (List (List Val))} {ms : List Nat}
    (h : runC5 (LK H) A σ (.mc p ops) = some (σ', outs, ms)) :
    ∃ M, metaCommitP (LK H) σ p ops (A.mc σ p ops) = .ok σ' M := by
  simp only [runC5] at h
  split at h
  · rename_i σ1 M1 hM
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨M1, hM⟩
  · cases h

theorem atomOr_map (arg : List Val) : (arg.map AVal.atom).map AVal.atomOr = arg := by
  simp [List.map_map, Function.comp_def, AVal.atomOr]

theorem rz_tau5 {m o1 o2 c : Nat} (h12 : o1 ≠ o2) (o : KVOp) (arg : List Val) (p : Nat) (w : List (Nat × List Val)) :
    kRz5 (thK5 m o1 o2 c) (.inv p (kTau5 (thK5 m o1 o2 c) o) (arg.map AVal.atom) w) = some (o, arg) := by
  cases o
  · dsimp only [kRz5, kTau5]
    rw [if_pos rfl, atomOr_map]; rfl
  · dsimp only [kRz5, kTau5]
    rw [if_neg (show instS5 kslots5 (thK5 m o1 o2 c) 2002 ≠ instS5 kslots5 (thK5 m o1 o2 c) 2001 from
      fun h => h12 h.symm), if_pos rfl, atomOr_map]; rfl

/-- **A2** against every commit of C-5's machine allowed from a K-reachable state. -/
theorem a2_5 {m o1 o2 c : Nat} (hg : C44.Acc.Gd m o1 o2 c) (hr0 : Reachable (LK H) (σK5 m o1 o2 c))
    {A : Alloc5 Formula Query} {allowed : State Formula Query → Commit5 Formula Query → Prop} :
    (KMap5 H).A2_5 (LK H) (thK5 m o1 o2 c) A allowed (KReach5 (LK H) A allowed (σK5 m o1 o2 c)) := by
  intro σ hσ κ σ' outs ms _ hrun
  obtain ⟨_, hK, _, hso⟩ := kinv5 H hr0 (kreach5_steps hσ)
  have h12 : o1 ≠ o2 := hg.2.2.2.2.1
  have htau : ∀ o arg, (KMap5 H).IsTau (thK5 m o1 o2 c) κ o arg →
      (KMap5 H).rz (thK5 m o1 o2 c) σ κ = some (o, arg) := by
    rintro o arg ⟨p', w', rfl⟩; exact rz_tau5 h12 o arg p' w'
  cases κ with
  | mc p ops =>
    obtain ⟨M, h⟩ := runC5_mc5 H hrun
    refine ⟨fun _ r => ?_, fun o arg h => (by simp [KMap5, kRz5] at h), htau⟩
    rw [kalpha, kalpha]
    by_cases hr : r = MAPR
    · subst hr; rw [alpha_MAPR, alpha_MAPR]
      exact rows_setEq5 (fun t => meta_user5 h _ rfl)
    · rw [alpha_ne _ _ hr, alpha_ne _ _ hr]; exact SetEq.refl _
  | inv p o args w =>
    obtain ⟨Z, h⟩ := runC5_inv5 H hrun
    rcases inv_effect5 H hK hso h12 h with ⟨ho, k, v, rfl, rfl, rfl, rfl⟩ | ⟨ho, k, rfl, rfl, hp, rfl, rfl⟩ |
      ⟨n1, n2, he⟩
    · subst o
      have hrz : (KMap5 H).rz (thK5 m o1 o2 c) σ (.inv p o1 (argsPut k v) []) = some (.put, [.str k, .str v]) := by
        rw [krz]; dsimp only [kRz5]
        rw [if_pos (iS1 m o1 o2 c).symm]; rfl
      refine ⟨fun h => (by rw [hrz] at h; cases h), fun o arg h => ?_, htau⟩
      rw [hrz] at h; cases h
      refine ⟨by simp [C43.Val.ident?], _, .unit, ⟨.str k, .str v, rfl, _, rfl, fun t => ?_, fun r hr => ?_⟩,
        SEq.refl _, fun _ => rfl⟩
      · rw [kalpha, kalpha, alpha_MAPR, alpha_MAPR]
        exact rows_put5 H hK k v _ t
      · rw [kalpha, kalpha, alpha_ne _ _ hr, alpha_ne _ _ hr]; exact SetEq.refl _
    · subst o
      have hrz : (KMap5 H).rz (thK5 m o1 o2 c) σ (.inv p o2 (argsRem k) []) = some (.remove, [.str k]) := by
        rw [krz]; dsimp only [kRz5]
        rw [if_neg (show o2 ≠ instS5 kslots5 (thK5 m o1 o2 c) 2001 from fun h => h12 h.symm), if_pos (iS2 m o1 o2 c).symm]; rfl
      refine ⟨fun h => (by rw [hrz] at h; cases h), fun o arg h => ?_, htau⟩
      rw [hrz] at h; cases h
      refine ⟨by simp [C43.Val.ident?], _, .unit, ⟨.str k, rfl, Or.inr ⟨?_, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩,
        SEq.refl _, fun _ => rfl⟩
      · rw [kalpha, alpha_MAPR]; exact hp
      · rw [kalpha, kalpha, alpha_MAPR, alpha_MAPR]
        exact rows_remove5 H hK k _ t
      · rw [kalpha, kalpha, alpha_ne _ _ hr, alpha_ne _ _ hr]; exact SetEq.refl _
    · have hrz : (KMap5 H).rz (thK5 m o1 o2 c) σ (.inv p o args w) = none := by
        rw [krz]; dsimp only [kRz5]
        rw [if_neg (show o ≠ instS5 kslots5 (thK5 m o1 o2 c) 2001 from n1),
          if_neg (show o ≠ instS5 kslots5 (thK5 m o1 o2 c) 2002 from n2)]
      refine ⟨fun _ r => ?_, fun o arg h => (by rw [hrz] at h; cases h), htau⟩
      rw [kalpha, kalpha]
      by_cases hr : r = MAPR
      · subst hr; rw [alpha_MAPR, alpha_MAPR]; exact rows_setEq5 he
      · rw [alpha_ne _ _ hr, alpha_ne _ _ hr]; exact SetEq.refl _

/-- **A3** (a)–(c), every principal and every allocator choice. -/
theorem a3_5 {m o1 o2 c : Nat} (hr0 : Reachable (LK H) (σK5 m o1 o2 c)) {reach : State Formula Query → Prop}
    (hR : ∀ σ, reach σ → Steps (LK H) (σK5 m o1 o2 c) σ) :
    (KMap5 H).A3_5 (LK H) (thK5 m o1 o2 c) .strict reach := by
  intro σ hs o arg hsort hids
  obtain ⟨_, hK, _, _⟩ := kinv5 H hr0 (hR σ hs)
  obtain ⟨F, alloc⟩ := σ
  cases o with
  | put =>
    obtain ⟨k, v, rfl⟩ := sorts2 hsort
    refine ⟨fun _ p _ zf => Or.inl ⟨_, _, _, invoke_put5 H p k v zf F hK alloc⟩, fun ℓ h => ?_⟩
    obtain ⟨_, _, _, _, h, _⟩ := h; cases h
  | remove =>
    obtain ⟨k, rfl⟩ := sorts1 hsort
    refine ⟨fun ⟨s', ret, hok⟩ p _ zf => ?_, fun ℓ h => ?_⟩
    · obtain ⟨k', hk, h⟩ := hok
      simp only [List.cons.injEq, and_true] at hk; subst hk
      rcases h with ⟨_, h⟩ | ⟨⟨x, hx⟩, _⟩
      · cases h
      · exact Or.inl ⟨_, _, _, invoke_remove_present5 H p k zf F hK alloc ⟨x, hx⟩⟩
    · obtain ⟨k', hk, h⟩ := h
      simp only [List.cons.injEq, and_true] at hk; subst hk
      rcases h with ⟨habs, hl⟩ | ⟨_, _, h, _⟩
      · cases hl
        have habs' : ¬ ∃ x, [Val.str k, x] ∈ rows F m := habs
        have hf : ∀ p zf, invoke (LK H) ⟨F, alloc⟩ p o2 (argsRem k) [] zf = .fail C43.P2.KMapRun.absentL :=
          fun p zf => invoke_remove_absent5 H p k zf F hK alloc habs'
        refine ⟨fun p w zf => ?_, fun p zf => Or.inr (hf p zf)⟩
        cases w with
        | nil => exact Or.inr (Or.inl (hf p zf))
        | cons e w =>
          refine Or.inr (Or.inr ?_)
          show invoke (LK H) ⟨F, alloc⟩ p o2 (argsRem k) (e :: w) zf = .malformed
          apply invoke_malformed5 hK.op2
          cases e' : wellShaped (codeRemove5 m) (argsRem k) (e :: w)
          · rfl
          · have := (shape_remove5 e').2; cases this
      · cases h

/-- **A4** (`get`, `keys`). -/
theorem a4_5 {m o1 o2 c : Nat} (hr0 : Reachable (LK H) (σK5 m o1 o2 c)) {reach : State Formula Query → Prop}
    (hR : ∀ σ, reach σ → Steps (LK H) (σK5 m o1 o2 c) σ) :
    A4_5 (LK H) (KMap5 H).toTmpl5 (thK5 m o1 o2 c) reach := by
  intro σ hs q arg hsort hids
  obtain ⟨_, hK, _, _⟩ := kinv5 H hr0 (hR σ hs)
  cases q with
  | get =>
    obtain ⟨k, rfl⟩ := sorts1 hsort
    show OutEq ((Dec.proj 0).runQ (evalQ H (Query.up (C44.Acc.qGetM m)) (progS σ.F [m])
      (obsParams ([Val.str k].map AVal.atom)))) (C43.P2.kvObs .get (alphaK (thK5 m o1 o2 c) σ) [.str k])
    rw [evalQ_tf H rfl _ (by simp [obsParams, AVal.isAtom])]
    rw [show ∀ R, (Dec.proj 0).runQ R = .set (dedup (R.map fun t => [t.getD 0 .bot])) from fun _ => rfl]
    rw [show C43.P2.kvObs .get (alphaK (thK5 m o1 o2 c) σ) [.str k] = .set (kvGet (.str k) (rows σ.F m)) from rfl]
    show SetEq _ _
    intro x
    rw [mem_dedup, List.mem_map, kvGet, mem_dedup, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨v, _, hm, rfl, _⟩ := C44.Acc.mem_qGet.1 ht
      refine ⟨[.str k, v], by simpa [progS, obsParams, Params.down, AVal.atomOr] using hm, ?_⟩
      simp [obsParams, Params.down, AVal.atomOr]
    · rintro ⟨t, ht, he⟩
      obtain ⟨a, b, rfl⟩ := hK.typed t ht
      simp only at he
      split at he
      · rename_i hak
        cases he
        refine ⟨[.str b], C44.Acc.mem_qGet.2 ⟨.str b, rfl, ?_, by simp [obsParams, Params.down, AVal.atomOr],
          by simp [obsParams, Params.down, AVal.atomOr]⟩, rfl⟩
        rw [hak] at ht
        simpa [progS, obsParams, Params.down, AVal.atomOr] using ht
      · cases he
  | keys =>
    have harg : arg = [] := by
      cases arg with
      | nil => rfl
      | cons a l => simp [SKV, sortsMatch] at hsort
    subst harg
    show OutEq ((Dec.proj 0).runQ (evalQ H (Query.up (C44.Acc.qKeysM m)) (progS σ.F [m])
      (obsParams (([] : List Val).map AVal.atom)))) (C43.P2.kvObs .keys (alphaK (thK5 m o1 o2 c) σ) [])
    rw [evalQ_tf H rfl _ (by simp [obsParams, AVal.isAtom])]
    rw [show ∀ R, (Dec.proj 0).runQ R = .set (dedup (R.map fun t => [t.getD 0 .bot])) from fun _ => rfl]
    rw [show C43.P2.kvObs .keys (alphaK (thK5 m o1 o2 c) σ) [] = .set (kvKeys (rows σ.F m)) from rfl]
    show SetEq _ _
    intro x
    rw [mem_dedup, List.mem_map, kvKeys, mem_dedup, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, b, _, _, hm, rfl⟩ := C44.Acc.mem_qKeys.1 ht
      exact ⟨[a, b], by simpa [progS] using hm, rfl⟩
    · rintro ⟨t, ht, he⟩
      obtain ⟨a, b, rfl⟩ := hK.typed t ht
      simp only [Option.some.injEq] at he; subst he
      exact ⟨[.str a], C44.Acc.mem_qKeys.2 ⟨.str a, .str b, rfl, rfl, by simpa [progS] using ht, rfl⟩, rfl⟩

/-- **A1** (i), (iii), (iv). -/
theorem a1_5 {m o1 o2 c : Nat} {reach : State Formula Query → Prop} :
    (KMap5 H).A1_5 (rfL5E H) (thK5 m o1 o2 c) genesis reach where
  local_ := by
    intro σ σ' h r
    rw [kalpha, kalpha]
    by_cases hr : r = MAPR
    · subst hr; rw [alpha_MAPR, alpha_MAPR]; exact h m (by simp [KMap5, KMapS, STmpl5.toTmpl5, iS0])
    · rw [alpha_ne _ _ hr, alpha_ne _ _ hr]; exact SetEq.refl _
  equiv := by
    intro π hπ _ _ σ r
    show SetEq (alphaK (thetaRen5 π (thK5 m o1 o2 c)) ((renL5E hπ H).st σ) r) (renLL π (alphaK (thK5 m o1 o2 c) σ r))
    by_cases hr : r = MAPR
    · subst hr
      show SetEq (rows (σ.F.map (renL5E hπ H).fact) (π m)) (renLL π (rows σ.F m))
      rw [(renL5E hπ H).rows_ren hπ]; exact SetEq.refl _
    · rw [alpha_ne _ _ hr, alpha_ne _ _ hr]; exact SetEq.refl _
  ents := by
    intro σ _ e he
    simp [SKV] at he

/-- **A1(ii)**: α is in `Σ_S` on every K-reachable state (typed rows, `Inv_KV`). -/
theorem a1ii_5 {m o1 o2 c : Nat} (hg : C44.Acc.Gd m o1 o2 c) (hr0 : Reachable (LK H) (σK5 m o1 o2 c))
    {reach : State Formula Query → Prop} (hR : ∀ σ, reach σ → Steps (LK H) (σK5 m o1 o2 c) σ) :
    (KMap5 H).A1ii_5 (thK5 m o1 o2 c) reach := by
  intro σ hs
  have hf := func_inv5 H hg hr0 (hR σ hs)
  obtain ⟨_, hK, _, _⟩ := kinv5 H hr0 (hR σ hs)
  rw [kalpha]
  refine ⟨fun r hr => ?_, fun r hr t ht => ?_, fun I hI => ?_⟩
  · have : r ≠ MAPR := by simpa [SKV] using hr
    exact alpha_ne _ _ this
  · have hr' : r = MAPR := by simpa [SKV] using hr
    subst hr'
    rw [alpha_MAPR] at ht
    obtain ⟨a, b, rfl⟩ := hK.typed t ht
    rfl
  · have hI' : I = invKV := by simpa [SKV] using hI
    subst hI'
    exact C44.Acc.eval_invKV_of (h := MAPR) (fun a b b' h1 h2 => hf a b b' h1 h2)

/-- **T1** (`η(Map) = Map`, `V_S = V_K = [Map]`). -/
theorem t1_5 {m o1 o2 c : Nat} {reach : State Formula Query → Prop} :
    (KMap5 H).T1_5 (thK5 m o1 o2 c) reach where
  inj := by simp [KMap5]
  sub := fun h hh => hh
  rel := by
    intro σ _ r hr
    have hr' : r = MAPR := by simpa [SKV] using hr
    subst hr'
    rw [kalpha, alpha_MAPR]; exact SetEq.refl _

theorem rows_dp5 {F F' : List (Fact Formula Query)} {h : Nat} {t : List Val} :
    t ∈ rows (F'.filter (fun f => decide (f ∉ F))) h ↔ t ∈ rows F' h ∧ t ∉ rows F h := by
  rw [mem_rows5, mem_rows5, mem_rows5, List.mem_filter, decide_eq_true_eq]

theorem scope_TKV5 (m : Nat) {h : Nat} (hh : h ∈ scope (LK H) (TKV5 m)) : h = m := by
  simpa [scope, LK, L5, TKV5, Formula.refs_up, C44.Acc.TKVM, C43.Formula.refs, C43.Ref.head] using hh

theorem m_scope_TKV5 (m : Nat) : m ∈ scope (LK H) (TKV5 m) := by
  simp [scope, LK, L5, TKV5, Formula.refs_up, C44.Acc.TKVM, C43.Formula.refs, C43.Ref.head]

theorem scope_invKV5 (m : Nat) {h : Nat} (hh : h ∈ scope (LK H) (Formula.up (C44.Acc.invKVh m))) : h = m := by
  simpa [scope, LK, L5, Formula.refs_up, C44.Acc.invKVh, C43.Formula.refs, C43.Ref.head] using hh

/-- **T2** for `Inv_KV`, by the own guard `T_KV` (transition form; the obligation holds for all
finite fact sets, every principal, every `invoked`). -/
theorem t2_5 {m o1 o2 c : Nat} : (KMap5 H).T2_5 (LK H) Formula.up (thK5 m o1 o2 c) (σK5 m o1 o2 c) := by
  intro I hI
  have hI' : I = invKV := by simpa [SKV] using hI
  subst hI'
  have hren : C43.Formula.ren ((KMap5 H).etaF5 (thK5 m o1 o2 c)) invKV = C44.Acc.invKVh m := rfl
  refine ⟨c, TKV5 m, by simp [σK5, FK5, KMap5], ?_, ?_, Or.inr ?_⟩
  · intro h hh
    rw [scope_TKV5 H m hh]
    show m ∈ [m]; simp
  · intro h hh
    rw [hren] at hh
    rw [scope_invKV5 H m hh]
    exact m_scope_TKV5 H m
  · intro F F' p o hF hT
    rw [hren] at hF ⊢
    have hp05 : ∀ a ∈ p05.args, a.isAtom = true := by simp [p05]
    have hcp : ∀ a ∈ (conParams p o).args, a.isAtom = true := by simp [conParams]
    change eval H _ _ _ = true at hF hT
    change eval H _ _ _ = true
    rw [eval_tf H rfl _ hp05] at hF ⊢
    apply C44.Acc.eval_invKV_of'
    intro a b b' ha hb hb' h1 h2
    simp only [plainS5] at h1 h2
    have hF' : ∀ {x y : Val}, x.srt? = some .str → y.srt? = some .str → [a, x] ∈ rows F m →
        [a, y] ∈ rows F m → x = y :=
      fun hx hy hx' hy' => C44.Acc.eval_invKV_imp hF ha hx hy (by simpa [plainS5] using hx')
        (by simpa [plainS5] using hy')
    by_cases d1 : [a, b] ∈ rows F m
    · by_cases d2 : [a, b'] ∈ rows F m
      · exact hF' hb hb' d1 d2
      · exact (eval_TKV5_imp H hcp hT ha hb' hb (by simpa [conS] using rows_dp5.2 ⟨h2, d2⟩)
          (by simpa [conS] using h1)).symm
    · exact eval_TKV5_imp H hcp hT ha hb hb' (by simpa [conS] using rows_dp5.2 ⟨h1, d1⟩)
        (by simpa [conS] using h2)

/-- **A0** (ii)–(v). -/
theorem a0_5 {m o1 o2 c : Nat} (hg : C44.Acc.Gd m o1 o2 c) :
    (KMap5 H).A0_5 (thK5 m o1 o2 c) genesis (σK5 m o1 o2 c) .frozen .strict where
  init := by
    refine ⟨id, fun a b h => h, fun b => ⟨b, rfl⟩, fun r => ?_⟩
    show SetEq (if r = MAPR then rows (FK5 m o1 o2 c) m else []) (renLL id [])
    have h0 : rows (FK5 m o1 o2 c) m = [] := rfl
    rw [h0]; split <;> exact SetEq.refl _
  vk := by
    intro h hh
    have hh' : h = m := by change h ∈ [m] at hh; simpa using hh
    subst hh'
    obtain ⟨⟨g1, _, _, _⟩, _⟩ := hg
    refine ⟨⟨[.str, .str], by simp [σK5, FK5, KMap5]⟩, by simp [σK5], ?_⟩
    simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]
    omega
  seals := by
    intro h hh o ho
    have hh' : h = m := by change h ∈ [m] at hh; simpa using hh
    subst hh'
    obtain ⟨⟨g1, g2, g3, _⟩, hd⟩ := hg
    simp [σK5, FK5] at ho
    rcases ho with rfl | rfl
    · refine ⟨?_, C44.Acc.pK, codePut5 h, by simp [σK5, FK5]⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
    · refine ⟨?_, C44.Acc.pK, codeRemove5 h, by simp [σK5, FK5]⟩
      simp only [genesis, genesisIds, List.mem_cons, List.not_mem_nil, or_false]; omega
  strictG := by
    intro _ g a b H' k b0 b1 rev hm
    simp [σK5, FK5] at hm

theorem a5_5 {m o1 o2 c : Nat} {A : Alloc5 Formula Query} {allowed : State Formula Query → Commit5 Formula Query → Prop}
    {reach : State Formula Query → Prop} : (KMap5 H).A5_5 (LK H) (thK5 m o1 o2 c) A allowed reach := by
  intro σ _ κ σ' outs ms _ _ e he
  simp [SKV] at he

theorem strict_5 {m o1 o2 c : Nat} : SetEq ((KMap5 H).VK (thK5 m o1 o2 c)) ((KMap5 H).VS (thK5 m o1 o2 c)) := by
  show SetEq [m] [m]; exact SetEq.refl _

end Cond

/-! ## RC-23: `K_map` accommodates `S_KV` on C-5 -/

/-- **RC-23 (first of four): `S_KV` is accommodated by `K_map` on C-5's machine** — FS-14's
complete per-template body (A0–A5, A1(ii), T1, T2), frozen, strictly transparent, strict, Γ = σ_g,
for **every allocator of FS-0's class** `Adm5`, on `L5 H E₅^{64}`, every `H`. -/
theorem accKFull5_KMap (H : Str → Str) :
    AccKFull5 (LK H) (rfL5E H) Formula.up (Adm5 (LK H)) frozen5 .frozen .strict .strict genesis (KMap5 H) := by
  intro A hA
  obtain ⟨m, o1, o2, c, hg, hI⟩ := instantiate_KMap5 H hA
  have hr0 : Reachable (LK H) (σK5 m o1 o2 c) := runScript5_steps _ _ _ _ _ hI
  have hR : ∀ σ, KReach5 (LK H) A (frozen5 A (thK5 m o1 o2 c)) (σK5 m o1 o2 c) σ →
      Steps (LK H) (σK5 m o1 o2 c) σ := fun σ h => kreach5_steps h
  exact ⟨thK5 m o1 o2 c, σK5 m o1 o2 c, hI, a0_5 H hg, a1_5 H, a1ii_5 H hg hr0 hR, a2_5 H hg hr0,
    a3_5 H hr0 hR, a4_5 H hr0 hR, a5_5 H, fun _ => ⟨t1_5 H, t2_5 H⟩, fun _ => strict_5 H⟩

/-- The `AccK5` form (so `thG_op5_L5E` applies). -/
theorem accK5_KMap (H : Str → Str) :
    AccK5 (LK H) (rfL5E H) (Adm5 (LK H)) frozen5 .frozen .strict .strict genesis (KMap5 H) :=
  (accKFull5_KMap H).toAccK5

end Quintessence.C5.KM
