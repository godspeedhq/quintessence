import Quintessence.Checker.I6Tmpl
import Quintessence.Checker.Log
import Quintessence.Checker.C11Tmpl
import Quintessence.C5.ThG

/-!
# A0–A6 checker: A0 (installation) by evaluation, and a renaming transfer

Status: **Machine-checked** (no `sorry`, no `native_decide`, no added axiom).

* `A0Prop L A script Γ τ strict K` — FS-14 A0 for one allocator `A`, in the form of
  `C5/ThGOp.A0_5` (ii)–(v) plus (i′): the script, run from `Γ` by `runScript5` under `A`, yields
  exactly `K.σ₀`; `α(σ₀) = S.init`; every head of `V_K` is registered in mode τ with owner `K.p`,
  allocated by the script (in `σ₀.alloc`, not in `Γ.alloc`); every `SEAL` on `V_K` names an
  installed program minted by the script; under `strict`, no `GRANT` names a head of `V_K`.
  (A0_5's (i) allows `α(σ₀) ≅ π·init`; here equality, which implies it with π = id.)
* `a0check`, **`a0check_sound`**: the decidable check and its soundness.
* **`a0_I6`**, **`a0_C11`**: A0 holds for both templates under the canonical allocator `Acan…`
  (one meta-commit: `register` the five heads, `installOpS` each program with the heads as batch
  placeholders, `seal` each head to the programs that write it). The script's output is the
  `σ₀` from which the bounded checks start.
* **`a0skel_ren`**: the A0 skeleton (`vk`, `seals`, `strictG`) is invariant under every injective
  renaming π of the Idents in `rel`/`seal`/`op`/`grant` facts, `Γ.alloc`, `σ₀.alloc` and `V_K`.
  **Not established**: that every admissible allocator's script run is such a π-image of the
  canonical one. That needs an L₆ renaming `C5.LRen (L6 H c) π` with `MetaOK` (for
  `C5.LRen.runScript5_conj`); the repository has it for L₅ only (`renL5E`). So A0 is checked for
  the canonical allocator, not for all allocators.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 0

namespace Quintessence.Checker.A0

open Quintessence.C43 (Val Srt Str Mode Kind genesisIds PH)
open Quintessence.C5 (Logic5 Fact Code State MetaOpP Alloc5 Commit5 Theta5 runScript5)
open Quintessence.C6
open Quintessence.Checker

variable {S : TSys}

/-- FS-14 **A0** for one allocator (see the module docstring). -/
structure A0Prop (L : Logic5 Formula6 Query6) (A : Alloc5 Formula6 Query6)
    (script : List (Theta5 → Commit5 Formula6 Query6)) (Γ : St6) (τ : Mode) (strict : Bool)
    (K : Template6 S) : Prop where
  run : ∃ θ, runScript5 L A Γ [] script = some (θ, K.σ₀)
  init : K.alpha K.σ₀ = some S.init
  vk : ∀ h ∈ K.VK, (∃ s, Fact.rel h K.p τ s ∈ K.σ₀.F) ∧ h ∈ K.σ₀.alloc ∧ h ∉ Γ.alloc
  seals : ∀ h ∈ K.VK, ∀ o, Fact.seal h o ∈ K.σ₀.F → o ∉ Γ.alloc ∧ ∃ q c, Fact.op o q c ∈ K.σ₀.F
  strictG : strict = true → ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ K.σ₀.F →
    ∀ h ∈ H, h ∉ K.VK

def isRelOf (h p : Nat) (τ : Mode) : Fact Formula6 Query6 → Bool
  | .rel r q m _ => decide (r = h) && decide (q = p) && decide (m = τ)
  | _ => false

def isOpOf (o : Nat) : Fact Formula6 Query6 → Bool
  | .op o' _ _ => decide (o' = o)
  | _ => false

def factOK (Γ : St6) (σ : St6) (VK : List Nat) (strict : Bool) : Fact Formula6 Query6 → Bool
  | .seal h o => !decide (h ∈ VK) || (decide (o ∉ Γ.alloc) && σ.F.any (isOpOf o))
  | .grant _ _ _ H _ _ _ _ => !strict || H.all (fun h => decide (h ∉ VK))
  | _ => true

/-- The A0 skeleton check (vk, seals, strictG). -/
def skelCheck (Γ σ : St6) (VK : List Nat) (p : Nat) (τ : Mode) (strict : Bool) : Bool :=
  VK.all (fun h => σ.F.any (isRelOf h p τ) && decide (h ∈ σ.alloc) && decide (h ∉ Γ.alloc)) &&
  σ.F.all (factOK Γ σ VK strict)

def a0check (L : Logic5 Formula6 Query6) (A : Alloc5 Formula6 Query6)
    (script : List (Theta5 → Commit5 Formula6 Query6)) (Γ : St6) (τ : Mode) (strict : Bool)
    (K : Template6 S) : Bool :=
  (match runScript5 L A Γ [] script with
   | some (_, σ) => decide (σ = K.σ₀)
   | none => false) &&
  decide (K.alpha K.σ₀ = some S.init) && skelCheck Γ K.σ₀ K.VK K.p τ strict

/-- The skeleton as a proposition. -/
structure Skel (Γ σ : St6) (VK : List Nat) (p : Nat) (τ : Mode) (strict : Bool) : Prop where
  vk : ∀ h ∈ VK, (∃ s, Fact.rel h p τ s ∈ σ.F) ∧ h ∈ σ.alloc ∧ h ∉ Γ.alloc
  seals : ∀ h ∈ VK, ∀ o, Fact.seal h o ∈ σ.F → o ∉ Γ.alloc ∧ ∃ q c, Fact.op o q c ∈ σ.F
  strictG : strict = true → ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ.F →
    ∀ h ∈ H, h ∉ VK

theorem skelCheck_sound {Γ σ : St6} {VK : List Nat} {p : Nat} {τ : Mode} {strict : Bool}
    (h : skelCheck Γ σ VK p τ strict = true) : Skel Γ σ VK p τ strict := by
  simp only [skelCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hf⟩ := h
  refine ⟨fun x hx => ?_, fun x hx o hs => ?_, fun hst g a b H k b0 b1 rev hg y hy => ?_⟩
  · obtain ⟨⟨⟨f, hfm, hr⟩, ha⟩, hn⟩ := hv x hx
    refine ⟨?_, ha, hn⟩
    cases f with
    | rel r q m s =>
      simp only [isRelOf, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hr
      exact ⟨s, hfm⟩
    | _ => simp [isRelOf] at hr
  · have := hf _ hs
    simp only [factOK, hx, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true] at this
    obtain ⟨hn, f, hfm, hop⟩ := this
    refine ⟨hn, ?_⟩
    cases f with
    | op o' q c =>
      simp only [isOpOf, decide_eq_true_eq] at hop
      subst hop; exact ⟨q, c, hfm⟩
    | _ => simp [isOpOf] at hop
  · have := hf _ hg
    simp only [factOK, hst, Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at this
    exact this y hy

/-- **Soundness of the A0 check.** -/
theorem a0check_sound {L : Logic5 Formula6 Query6} {A : Alloc5 Formula6 Query6}
    {script : List (Theta5 → Commit5 Formula6 Query6)} {Γ : St6} {τ : Mode} {strict : Bool}
    {K : Template6 S} (h : a0check L A script Γ τ strict K = true) : A0Prop L A script Γ τ strict K := by
  unfold a0check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hi⟩, hs⟩ := h
  have sk := skelCheck_sound hs
  refine ⟨?_, hi, sk.vk, sk.seals, sk.strictG⟩
  split at hr
  · rename_i θ σ he
    simp only [decide_eq_true_eq] at hr
    exact ⟨θ, hr ▸ he⟩
  · cases hr

/-! ## Renaming transfer of the skeleton -/

/-- π on the Ident fields that A0 reads (codes, user facts, guards and names are left alone: A0
does not read them). -/
def renF0 (π : Nat → Nat) : Fact Formula6 Query6 → Fact Formula6 Query6
  | .rel r p m s => .rel (π r) p m s
  | .seal h o => .seal (π h) (π o)
  | .op o p c => .op (π o) p c
  | .grant g a b H k b0 b1 rev => .grant (π g) a b (H.map π) k b0 b1 rev
  | f => f

def renS0 (π : Nat → Nat) (σ : St6) : St6 := ⟨σ.F.map (renF0 π), σ.alloc.map π⟩

theorem mem_map_inj {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {x : Nat} {l : List Nat} :
    π x ∈ l.map π ↔ x ∈ l := by
  constructor
  · intro h; obtain ⟨y, hy, he⟩ := List.mem_map.1 h; rw [← hπ _ _ he]; exact hy
  · exact List.mem_map_of_mem

/-- **The A0 skeleton is invariant under injective renaming.** -/
theorem a0skel_ren {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {Γ σ : St6} {VK : List Nat}
    {p : Nat} {τ : Mode} {strict : Bool} (h : Skel Γ σ VK p τ strict) :
    Skel (renS0 π Γ) (renS0 π σ) (VK.map π) p τ strict := by
  refine ⟨fun x hx => ?_, fun x hx o hs => ?_, fun hst g a b H k b0 b1 rev hg y hy => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨⟨s, hs⟩, ha, hn⟩ := h.vk y hy
    refine ⟨⟨s, List.mem_map.2 ⟨_, hs, rfl⟩⟩, List.mem_map_of_mem ha, ?_⟩
    simp only [renS0]; rw [mem_map_inj hπ]; exact hn
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hs
    cases f with
    | «seal» h' o' =>
      simp only [renF0, Fact.seal.injEq] at hfe
      obtain ⟨he1, rfl⟩ := hfe
      obtain rfl := hπ _ _ he1
      obtain ⟨hn, q, c, hop⟩ := h.seals h' hy o' hf
      refine ⟨?_, q, c, List.mem_map.2 ⟨_, hop, rfl⟩⟩
      simp only [renS0]; rw [mem_map_inj hπ]; exact hn
    | rel => simp [renF0] at hfe
    | op => simp [renF0] at hfe
    | grant => simp [renF0] at hfe
    | user => simp [renF0] at hfe
    | guard => simp [renF0] at hfe
    | name => simp [renF0] at hfe
  · obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hg
    cases f with
    | grant g' a' b' H' k' c0 c1 r' =>
      simp only [renF0, Fact.grant.injEq] at hfe
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfe
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      rw [mem_map_inj hπ]
      exact h.strictG hst g' a' b' H' k' c0 c1 r' hf z hz
    | rel => simp [renF0] at hfe
    | op => simp [renF0] at hfe
    | «seal» => simp [renF0] at hfe
    | user => simp [renF0] at hfe
    | guard => simp [renF0] at hfe
    | name => simp [renF0] at hfe

/-! ## The scripts -/

abbrev LE := L6E id (cost6 id)
abbrev LR := L6 id (cost6 id)

/-- A one-commit installation script for a template whose five heads are `h0..h0+4` and whose
programs (with the heads they write) are `ps`: `register`, `installOpS` with the heads as batch
placeholders (slots `1..5`), `seal`. -/
def scriptOps (sorts : List (List Srt)) (h0 : Nat) (ps : List (Nat × Code Formula6 Query6 × List Nat)) :
    List (MetaOpP Formula6 Query6) :=
  let g : Nat → Nat := fun i => if h0 ≤ i ∧ i < h0 + 5 then i - h0 + 1 else i
  let sub : List (Nat × PH) := (List.range 5).map (fun k => (k + 1, .ph 0 k))
  [.register sorts .frozen] ++
  ps.map (fun e => .installOpS (Quintessence.C5.Code.subst LE g e.2.1) sub) ++
  (ps.zipIdx).flatMap (fun x => x.1.2.2.map (fun h => .seal (.ph 0 (h - h0)) (.ph (x.2 + 1) 0)))

/-- The canonical allocator: the meta-commit's mints are the given list. -/
def Acan (M : List Nat) : Alloc5 Formula6 Query6 := ⟨fun _ _ _ _ _ _ => 0, fun _ _ _ => M⟩

def genesis6 : St6 := Quintessence.C5.genesis

def scriptI6 : List (Theta5 → Commit5 Formula6 Query6) :=
  [fun _ => .mc I6.pK (scriptOps (I6.headSorts.map Prod.snd) 11 I6.progs)]

def scriptC11 : List (Theta5 → Commit5 Formula6 Query6) :=
  [fun _ => .mc C11.pK (scriptOps (C11.headSorts.map Prod.snd) 41 C11.progs)]

theorem a0check_I6 :
    a0check LE (Acan (I6.heads ++ I6.progs.map Prod.fst)) scriptI6 genesis6 .frozen true (I6.tmpl 1) = true := by
  decide +kernel

theorem a0check_C11 :
    a0check LE (Acan (C11.heads ++ C11.progs.map Prod.fst)) scriptC11 genesis6 .frozen true (C11.tmpl 2) = true := by
  decide +kernel

/-- **A0 for V4-I6** (one key), canonical allocator, reference evaluator. -/
theorem a0_I6 : A0Prop LR (Acan (I6.heads ++ I6.progs.map Prod.fst)) scriptI6 genesis6 .frozen true (I6.tmpl 1) := by
  rw [show LR = LE from (L6E_eq _ _).symm]; exact a0check_sound a0check_I6

/-- **A0 for the V4-C11 namespace template** (two names), canonical allocator, reference evaluator. -/
theorem a0_C11 : A0Prop LR (Acan (C11.heads ++ C11.progs.map Prod.fst)) scriptC11 genesis6 .frozen true (C11.tmpl 2) := by
  rw [show LR = LE from (L6E_eq _ _).symm]; exact a0check_sound a0check_C11

end Quintessence.Checker.A0

#eval Quintessence.Checker.logAxioms [``Quintessence.Checker.A0.a0check_sound, ``Quintessence.Checker.A0.a0skel_ren, ``Quintessence.Checker.A0.a0_I6, ``Quintessence.Checker.A0.a0_C11]
