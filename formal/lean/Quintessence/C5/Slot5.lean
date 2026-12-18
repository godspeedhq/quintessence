import Quintessence.C5.Lemmas5

/-!
# Spec issue 35 (repair): FS-11.1 slot syntax for C-5 templates; `KFix5` proved, not assumed

Status: **Machine-checked** (phase 11). Spec: `foundations/candidates/C-5.4.md` FS-11.1 (unchanged
from C-4.12: an installation script is a list of commits *written with slot names*; a slot `x ↦ (k, j)`
denotes the `j`-th Ident minted by script commit `k`), FS-14, FS-15 G1b′, §3.3 RC-21. C-4.12
originals: `C43/Phase2/Framework.lean` (`SCommit`, `SCommit.ren`, `instS`, `slotsOK`, `runScript`),
`C44/Accommodation2/ThGCl.lean` (`KFix` from "π fixes every Ident written in K").

Phase 5–10 modelled a script commit as an arbitrary function `Theta5 → Commit5` (`Tmpl5.script`), so
`KFix5` (π commutes with the script, `V_K`, `Q`) was a hypothesis of every Th-G theorem (spec
issue 35). This module adds the **syntactic subclass**:

* `Commit5.subst L f` — Ident substitution in a commit at every Ident position (invocation: the
  program Ident, every Ident inside an atom or `Rel` argument and inside a witness; meta-commit:
  `MetaOpP.subst`, i.e. every `PH` literal, every slot key of `installOpS`/`installGuardS`, and every
  Ident inside a code or constraint, through `Code.subst`/`Logic5.renF`);
* `instS5 slots θ` — C-4.12's `instS` on C-5's `Theta5`;
* `STmpl5` — a template written as syntax: script commits, a slot table, `V_K` as a list of Idents
  (slots allowed), one query per observer; `STmpl5.toTmpl5 L` is the `Tmpl5` it denotes (commit
  `k` at θ is `c_k[instS θ]`, observer arguments by M-in on atoms);
* **`STmpl5.kfix`** — for every injective π with a meta-compatible logic renaming, if π fixes
  every Ident written in the template (`STmpl5.ids`, slot keys included, and the Idents of each
  observer query), then `KFix5 R (K.toTmpl5 L)` holds; **`STmpl5.uniform`** packages it as
  `Uniform5` (fixing every Ident below a bound suffices), which is what G1b′ needs.

Deviation recorded (spec issue 36): C-4.12's `runScript` fails on an unresolved slot (`slotsOK`);
here an unresolved slot denotes its own name. This only lets *more* syntactic templates instantiate,
so negative results over `STmpl5` (G1b′) are at least as strong as over C-4.12's class.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds PH Mode Kind)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## Substitution in commits -/

/-- Ident substitution in a meta-operation with placeholders (every Ident position, slot keys of
`installOpS`/`installGuardS` included). -/
def MetaOpP.subst (L : Logic5 Fm Qm) (f : Nat → Nat) : MetaOpP Fm Qm → MetaOpP Fm Qm :=
  MetaOpP.ren5 (L.renF f) (Code.subst L f) f

/-- Ident substitution in a commit (C-4.12 `SCommit.ren`). -/
def Commit5.subst (L : Logic5 Fm Qm) (f : Nat → Nat) : Commit5 Fm Qm → Commit5 Fm Qm
  | .inv p o args w => .inv p (f o) (args.map (AVal.ren f)) (wren5 f w)
  | .mc p ops => .mc p (ops.map (MetaOpP.subst L f))

/-- Every Ident written in a meta-operation (slot keys included). -/
def MetaOpP.ids (L : Logic5 Fm Qm) : MetaOpP Fm Qm → List Nat
  | .register _ _ => []
  | .installOp code => code.idents L
  | .seal r o => r.lits ++ o.lits
  | .unseal r o => r.lits ++ o.lits
  | .installGuard code g => L.idents code ++ g.lits
  | .removeGuard c => c.lits
  | .grant _ H _ _ _ _ => H.flatMap PH.lits
  | .revoke g => g.lits
  | .name _ r => r.lits
  | .unname _ => []
  | .installOpS code sub => code.idents L ++ sub.flatMap (fun e => e.1 :: e.2.lits)
  | .installGuardS code sub g => L.idents code ++ sub.flatMap (fun e => e.1 :: e.2.lits) ++ g.lits

/-- Every Ident written in a commit (C-4.12 `SCommit.idents`, slot keys included). -/
def Commit5.ids (L : Logic5 Fm Qm) : Commit5 Fm Qm → List Nat
  | .inv _ o args w => o :: argIdents args w
  | .mc _ ops => ops.flatMap (MetaOpP.ids L)

/-- The substitution laws of a logic (part of `LRen.MetaOK`). -/
structure SubstLaws (L : Logic5 Fm Qm) : Prop where
  renF_comp : ∀ f g φ, L.renF g (L.renF f φ) = L.renF (g ∘ f) φ
  renQ_comp : ∀ f g q, L.renQ g (L.renQ f q) = L.renQ (g ∘ f) q
  renF_congr : ∀ f g φ, (∀ x ∈ L.idents φ, f x = g x) → L.renF f φ = L.renF g φ
  renQ_congr : ∀ f g q, (∀ x ∈ L.identsQ q, f x = g x) → L.renQ f q = L.renQ g q

theorem LRen.MetaOK.laws {L : Logic5 Fm Qm} {π : Nat → Nat} {R : LRen L π} (hM : R.MetaOK) :
    SubstLaws L := ⟨hM.renF_comp, hM.renQ_comp, hM.renF_congr, hM.renQ_congr⟩

theorem PH.ren_comp5 (f g : Nat → Nat) (x : PH) : PH.ren g (PH.ren f x) = PH.ren (g ∘ f) x := by
  cases x <;> rfl

theorem PH.ren_congr5 {f g : Nat → Nat} (x : PH) (h : ∀ y ∈ x.lits, f y = g y) : PH.ren f x = PH.ren g x := by
  cases x with
  | lit y => simp only [PH.ren]; rw [h y (by simp [PH.lits])]
  | ph i j => rfl

theorem renLL_comp5 (f g : Nat → Nat) (R : List (List Val)) : renLL g (renLL f R) = renLL (g ∘ f) R := by
  simp [renLL, List.map_map, Function.comp_def, C43.Val.ren_comp]

theorem AVal.ren_comp5 (f g : Nat → Nat) (a : AVal) : AVal.ren g (AVal.ren f a) = AVal.ren (g ∘ f) a := by
  cases a with
  | atom v => simp only [AVal.ren, C43.Val.ren_comp]
  | rel R => simp only [AVal.ren, renLL_comp5]

theorem wren5_comp (f g : Nat → Nat) (w : List (Nat × List Val)) : wren5 g (wren5 f w) = wren5 (g ∘ f) w := by
  simp [wren5, List.map_map, Function.comp_def, C43.Val.ren_comp]

theorem Val.ren_congr_ids {f g : Nat → Nat} {v : Val} (h : ∀ i, v = .id i → f i = g i) : v.ren f = v.ren g := by
  cases v <;> simp_all [Val.ren]

theorem vals_ren_congr {f g : Nat → Nat} (vs : List Val) (h : ∀ i ∈ vs.filterMap Val.ident?, f i = g i) :
    vs.map (Val.ren f) = vs.map (Val.ren g) := by
  apply List.map_congr_left
  intro v hv
  apply Val.ren_congr_ids
  intro i hi; subst hi
  exact h i (List.mem_filterMap.2 ⟨_, hv, rfl⟩)

theorem AVal.ren_congr5 {f g : Nat → Nat} (a : AVal) (h : ∀ i ∈ a.idents, f i = g i) :
    AVal.ren f a = AVal.ren g a := by
  cases a with
  | atom v =>
    simp only [AVal.ren]; congr 1
    apply Val.ren_congr_ids; intro i hi; subst hi; exact h i (by simp [AVal.idents, Val.ident?])
  | rel R =>
    simp only [AVal.ren, renLL]; congr 1
    apply List.map_congr_left
    intro t ht
    apply vals_ren_congr
    intro i hi
    apply h
    simp only [AVal.idents, List.mem_filterMap] at hi ⊢
    obtain ⟨v, hv, e⟩ := hi
    exact ⟨v, List.mem_flatten.2 ⟨t, ht, hv⟩, e⟩

section Laws
variable {L : Logic5 Fm Qm} (hL : SubstLaws L)
include hL

theorem Code.subst_congr5 {f g : Nat → Nat} (c : Code Fm Qm) (h : ∀ x ∈ c.idents L, f x = g x) :
    Code.subst L f c = Code.subst L g c := by
  obtain ⟨Asig, W, Rd, Wsig, β, G, N, Dl, In, Out⟩ := c
  simp only [Code.idents, List.mem_append, List.mem_flatMap, List.mem_cons] at h
  simp only [Code.subst, Code.mk.injEq]
  refine ⟨trivial, ?_, ?_, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.map_congr_left (fun x hx => h x (by simp [hx]))
  · exact List.map_congr_left (fun x hx => h x (by simp [hx]))
  · refine List.map_congr_left (fun e he => ?_)
    rw [hL.renF_congr f g e.2 (fun x hx => h x (by
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, he, hx⟩))))))]
  · refine List.map_congr_left (fun q hq => ?_)
    exact hL.renQ_congr f g q (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, hx⟩)))))
  · refine List.map_congr_left (fun d hd => ?_)
    rw [h d.1 (Or.inl (Or.inl (Or.inr ⟨d, hd, Or.inl rfl⟩))),
      hL.renQ_congr f g d.2 (fun x hx => h x (Or.inl (Or.inl (Or.inr ⟨d, hd, Or.inr hx⟩))))]
  · refine List.map_congr_left (fun d hd => ?_)
    rw [h d.1 (Or.inl (Or.inr ⟨d, hd, Or.inl rfl⟩)),
      hL.renQ_congr f g d.2 (fun x hx => h x (Or.inl (Or.inr ⟨d, hd, Or.inr hx⟩)))]
  · refine List.map_congr_left (fun q hq => ?_)
    exact hL.renQ_congr f g q (fun x hx => h x (Or.inr ⟨q, hq, hx⟩))

theorem sub_congr5 {f g : Nat → Nat} (sub : List (Nat × PH))
    (h : ∀ x ∈ sub.flatMap (fun e => e.1 :: e.2.lits), f x = g x) :
    sub.map (fun e => (f e.1, e.2.ren f)) = sub.map (fun e => (g e.1, e.2.ren g)) := by
  apply List.map_congr_left
  intro e he
  have h1 : f e.1 = g e.1 := h _ (List.mem_flatMap.2 ⟨e, he, List.mem_cons_self⟩)
  have h2 := PH.ren_congr5 (f := f) (g := g) e.2 (fun y hy =>
    h _ (List.mem_flatMap.2 ⟨e, he, List.mem_cons_of_mem _ hy⟩))
  rw [h1, h2]

theorem MetaOpP.subst_congr5 {f g : Nat → Nat} (op : MetaOpP Fm Qm) (h : ∀ x ∈ op.ids L, f x = g x) :
    MetaOpP.subst L f op = MetaOpP.subst L g op := by
  cases op with
  | register s m => rfl
  | installOp code =>
    simp only [MetaOpP.subst, MetaOpP.ren5]; rw [Code.subst_congr5 hL code h]
  | «seal» r o =>
    simp only [MetaOpP.ids, List.mem_append] at h
    simp only [MetaOpP.subst, MetaOpP.ren5]
    rw [PH.ren_congr5 r (fun y hy => h y (Or.inl hy)), PH.ren_congr5 o (fun y hy => h y (Or.inr hy))]
  | «unseal» r o =>
    simp only [MetaOpP.ids, List.mem_append] at h
    simp only [MetaOpP.subst, MetaOpP.ren5]
    rw [PH.ren_congr5 r (fun y hy => h y (Or.inl hy)), PH.ren_congr5 o (fun y hy => h y (Or.inr hy))]
  | installGuard code gg =>
    simp only [MetaOpP.ids, List.mem_append] at h
    simp only [MetaOpP.subst, MetaOpP.ren5]
    rw [hL.renF_congr f g code (fun y hy => h y (Or.inl hy)), PH.ren_congr5 gg (fun y hy => h y (Or.inr hy))]
  | removeGuard c =>
    simp only [MetaOpP.subst, MetaOpP.ren5]; rw [PH.ren_congr5 c h]
  | grant b H k b0 b1 rev =>
    simp only [MetaOpP.ids, List.mem_flatMap] at h
    simp only [MetaOpP.subst, MetaOpP.ren5]
    congr 1
    exact List.map_congr_left (fun x hx => PH.ren_congr5 x (fun y hy => h y ⟨x, hx, hy⟩))
  | revoke gg =>
    simp only [MetaOpP.subst, MetaOpP.ren5]; rw [PH.ren_congr5 gg h]
  | name s r =>
    simp only [MetaOpP.subst, MetaOpP.ren5]; rw [PH.ren_congr5 r h]
  | unname s => rfl
  | installOpS code sub =>
    simp only [MetaOpP.ids, List.mem_append] at h
    simp only [MetaOpP.subst, MetaOpP.ren5]
    rw [Code.subst_congr5 hL code (fun y hy => h y (Or.inl hy)), sub_congr5 hL sub (fun y hy => h y (Or.inr hy))]
  | installGuardS code sub gg =>
    simp only [MetaOpP.ids, List.mem_append] at h
    simp only [MetaOpP.subst, MetaOpP.ren5]
    rw [hL.renF_congr f g code (fun y hy => h y (Or.inl (Or.inl hy))),
      sub_congr5 hL sub (fun y hy => h y (Or.inl (Or.inr hy))), PH.ren_congr5 gg (fun y hy => h y (Or.inr hy))]

theorem Commit5.subst_congr5 {f g : Nat → Nat} (c : Commit5 Fm Qm) (h : ∀ x ∈ c.ids L, f x = g x) :
    Commit5.subst L f c = Commit5.subst L g c := by
  cases c with
  | inv p o args w =>
    simp only [Commit5.ids, List.mem_cons, argIdents, List.mem_append] at h
    simp only [Commit5.subst]
    rw [h o (Or.inl rfl)]
    congr 1
    · apply List.map_congr_left
      intro a ha
      exact AVal.ren_congr5 a (fun i hi => h i (Or.inr (Or.inl (List.mem_flatMap.2 ⟨a, ha, hi⟩))))
    · simp only [wren5]
      apply List.map_congr_left
      intro e he
      congr 1
      apply vals_ren_congr
      intro i hi
      apply h i (Or.inr (Or.inr _))
      simp only [List.mem_filterMap] at hi ⊢
      obtain ⟨v, hv, e'⟩ := hi
      exact ⟨v, List.mem_flatMap.2 ⟨e, he, hv⟩, e'⟩
  | mc p ops =>
    simp only [Commit5.ids, List.mem_flatMap] at h
    simp only [Commit5.subst]
    congr 1
    exact List.map_congr_left (fun op hop => MetaOpP.subst_congr5 hL op (fun x hx => h x ⟨op, hop, hx⟩))

end Laws

/-! ## The renaming of a substituted commit -/

namespace LRen
variable {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π) (hM : R.MetaOK)
include hM

theorem code_subst5 (f : Nat → Nat) (c : Code Fm Qm) : R.code (Code.subst L f c) = Code.subst L (π ∘ f) c := by
  obtain ⟨Asig, W, Rd, Wsig, β, G, N, Dl, In, Out⟩ := c
  simp only [LRen.code, Code.subst, List.map_map, Function.comp_def, hM.rF_eq, hM.rQ_eq, hM.renF_comp,
    hM.renQ_comp]

theorem mopP_subst5 (f : Nat → Nat) (op : MetaOpP Fm Qm) :
    R.mopP (MetaOpP.subst L f op) = MetaOpP.subst L (π ∘ f) op := by
  cases op <;> simp only [LRen.mopP, MetaOpP.subst, MetaOpP.ren5, PH.ren_comp5, R.code_subst5 hM,
    hM.rF_eq, hM.renF_comp, List.map_map, Function.comp_def] <;> rfl

/-- π after a substitution is the composed substitution. -/
theorem commit_subst5 (f : Nat → Nat) (c : Commit5 Fm Qm) :
    R.commit (Commit5.subst L f c) = Commit5.subst L (π ∘ f) c := by
  cases c with
  | inv p o args w =>
    simp only [LRen.commit, Commit5.subst, List.map_map, wren5_comp]
    congr 1
    exact List.map_congr_left (fun a _ => AVal.ren_comp5 f π a)
  | mc p ops =>
    simp only [LRen.commit, Commit5.subst, List.map_map]
    congr 1
    exact List.map_congr_left (fun op _ => R.mopP_subst5 hM f op)

end LRen

/-! ## Slots (FS-11.1) -/

/-- `θ[k][j]`: the `j`-th Ident minted by script commit `k`. -/
def thetaGet5 (θ : Theta5) (k j : Nat) : Option Nat := (θ[k]?).bind (fun l => l[j]?)

/-- C-4.12 `instS`: a slot `x ↦ (k, j)` denotes `θ[k][j]` (its own name if undefined); every other
Ident is itself. -/
def instS5 (slots : List (Nat × Nat × Nat)) (θ : Theta5) : Nat → Nat := fun x =>
  match slots.lookup x with
  | some (k, j) => (thetaGet5 θ k j).getD x
  | none => x

theorem thetaGet5_ren (π : Nat → Nat) (θ : Theta5) (k j : Nat) :
    thetaGet5 (thetaRen5 π θ) k j = (thetaGet5 θ k j).map π := by
  simp only [thetaGet5, thetaRen5, List.getElem?_map]
  cases θ[k]? with
  | none => rfl
  | some l => simp [List.getElem?_map]

theorem instS5_ren (π : Nat → Nat) (slots : List (Nat × Nat × Nat)) (θ : Theta5) {x : Nat} (hx : π x = x) :
    instS5 slots (thetaRen5 π θ) x = π (instS5 slots θ x) := by
  unfold instS5
  cases slots.lookup x with
  | none => exact hx.symm
  | some kj =>
    obtain ⟨k, j⟩ := kj
    simp only [thetaGet5_ren]
    cases thetaGet5 θ k j with
    | none => exact hx.symm
    | some y => rfl

/-! ## Syntactic templates -/

/-- An FS-11 template **written as syntax** (the observer part read by Th-G): script commits with
slot names, the slot table, `V_K` (slots allowed), the abstraction α, one query per observer. -/
structure STmpl5 (Fm Qm : Type) (S : Spec) where
  script : List (Commit5 Fm Qm)
  slots : List (Nat × Nat × Nat)
  VK : List Nat
  alpha : Theta5 → State Fm Qm → SSt
  Q : S.Ob → Qm
  decQ : S.Ob → Dec

namespace STmpl5
variable {S : Spec}

/-- The template a syntactic template denotes: commit `k` at θ is `c_k[instS θ]`; `V_K[θ]`,
`Q_q[θ]` likewise; observer arguments by M-in on atoms. -/
def toTmpl5 (L : Logic5 Fm Qm) (K : STmpl5 Fm Qm S) : Tmpl5 Fm Qm S where
  script := K.script.map (fun c θ => c.subst L (instS5 K.slots θ))
  VK θ := K.VK.map (instS5 K.slots θ)
  alpha := K.alpha
  Q θ q := L.renQ (instS5 K.slots θ) (K.Q q)
  inpQ _ arg := arg.map AVal.atom
  decQ := K.decQ

/-- Every Ident written in the template's script, slot table and `V_K` (observer queries apart). -/
def ids (L : Logic5 Fm Qm) (K : STmpl5 Fm Qm S) : List Nat :=
  K.script.flatMap (Commit5.ids L) ++ K.VK

/-- **Issue 35 repaired: `KFix5` is a theorem for syntactic templates.** If π (injective, with a
meta-compatible logic renaming `R`) fixes every Ident written in K and in its observer queries,
then π fixes the template. -/
theorem kfix {L : Logic5 Fm Qm} {π : Nat → Nat} (R : LRen L π) (hM : R.MetaOK) (K : STmpl5 Fm Qm S)
    (hfix : ∀ x ∈ K.ids L, π x = x) (hQ : ∀ q, ∀ x ∈ L.identsQ (K.Q q), π x = x) :
    KFix5 R (K.toTmpl5 L) := by
  have hL := hM.laws
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc θ
    simp only [toTmpl5, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    show c0.subst L (instS5 K.slots (thetaRen5 π θ)) = R.commit (c0.subst L (instS5 K.slots θ))
    rw [R.commit_subst5 hM]
    apply Commit5.subst_congr5 hL
    intro x hx
    exact instS5_ren π K.slots θ (hfix x (List.mem_append_left _ (List.mem_flatMap.2 ⟨c0, hc0, hx⟩)))
  · intro θ
    simp only [toTmpl5, List.map_map]
    apply List.map_congr_left
    intro x hx
    exact instS5_ren π K.slots θ (hfix x (List.mem_append_right _ hx))
  · intro θ q
    simp only [toTmpl5]
    rw [hM.rQ_eq, hM.renQ_comp]
    exact hL.renQ_congr _ _ _ (fun x hx => (instS5_ren π K.slots θ (hQ q x hx)).symm)
  · intro q arg
    simp [toTmpl5, List.map_map, Function.comp_def, AVal.ren]

end STmpl5

/-- A template is **uniform** for a renaming family if every injective π fixing every Ident below
some bound fixes the template (C-4.12's "π fixes every Ident written in K", read through `bnd`). -/
def Uniform5 {S : Spec} {L : Logic5 Fm Qm} (RF : RenFam L) (K : Tmpl5 Fm Qm S) : Prop :=
  ∃ B : Nat, ∀ π (hπ : ∀ a b, π a = π b → a = b), (∀ x, x < B → π x = x) → KFix5 (RF π hπ) K

/-- Syntactic templates with finitely many observer Idents are uniform. -/
theorem STmpl5.uniform {S : Spec} {L : Logic5 Fm Qm} (RF : RenFam L)
    (hM : ∀ π hπ, (RF π hπ).MetaOK) (K : STmpl5 Fm Qm S)
    (hQ : ∃ l : List Nat, ∀ q, ∀ x ∈ L.identsQ (K.Q q), x ∈ l) :
    Uniform5 RF (K.toTmpl5 L) := by
  obtain ⟨l, hl⟩ := hQ
  refine ⟨bnd5 (K.ids L ++ l), fun π hπ hfix => K.kfix (RF π hπ) (hM π hπ) ?_ ?_⟩
  · exact fun x hx => hfix x (lt_bnd5 (List.mem_append_left _ hx))
  · exact fun q x hx => hfix x (lt_bnd5 (List.mem_append_right _ (hl q x hx)))

/-- L₅/E₅ instance (every `H`). -/
theorem STmpl5.uniform_L5E {S : Spec} (H : Str → Str) (K : STmpl5 Formula Query S)
    (hQ : ∃ l : List Nat, ∀ q, ∀ x ∈ Query.idents (K.Q q), x ∈ l) :
    Uniform5 (rfL5E H) (K.toTmpl5 (L5 H (cost5 H))) :=
  STmpl5.uniform (rfL5E H) (fun π hπ => metaOK_L5E hπ H) K hQ

end Quintessence.C5
