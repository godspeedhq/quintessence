import Quintessence.C43.Frame

/-!
# MC-T6′ (FS-9.2 outcome dependence, any states) and MC-T2b(b′, c) on Model-C4.3

Status: **Machine-checked** for the core running L₀.

FS-9.2: "Let σ₁ and σ₂ be **any** states, reachable or not, such that (a)–(g).
Then `invoke(p, o, args, w)` with choice `Z` returns the same label at σ₁ and σ₂,
with set payloads equal as sets. On success it returns the same `Δ⁻`, `Δ⁺`, `Z`
and `outs`. Every `E₀` charge of every formula it evaluates is equal."

Hypothesis forms (all at most as strong as FS-9.2's):
* (a) `findOp σ₁.F o = some code = findOp σ₂.F o` (`OP[o]` defined and equal);
* (b) `GUARD` facts whose scope meets `W` agree (membership);
* (c) for each `g` named by such a guard, the `GRANT(g, …)` facts agree;
* (d) `SEAL(h, o)` agree for `h ∈ W`;
* (e) user facts agree on `dep(o, σ₁)` (membership: "as sets");
* (f) `Alloc` agree on `idents(args, w)`;
* (g) C-4.3 form: "`Z` is admissible at σ₁ iff at σ₂, and at both" (FS-0
  admissibility reads `Alloc`, `live(F)` and `lits`).

`DepHyp0` collects (a)–(f); `DepHyp` adds (g). The lemmas needing only (a)–(f)
are stated for `DepHyp0`, so that MC-T2b(b′) can reuse them for any allocator
choice.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43

abbrev FactL := Fact Formula Query
abbrev StL := State Formula Query

theorem SetEq.filter_congr {α : Type} {l1 l2 : List α} {p1 p2 : α → Bool} (h : SetEq l1 l2)
    (hp : ∀ x ∈ l1, p1 x = p2 x) : SetEq (l1.filter p1) (l2.filter p2) := by
  intro x; simp only [List.mem_filter]
  constructor
  · rintro ⟨hx, hq⟩; exact ⟨(h x).1 hx, by rw [← hp x hx]; exact hq⟩
  · rintro ⟨hx, hq⟩; have hx1 := (h x).2 hx; exact ⟨hx1, by rw [hp x hx1]; exact hq⟩

theorem SetEq.dedup {α : Type} [DecidableEq α] {l1 l2 : List α} (h : SetEq l1 l2) :
    SetEq (Quintessence.C43.dedup l1) (Quintessence.C43.dedup l2) := fun x => by
  rw [mem_dedup, mem_dedup]; exact h x

theorem LRel.map_of {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ (l : List α), (∀ a ∈ l, R (f a) (g a)) → LRel R (l.map f) (l.map g)
  | [], _ => .nil
  | a :: l, h => .cons (h a (by simp)) (LRel.map_of l (fun b hb => h b (by simp [hb])))

section Dep

variable (code : Code Formula Query) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
  (zf : Nat × List Val → Nat)

def P0of : Params := ⟨args, w, [], .prin p, none⟩
def Tof (F : List FactL) : List (Nat × List Val) :=
  mintReqs L0 code.N (progS F code.Rd) (P0of p args w)
def Zof (F : List FactL) : List (Nat × List Val × Nat) :=
  (Tof code p args w F).map fun e => (e.1, e.2, zf e)
def zsOf (F : List FactL) : List Nat := (Zof code p args w zf F).map (fun e => e.2.2)
def P1of (F : List FactL) : Params := { P0of p args w with minted := Zof code p args w zf F }
def delOf (F : List FactL) : List FactL :=
  deltaFacts L0 code code.Dl (progS F code.Rd) (P1of code p args w zf F)
def insOf (F : List FactL) : List FactL :=
  deltaFacts L0 code code.In (progS F code.Rd) (P1of code p args w zf F)
def FpOf (F : List FactL) : List FactL :=
  applyΔ F (delOf code p args w zf F) (insOf code p args w zf F)
def dmOf (F : List FactL) : List FactL := F.filter (fun f => decide (f ∉ FpOf code p args w zf F))
def dpOf (F : List FactL) : List FactL := (FpOf code p args w zf F).filter (fun f => decide (f ∉ F))
def HOf (F : List FactL) : List Nat :=
  dedup ((dmOf code p args w zf F ++ dpOf code p args w zf F).map Fact.head |>.filter
    (fun h => !sealedBy F h o))
def IOf (F : List FactL) : List Nat :=
  dedup (((dpOf code p args w zf F).flatMap Fact.vals).filter
    (fun i => decide (i ∉ liveRd code.Rd F) && decide (i ∉ zsOf code p args w zf F)))
def BOf (F : List FactL) : List Nat :=
  vetoB L0 F (FpOf code p args w zf F) (dmOf code p args w zf F) (dpOf code p args w zf F) p o
def VOf (F : List FactL) : List Nat :=
  vetoV L0 F (FpOf code p args w zf F) (dmOf code p args w zf F) (dpOf code p args w zf F) p o
def outsOf (F : List FactL) : List (List (List Val)) :=
  code.Out.map fun q => evalQ q (progS (FpOf code p args w zf F) code.Rd) (P1of code p args w zf F)

/-- Steps 2–10 as a function of the quantities they compute. -/
def core9 (wsh tb allA : Bool) (ff : Option Str) (fr : Bool) (H I B V : List Nat) (F' : List FactL)
    (alloc : List Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))) : Res Formula Query :=
  if !wsh then .malformed
  else if tb then .tooLarge
  else if !allA then .forged
  else match ff with
  | some l => .fail l
  | none =>
  if !fr then .inadmissible
  else if H ≠ [] then .sealed H
  else if I ≠ [] then .dead I
  else if B ≠ [] ∨ V ≠ [] then .veto B V
  else .ok ⟨F', alloc⟩ Z outs

theorem invoke_core (σ : StL) (hop : findOp σ.F o = some code) :
    invoke L0 σ p o args w zf =
      core9 (wellShaped code args w) (tooBig code σ.F args w)
        ((argIdents args w).all (fun i => decide (i ∈ σ.alloc)))
        (firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w))
        (admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F))
        (HOf code p o args w zf σ.F) (IOf code p args w zf σ.F)
        (BOf code p o args w zf σ.F) (VOf code p o args w zf σ.F)
        (FpOf code p args w zf σ.F) (σ.alloc ++ zsOf code p args w zf σ.F)
        (Zof code p args w zf σ.F) (outsOf code p args w zf σ.F) := by
  unfold invoke
  rw [hop]
  rfl

end Dep

theorem core9_equiv {wsh tb allA : Bool} {ff : Option Str} {fr : Bool}
    {H1 I1 B1 V1 H2 I2 B2 V2 : List Nat} {F1 F2 : List FactL} {a1 a2 : List Nat}
    {Z1 Z2 : List (Nat × List Val × Nat)} {o1 o2 : List (List (List Val))}
    (hH : SetEq H1 H2) (hI : SetEq I1 I2) (hB : SetEq B1 B2) (hV : SetEq V1 V2)
    (hZ : SetEq Z1 Z2) (ho : LRel SetEq o1 o2) :
    LabelEquiv (core9 wsh tb allA ff fr H1 I1 B1 V1 F1 a1 Z1 o1)
      (core9 wsh tb allA ff fr H2 I2 B2 V2 F2 a2 Z2 o2) := by
  unfold core9
  cases wsh <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
  · trivial
  cases tb <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · cases allA <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
    · trivial
    cases ff with
    | some l => exact (rfl : l = l)
    | none =>
      cases fr <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
      · trivial
      have eH := hH.nil_iff; have eI := hI.nil_iff; have eB := hB.nil_iff; have eV := hV.nil_iff
      by_cases h1 : H1 = []
      · have h2 := eH.1 h1
        simp only [h1, h2, ne_eq, not_true_eq_false, ite_false]
        by_cases i1 : I1 = []
        · have i2 := eI.1 i1
          simp only [i1, i2, ne_eq, not_true_eq_false, ite_false]
          by_cases b1 : B1 = [] ∧ V1 = []
          · have b2 : B2 = [] ∧ V2 = [] := ⟨eB.1 b1.1, eV.1 b1.2⟩
            simp only [b1, b2, ne_eq, not_true_eq_false, or_self, ite_false]
            exact ⟨hZ, ho⟩
          · have b2 : ¬ (B2 = [] ∧ V2 = []) := fun h => b1 ⟨eB.2 h.1, eV.2 h.2⟩
            have c1 : B1 ≠ [] ∨ V1 ≠ [] := by
              by_cases x : B1 = []
              · exact Or.inr fun y => b1 ⟨x, y⟩
              · exact Or.inl x
            have c2 : B2 ≠ [] ∨ V2 ≠ [] := by
              by_cases x : B2 = []
              · exact Or.inr fun y => b2 ⟨x, y⟩
              · exact Or.inl x
            simp only [c1, c2, ite_true]
            exact ⟨hB, hV⟩
        · have i2 : I2 ≠ [] := fun h => i1 (eI.2 h)
          simp only [ne_eq, i1, i2, not_false_eq_true, ite_true]
          exact hI
      · have h2 : H2 ≠ [] := fun h => h1 (eH.2 h)
        simp only [ne_eq, h1, h2, not_false_eq_true, ite_true]
        exact hH
  · trivial

theorem core9_resequiv {wsh tb allA : Bool} {ff : Option Str} {fr : Bool}
    {H1 I1 B1 V1 H2 I2 B2 V2 : List Nat} {F1 F2 : List FactL} {a1 a2 : List Nat}
    {Z1 Z2 : List (Nat × List Val × Nat)} {o1 o2 : List (List (List Val))}
    (hH : SetEq H1 H2) (hI : SetEq I1 I2) (hB : SetEq B1 B2) (hV : SetEq V1 V2)
    (hZ : SetEq Z1 Z2) (ho : LRel SetEq o1 o2) (hF : SetEq F1 F2) (ha : SetEq a1 a2) :
    ResEquiv (core9 wsh tb allA ff fr H1 I1 B1 V1 F1 a1 Z1 o1)
      (core9 wsh tb allA ff fr H2 I2 B2 V2 F2 a2 Z2 o2) := by
  unfold core9
  cases wsh <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
  · trivial
  cases tb <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · cases allA <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
    · trivial
    cases ff with
    | some l => exact (rfl : l = l)
    | none =>
      cases fr <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
      · trivial
      have eH := hH.nil_iff; have eI := hI.nil_iff; have eB := hB.nil_iff; have eV := hV.nil_iff
      by_cases h1 : H1 = []
      · have h2 := eH.1 h1
        simp only [h1, h2, ne_eq, not_true_eq_false, ite_false]
        by_cases i1 : I1 = []
        · have i2 := eI.1 i1
          simp only [i1, i2, ne_eq, not_true_eq_false, ite_false]
          by_cases b1 : B1 = [] ∧ V1 = []
          · have b2 : B2 = [] ∧ V2 = [] := ⟨eB.1 b1.1, eV.1 b1.2⟩
            simp only [b1, b2, ne_eq, not_true_eq_false, or_self, ite_false]
            exact ⟨hF, ha, hZ, ho⟩
          · have b2 : ¬ (B2 = [] ∧ V2 = []) := fun h => b1 ⟨eB.2 h.1, eV.2 h.2⟩
            have c1 : B1 ≠ [] ∨ V1 ≠ [] := by
              by_cases x : B1 = []
              · exact Or.inr fun y => b1 ⟨x, y⟩
              · exact Or.inl x
            have c2 : B2 ≠ [] ∨ V2 ≠ [] := by
              by_cases x : B2 = []
              · exact Or.inr fun y => b2 ⟨x, y⟩
              · exact Or.inl x
            simp only [c1, c2, ite_true]
            exact ⟨hB, hV⟩
        · have i2 : I2 ≠ [] := fun h => i1 (eI.2 h)
          simp only [ne_eq, i1, i2, not_false_eq_true, ite_true]
          exact hI
      · have h2 : H2 ≠ [] := fun h => h1 (eH.2 h)
        simp only [ne_eq, h1, h2, not_false_eq_true, ite_true]
        exact hH
  · trivial

/-! ## The hypotheses (a)–(g) -/

/-- `scope(κ) ∩ W ≠ ∅`. -/
def meetsW (W : List Nat) (κ : Formula) : Bool := (scope L0 κ).any (fun h => decide (h ∈ W))

/-- `dep(o, σ) := Rd ∪ ⋃{scope(κ) : GUARD(c, q, g, κ) ∈ 𝒢_W(σ)}`. -/
def depOf (code : Code Formula Query) (F : List FactL) : List Nat :=
  code.Rd ++ F.flatMap fun f => match f with
    | .guard _ _ _ κ => if meetsW code.W κ then scope L0 κ else []
    | _ => []

structure DepHyp0 (σ1 σ2 : StL) (o : Nat) (code : Code Formula Query) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) : Prop where
  ha1 : findOp σ1.F o = some code
  ha2 : findOp σ2.F o = some code
  hb : ∀ c q g κ, meetsW code.W κ = true → (Fact.guard c q g κ ∈ σ1.F ↔ Fact.guard c q g κ ∈ σ2.F)
  hc : ∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW code.W κ = true → g ≠ SELF →
    ∀ a b H k b0 b1 rev, (Fact.grant g a b H k b0 b1 rev ∈ σ1.F ↔ Fact.grant g a b H k b0 b1 rev ∈ σ2.F)
  hd : ∀ h ∈ code.W, (Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ2.F)
  he : ∀ h ∈ depOf code σ1.F, ∀ vs, (Fact.user h vs ∈ σ1.F ↔ Fact.user h vs ∈ σ2.F)
  hf : ∀ i ∈ argIdents args w, (i ∈ σ1.alloc ↔ i ∈ σ2.alloc)

/-- FS-9.2 hypotheses (a)–(g). (g): "`Z` is admissible at σ₁ iff at σ₂, and at both". -/
structure DepHyp (σ1 σ2 : StL) (p o : Nat) (code : Code Formula Query) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) : Prop extends DepHyp0 σ1 σ2 o code args w zf where
  hg : (admissible L0 σ1 (litsI o args w) (zsOf code p args w zf σ1.F) = true ↔
        admissible L0 σ2 (litsI o args w) (zsOf code p args w zf σ2.F) = true) ∧
       admissible L0 σ1 (litsI o args w) (zsOf code p args w zf σ1.F) = true ∧
       admissible L0 σ2 (litsI o args w) (zsOf code p args w zf σ2.F) = true

section Proof

variable {σ1 σ2 : StL} {p o : Nat} {code : Code Formula Query} {args : List Val}
  {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}

theorem Rd_sub_dep {F : List FactL} {h : Nat} (hh : h ∈ code.Rd) : h ∈ depOf code F :=
  List.mem_append_left _ hh

theorem scope_sub_dep {F : List FactL} {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ F)
    (hw : meetsW code.W κ = true) {h : Nat} (hh : h ∈ scope L0 κ) : h ∈ depOf code F :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, by simp [hw, hh]⟩)

theorem progS_seteq {F1 F2 : List FactL} {Rd : List Nat}
    (h : ∀ x ∈ Rd, ∀ vs, (Fact.user x vs ∈ F1 ↔ Fact.user x vs ∈ F2)) :
    ∀ r, SetEq (progS F2 Rd r) (progS F1 Rd r) := by
  intro r
  cases r with
  | pre x =>
    simp only [progS]
    split
    · rename_i hx; exact rows_seteq (h x hx)
    · exact SetEq.refl _
  | _ => exact SetEq.refl _

theorem mintLookup_Z (T : List (Nat × List Val)) (j : Nat) (t : List Val) :
    mintLookup ⟨args, w, T.map (fun e => (e.1, e.2, zf e)), .prin p, none⟩ j t =
      if (j, t) ∈ T then .id (zf (j, t)) else .bot := by
  unfold mintLookup
  split
  · rename_i e hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hm
    obtain ⟨h1, h2⟩ := hp
    simp only at h1 h2
    subst h1; subst h2
    simp [he']
  · rename_i hf
    rw [List.find?_eq_none] at hf
    split
    · rename_i hm
      have := hf _ (List.mem_map_of_mem hm)
      simp at this
    · rfl

variable (H : DepHyp0 σ1 σ2 o code args w zf)
include H

theorem DepHyp0.rd : ∀ x ∈ code.Rd, ∀ vs, (Fact.user x vs ∈ σ1.F ↔ Fact.user x vs ∈ σ2.F) :=
  fun x hx => H.he x (Rd_sub_dep hx)

theorem DepHyp0.S0 : ∀ r, SetEq (progS σ2.F code.Rd r) (progS σ1.F code.Rd r) :=
  progS_seteq H.rd

theorem DepHyp0.tb : tooBig code σ2.F args w = tooBig code σ1.F args w := by
  unfold tooBig rdCells
  congr 3
  congr 1
  apply List.Perm.sum_nat
  apply List.Perm.map
  apply dedup_perm
  intro f
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hf, hu, hh⟩
    cases f <;> simp [Fact.isUser] at hu
    exact ⟨(H.rd _ hh _).2 hf, rfl, hh⟩
  · rintro ⟨hf, hu, hh⟩
    cases f <;> simp [Fact.isUser] at hu
    exact ⟨(H.rd _ hh _).1 hf, rfl, hh⟩

theorem DepHyp0.allA : (argIdents args w).all (fun i => decide (i ∈ σ2.alloc)) =
    (argIdents args w).all (fun i => decide (i ∈ σ1.alloc)) := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i hi => (H.hf i hi).2 (h i hi), fun h i hi => (H.hf i hi).1 (h i hi)⟩

theorem DepHyp0.ff : firstFail L0 code.G (progS σ2.F code.Rd) (P0of p args w) =
    firstFail L0 code.G (progS σ1.F code.Rd) (P0of p args w) := by
  unfold firstFail
  congr 1
  funext e
  have := (eval_congr (φ := e.2) (fun r _ => H.S0 r) (PRel.refl (P0of p args w)) 64).1
  show (if eval e.2 _ _ then _ else _) = (if eval e.2 _ _ then _ else _)
  rw [this]

theorem DepHyp0.Tset : SetEq (Tof code p args w σ2.F) (Tof code p args w σ1.F) := by
  unfold Tof mintReqs
  apply SetEq.dedup
  intro x
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := (evalQ_congr (q := e.1) (fun r _ => H.S0 r) (PRel.refl (P0of p args w)) 64).1
    exact ⟨_, ⟨e, he, rfl⟩, List.mem_map.2 ⟨t, (this t).1 ht, rfl⟩⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := (evalQ_congr (q := e.1) (fun r _ => H.S0 r) (PRel.refl (P0of p args w)) 64).1
    exact ⟨_, ⟨e, he, rfl⟩, List.mem_map.2 ⟨t, (this t).2 ht, rfl⟩⟩

theorem DepHyp0.Tperm : (Tof code p args w σ2.F).Perm (Tof code p args w σ1.F) := by
  unfold Tof mintReqs
  exact (List.perm_ext_iff_of_nodup (nodup_dedup _) (nodup_dedup _)).2 (H.Tset (p := p))

theorem DepHyp0.Z : SetEq (Zof code p args w zf σ2.F) (Zof code p args w zf σ1.F) :=
  (H.Tset (p := p)).map _

theorem DepHyp0.zs : SetEq (zsOf code p args w zf σ2.F) (zsOf code p args w zf σ1.F) :=
  H.Z.map _

theorem DepHyp0.prel (F F' : List FactL) (hT : SetEq (Tof code p args w F') (Tof code p args w F)) :
    PRel (@_root_.id Nat) (P1of code p args w zf F) (P1of code p args w zf F') := by
  refine PRel.id_of (P := P1of code p args w zf F) (P' := P1of code p args w zf F') rfl (SetEq.refl _)
    (hT.map _) ?_ rfl rfl
  intro j t
  show mintLookup ⟨args, w, (Tof code p args w F').map (fun e => (e.1, e.2, zf e)), .prin p, none⟩ j t =
    mintLookup ⟨args, w, (Tof code p args w F).map (fun e => (e.1, e.2, zf e)), .prin p, none⟩ j t
  rw [mintLookup_Z, mintLookup_Z]
  by_cases h1 : (j, t) ∈ Tof code p args w F
  · rw [if_pos h1, if_pos ((hT _).2 h1)]
  · rw [if_neg h1, if_neg (fun h => h1 ((hT _).1 h))]

theorem DepHyp0.P12 : PRel (@_root_.id Nat) (P1of code p args w zf σ1.F) (P1of code p args w zf σ2.F) :=
  H.prel _ _ (H.Tset (p := p))
theorem DepHyp0.P21 : PRel (@_root_.id Nat) (P1of code p args w zf σ2.F) (P1of code p args w zf σ1.F) :=
  H.prel _ _ (SetEq.symm (H.Tset (p := p)))

theorem DepHyp0.del : SetEq (delOf code p args w zf σ2.F) (delOf code p args w zf σ1.F) := by
  unfold delOf deltaFacts
  apply SetEq.flatMap_congr
  intro e
  exact SetEq.map _ (evalQ_congr (q := e.2) (fun r _ => H.S0 r) (H.P12 (p := p)) 64).1

theorem DepHyp0.ins : SetEq (insOf code p args w zf σ2.F) (insOf code p args w zf σ1.F) := by
  unfold insOf deltaFacts
  apply SetEq.flatMap_congr
  intro e
  exact SetEq.map _ (evalQ_congr (q := e.2) (fun r _ => H.S0 r) (H.P12 (p := p)) 64).1

omit H in
theorem delta_user {F : List FactL} {E : List (Nat × Query)} {f : FactL}
    (hf : f ∈ deltaFacts L0 code E (progS F code.Rd) (P1of code p args w zf F)) :
    ∃ h vs, f = .user h vs ∧ h ∈ code.W ∧ h ∈ code.Rd := by
  obtain ⟨e, _, hW, hR, vs, _, rfl⟩ := mem_deltaFacts.1 hf
  exact ⟨_, _, rfl, hW, hR⟩

omit H in
theorem mem_dmOf {F : List FactL} {f : FactL} :
    f ∈ dmOf code p args w zf F ↔ f ∈ F ∧ f ∈ delOf code p args w zf F ∧ f ∉ insOf code p args w zf F := by
  unfold dmOf FpOf
  simp only [List.mem_filter, decide_eq_true_eq, mem_applyΔ]
  by_cases a : f ∈ F <;> by_cases b : f ∈ delOf code p args w zf F <;>
    by_cases c : f ∈ insOf code p args w zf F <;> simp [a, b, c]

omit H in
theorem mem_dpOf {F : List FactL} {f : FactL} :
    f ∈ dpOf code p args w zf F ↔ f ∈ insOf code p args w zf F ∧ f ∉ F := by
  unfold dpOf FpOf
  simp only [List.mem_filter, decide_eq_true_eq, mem_applyΔ]
  by_cases a : f ∈ F <;> by_cases c : f ∈ insOf code p args w zf F <;> simp [a, c]

theorem DepHyp0.dIn {f : FactL}
    (hf : f ∈ delOf code p args w zf σ1.F ∨ f ∈ insOf code p args w zf σ1.F) : (f ∈ σ1.F ↔ f ∈ σ2.F) := by
  rcases hf with hf | hf <;> obtain ⟨h, vs, rfl, _, hR⟩ := delta_user hf <;> exact H.rd h hR vs

theorem DepHyp0.dm : SetEq (dmOf code p args w zf σ2.F) (dmOf code p args w zf σ1.F) := by
  intro f
  rw [mem_dmOf, mem_dmOf]
  have hd := H.del (p := p) f; have hi := H.ins (p := p) f
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨(H.dIn (Or.inl (hd.1 b))).2 a, hd.1 b, fun x => c (hi.2 x)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨(H.dIn (Or.inl b)).1 a, hd.2 b, fun x => c (hi.1 x)⟩

theorem DepHyp0.dp : SetEq (dpOf code p args w zf σ2.F) (dpOf code p args w zf σ1.F) := by
  intro f
  rw [mem_dpOf, mem_dpOf]
  have hi := H.ins (p := p) f
  constructor
  · rintro ⟨b, c⟩; exact ⟨hi.1 b, fun x => c ((H.dIn (Or.inr (hi.1 b))).1 x)⟩
  · rintro ⟨b, c⟩; exact ⟨hi.2 b, fun x => c ((H.dIn (Or.inr b)).2 x)⟩

theorem DepHyp0.Δ : SetEq (dmOf code p args w zf σ2.F ++ dpOf code p args w zf σ2.F)
    (dmOf code p args w zf σ1.F ++ dpOf code p args w zf σ1.F) := H.dm.append H.dp

omit H in
theorem delta_head {F : List FactL} {f : FactL}
    (hf : f ∈ dmOf code p args w zf F ++ dpOf code p args w zf F) : f.head ∈ code.W := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨_, hd, _⟩ := mem_dmOf.1 hf
    obtain ⟨h, vs, rfl, hW, _⟩ := delta_user hd; exact hW
  · obtain ⟨hd, _⟩ := mem_dpOf.1 hf
    obtain ⟨h, vs, rfl, hW, _⟩ := delta_user hd; exact hW

theorem DepHyp0.post {h : Nat} (hh : h ∈ depOf code σ1.F) (vs : List Val) :
    (Fact.user h vs ∈ FpOf code p args w zf σ1.F ↔ Fact.user h vs ∈ FpOf code p args w zf σ2.F) := by
  unfold FpOf
  rw [mem_applyΔ, mem_applyΔ, H.he h hh vs, ← H.del (p := p), ← H.ins (p := p)]

theorem DepHyp0.Hset : SetEq (HOf code p o args w zf σ2.F) (HOf code p o args w zf σ1.F) := by
  unfold HOf
  apply SetEq.dedup
  apply SetEq.filter_congr (H.Δ.map _)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  have hw := delta_head hf
  simp only [sealedBy, (H.hd _ hw)]

theorem DepHyp0.liveRdS : SetEq (liveRd code.Rd σ2.F) (liveRd code.Rd σ1.F) := by
  unfold liveRd
  apply SetEq.append (SetEq.refl _)
  apply SetEq.flatMap
  intro f
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hf, hu, hh⟩
    cases f <;> simp [Fact.isUser] at hu
    exact ⟨(H.rd _ hh _).2 hf, rfl, hh⟩
  · rintro ⟨hf, hu, hh⟩
    cases f <;> simp [Fact.isUser] at hu
    exact ⟨(H.rd _ hh _).1 hf, rfl, hh⟩

theorem DepHyp0.I : SetEq (IOf code p args w zf σ2.F) (IOf code p args w zf σ1.F) := by
  unfold IOf
  apply SetEq.dedup
  apply SetEq.filter_congr (H.dp.flatMap _)
  intro x _
  have e1 := H.liveRdS x; have e2 := H.zs (p := p) x
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [e1, e2]

omit H in
theorem meetsW_of_touch {F : List FactL} {κ : Formula}
    (ht : touches (scope L0 κ) (dmOf code p args w zf F ++ dpOf code p args w zf F) = true) :
    meetsW code.W κ = true := by
  simp only [touches, List.any_eq_true, decide_eq_true_eq] at ht
  obtain ⟨f, hf, hs⟩ := ht
  simp only [meetsW, List.any_eq_true, decide_eq_true_eq]
  exact ⟨_, hs, delta_head hf⟩

theorem DepHyp0.touch (κ : Formula) :
    touches (scope L0 κ) (dmOf code p args w zf σ2.F ++ dpOf code p args w zf σ2.F) =
    touches (scope L0 κ) (dmOf code p args w zf σ1.F ++ dpOf code p args w zf σ1.F) := by
  unfold touches; exact H.Δ.any _

theorem DepHyp0.trigS : SetEq (trig L0 σ2.F (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
    (trig L0 σ1.F (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F)) := by
  intro x
  rw [mem_trig, mem_trig]
  obtain ⟨c, g, κ⟩ := x
  rw [H.touch (p := p) κ]
  constructor
  · rintro ⟨q, hm, ht⟩; exact ⟨q, (H.hb c q g κ (meetsW_of_touch ht)).2 hm, ht⟩
  · rintro ⟨q, hm, ht⟩; exact ⟨q, (H.hb c q g κ (meetsW_of_touch ht)).1 hm, ht⟩

omit H in
theorem rows_seteq_of {F1 F2 : List FactL} (h : SetEq F1 F2) (x : Nat) : SetEq (rows F1 x) (rows F2 x) :=
  h.filterMap _

/-- Step-9 structures agree on every reference of a guard meeting `W` in σ₁. -/
theorem DepHyp0.conSS {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ1.F)
    (hw : meetsW code.W κ = true) :
    ∀ r ∈ κ.refs, SetEq
      (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F) r)
      (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F) r) := by
  intro r hr
  have hh : r.head ∈ depOf code σ1.F := scope_sub_dep hm hw (List.mem_map_of_mem hr)
  cases r with
  | pre x => exact rows_seteq (H.he x hh)
  | post x => exact rows_seteq (H.post (p := p) hh)
  | ins x => exact rows_seteq_of H.dp x
  | del x => exact rows_seteq_of H.dm x

theorem DepHyp0.grantOfE {g : Nat}
    (hg : ∀ a b H k b0 b1 rev, (Fact.grant g a b H k b0 b1 rev ∈ σ1.F ↔ Fact.grant g a b H k b0 b1 rev ∈ σ2.F)) :
    grantOf σ2.F g = grantOf σ1.F g := by
  unfold grantOf
  apply uniq?_congr
  intro x
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f <;> simp only [reduceCtorEq] at he
    rename_i g' a b H' k b0 b1 rev
    split at he
    · subst_vars; exact ⟨_, (hg _ _ _ _ _ _ _).2 hf, by simpa using he⟩
    · cases he
  · rintro ⟨f, hf, he⟩
    cases f <;> simp only [reduceCtorEq] at he
    rename_i g' a b H' k b0 b1 rev
    split at he
    · subst_vars; exact ⟨_, (hg _ _ _ _ _ _ _).1 hf, by simpa using he⟩
    · cases he

/-- **Guard charges**: every triggered guard has the same `E₀^{64}`, verdict and fuel. -/
theorem DepHyp0.guard {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ1.F)
    (hw : meetsW code.W κ = true) :
    L0.cost κ (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
        (conParams p o) =
      L0.cost κ (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F))
        (conParams p o) ∧
    L0.eval κ (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
        (conParams p o) =
      L0.eval κ (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F))
        (conParams p o) ∧
    (g ≠ SELF → ∀ δ, fuel σ2.F g δ = fuel σ1.F g δ) := by
  have := eval_congr (H.conSS (p := p) hm hw) (PRel.refl (conParams p o)) 64
  refine ⟨this.2, this.1, fun hg δ => ?_⟩
  unfold fuel; rw [H.grantOfE (H.hc c q g κ hm hw hg)]

theorem DepHyp0.deltaCE (κ : Formula) :
    deltaC (scope L0 κ) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F) =
      deltaC (scope L0 κ) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F) := by
  unfold deltaC
  exact (dedup_perm (H.Δ.filter _)).length_eq

theorem DepHyp0.hits {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ1.F)
    (hw : meetsW code.W κ = true) :
    budgetHit L0 σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F) p o g κ =
      budgetHit L0 σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F) p o g κ ∧
    violHit L0 σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F) p o g κ =
      violHit L0 σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F) p o g κ := by
  obtain ⟨hc, he, hf⟩ := H.guard (p := p) hm hw
  have hb : budgetHit L0 σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F) p o g κ =
      budgetHit L0 σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F) p o g κ := by
    unfold budgetHit
    by_cases hg : g = SELF
    · simp [hg]
    · rw [hf hg, H.deltaCE, hc]
  refine ⟨hb, ?_⟩
  unfold violHit
  rw [hb, he]

theorem DepHyp0.BV : SetEq (BOf code p o args w zf σ2.F) (BOf code p o args w zf σ1.F) ∧
    SetEq (VOf code p o args w zf σ2.F) (VOf code p o args w zf σ1.F) := by
  have key : ∀ x ∈ trig L0 σ2.F (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F),
      ∃ q, Fact.guard x.1 q x.2.1 x.2.2 ∈ σ1.F ∧ meetsW code.W x.2.2 = true := by
    intro x hx
    have hx1 := (H.trigS (p := p) x).1 hx
    obtain ⟨c, g, κ⟩ := x
    obtain ⟨q, hm, ht⟩ := mem_trig.1 hx1
    exact ⟨q, hm, meetsW_of_touch ht⟩
  constructor
  · unfold BOf vetoB
    apply SetEq.dedup; apply SetEq.map
    apply SetEq.filter_congr H.trigS
    intro x hx; obtain ⟨q, hm, hw⟩ := key x hx; exact (H.hits hm hw).1
  · unfold VOf vetoV
    apply SetEq.dedup; apply SetEq.map
    apply SetEq.filter_congr H.trigS
    intro x hx; obtain ⟨q, hm, hw⟩ := key x hx; exact (H.hits hm hw).2

theorem DepHyp0.outs : LRel SetEq (outsOf code p args w zf σ1.F) (outsOf code p args w zf σ2.F) := by
  unfold outsOf
  apply LRel.map_of
  intro q _
  apply (evalQ_congr (q := q) (S := progS (FpOf code p args w zf σ2.F) code.Rd)
    (S' := progS (FpOf code p args w zf σ1.F) code.Rd) (fun r _ => ?_) (H.P21 (p := p)) 64).1
  exact progS_seteq (fun x hx vs => (H.post (p := p) (Rd_sub_dep hx) vs).symm) r

/-- The (a)–(f) core of MC-T6′, given equal step-6 admissibility. -/
theorem outcome_dependence0
    (hfr : admissible L0 σ2 (litsI o args w) (zsOf code p args w zf σ2.F) =
      admissible L0 σ1 (litsI o args w) (zsOf code p args w zf σ1.F)) :
    LabelEquiv (invoke L0 σ1 p o args w zf) (invoke L0 σ2 p o args w zf) ∧
    SetEq (dmOf code p args w zf σ1.F) (dmOf code p args w zf σ2.F) ∧
    SetEq (dpOf code p args w zf σ1.F) (dpOf code p args w zf σ2.F) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW code.W κ = true →
      L0.cost κ (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F))
        (conParams p o) =
      L0.cost κ (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
        (conParams p o)) ∧
    (∀ e ∈ code.G, costU 64 e.2 (progS σ1.F code.Rd) (P0of p args w) =
      costU 64 e.2 (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ q ∈ code.N, costQU u q (progS σ1.F code.Rd) (P0of p args w) =
      costQU u q (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ e ∈ code.Dl ++ code.In,
      costQU u e.2 (progS σ1.F code.Rd) (P1of code p args w zf σ1.F) =
      costQU u e.2 (progS σ2.F code.Rd) (P1of code p args w zf σ2.F)) ∧
    (∀ u, ∀ q ∈ code.Out,
      costQU u q (progS (FpOf code p args w zf σ1.F) code.Rd) (P1of code p args w zf σ1.F) =
      costQU u q (progS (FpOf code p args w zf σ2.F) code.Rd) (P1of code p args w zf σ2.F)) := by
  refine ⟨?_, H.dm.symm, H.dp.symm, fun c q g κ hm hw => (H.guard hm hw).1.symm,
    fun e _ => ((eval_congr (φ := e.2) (fun r _ => H.S0 r) (PRel.refl (P0of p args w)) 64).2).symm,
    fun u q _ => ((evalQ_congr (q := q) (fun r _ => H.S0 r) (PRel.refl (P0of p args w)) u).2).symm,
    fun u e _ => ((evalQ_congr (q := e.2) (fun r _ => H.S0 r) (H.P12 (p := p)) u).2).symm,
    fun u q _ => ((evalQ_congr (q := q) (S := progS (FpOf code p args w zf σ2.F) code.Rd)
      (S' := progS (FpOf code p args w zf σ1.F) code.Rd)
      (fun r _ => progS_seteq (fun x hx vs => (H.post (p := p) (Rd_sub_dep hx) vs).symm) r)
      (H.P21 (p := p)) u).2)⟩
  rw [invoke_core code p o args w zf σ1 H.ha1, invoke_core code p o args w zf σ2 H.ha2,
    H.tb, H.allA, H.ff, hfr]
  exact core9_equiv H.Hset.symm H.I.symm H.BV.1.symm H.BV.2.symm H.Z.symm H.outs

theorem DepHyp0.Fp (hF : SetEq σ1.F σ2.F) :
    SetEq (FpOf code p args w zf σ1.F) (FpOf code p args w zf σ2.F) := by
  intro f
  unfold FpOf
  rw [mem_applyΔ, mem_applyΔ, hF f, ← H.del (p := p), ← H.ins (p := p)]

end Proof

/-- **MC-T6′ (FS-9.2), for any states, hypotheses (a)–(g) exactly.** Conclusion:
equal labels up to set payloads (`LabelEquiv`); `Δ⁻`, `Δ⁺` `SetEq`; equal `E₀^{64}`
for every guard of `𝒢_W` (step 9) and every step-5 guard; and equal `costQ^u`,
every `u`, for every query of `N`, `Dl`, `In` and `Out`. -/
theorem outcome_dependence {σ1 σ2 : StL} {p o : Nat} {code : Code Formula Query} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (H : DepHyp σ1 σ2 p o code args w zf) :
    LabelEquiv (invoke L0 σ1 p o args w zf) (invoke L0 σ2 p o args w zf) ∧
    SetEq (dmOf code p args w zf σ1.F) (dmOf code p args w zf σ2.F) ∧
    SetEq (dpOf code p args w zf σ1.F) (dpOf code p args w zf σ2.F) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW code.W κ = true →
      L0.cost κ (conS σ1.F (FpOf code p args w zf σ1.F) (dmOf code p args w zf σ1.F) (dpOf code p args w zf σ1.F))
        (conParams p o) =
      L0.cost κ (conS σ2.F (FpOf code p args w zf σ2.F) (dmOf code p args w zf σ2.F) (dpOf code p args w zf σ2.F))
        (conParams p o)) ∧
    (∀ e ∈ code.G, costU 64 e.2 (progS σ1.F code.Rd) (P0of p args w) =
      costU 64 e.2 (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ q ∈ code.N, costQU u q (progS σ1.F code.Rd) (P0of p args w) =
      costQU u q (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ e ∈ code.Dl ++ code.In,
      costQU u e.2 (progS σ1.F code.Rd) (P1of code p args w zf σ1.F) =
      costQU u e.2 (progS σ2.F code.Rd) (P1of code p args w zf σ2.F)) ∧
    (∀ u, ∀ q ∈ code.Out,
      costQU u q (progS (FpOf code p args w zf σ1.F) code.Rd) (P1of code p args w zf σ1.F) =
      costQU u q (progS (FpOf code p args w zf σ2.F) code.Rd) (P1of code p args w zf σ2.F)) :=
  outcome_dependence0 H.toDepHyp0 (by rw [H.hg.2.1, H.hg.2.2])

theorem live_seteq {F1 F2 : List FactL} (h : SetEq F1 F2) : SetEq (live L0 F1) (live L0 F2) := by
  intro x; simp only [live, List.mem_flatMap]
  exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, (h f).1 hf, hx⟩, fun ⟨f, hf, hx⟩ => ⟨f, (h f).2 hf, hx⟩⟩

/-- Admissibility is set-extensional in `F`, `Alloc` and the chosen list. -/
theorem admissible_seteq {σ1 σ2 : StL} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (ls : List Nat) {zs1 zs2 : List Nat} (hz : zs1.Perm zs2) :
    admissible L0 σ1 ls zs1 = admissible L0 σ2 ls zs2 := by
  apply Bool.eq_iff_iff.2
  rw [admissible_iff, admissible_iff, hz.nodup_iff]
  have hl := live_seteq hF
  constructor
  · rintro ⟨hn, h⟩; exact ⟨hn, fun z hz' => by
      obtain ⟨a, b, c⟩ := h z (hz.mem_iff.2 hz'); exact ⟨fun x => a ((hA z).2 x), fun x => b ((hl z).2 x), c⟩⟩
  · rintro ⟨hn, h⟩; exact ⟨hn, fun z hz' => by
      obtain ⟨a, b, c⟩ := h z (hz.mem_iff.1 hz'); exact ⟨fun x => a ((hA z).1 x), fun x => b ((hl z).1 x), c⟩⟩

theorem opOf_congr {F1 F2 : List FactL} (h : SetEq F1 F2) (o : Nat) : opOf F1 o = opOf F2 o :=
  uniq?_congr (h.filterMap _)

/-- **MC-T2b(b′) (set-extensionality), invocations.** For **every** pair of states
with the same set of facts and the same set `Alloc`, every invocation (with the
same allocator choice) gives `ResEquiv` results; in particular the post-states
have the same set of facts. -/
theorem invoke_setext {σ1 σ2 : StL} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p o : Nat) (args : List Val) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv (invoke L0 σ1 p o args w zf) (invoke L0 σ2 p o args w zf) := by
  have hop : findOp σ1.F o = findOp σ2.F o := by unfold findOp; rw [opOf_congr hF]
  cases h1 : findOp σ1.F o with
  | none =>
    have h2 : findOp σ2.F o = none := hop ▸ h1
    unfold invoke; rw [h1, h2]; trivial
  | some code =>
    have H : DepHyp0 σ1 σ2 o code args w zf :=
      { ha1 := h1, ha2 := hop ▸ h1, hb := fun _ _ _ _ _ => hF _, hc := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hF _,
        hd := fun _ _ => hF _, he := fun _ _ _ => hF _, hf := fun i _ => hA i }
    rw [invoke_core code p o args w zf σ1 H.ha1, invoke_core code p o args w zf σ2 H.ha2,
      H.tb, H.allA, H.ff,
      admissible_seteq (σ1 := σ2) (σ2 := σ1) hF.symm hA.symm (litsI o args w)
        (zs1 := zsOf code p args w zf σ2.F) (zs2 := zsOf code p args w zf σ1.F)
        (((H.Tperm (p := p)).map _).map _)]
    exact core9_resequiv H.Hset.symm H.I.symm H.BV.1.symm H.BV.2.symm H.Z.symm H.outs (H.Fp hF)
      (hA.append H.zs.symm)

/-- **MC-T2b(c) (corollary), invocations.** Two histories reaching the same
`(F, Alloc)` (as sets) give `ResEquiv` results for every invocation. -/
theorem same_state_same_result {σ1 σ2 : StL} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (_h1 : Reachable L0 σ1) (_h2 : Reachable L0 σ2) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv (invoke L0 σ1 p o args w zf) (invoke L0 σ2 p o args w zf) :=
  invoke_setext hF hA p o args w zf



end Quintessence.C43
