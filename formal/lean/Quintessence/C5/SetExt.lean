import Quintessence.C5.InvokeEq

/-!
# RC-11 (set-extensionality half), RC-15 (FS-9.2 outcome dependence), RC-14 (FS-9.1 frame)

Status: **Machine-checked** (phase 5). Spec: `foundations/candidates/C-5.4.md` FS-7 (Δ4), FS-9.1,
FS-9.2, §3.3 RC-11, RC-14, RC-15. C-4.12 originals: `C43/Dependence.lean` (`invoke_setext`,
`outcome_dependence`, `DepHyp0.*`), `C43/Frame.lean` (`frame`), `C413/DepE.lean` (L0E form).

The proof is **generic in the logic**, as `InvokeEq.LRen` is: `LSet L` packages what the core
needs from a logic for set-extensionality — `eval` and `cost` depend only on the **sets** `S(r)`
for `r ∈ refs(φ)` and on `π̄` up to `PRelS id` (`Rel` arguments, witnesses, minted triples as
sets); `evalQ` returns set-equal answers on set-equal structures. C-4.12's proof
(`Dependence.DepHyp0.*`) is re-run step by step over `LSet`.

* `LSet.outcome_dependence` — **FS-9.2 (MC-T6′) for any two states**, hypotheses (a)–(g) of
  C-4.12 (`DepHyp`): same label up to set payloads (`LabelEquiv5`), `Δ⁻`, `Δ⁺` set-equal, equal
  step-9 charge, verdict and fuel for every guard of `𝒢_W`, equal step-5 guard costs;
* `LSet.invoke_setext` — **MC-T2b(b′), invocations**: on states with set-equal facts and `Alloc`,
  every invocation (same allocator choice) gives `ResEquiv5` results;
* `LSet.frame` — **FS-9.1** for any two fact lists agreeing on the user facts of `heads(φ)`;
* `lsetL5E : LSet (L5 H (cost5 H))` — **no hypothesis** (`eval_congr5`, `evalQ_congr5`,
  `costU5_congr`); headline instances `outcome_dependence_L5E` (with every `E₅^u` charge of
  every step-5 guard and every query of `N`, `Dl`, `In`, `Out`), `invoke_setext_L5E`,
  `same_state_same_result_L5E`, `frame_L5E` (every `u`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct dedup uniq? SetEq LRel SELF renLL mem_dedup nodup_dedup
  dedup_perm uniq?_congr)

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## Result equivalence (C-4.12 F19) on C-5 results -/

/-- Results equal up to set payloads (C-4.12 `ResEquiv`). -/
def ResEquiv5 : Res Fm Qm → Res Fm Qm → Prop
  | .ok σ1 Z1 o1, .ok σ2 Z2 o2 =>
    SetEq σ1.F σ2.F ∧ SetEq σ1.alloc σ2.alloc ∧ SetEq Z1 Z2 ∧ LRel SetEq o1 o2
  | .unknown, .unknown | .malformed, .malformed | .tooLarge, .tooLarge | .forged, .forged
  | .inadmissible, .inadmissible => True
  | .fail l1, .fail l2 => l1 = l2
  | .sealed H1, .sealed H2 => SetEq H1 H2
  | .dead I1, .dead I2 => SetEq I1 I2
  | .veto B1 V1, .veto B2 V2 => SetEq B1 B2 ∧ SetEq V1 V2
  | _, _ => False

/-- As `ResEquiv5`, but on `ok` only `Z` and `outs` (FS-9.2: the pre-states differ). -/
def LabelEquiv5 : Res Fm Qm → Res Fm Qm → Prop
  | .ok _ Z1 o1, .ok _ Z2 o2 => SetEq Z1 Z2 ∧ LRel SetEq o1 o2
  | r1, r2 => ResEquiv5 r1 r2

/-! ## What the core needs from a logic for set-extensionality -/

/-- A logic whose evaluation, cost and query answers read relations (on the references of the
formula) and `π̄` only as sets. -/
structure LSet (L : Logic5 Fm Qm) : Prop where
  eval : ∀ φ {S S' : Struct} {P P' : Params}, (∀ r ∈ L.refs φ, SetEq (S' r) (S r)) →
    PRelS (@_root_.id Nat) P P' → L.eval φ S' P' = L.eval φ S P
  cost : ∀ φ {S S' : Struct} {P P' : Params}, (∀ r ∈ L.refs φ, SetEq (S' r) (S r)) →
    PRelS (@_root_.id Nat) P P' → L.cost φ S' P' = L.cost φ S P
  evalQ : ∀ q {S S' : Struct} {P P' : Params}, (∀ r, SetEq (S' r) (S r)) →
    PRelS (@_root_.id Nat) P P' → SetEq (L.evalQ q S' P') (L.evalQ q S P)

theorem PRelS.rfl5 (P : Params) : PRelS (@_root_.id Nat) P P :=
  PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl

/-! ## List and fact lemmas (C-5 types) -/

theorem SetEq.filter_congr5 {α : Type} {l1 l2 : List α} {p1 p2 : α → Bool} (h : SetEq l1 l2)
    (hp : ∀ x ∈ l1, p1 x = p2 x) : SetEq (l1.filter p1) (l2.filter p2) := by
  intro x; simp only [List.mem_filter]
  constructor
  · rintro ⟨hx, hq⟩; exact ⟨(h x).1 hx, by rw [← hp x hx]; exact hq⟩
  · rintro ⟨hx, hq⟩; have hx1 := (h x).2 hx; exact ⟨hx1, by rw [hp x hx1]; exact hq⟩

theorem SetEq.dedup5 {α : Type} [DecidableEq α] {l1 l2 : List α} (h : SetEq l1 l2) :
    SetEq (dedup l1) (dedup l2) := fun x => by
  rw [mem_dedup, mem_dedup]; exact h x

theorem LRel.map_of5 {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ (l : List α), (∀ a ∈ l, R (f a) (g a)) → LRel R (l.map f) (l.map g)
  | [], _ => .nil
  | a :: l, h => .cons (h a (by simp)) (LRel.map_of5 l (fun b hb => h b (by simp [hb])))

theorem mem_rows5 {F : List (Fact Fm Qm)} {h : Nat} {vs : List Val} :
    vs ∈ rows F h ↔ Fact.user h vs ∈ F := by
  unfold rows
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f <;> simp at he
    rename_i h' vs'
    obtain ⟨rfl, rfl⟩ := he; exact hf
  · intro hm; exact ⟨_, hm, by simp⟩

theorem rows_seteq5 {F F' : List (Fact Fm Qm)} {h : Nat}
    (hu : ∀ vs, Fact.user h vs ∈ F ↔ Fact.user h vs ∈ F') : SetEq (rows F' h) (rows F h) :=
  fun vs => by rw [mem_rows5, mem_rows5]; exact (hu vs).symm

theorem rows_seteq_of5 {F1 F2 : List (Fact Fm Qm)} (h : SetEq F1 F2) (x : Nat) :
    SetEq (rows F1 x) (rows F2 x) :=
  h.filterMap _

theorem mem_applyΔ5 {F del ins : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ applyΔ F del ins ↔ (f ∈ F ∧ f ∉ del) ∨ f ∈ ins := by
  unfold applyΔ
  simp only [List.mem_append, List.mem_filter, mem_dedup, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h1 : f ∈ F <;> by_cases h2 : f ∈ ins <;> simp [h1, h2]

theorem mem_deltaFacts5 {L : Logic5 Fm Qm} {code : Code Fm Qm} {E : List (Nat × Qm)} {S : Struct}
    {P : Params} {f : Fact Fm Qm} :
    f ∈ deltaFacts L code E S P ↔
      ∃ e ∈ E, e.1 ∈ code.W ∧ e.1 ∈ code.Rd ∧ ∃ vs ∈ L.evalQ e.2 S P, f = .user e.1 vs := by
  unfold deltaFacts
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, hw, hr⟩, vs, hvs, rfl⟩; exact ⟨e, he, hw, hr, vs, hvs, rfl⟩
  · rintro ⟨e, he, hw, hr, vs, hvs, rfl⟩; exact ⟨e, ⟨he, hw, hr⟩, vs, hvs, rfl⟩

theorem mem_trig5 {L : Logic5 Fm Qm} {F dm dp : List (Fact Fm Qm)} {x : Nat × Nat × Fm} :
    x ∈ trig L F dm dp ↔ ∃ q, Fact.guard x.1 q x.2.1 x.2.2 ∈ F ∧ touches (scope L x.2.2) (dm ++ dp) = true := by
  unfold trig
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | guard c q g κ =>
      simp only at he
      split at he
      · cases he; exact ⟨q, hf, by assumption⟩
      · cases he
    | _ => simp at he
  · rintro ⟨q, hf, ht⟩
    exact ⟨_, hf, by simp [ht]⟩

theorem admissible_iff5 {L : Logic5 Fm Qm} {σ : State Fm Qm} {ls zs : List Nat} :
    admissible L σ ls zs = true ↔ zs.Nodup ∧ ∀ z ∈ zs, z ∉ σ.alloc ∧ z ∉ live L σ.F ∧ z ∉ ls := by
  unfold admissible fresh
  simp [List.all_eq_true, List.mem_append, not_or, and_assoc]

theorem live_seteq5 {L : Logic5 Fm Qm} {F1 F2 : List (Fact Fm Qm)} (h : SetEq F1 F2) :
    SetEq (live L F1) (live L F2) := by
  intro x; simp only [live, List.mem_flatMap]
  exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, (h f).1 hf, hx⟩, fun ⟨f, hf, hx⟩ => ⟨f, (h f).2 hf, hx⟩⟩

/-- Admissibility is set-extensional in `F`, `Alloc` and the chosen list. -/
theorem admissible_seteq5 {L : Logic5 Fm Qm} {σ1 σ2 : State Fm Qm} (hF : SetEq σ1.F σ2.F)
    (hA : SetEq σ1.alloc σ2.alloc) (ls : List Nat) {zs1 zs2 : List Nat} (hz : zs1.Perm zs2) :
    admissible L σ1 ls zs1 = admissible L σ2 ls zs2 := by
  apply Bool.eq_iff_iff.2
  rw [admissible_iff5, admissible_iff5, hz.nodup_iff]
  have hl := live_seteq5 (L := L) hF
  constructor
  · rintro ⟨hn, h⟩; exact ⟨hn, fun z hz' => by
      obtain ⟨a, b, c⟩ := h z (hz.mem_iff.2 hz'); exact ⟨fun x => a ((hA z).2 x), fun x => b ((hl z).2 x), c⟩⟩
  · rintro ⟨hn, h⟩; exact ⟨hn, fun z hz' => by
      obtain ⟨a, b, c⟩ := h z (hz.mem_iff.1 hz'); exact ⟨fun x => a ((hA z).1 x), fun x => b ((hl z).1 x), c⟩⟩

theorem opOf_congr5 {F1 F2 : List (Fact Fm Qm)} (h : SetEq F1 F2) (o : Nat) : opOf F1 o = opOf F2 o :=
  uniq?_congr (h.filterMap _)

theorem mintLookup_Z5 (p : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)
    (T : List (Nat × List Val)) (j : Nat) (t : List Val) :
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

/-! ## The hypotheses (a)–(g) of FS-9.2, for any logic -/

/-- `scope(κ) ∩ W ≠ ∅`. -/
def meetsW5 (L : Logic5 Fm Qm) (W : List Nat) (κ : Fm) : Bool := (scope L κ).any (fun h => decide (h ∈ W))

/-- `dep(o, σ) := Rd ∪ ⋃{scope(κ) : GUARD(c, q, g, κ) ∈ 𝒢_W(σ)}`. -/
def depOf5 (L : Logic5 Fm Qm) (code : Code Fm Qm) (F : List (Fact Fm Qm)) : List Nat :=
  code.Rd ++ F.flatMap fun f => match f with
    | .guard _ _ _ κ => if meetsW5 L code.W κ then scope L κ else []
    | _ => []

/-- FS-9.2 (a)–(f) (C-4.12 `DepHyp0`), for a C-5 logic. -/
structure DepHyp05 (L : Logic5 Fm Qm) (σ1 σ2 : State Fm Qm) (o : Nat) (code : Code Fm Qm)
    (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) : Prop where
  ha1 : findOp σ1.F o = some code
  ha2 : findOp σ2.F o = some code
  hb : ∀ c q g κ, meetsW5 L code.W κ = true → (Fact.guard c q g κ ∈ σ1.F ↔ Fact.guard c q g κ ∈ σ2.F)
  hc : ∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW5 L code.W κ = true → g ≠ SELF →
    ∀ a b H k b0 b1 rev, (Fact.grant g a b H k b0 b1 rev ∈ σ1.F ↔ Fact.grant g a b H k b0 b1 rev ∈ σ2.F)
  hd : ∀ h ∈ code.W, (Fact.seal h o ∈ σ1.F ↔ Fact.seal h o ∈ σ2.F)
  he : ∀ h ∈ depOf5 L code σ1.F, ∀ vs, (Fact.user h vs ∈ σ1.F ↔ Fact.user h vs ∈ σ2.F)
  hf : ∀ i ∈ argIdents args w, (i ∈ σ1.alloc ↔ i ∈ σ2.alloc)

/-- FS-9.2 (a)–(g); (g): "`Z` is admissible at σ₁ iff at σ₂, and at both". -/
structure DepHyp5 (L : Logic5 Fm Qm) (σ1 σ2 : State Fm Qm) (p o : Nat) (code : Code Fm Qm)
    (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) : Prop
    extends DepHyp05 L σ1 σ2 o code args w zf where
  hg : admissible L σ1 (litsI o args w) (zsOf L code p args w zf σ1.F) = true ∧
       admissible L σ2 (litsI o args w) (zsOf L code p args w zf σ2.F) = true

/-! ## Step-by-step agreement (C-4.12 `DepHyp0.*`) -/

section Proof

variable {L : Logic5 Fm Qm} {σ1 σ2 : State Fm Qm} {p o : Nat} {code : Code Fm Qm} {args : List AVal}
  {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}

theorem Rd_sub_dep5 {F : List (Fact Fm Qm)} {h : Nat} (hh : h ∈ code.Rd) : h ∈ depOf5 L code F :=
  List.mem_append_left _ hh

theorem scope_sub_dep5 {F : List (Fact Fm Qm)} {c q g : Nat} {κ : Fm} (hm : Fact.guard c q g κ ∈ F)
    (hw : meetsW5 L code.W κ = true) {h : Nat} (hh : h ∈ scope L κ) : h ∈ depOf5 L code F :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, by simp [hw, hh]⟩)

theorem progS_seteq5 {F1 F2 : List (Fact Fm Qm)} {Rd : List Nat}
    (h : ∀ x ∈ Rd, ∀ vs, (Fact.user x vs ∈ F1 ↔ Fact.user x vs ∈ F2)) :
    ∀ r, SetEq (progS F2 Rd r) (progS F1 Rd r) := by
  intro r
  cases r with
  | pre x =>
    simp only [progS]
    split
    · rename_i hx; exact rows_seteq5 (h x hx)
    · exact SetEq.refl _
  | _ => exact SetEq.refl _

/-- `P1` built from set-equal mint requests are `PRelS id`-related (`z_j` lookups agree). -/
theorem prel_P1 (L : Logic5 Fm Qm) (code : Code Fm Qm) (p : Nat) (args : List AVal)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (F F' : List (Fact Fm Qm))
    (hT : SetEq (Tof L code p args w F') (Tof L code p args w F)) :
    PRelS (@_root_.id Nat) (P1of L code p args w zf F) (P1of L code p args w zf F') where
  atom i := by rw [C43.Val.ren_id]; rfl
  rel i := by rw [C43.renLL_id]; exact SetEq.refl _
  wit := by
    have : (fun e : Nat × List Val => (e.1, e.2.map (Val.ren (@_root_.id Nat)))) = fun e => e := by
      funext e; simp
    show SetEq w (w.map _); rw [this, List.map_id']; exact SetEq.refl _
  minted := by
    have : (fun e : Nat × List Val × Nat => (e.1, e.2.1.map (Val.ren (@_root_.id Nat)), @_root_.id Nat e.2.2)) =
        fun e => e := by
      funext e; simp
    show SetEq (Zof L code p args w zf F') ((Zof L code p args w zf F).map _)
    rw [this, List.map_id']
    exact hT.map _
  look j t := by
    have : t.map (Val.ren (@_root_.id Nat)) = t := by simp
    rw [this, C43.Val.ren_id]
    show mintLookup ⟨args, w, (Tof L code p args w F').map (fun e => (e.1, e.2, zf e)), .prin p, none⟩ j t =
      mintLookup ⟨args, w, (Tof L code p args w F).map (fun e => (e.1, e.2, zf e)), .prin p, none⟩ j t
    rw [mintLookup_Z5, mintLookup_Z5]
    by_cases h1 : (j, t) ∈ Tof L code p args w F
    · rw [if_pos h1, if_pos ((hT _).2 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 ((hT _).1 h))]
  prin := by rw [C43.Val.ren_id]; rfl
  inv := rfl

theorem delta_user5 {E : List (Nat × Qm)} {f : Fact Fm Qm} {S : Struct} {P : Params}
    (hf : f ∈ deltaFacts L code E S P) :
    ∃ h vs, f = .user h vs ∧ h ∈ code.W ∧ h ∈ code.Rd := by
  obtain ⟨e, _, hW, hR, vs, _, rfl⟩ := mem_deltaFacts5.1 hf
  exact ⟨_, _, rfl, hW, hR⟩

theorem mem_dmOf5 {F : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ dmOf L code p args w zf F ↔
      f ∈ F ∧ f ∈ delOf L code p args w zf F ∧ f ∉ insOf L code p args w zf F := by
  unfold dmOf FpOf
  simp only [List.mem_filter, decide_eq_true_eq, mem_applyΔ5]
  by_cases a : f ∈ F <;> by_cases b : f ∈ delOf L code p args w zf F <;>
    by_cases c : f ∈ insOf L code p args w zf F <;> simp [a, b, c]

theorem mem_dpOf5 {F : List (Fact Fm Qm)} {f : Fact Fm Qm} :
    f ∈ dpOf L code p args w zf F ↔ f ∈ insOf L code p args w zf F ∧ f ∉ F := by
  unfold dpOf FpOf
  simp only [List.mem_filter, decide_eq_true_eq, mem_applyΔ5]
  by_cases a : f ∈ F <;> by_cases c : f ∈ insOf L code p args w zf F <;> simp [a, c]

theorem delta_head5 {F : List (Fact Fm Qm)} {f : Fact Fm Qm}
    (hf : f ∈ dmOf L code p args w zf F ++ dpOf L code p args w zf F) : f.head ∈ code.W := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨_, hd, _⟩ := mem_dmOf5.1 hf
    obtain ⟨h, vs, rfl, hW, _⟩ := delta_user5 hd; exact hW
  · obtain ⟨hd, _⟩ := mem_dpOf5.1 hf
    obtain ⟨h, vs, rfl, hW, _⟩ := delta_user5 hd; exact hW

theorem meetsW_of_touch5 {F : List (Fact Fm Qm)} {κ : Fm}
    (ht : touches (scope L κ) (dmOf L code p args w zf F ++ dpOf L code p args w zf F) = true) :
    meetsW5 L code.W κ = true := by
  simp only [touches, List.any_eq_true, decide_eq_true_eq] at ht
  obtain ⟨f, hf, hs⟩ := ht
  simp only [meetsW5, List.any_eq_true, decide_eq_true_eq]
  exact ⟨_, hs, delta_head5 hf⟩

theorem grantOf_congr5 {F1 F2 : List (Fact Fm Qm)} {g : Nat}
    (hg : ∀ a b H k b0 b1 rev, (Fact.grant g a b H k b0 b1 rev ∈ F1 ↔ Fact.grant g a b H k b0 b1 rev ∈ F2)) :
    grantOf F2 g = grantOf F1 g := by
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

variable (LS : LSet L) (H : DepHyp05 L σ1 σ2 o code args w zf)
include H

theorem DepHyp05.rd : ∀ x ∈ code.Rd, ∀ vs, (Fact.user x vs ∈ σ1.F ↔ Fact.user x vs ∈ σ2.F) :=
  fun x hx => H.he x (Rd_sub_dep5 hx)

theorem DepHyp05.S0 : ∀ r, SetEq (progS σ2.F code.Rd r) (progS σ1.F code.Rd r) :=
  progS_seteq5 H.rd

theorem DepHyp05.tb : tooBig code σ2.F args w = tooBig code σ1.F args w := by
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

theorem DepHyp05.allA : (argIdents args w).all (fun i => decide (i ∈ σ2.alloc)) =
    (argIdents args w).all (fun i => decide (i ∈ σ1.alloc)) := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i hi => (H.hf i hi).2 (h i hi), fun h i hi => (H.hf i hi).1 (h i hi)⟩

include LS in
theorem DepHyp05.ff : firstFail L code.G (progS σ2.F code.Rd) (P0of p args w) =
    firstFail L code.G (progS σ1.F code.Rd) (P0of p args w) := by
  unfold firstFail
  congr 1
  funext e
  have := LS.eval e.2 (fun r _ => H.S0 r) (PRelS.rfl5 (P0of p args w))
  show (if L.eval e.2 _ _ then _ else _) = (if L.eval e.2 _ _ then _ else _)
  rw [this]

include LS in
theorem DepHyp05.Tset : SetEq (Tof L code p args w σ2.F) (Tof L code p args w σ1.F) := by
  unfold Tof mintReqs
  apply SetEq.dedup5
  intro x
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := LS.evalQ e.1 (fun r => H.S0 r) (PRelS.rfl5 (P0of p args w))
    exact ⟨_, ⟨e, he, rfl⟩, List.mem_map.2 ⟨t, (this t).1 ht, rfl⟩⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := LS.evalQ e.1 (fun r => H.S0 r) (PRelS.rfl5 (P0of p args w))
    exact ⟨_, ⟨e, he, rfl⟩, List.mem_map.2 ⟨t, (this t).2 ht, rfl⟩⟩

include LS in
theorem DepHyp05.Tperm : (Tof L code p args w σ2.F).Perm (Tof L code p args w σ1.F) := by
  unfold Tof mintReqs
  exact (List.perm_ext_iff_of_nodup (nodup_dedup _) (nodup_dedup _)).2 (H.Tset LS (p := p))

include LS in
theorem DepHyp05.Z : SetEq (Zof L code p args w zf σ2.F) (Zof L code p args w zf σ1.F) :=
  (H.Tset LS (p := p)).map _

include LS in
theorem DepHyp05.zs : SetEq (zsOf L code p args w zf σ2.F) (zsOf L code p args w zf σ1.F) :=
  (H.Z LS (p := p)).map _

include LS in
theorem DepHyp05.P12 : PRelS (@_root_.id Nat) (P1of L code p args w zf σ1.F) (P1of L code p args w zf σ2.F) :=
  prel_P1 L code p args w zf _ _ (H.Tset LS (p := p))

include LS in
theorem DepHyp05.P21 : PRelS (@_root_.id Nat) (P1of L code p args w zf σ2.F) (P1of L code p args w zf σ1.F) :=
  prel_P1 L code p args w zf _ _ (SetEq.symm (H.Tset LS (p := p)))

include LS in
theorem DepHyp05.del : SetEq (delOf L code p args w zf σ2.F) (delOf L code p args w zf σ1.F) := by
  unfold delOf deltaFacts
  apply C43.SetEq.flatMap_congr
  intro e
  exact SetEq.map _ (LS.evalQ e.2 (fun r => H.S0 r) (H.P12 LS (p := p)))

include LS in
theorem DepHyp05.ins : SetEq (insOf L code p args w zf σ2.F) (insOf L code p args w zf σ1.F) := by
  unfold insOf deltaFacts
  apply C43.SetEq.flatMap_congr
  intro e
  exact SetEq.map _ (LS.evalQ e.2 (fun r => H.S0 r) (H.P12 LS (p := p)))

theorem DepHyp05.dIn {f : Fact Fm Qm}
    (hf : f ∈ delOf L code p args w zf σ1.F ∨ f ∈ insOf L code p args w zf σ1.F) :
    (f ∈ σ1.F ↔ f ∈ σ2.F) := by
  rcases hf with hf | hf <;> obtain ⟨h, vs, rfl, _, hR⟩ := delta_user5 hf <;> exact H.rd h hR vs

include LS in
theorem DepHyp05.dm : SetEq (dmOf L code p args w zf σ2.F) (dmOf L code p args w zf σ1.F) := by
  intro f
  rw [mem_dmOf5, mem_dmOf5]
  have hd := H.del LS (p := p) f; have hi := H.ins LS (p := p) f
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨(H.dIn (p := p) (Or.inl (hd.1 b))).2 a, hd.1 b, fun x => c (hi.2 x)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨(H.dIn (p := p) (Or.inl b)).1 a, hd.2 b, fun x => c (hi.1 x)⟩

include LS in
theorem DepHyp05.dp : SetEq (dpOf L code p args w zf σ2.F) (dpOf L code p args w zf σ1.F) := by
  intro f
  rw [mem_dpOf5, mem_dpOf5]
  have hi := H.ins LS (p := p) f
  constructor
  · rintro ⟨b, c⟩; exact ⟨hi.1 b, fun x => c ((H.dIn (p := p) (Or.inr (hi.1 b))).1 x)⟩
  · rintro ⟨b, c⟩; exact ⟨hi.2 b, fun x => c ((H.dIn (p := p) (Or.inr b)).2 x)⟩

include LS in
theorem DepHyp05.Δ : SetEq (dmOf L code p args w zf σ2.F ++ dpOf L code p args w zf σ2.F)
    (dmOf L code p args w zf σ1.F ++ dpOf L code p args w zf σ1.F) :=
  (H.dm LS (p := p)).append (H.dp LS (p := p))

include LS in
theorem DepHyp05.post {h : Nat} (hh : h ∈ depOf5 L code σ1.F) (vs : List Val) :
    (Fact.user h vs ∈ FpOf L code p args w zf σ1.F ↔ Fact.user h vs ∈ FpOf L code p args w zf σ2.F) := by
  unfold FpOf
  rw [mem_applyΔ5, mem_applyΔ5, H.he h hh vs, ← H.del LS (p := p), ← H.ins LS (p := p)]

include LS in
theorem DepHyp05.Hset : SetEq (HOf L code p o args w zf σ2.F) (HOf L code p o args w zf σ1.F) := by
  unfold HOf
  apply SetEq.dedup5
  apply SetEq.filter_congr5 ((H.Δ LS (p := p)).map _)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  have hw := delta_head5 hf
  simp only [sealedBy, (H.hd _ hw)]

theorem DepHyp05.liveRdS : SetEq (liveRd code.Rd σ2.F) (liveRd code.Rd σ1.F) := by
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

include LS in
theorem DepHyp05.I : SetEq (IOf L code p args w zf σ2.F) (IOf L code p args w zf σ1.F) := by
  unfold IOf
  apply SetEq.dedup5
  apply SetEq.filter_congr5 ((H.dp LS (p := p)).flatMap _)
  intro x _
  have e1 := H.liveRdS x; have e2 := H.zs LS (p := p) x
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [e1, e2]

include LS in
theorem DepHyp05.touch (κ : Fm) :
    touches (scope L κ) (dmOf L code p args w zf σ2.F ++ dpOf L code p args w zf σ2.F) =
    touches (scope L κ) (dmOf L code p args w zf σ1.F ++ dpOf L code p args w zf σ1.F) := by
  unfold touches; exact (H.Δ LS (p := p)).any _

include LS in
theorem DepHyp05.trigS :
    SetEq (trig L σ2.F (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F))
      (trig L σ1.F (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F)) := by
  intro x
  rw [mem_trig5, mem_trig5]
  obtain ⟨c, g, κ⟩ := x
  rw [H.touch LS (p := p) κ]
  constructor
  · rintro ⟨q, hm, ht⟩; exact ⟨q, (H.hb c q g κ (meetsW_of_touch5 ht)).2 hm, ht⟩
  · rintro ⟨q, hm, ht⟩; exact ⟨q, (H.hb c q g κ (meetsW_of_touch5 ht)).1 hm, ht⟩

/-- Step-9 structures agree on every reference of a guard meeting `W` in σ₁. -/
theorem DepHyp05.conSS (LS : LSet L) {c q g : Nat} {κ : Fm} (hm : Fact.guard c q g κ ∈ σ1.F)
    (hw : meetsW5 L code.W κ = true) :
    ∀ r ∈ L.refs κ, SetEq
      (conS σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F) r)
      (conS σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F) r) := by
  intro r hr
  have hh : r.head ∈ depOf5 L code σ1.F := scope_sub_dep5 hm hw (List.mem_map_of_mem hr)
  cases r with
  | pre x => exact rows_seteq5 (H.he x hh)
  | post x => exact rows_seteq5 (H.post LS (p := p) hh)
  | ins x => exact rows_seteq_of5 (H.dp LS (p := p)) x
  | del x => exact rows_seteq_of5 (H.dm LS (p := p)) x

/-- **Guard charges**: every triggered guard has the same step-9 cost, verdict and fuel. -/
theorem DepHyp05.guard (LS : LSet L) {c q g : Nat} {κ : Fm} (hm : Fact.guard c q g κ ∈ σ1.F)
    (hw : meetsW5 L code.W κ = true) :
    L.cost κ (conS σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F))
        (conParams p o) =
      L.cost κ (conS σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F))
        (conParams p o) ∧
    L.eval κ (conS σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F))
        (conParams p o) =
      L.eval κ (conS σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F))
        (conParams p o) ∧
    (g ≠ SELF → ∀ δ, fuel σ2.F g δ = fuel σ1.F g δ) := by
  refine ⟨LS.cost κ (H.conSS LS (p := p) hm hw) (PRelS.rfl5 _),
    LS.eval κ (H.conSS LS (p := p) hm hw) (PRelS.rfl5 _), fun hg δ => ?_⟩
  unfold fuel; rw [grantOf_congr5 (H.hc c q g κ hm hw hg)]

include LS in
theorem DepHyp05.deltaCE (κ : Fm) :
    deltaC (scope L κ) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F) =
      deltaC (scope L κ) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F) := by
  unfold deltaC
  exact (dedup_perm ((H.Δ LS (p := p)).filter _)).length_eq

theorem DepHyp05.hits (LS : LSet L) {c q g : Nat} {κ : Fm} (hm : Fact.guard c q g κ ∈ σ1.F)
    (hw : meetsW5 L code.W κ = true) :
    budgetHit L σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F) p o g κ =
      budgetHit L σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F) p o g κ ∧
    violHit L σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F) p o g κ =
      violHit L σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F) p o g κ := by
  obtain ⟨hc, he, hf⟩ := H.guard LS (p := p) hm hw
  have hb : budgetHit L σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F) p o g κ =
      budgetHit L σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F) p o g κ := by
    unfold budgetHit
    by_cases hg : g = SELF
    · simp [hg]
    · rw [hf hg, H.deltaCE LS (p := p), hc]
  refine ⟨hb, ?_⟩
  unfold violHit
  rw [hb, he]

include LS in
theorem DepHyp05.BV : SetEq (BOf L code p o args w zf σ2.F) (BOf L code p o args w zf σ1.F) ∧
    SetEq (VOf L code p o args w zf σ2.F) (VOf L code p o args w zf σ1.F) := by
  have key : ∀ x ∈ trig L σ2.F (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F),
      ∃ q, Fact.guard x.1 q x.2.1 x.2.2 ∈ σ1.F ∧ meetsW5 L code.W x.2.2 = true := by
    intro x hx
    have hx1 := (H.trigS LS (p := p) x).1 hx
    obtain ⟨c, g, κ⟩ := x
    obtain ⟨q, hm, ht⟩ := mem_trig5.1 hx1
    exact ⟨q, hm, meetsW_of_touch5 ht⟩
  constructor
  · unfold BOf vetoB
    apply SetEq.dedup5; apply SetEq.map
    apply SetEq.filter_congr5 (H.trigS LS (p := p))
    intro x hx; obtain ⟨q, hm, hw⟩ := key x hx; exact (H.hits LS hm hw).1
  · unfold VOf vetoV
    apply SetEq.dedup5; apply SetEq.map
    apply SetEq.filter_congr5 (H.trigS LS (p := p))
    intro x hx; obtain ⟨q, hm, hw⟩ := key x hx; exact (H.hits LS hm hw).2

include LS in
theorem DepHyp05.postS :
    ∀ r, SetEq (progS (FpOf L code p args w zf σ2.F) code.Rd r) (progS (FpOf L code p args w zf σ1.F) code.Rd r) :=
  progS_seteq5 (fun x hx vs => H.post LS (p := p) (Rd_sub_dep5 hx) vs)

include LS in
theorem DepHyp05.outs : LRel SetEq (outsOf L code p args w zf σ1.F) (outsOf L code p args w zf σ2.F) := by
  unfold outsOf
  apply LRel.map_of5
  intro q _
  exact LS.evalQ q (S := progS (FpOf L code p args w zf σ2.F) code.Rd)
    (S' := progS (FpOf L code p args w zf σ1.F) code.Rd)
    (fun r => SetEq.symm (H.postS LS (p := p) r)) (H.P21 LS (p := p))

theorem DepHyp05.Fp (LS : LSet L) (hF : SetEq σ1.F σ2.F) :
    SetEq (FpOf L code p args w zf σ1.F) (FpOf L code p args w zf σ2.F) := by
  intro f
  unfold FpOf
  rw [mem_applyΔ5, mem_applyΔ5, hF f, ← H.del LS (p := p), ← H.ins LS (p := p)]

end Proof

theorem core9_equiv5 {wsh tb allA : Bool} {ff : Option Str} {fr : Bool}
    {H1 I1 B1 V1 H2 I2 B2 V2 : List Nat} {F1 F2 : List (Fact Fm Qm)} {a1 a2 : List Nat}
    {Z1 Z2 : List (Nat × List Val × Nat)} {o1 o2 : List (List (List Val))}
    (hH : SetEq H1 H2) (hI : SetEq I1 I2) (hB : SetEq B1 B2) (hV : SetEq V1 V2)
    (hZ : SetEq Z1 Z2) (ho : LRel SetEq o1 o2) :
    LabelEquiv5 (core9 wsh tb allA ff fr H1 I1 B1 V1 F1 a1 Z1 o1)
      (core9 wsh tb allA ff fr H2 I2 B2 V2 F2 a2 Z2 o2) ∧
    ((SetEq F1 F2 ∧ SetEq a1 a2) → ResEquiv5 (core9 wsh tb allA ff fr H1 I1 B1 V1 F1 a1 Z1 o1)
      (core9 wsh tb allA ff fr H2 I2 B2 V2 F2 a2 Z2 o2)) := by
  unfold core9
  cases wsh <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
  · exact ⟨trivial, fun _ => trivial⟩
  cases tb <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · cases allA <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
    · exact ⟨trivial, fun _ => trivial⟩
    cases ff with
    | some l => exact ⟨(rfl : l = l), fun _ => (rfl : l = l)⟩
    | none =>
      cases fr <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true]
      · exact ⟨trivial, fun _ => trivial⟩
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
            exact ⟨⟨hZ, ho⟩, fun h => ⟨h.1, h.2, hZ, ho⟩⟩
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
            exact ⟨⟨hB, hV⟩, fun _ => ⟨hB, hV⟩⟩
        · have i2 : I2 ≠ [] := fun h => i1 (eI.2 h)
          simp only [ne_eq, i1, i2, not_false_eq_true, ite_true]
          exact ⟨hI, fun _ => hI⟩
      · have h2 : H2 ≠ [] := fun h => h1 (eH.2 h)
        simp only [ne_eq, h1, h2, not_false_eq_true, ite_true]
        exact ⟨hH, fun _ => hH⟩
  · exact ⟨trivial, fun _ => trivial⟩

/-! ## FS-9.2 and MC-T2b(b′), for any logic with `LSet` -/

namespace LSet
variable {L : Logic5 Fm Qm} (LS : LSet L)
include LS

/-- The (a)–(f) core of FS-9.2 given equal step-6 admissibility. -/
theorem outcome_dependence0 {σ1 σ2 : State Fm Qm} {p o : Nat} {code : Code Fm Qm} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (H : DepHyp05 L σ1 σ2 o code args w zf)
    (hfr : admissible L σ2 (litsI o args w) (zsOf L code p args w zf σ2.F) =
      admissible L σ1 (litsI o args w) (zsOf L code p args w zf σ1.F)) :
    LabelEquiv5 (invoke L σ1 p o args w zf) (invoke L σ2 p o args w zf) ∧
    SetEq (dmOf L code p args w zf σ1.F) (dmOf L code p args w zf σ2.F) ∧
    SetEq (dpOf L code p args w zf σ1.F) (dpOf L code p args w zf σ2.F) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW5 L code.W κ = true →
      L.cost κ (conS σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F))
        (conParams p o) =
      L.cost κ (conS σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F))
        (conParams p o) ∧
      L.eval κ (conS σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F))
        (conParams p o) =
      L.eval κ (conS σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F))
        (conParams p o)) ∧
    (∀ e ∈ code.G, L.cost e.2 (progS σ1.F code.Rd) (P0of p args w) =
      L.cost e.2 (progS σ2.F code.Rd) (P0of p args w)) := by
  refine ⟨?_, (H.dm LS).symm, (H.dp LS).symm,
    fun c q g κ hm hw => ⟨(H.guard LS hm hw).1.symm, (H.guard LS hm hw).2.1.symm⟩,
    fun e _ => (LS.cost e.2 (fun r _ => H.S0 r) (PRelS.rfl5 _)).symm⟩
  rw [invoke_core L code p o args w zf σ1 H.ha1, invoke_core L code p o args w zf σ2 H.ha2,
    H.tb, H.allA, H.ff LS, hfr]
  exact (core9_equiv5 (H.Hset LS).symm (H.I LS).symm (H.BV LS).1.symm (H.BV LS).2.symm
    (H.Z LS).symm (H.outs LS)).1

/-- **FS-9.2 (MC-T6′) for any two states, hypotheses (a)–(g)**, for any logic with `LSet`. -/
theorem outcome_dependence {σ1 σ2 : State Fm Qm} {p o : Nat} {code : Code Fm Qm} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} (H : DepHyp5 L σ1 σ2 p o code args w zf) :
    LabelEquiv5 (invoke L σ1 p o args w zf) (invoke L σ2 p o args w zf) ∧
    SetEq (dmOf L code p args w zf σ1.F) (dmOf L code p args w zf σ2.F) ∧
    SetEq (dpOf L code p args w zf σ1.F) (dpOf L code p args w zf σ2.F) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW5 L code.W κ = true →
      L.cost κ (conS σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F))
        (conParams p o) =
      L.cost κ (conS σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F))
        (conParams p o) ∧
      L.eval κ (conS σ1.F (FpOf L code p args w zf σ1.F) (dmOf L code p args w zf σ1.F) (dpOf L code p args w zf σ1.F))
        (conParams p o) =
      L.eval κ (conS σ2.F (FpOf L code p args w zf σ2.F) (dmOf L code p args w zf σ2.F) (dpOf L code p args w zf σ2.F))
        (conParams p o)) ∧
    (∀ e ∈ code.G, L.cost e.2 (progS σ1.F code.Rd) (P0of p args w) =
      L.cost e.2 (progS σ2.F code.Rd) (P0of p args w)) :=
  LS.outcome_dependence0 H.toDepHyp05 (by rw [H.hg.1, H.hg.2])

/-- **MC-T2b(b′) (set-extensionality), invocations** (RC-11): on states with the same set of
facts and the same set `Alloc`, every invocation with the same allocator choice gives
`ResEquiv5` results (post-states set-equal). -/
theorem invoke_setext {σ1 σ2 : State Fm Qm} (hF : SetEq σ1.F σ2.F) (hA : SetEq σ1.alloc σ2.alloc)
    (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv5 (invoke L σ1 p o args w zf) (invoke L σ2 p o args w zf) := by
  have hop : findOp σ1.F o = findOp σ2.F o := by unfold findOp; rw [opOf_congr5 hF]
  cases h1 : findOp σ1.F o with
  | none =>
    have h2 : findOp σ2.F o = none := hop ▸ h1
    unfold invoke; rw [h1, h2]; trivial
  | some code =>
    have H : DepHyp05 L σ1 σ2 o code args w zf :=
      { ha1 := h1, ha2 := hop ▸ h1, hb := fun _ _ _ _ _ => hF _,
        hc := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hF _,
        hd := fun _ _ => hF _, he := fun _ _ _ => hF _, hf := fun i _ => hA i }
    rw [invoke_core L code p o args w zf σ1 H.ha1, invoke_core L code p o args w zf σ2 H.ha2,
      H.tb, H.allA, H.ff LS,
      admissible_seteq5 (σ1 := σ2) (σ2 := σ1) hF.symm hA.symm (litsI o args w)
        (zs1 := zsOf L code p args w zf σ2.F) (zs2 := zsOf L code p args w zf σ1.F)
        (((H.Tperm LS (p := p)).map _).map _)]
    exact (core9_equiv5 (H.Hset LS).symm (H.I LS).symm (H.BV LS).1.symm (H.BV LS).2.symm
      (H.Z LS).symm (H.outs LS)).2 ⟨H.Fp LS hF, hA.append (H.zs LS).symm⟩

/-- **MC-T2b(c), invocations**: two histories reaching the same `(F, Alloc)` as sets. -/
theorem same_state_same_result {σ1 σ2 : State Fm Qm} (hF : SetEq σ1.F σ2.F)
    (hA : SetEq σ1.alloc σ2.alloc) (_h1 : Reachable L σ1) (_h2 : Reachable L σ2) (p o : Nat)
    (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv5 (invoke L σ1 p o args w zf) (invoke L σ2 p o args w zf) :=
  LS.invoke_setext hF hA p o args w zf

/-- The plain state structure: every reference to `h` reads `F|h`. -/
def stS5 (F : List (Fact Fm Qm)) : Struct := fun r => rows F r.head

/-- **FS-9.1 (frame), any two fact lists** (RC-14): if no user fact of a head of `φ` differs,
`eval` and the cost agree. -/
theorem frame {F F' : List (Fact Fm Qm)} (φ : Fm)
    (hu : ∀ x ∈ scope L φ, ∀ vs, Fact.user x vs ∈ F ↔ Fact.user x vs ∈ F') (P : Params) :
    L.eval φ (stS5 F') P = L.eval φ (stS5 F) P ∧ L.cost φ (stS5 F') P = L.cost φ (stS5 F) P :=
  ⟨LS.eval φ (fun r hr => rows_seteq5 (hu r.head (List.mem_map_of_mem hr))) (PRelS.rfl5 P),
   LS.cost φ (fun r hr => rows_seteq5 (hu r.head (List.mem_map_of_mem hr))) (PRelS.rfl5 P)⟩

/-- FS-9.1 on the step-9 / program structures: a commit whose effective delta `dm ∪ dp` has no
fact with a head in `scope(φ)` leaves `eval` and the cost of φ unchanged between `F` and
`applyΔ`-style post-states, as long as the user facts of `scope(φ)` agree. -/
theorem frame_progS {F F' : List (Fact Fm Qm)} (φ : Fm) (Rd : List Nat)
    (hu : ∀ x ∈ scope L φ, ∀ vs, Fact.user x vs ∈ F ↔ Fact.user x vs ∈ F') (P : Params) :
    L.eval φ (progS F' Rd) P = L.eval φ (progS F Rd) P ∧ L.cost φ (progS F' Rd) P = L.cost φ (progS F Rd) P := by
  have hS : ∀ r ∈ L.refs φ, SetEq (progS F' Rd r) (progS F Rd r) := by
    intro r hr
    cases r with
    | pre x =>
      simp only [progS]
      split
      · exact rows_seteq5 (hu x (List.mem_map_of_mem hr))
      · exact SetEq.refl _
    | _ => exact SetEq.refl _
  exact ⟨LS.eval φ hS (PRelS.rfl5 P), LS.cost φ hS (PRelS.rfl5 P)⟩

end LSet

/-! ## The L₅ instance -/

/-- `L5 H c` is set-extensional for every `H` and every set-extensional cost `c`. -/
theorem lsetL5 (H : Str → Str) (c : Formula → Struct → Params → Nat)
    (hc : ∀ φ {S S' : Struct} {P P' : Params}, (∀ r ∈ φ.refs, SetEq (S' r) (S r)) →
      PRelS (@_root_.id Nat) P P' → c φ S' P' = c φ S P) : LSet (L5 H c) where
  eval φ _ _ _ _ hS hP := eval_congr5 H φ hS hP
  cost φ _ _ _ _ hS hP := hc φ hS hP
  evalQ q _ _ _ _ hS hP := evalQ_congr5 H q (fun r _ => hS r) hP

/-- `L5 H E₅^{64}`: **no hypothesis** (`Cost5Gen.costU5_congr`). -/
theorem lsetL5E (H : Str → Str) : LSet (L5 H (cost5 H)) :=
  lsetL5 H (cost5 H) (fun φ _ _ _ _ hS hP => costU5_congr 64 H φ hS hP)

/-- **RC-11 set-extensionality on C-5's L₅ machine with E₅, every `H`.** -/
theorem invoke_setext_L5E (H : Str → Str) {σ1 σ2 : State Formula Query} (hF : SetEq σ1.F σ2.F)
    (hA : SetEq σ1.alloc σ2.alloc) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    ResEquiv5 (invoke (L5 H (cost5 H)) σ1 p o args w zf) (invoke (L5 H (cost5 H)) σ2 p o args w zf) :=
  (lsetL5E H).invoke_setext hF hA p o args w zf

theorem same_state_same_result_L5E (H : Str → Str) {σ1 σ2 : State Formula Query} (hF : SetEq σ1.F σ2.F)
    (hA : SetEq σ1.alloc σ2.alloc) (h1 : Reachable (L5 H (cost5 H)) σ1) (h2 : Reachable (L5 H (cost5 H)) σ2)
    (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    ResEquiv5 (invoke (L5 H (cost5 H)) σ1 p o args w zf) (invoke (L5 H (cost5 H)) σ2 p o args w zf) :=
  (lsetL5E H).same_state_same_result hF hA h1 h2 p o args w zf

/-- **FS-9.2 (MC-T6′) on L₅ with E₅, every `H`** (RC-15): the label, `Δ⁻`, `Δ⁺`, every step-9
`E₅^{64}` charge and verdict of `𝒢_W`, and **every `E₅^u`** charge of each step-5 guard and each
query of `N`, `Dl`, `In`, `Out` agree. -/
theorem outcome_dependence_L5E (H : Str → Str) {σ1 σ2 : State Formula Query} {p o : Nat}
    {code : Code Formula Query} {args : List AVal} {w : List (Nat × List Val)} {zf : Nat × List Val → Nat}
    (D : DepHyp5 (L5 H (cost5 H)) σ1 σ2 p o code args w zf) :
    LabelEquiv5 (invoke (L5 H (cost5 H)) σ1 p o args w zf) (invoke (L5 H (cost5 H)) σ2 p o args w zf) ∧
    SetEq (dmOf (L5 H (cost5 H)) code p args w zf σ1.F) (dmOf (L5 H (cost5 H)) code p args w zf σ2.F) ∧
    SetEq (dpOf (L5 H (cost5 H)) code p args w zf σ1.F) (dpOf (L5 H (cost5 H)) code p args w zf σ2.F) ∧
    (∀ c q g κ, Fact.guard c q g κ ∈ σ1.F → meetsW5 (L5 H (cost5 H)) code.W κ = true →
      cost5 H κ (conS σ1.F (FpOf (L5 H (cost5 H)) code p args w zf σ1.F) (dmOf (L5 H (cost5 H)) code p args w zf σ1.F)
          (dpOf (L5 H (cost5 H)) code p args w zf σ1.F)) (conParams p o) =
      cost5 H κ (conS σ2.F (FpOf (L5 H (cost5 H)) code p args w zf σ2.F) (dmOf (L5 H (cost5 H)) code p args w zf σ2.F)
          (dpOf (L5 H (cost5 H)) code p args w zf σ2.F)) (conParams p o)) ∧
    (∀ u, ∀ e ∈ code.G, costU5 u H e.2 (progS σ1.F code.Rd) (P0of p args w) =
      costU5 u H e.2 (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ q ∈ code.N, costQU5 u H q (progS σ1.F code.Rd) (P0of p args w) =
      costQU5 u H q (progS σ2.F code.Rd) (P0of p args w)) ∧
    (∀ u, ∀ e ∈ code.Dl ++ code.In,
      costQU5 u H e.2 (progS σ1.F code.Rd) (P1of (L5 H (cost5 H)) code p args w zf σ1.F) =
      costQU5 u H e.2 (progS σ2.F code.Rd) (P1of (L5 H (cost5 H)) code p args w zf σ2.F)) ∧
    (∀ u, ∀ q ∈ code.Out,
      costQU5 u H q (progS (FpOf (L5 H (cost5 H)) code p args w zf σ1.F) code.Rd)
          (P1of (L5 H (cost5 H)) code p args w zf σ1.F) =
      costQU5 u H q (progS (FpOf (L5 H (cost5 H)) code p args w zf σ2.F) code.Rd)
          (P1of (L5 H (cost5 H)) code p args w zf σ2.F)) := by
  have LS := lsetL5E H
  have H0 := D.toDepHyp05
  obtain ⟨h1, h2, h3, h4, -⟩ := LS.outcome_dependence D
  refine ⟨h1, h2, h3, fun c q g κ hm hw => (h4 c q g κ hm hw).1,
    fun u e _ => (costU5_congr u H e.2 (fun r _ => H0.S0 r) (PRelS.rfl5 _)).symm,
    fun u q _ => (costQU5_congr u H q (fun r _ => H0.S0 r) (PRelS.rfl5 _)).symm,
    fun u e _ => (costQU5_congr u H e.2 (fun r _ => H0.S0 r) (H0.P12 LS)).symm,
    fun u q _ => costQU5_congr u H q (fun r _ => SetEq.symm (H0.postS LS r)) (H0.P21 LS)⟩

/-- **FS-9.1 on L₅, every `E₅^u`** (RC-14). -/
theorem frame_L5E (H : Str → Str) {F F' : List (Fact Formula Query)} (φ : Formula)
    (hu : ∀ x ∈ φ.refs.map Ref.head, ∀ vs, Fact.user x vs ∈ F ↔ Fact.user x vs ∈ F') (P : Params) (u : Nat) :
    eval H φ (LSet.stS5 F') P = eval H φ (LSet.stS5 F) P ∧
      costU5 u H φ (LSet.stS5 F') P = costU5 u H φ (LSet.stS5 F) P :=
  ⟨eval_congr5 H φ (fun r hr => rows_seteq5 (hu r.head (List.mem_map_of_mem hr))) (PRelS.rfl5 P),
   costU5_congr u H φ (fun r hr => rows_seteq5 (hu r.head (List.mem_map_of_mem hr))) (PRelS.rfl5 P)⟩

end Quintessence.C5
