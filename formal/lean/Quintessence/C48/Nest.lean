import Quintessence.C47.Faith.Tmpl
import Quintessence.C48.VectorsTR

/-!
# C-11.2-OUT corrected: set-canonical `nest_map` / `nest_set` (F-021, divergence 2 of F-018)

Status: **Machine-checked.**

F-018 (`run_nestMap_setext_false`, `run_nestSet_setext_false`) showed the model's
`nest_map`/`nest_set` outputs depend on the listing of the input relation (`SOut.map` is
compared as a list; a `nest_set` group is the concatenation of its tuples, which also
identifies the group `{(1), (2)}` with `{(1, 2)}`). Here:

* `NOut` — decoder outputs with two set-canonical constructors: `nmap` (a finite map from
  key tuples to **sets** of rest tuples, compared extensionally, `MapEq`) and `nset`
  (a **set of sets** of tuples, `SetSetEq`); every other output is `old o` (`SOut`);
* `runDC`, `runQC`, `runOC` — the corrected decoder semantics (groups are not
  flattened);
* `nestMapC_spec`, `nestSetC_spec` — the FS-11.2 clauses ("the map from key tuples to the
  set of remaining-column tuples"; "the set of its groups") as membership statements;
* `runQC_nestMap_setext`, `runQC_nestSet_setext` — **C-11.2-OUT holds** for the
  corrected decoders (set-extensional in `R`);
* transfer: for nest-free decoders `runQC = old ∘ runQ`, `runOC = old ∘ runO`; the
  corrected accommodation relation `AccRKC` (A2, A4 with `runOC`/`runQC`, `OutEqC`) is
  **equivalent** to `AccRK` for every template whose decoders are nest-free
  (`accRKC_iff`), and holds for `K_map`, `K_tb`, `K_gr`, `K_tr`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C48

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C45 (mrun5 KReachR allowedCR)
open Quintessence.C45.Acc (AccRK)

/-! ## Outputs -/

/-- A finite map from key tuples to sets of tuples, compared extensionally. -/
def MapEq (a b : List (List Val × List (List Val))) : Prop :=
  (∀ k, (∃ g, (k, g) ∈ a) ↔ (∃ g, (k, g) ∈ b)) ∧ ∀ k g g', (k, g) ∈ a → (k, g') ∈ b → SetEq g g'

/-- Sets of sets of tuples, compared extensionally. -/
def SetSetEq (a b : List (List (List Val))) : Prop :=
  (∀ g ∈ a, ∃ g' ∈ b, SetEq g g') ∧ (∀ g' ∈ b, ∃ g ∈ a, SetEq g g')

/-- Corrected decoder outputs. -/
inductive NOut where
  | old (o : SOut)
  | nmap (kv : List (List Val × List (List Val)))
  | nset (gs : List (List (List Val)))

/-- Corrected output equality (`old`/`old` is `OutEq`; a model `SOut.map` is compared
with `nmap` extensionally). -/
def OutEqC : NOut → NOut → Prop
  | .old a, .old b => OutEq a b
  | .nmap a, .nmap b => MapEq a b
  | .nmap a, .old (.map b) => MapEq a b
  | .old (.map a), .nmap b => MapEq a b
  | .nset a, .nset b => SetSetEq a b
  | _, _ => False

/-- Decoder values with nested outputs. -/
inductive DVC where
  | dv (x : DV)
  | nout (o : NOut)

def keyOf (ks : List Nat) (t : List Val) : List Val := ks.map (fun k => t.getD k .bot)

def restOf (ks : List Nat) (t : List Val) : List Val :=
  ((List.range t.length).filter (fun i => !decide (i ∈ ks))).map (fun i => t.getD i .bot)

/-- **Corrected decoder semantics**: `nest_map` keeps each group as a set of rest tuples
(as before) but is compared as a map; `nest_set` outputs the set of groups, each a set
of tuples (not their concatenation). Every other decoder is `Dec.run`. -/
def runDC : Dec → DVC → DVC
  | .nestMap ks, .dv (.rel R) => .nout (.nmap (groupBy ks (dedup R)))
  | .nestSet ks, .dv (.rel R) => .nout (.nset ((groupBy ks (dedup R)).map Prod.snd))
  | .nestMap _, _ => .nout (.old .bot)
  | .nestSet _, _ => .nout (.old .bot)
  | .comp d2 d1, x => runDC d2 (runDC d1 x)
  | d, .dv x => .dv (d.run x)
  | _, .nout _ => .nout (.old .bot)

def DVC.toOut : DVC → NOut
  | .dv x => .old x.toOut
  | .nout o => o

def runQC (d : Dec) (R : List (List Val)) : NOut := (runDC d (.dv (.rel R))).toOut
def runOC (d : Dec) (outs : Outs) : NOut := (runDC d (.dv (.rels outs))).toOut

def nestFree : Dec → Bool
  | .nestMap _ => false
  | .nestSet _ => false
  | .comp d2 d1 => nestFree d2 && nestFree d1
  | _ => true

theorem runC_of_nestFree : ∀ (d : Dec), nestFree d = true → ∀ x, runDC d (.dv x) = .dv (d.run x)
  | .comp d2 d1, h, x => by
    simp only [nestFree, Bool.and_eq_true] at h
    simp only [runDC, runC_of_nestFree d1 h.2, runC_of_nestFree d2 h.1, Dec.run]
  | .unit, _, x => by cases x <;> rfl
  | .out _, _, x => by cases x <;> rfl
  | .set, _, x => by cases x <;> rfl
  | .proj _, _, x => by cases x <;> rfl
  | .single, _, x => by cases x <;> rfl
  | .bool, _, x => by cases x <;> rfl
  | .seq _, _, x => by cases x <;> rfl
  | .sort _, _, x => by cases x <;> rfl
  | .nestMap _, h, _ => by cases h
  | .nestSet _, h, _ => by cases h

theorem runQC_of_nestFree {d : Dec} (h : nestFree d = true) (R : List (List Val)) :
    runQC d R = .old (d.runQ R) := by
  simp only [runQC, runC_of_nestFree d h, DVC.toOut, Dec.runQ]

theorem runOC_of_nestFree {d : Dec} (h : nestFree d = true) (outs : Outs) :
    runOC d outs = .old (d.runO outs) := by
  simp only [runOC, runC_of_nestFree d h, DVC.toOut, Dec.runO]

theorem outEqC_old (a b : SOut) : OutEqC (.old a) (.old b) ↔ OutEq a b := by
  cases a <;> cases b <;> simp [OutEqC, OutEq]

/-! ## FS-11.2 clauses for the corrected nest decoders -/

theorem mem_groupBy {ks : List Nat} {R : List (List Val)} {k : List Val} {g : List (List Val)} :
    (k, g) ∈ groupBy ks R ↔ (∃ t ∈ R, keyOf ks t = k) ∧ g = (R.filter (fun t => decide (keyOf ks t = k))).map (restOf ks) := by
  unfold groupBy
  simp only [List.mem_map, mem_dedup, Prod.mk.injEq]
  constructor
  · rintro ⟨key, ⟨t, ht, rfl⟩, rfl, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, rfl, rfl⟩

/-- **C-11.2-OUT, `nest_map(k̄)`, corrected**: "the map from key tuples (columns `k̄`)
to the set of remaining-column tuples" of the relation `R`. -/
theorem nestMapC_spec (ks : List Nat) (R : List (List Val)) :
    ∃ kv, runQC (Dec.nestMap ks) R = .nmap kv ∧
      (∀ k, (∃ g, (k, g) ∈ kv) ↔ ∃ t ∈ R, keyOf ks t = k) ∧
      ∀ k g, (k, g) ∈ kv → ∀ u, u ∈ g ↔ ∃ t ∈ R, keyOf ks t = k ∧ restOf ks t = u := by
  refine ⟨groupBy ks (dedup R), rfl, fun k => ?_, fun k g hg u => ?_⟩
  · constructor
    · rintro ⟨g, hg⟩
      obtain ⟨⟨t, ht, e⟩, -⟩ := mem_groupBy.1 hg
      exact ⟨t, mem_dedup.1 ht, e⟩
    · rintro ⟨t, ht, e⟩
      exact ⟨_, mem_groupBy.2 ⟨⟨t, mem_dedup.2 ht, e⟩, rfl⟩⟩
  · obtain ⟨-, rfl⟩ := mem_groupBy.1 hg
    simp only [List.mem_map, List.mem_filter, mem_dedup, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ⟨ht, e⟩, rfl⟩; exact ⟨t, ht, e, rfl⟩
    · rintro ⟨t, ht, e, rfl⟩; exact ⟨t, ⟨ht, e⟩, rfl⟩

/-- **C-11.2-OUT, `nest_set(k̄)`, corrected**: "the set of the groups of `nest_map(k̄)`",
each group a set of tuples. -/
theorem nestSetC_spec (ks : List Nat) (R : List (List Val)) :
    ∃ gs, runQC (Dec.nestSet ks) R = .nset gs ∧
      (∀ g ∈ gs, ∃ k, (∃ t ∈ R, keyOf ks t = k) ∧ ∀ u, u ∈ g ↔ ∃ t ∈ R, keyOf ks t = k ∧ restOf ks t = u) ∧
      ∀ k, (∃ t ∈ R, keyOf ks t = k) → ∃ g ∈ gs, ∀ u, u ∈ g ↔ ∃ t ∈ R, keyOf ks t = k ∧ restOf ks t = u := by
  obtain ⟨kv, hkv, h1, h2⟩ := nestMapC_spec ks R
  have e : kv = groupBy ks (dedup R) := by simpa [runQC, runDC, DVC.toOut] using hkv.symm
  subst e
  refine ⟨_, rfl, fun g hg => ?_, fun k hk => ?_⟩
  · obtain ⟨⟨k, g'⟩, hm, rfl⟩ := List.mem_map.1 hg
    exact ⟨k, (h1 k).1 ⟨_, hm⟩, h2 k _ hm⟩
  · obtain ⟨g, hg⟩ := (h1 k).2 hk
    exact ⟨g, List.mem_map.2 ⟨_, hg, rfl⟩, h2 k g hg⟩

/-- **C-11.2-OUT holds for the corrected `nest_map`**: set-extensional in `R`. -/
theorem runQC_nestMap_setext (ks : List Nat) {R R' : List (List Val)} (h : SetEq R R') :
    OutEqC (runQC (Dec.nestMap ks) R) (runQC (Dec.nestMap ks) R') := by
  obtain ⟨kv, e, h1, h2⟩ := nestMapC_spec ks R
  obtain ⟨kv', e', h1', h2'⟩ := nestMapC_spec ks R'
  rw [e, e']
  refine ⟨fun k => ?_, fun k g g' hg hg' u => ?_⟩
  · rw [h1, h1']
    exact ⟨fun ⟨t, ht, hk⟩ => ⟨t, (h t).1 ht, hk⟩, fun ⟨t, ht, hk⟩ => ⟨t, (h t).2 ht, hk⟩⟩
  · rw [h2 k g hg u, h2' k g' hg' u]
    exact ⟨fun ⟨t, ht, hk⟩ => ⟨t, (h t).1 ht, hk⟩, fun ⟨t, ht, hk⟩ => ⟨t, (h t).2 ht, hk⟩⟩

/-- **C-11.2-OUT holds for the corrected `nest_set`**: set-extensional in `R`. -/
theorem runQC_nestSet_setext (ks : List Nat) {R R' : List (List Val)} (h : SetEq R R') :
    OutEqC (runQC (Dec.nestSet ks) R) (runQC (Dec.nestSet ks) R') := by
  obtain ⟨gs, e, h1, h2⟩ := nestSetC_spec ks R
  obtain ⟨gs', e', h1', h2'⟩ := nestSetC_spec ks R'
  rw [e, e']
  have tr : ∀ k u, (∃ t ∈ R, keyOf ks t = k ∧ restOf ks t = u) ↔ (∃ t ∈ R', keyOf ks t = k ∧ restOf ks t = u) :=
    fun k u => ⟨fun ⟨t, ht, hk⟩ => ⟨t, (h t).1 ht, hk⟩, fun ⟨t, ht, hk⟩ => ⟨t, (h t).2 ht, hk⟩⟩
  refine ⟨fun g hg => ?_, fun g' hg' => ?_⟩
  · obtain ⟨k, ⟨t, ht, hk⟩, hu⟩ := h1 g hg
    obtain ⟨g', hg', hu'⟩ := h2' k ⟨t, (h t).1 ht, hk⟩
    exact ⟨g', hg', fun u => by rw [hu, hu', tr]⟩
  · obtain ⟨k, ⟨t, ht, hk⟩, hu'⟩ := h1' g' hg'
    obtain ⟨g, hg, hu⟩ := h2 k ⟨t, (h t).2 ht, hk⟩
    exact ⟨g, hg, fun u => by rw [hu, hu', tr]⟩

/-! ## Non-vacuity -/

namespace Cex

/-- F-018's `nest_map` pair: `OutEq`-distinct in the model, `OutEqC`-equal here. -/
theorem nestMap_repaired :
    ¬ OutEq ((Dec.nestMap [0]).runQ [[.id 1, .int 1], [.id 2, .int 2]])
        ((Dec.nestMap [0]).runQ [[.id 2, .int 2], [.id 1, .int 1]]) ∧
    OutEqC (runQC (Dec.nestMap [0]) [[.id 1, .int 1], [.id 2, .int 2]])
        (runQC (Dec.nestMap [0]) [[.id 2, .int 2], [.id 1, .int 1]]) := by
  refine ⟨fun h => C47.Faith.run_nestMap_setext_false ?_, runQC_nestMap_setext [0]
    (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm)⟩
  intro ks R R' hR
  exact absurd h (by
    rw [C47.Faith.run_nestMap_vec.1, C47.Faith.run_nestMap_vec.2]
    intro h2; injection h2 with h3; revert h3; decide)

/-- The model's `nest_set` identifies the group `{(1), (2)}` (from `{(a,1), (a,2)}`) with
the group `{(1, 2)}` (from `{(a,1,2)}`); the corrected `nest_set` distinguishes them. -/
theorem nestSet_concat_repaired :
    OutEq ((Dec.nestSet [0]).runQ [[.id 1, .int 1], [.id 1, .int 2]])
        ((Dec.nestSet [0]).runQ [[.id 1, .int 1, .int 2]]) ∧
    ¬ OutEqC (runQC (Dec.nestSet [0]) [[.id 1, .int 1], [.id 1, .int 2]])
        (runQC (Dec.nestSet [0]) [[.id 1, .int 1, .int 2]]) := by
  refine ⟨fun x => Iff.rfl, ?_⟩
  rintro ⟨h1, -⟩
  obtain ⟨g', hg', he⟩ := h1 [[.int 1], [.int 2]] (by decide)
  have : g' = [[.int 1, .int 2]] := by
    have hg'' : g' ∈ [[[Val.int 1, .int 2]]] := hg'
    simpa using hg''
  subst this
  have := (he [.int 1]).1 (by decide)
  revert this; decide

/-- F-018's `nest_set` pair: `OutEqC`-equal here. -/
theorem nestSet_order_repaired :
    OutEqC (runQC (Dec.nestSet [0]) [[.id 1, .int 1], [.id 1, .int 2]])
        (runQC (Dec.nestSet [0]) [[.id 1, .int 2], [.id 1, .int 1]]) :=
  runQC_nestSet_setext [0] (fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm)

end Cex

/-! ## Transfer: accommodation with the corrected decoders -/

section Conds
variable {S : P2.Spec} (K : Tmpl S)

/-- A2 (resolved exclusions) with the corrected decoders. -/
def A2RC (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, allowedCR τ K.pK (K.VKθ θ) A σ κ → runC mr A σ κ = some (σ', outs) →
    (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
    (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
        (K.IsTau θ κ o arg → OutEqC (runOC (K.decO o) outs) (.old ret))) ∧
    (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg))

/-- A4 with the corrected decoders. -/
def A4C (θ : Theta) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ q arg, sortsMatch (S.argQ q) arg = true → (∀ i ∈ argIds arg, i ∈ σ.alloc) →
    OutEqC (runQC (K.decQ q) (evalQ (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ))
      (obsParams (K.inpQ q arg)))) (.old (S.obs q (K.alpha θ σ) arg))

end Conds

/-- **`AccRK` with the corrected decoders** (Model-C4.5). -/
def AccRKC (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : P2.Spec) (K : Tmpl S) : Prop :=
  ∀ A : Allocator, AdmAlloc A →
    ∃ θ σ₀, instantiate mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2RC K θ mr A τ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3 K θ ν (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4C K θ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      C45.A5R K θ mr A τ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReachR mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

/-- Every decoder of the template is nest-free. -/
def _root_.Quintessence.C43.P2.Tmpl.NestFree {S : P2.Spec} (K : Tmpl S) : Prop := (∀ o, nestFree (K.decO o) = true) ∧ ∀ q, nestFree (K.decQ q) = true

/-- **Transfer**: for a template with nest-free decoders the corrected relation is the
model's. -/
theorem accRKC_iff {mr : MRun} {τ : Mode} {κ : Kap} {ν : Nu} {Γ : St} {S : P2.Spec} {K : Tmpl S}
    (hN : K.NestFree) : AccRKC mr τ κ ν Γ S K ↔ AccRK mr τ κ ν Γ S K := by
  unfold AccRKC AccRK A2RC A4C C45.A2R A4
  simp only [runOC_of_nestFree (hN.1 _), runQC_of_nestFree (hN.2 _), outEqC_old]

theorem kmap_nestFree : C44.Acc.KMap.NestFree := ⟨fun o => rfl, fun q => rfl⟩
theorem ktb_nestFree : C44.Acc2.KTB.NestFree := ⟨fun o => by cases o <;> rfl, fun q => by cases q <;> rfl⟩
theorem kgr_nestFree : C44.AccGR.KGr.NestFree := ⟨fun o => by cases o <;> rfl, fun q => rfl⟩
theorem ktr_nestFree : C44.AccTR.KTR.NestFree := ⟨fun o => by cases o <;> rfl, fun q => by cases q <;> rfl⟩

/-- **MC-T12′, MC-T23, MC-T20, MC-T24 with the corrected decoders.** -/
theorem acc_nest_corrected :
    AccRKC mrun5 .frozen .strict .strict genesis SKV C44.Acc.KMap ∧
    AccRKC mrun5 .frozen .transparent .strict genesis C44.Acc2.STB C44.Acc2.KTB ∧
    AccRKC mrun5 .frozen .strict .strict genesis C44.AccGR.SGR C44.AccGR.KGr ∧
    AccRKC mrun5 .frozen .strict .strict genesis C44.AccTR.STR C44.AccTR.KTR :=
  ⟨(accRKC_iff kmap_nestFree).2 C45.Acc.accRK_kmap5, (accRKC_iff ktb_nestFree).2 C45.Acc.accRK_tb5,
   (accRKC_iff kgr_nestFree).2 C45.Acc.accRK_gr5, (accRKC_iff ktr_nestFree).2 accRK_tr5⟩

end Quintessence.C48
