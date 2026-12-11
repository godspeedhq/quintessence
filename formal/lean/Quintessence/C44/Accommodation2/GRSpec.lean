import Quintessence.C44.Accommodation2.GRInv

/-!
# `S_GR` (C-4.5 §3.3, directed labelled graph) as an FS-13 specification (F-015)

Status: **Definition + machine-checked obligations.**

`τ_GR = {Vtx(v : entity, l : Str), Edge(u : entity, l : Str, v : entity)}` (relation
indices `VTX = 0`, `EDGE = 1`); `ents(s) = {v : ∃l. Vtx(v, l)}`;
`Inv_GR = {C1(Vtx), C2(Vtx, Edge)}` (the same formulas as the template's constraints,
on plain heads): (1) labels are functional, (2) edge endpoints are vertices.

Operations (stated by membership, so `SEq`-invariant; `absent = 0`):
* `addVertex(l)`: for every `v ∉ ents(s)`: `s ∪ {Vtx(v, l)}`, return `v`;
* `removeVertex(v)`: `absent` iff `v ∉ ents(s)`, else remove `Vtx(v, ·)` and every
  incident `Edge`, return `()`;
* `addEdge(u, l, v)`: `absent` iff `u ∉ ents(s)` or `v ∉ ents(s)`, else `s ∪ {Edge(u, l, v)}`;
* `removeEdge(u, l, v)`: `absent` iff `Edge(u, l, v) ∉ s`, else remove it.

Observers: `vertices()` (set of entities), `label(v)` (set of `Str`), `outEdges(u)`
(set of `(Str, entity)`).

Obligations: `SGR_total`, `SGR_closedA` (FS-13 Closure, the `Arg_o`-repaired
statement `Spec.closedA` of F-013), `SGR_detFail`, `SGR_entsOK`, `SGR_permClosed`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.AccGR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc (srt_str setEq_nil)
open Quintessence.C44.Acc2

inductive GOp where
  | addVertex | removeVertex | addEdge | removeEdge
  deriving DecidableEq

inductive GOb where
  | vertices | label | outEdges
  deriving DecidableEq

def VTX : Nat := 0
def EDGE : Nat := 1

def entOf (t : List Val) : Option Nat :=
  match t[0]? with
  | some (Val.id i) => some i
  | _ => none

/-- `ents(s) = {v : ∃l. Vtx(v, l)}` (column 0 of `Vtx`). -/
def gEnts (s : SSt) : List Nat := (s VTX).filterMap entOf

theorem mem_gEnts {s : SSt} {x : Nat} : x ∈ gEnts s ↔ ∃ t ∈ s VTX, t[0]? = some (.id x) := by
  unfold gEnts
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    unfold entOf at he
    split at he
    · rename_i i hi; cases he; exact hi
    · cases he
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, by simp [entOf, he]⟩

def gSorts (r : Nat) : List Srt :=
  if r = VTX then [.ident, .str] else if r = EDGE then [.ident, .str, .ident] else []

def gArgS : GOp → List Srt
  | .addVertex => [.str]
  | .removeVertex => [.ident]
  | .addEdge => [.ident, .str, .ident]
  | .removeEdge => [.ident, .str, .ident]

def gArgQ : GOb → List Srt
  | .vertices => []
  | .label => [.ident]
  | .outEdges => [.ident]

/-- Frame: every relation other than `r` is unchanged. -/
def frame (s s' : SSt) (rs : List Nat) : Prop := ∀ r, r ∉ rs → SetEq (s' r) (s r)

def gOps : GOp → SSt → List Val → Outcome → Prop
  | .addVertex, s, arg, out => ∃ l, arg = [.str l] ∧ ∃ z, z ∉ gEnts s ∧ ∃ s', out = .ok s' (.val (.id z)) ∧
      (∀ t, t ∈ s' VTX ↔ t ∈ s VTX ∨ t = [.id z, .str l]) ∧ frame s s' [VTX]
  | .removeVertex, s, arg, out => ∃ x, arg = [.id x] ∧
      ((x ∉ gEnts s ∧ out = .fail 0) ∨
       (x ∈ gEnts s ∧ ∃ s', out = .ok s' .unit ∧
        (∀ t, t ∈ s' VTX ↔ t ∈ s VTX ∧ t[0]? ≠ some (.id x)) ∧
        (∀ t, t ∈ s' EDGE ↔ t ∈ s EDGE ∧ t[0]? ≠ some (.id x) ∧ t[2]? ≠ some (.id x)) ∧
        frame s s' [VTX, EDGE]))
  | .addEdge, s, arg, out => ∃ a l b, arg = [.id a, .str l, .id b] ∧
      ((¬ (a ∈ gEnts s ∧ b ∈ gEnts s) ∧ out = .fail 0) ∨
       (a ∈ gEnts s ∧ b ∈ gEnts s ∧ ∃ s', out = .ok s' .unit ∧
        (∀ t, t ∈ s' EDGE ↔ t ∈ s EDGE ∨ t = [.id a, .str l, .id b]) ∧ frame s s' [EDGE]))
  | .removeEdge, s, arg, out => ∃ a l b, arg = [.id a, .str l, .id b] ∧
      (([.id a, .str l, .id b] ∉ s EDGE ∧ out = .fail 0) ∨
       ([.id a, .str l, .id b] ∈ s EDGE ∧ ∃ s', out = .ok s' .unit ∧
        (∀ t, t ∈ s' EDGE ↔ t ∈ s EDGE ∧ t ≠ [.id a, .str l, .id b]) ∧ frame s s' [EDGE]))

def gObs : GOb → SSt → List Val → SOut
  | .vertices, s, _ => .set ((gEnts s).map (fun i => [Val.id i]))
  | .label, s, arg => .set ((s VTX).filterMap (fun t =>
      if t.getD 0 .bot = arg.getD 0 .bot then some [t.getD 1 .bot] else none))
  | .outEdges, s, arg => .set ((s EDGE).filterMap (fun t =>
      if t.getD 0 .bot = arg.getD 0 .bot then some [t.getD 1 .bot, t.getD 2 .bot] else none))

/-- **`S_GR`** (§3.3). -/
def SGR : Spec where
  Op := GOp
  Ob := GOb
  rels := [VTX, EDGE]
  sorts := gSorts
  ents := gEnts
  inv := [c1F (.pre VTX), c2F (.pre VTX) (.pre EDGE)]
  init := fun _ => []
  argS := gArgS
  argQ := gArgQ
  prin := fun _ => none
  ops := gOps
  obs := gObs

/-! ## `Σ_GR` -/

theorem sm2 {s1 s2 : Srt} {args : List Val} (h : sortsMatch [s1, s2] args = true) :
    ∃ a b, args = [a, b] ∧ a.srt? = some s1 ∧ b.srt? = some s2 := by
  match args, h with
  | [a, b], h => simp [sortsMatch] at h; exact ⟨a, b, rfl, h.1, h.2⟩
  | [], h => simp [sortsMatch] at h
  | [_], h => simp [sortsMatch] at h
  | _ :: _ :: _ :: _, h => simp [sortsMatch] at h

theorem sigma_typedV {s : SSt} (hs : SGR.Sigma s) : ∀ t ∈ s VTX, ∃ i l, t = [Val.id i, Val.str l] := by
  intro t ht
  have := hs.2.1 VTX (by simp [SGR]) t ht
  simp only [SGR, gSorts, ↓reduceIte] at this
  obtain ⟨a, b, rfl, ha, hb⟩ := sm2 this
  obtain ⟨i, rfl⟩ := srt_id ha
  obtain ⟨l, rfl⟩ := srt_str hb
  exact ⟨i, l, rfl⟩

theorem sigma_typedE {s : SSt} (hs : SGR.Sigma s) : ∀ t ∈ s EDGE, ∃ i l j, t = [Val.id i, Val.str l, Val.id j] := by
  intro t ht
  have := hs.2.1 EDGE (by simp [SGR]) t ht
  simp only [SGR, gSorts, EDGE, VTX] at this
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 this
  obtain ⟨i, rfl⟩ := srt_id ha
  obtain ⟨l, rfl⟩ := srt_str hb
  obtain ⟨j, rfl⟩ := srt_id hc
  exact ⟨i, l, j, rfl⟩

theorem sigma_fn {s : SSt} (hs : SGR.Sigma s) : Fn1 (s VTX) :=
  (eval_c1 (r := .pre VTX)).1 (hs.2.2 _ (by simp [SGR]))

theorem sigma_ends {s : SSt} (hs : SGR.Sigma s) : EndsOK (s VTX) (s EDGE) :=
  (eval_c2 (rv := .pre VTX) (re := .pre EDGE)).1 (hs.2.2 _ (by simp [SGR]))

theorem sigma_of {s : SSt} (h0 : ∀ r, r ∉ [VTX, EDGE] → s r = [])
    (hV : ∀ t ∈ s VTX, ∃ i l, t = [Val.id i, Val.str l]) (hE : ∀ t ∈ s EDGE, ∃ i l j, t = [Val.id i, Val.str l, Val.id j])
    (hF : Fn1 (s VTX)) (hEn : EndsOK (s VTX) (s EDGE)) : SGR.Sigma s := by
  refine ⟨h0, fun r hr t ht => ?_, fun I hI => ?_⟩
  · simp only [SGR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨i, l, rfl⟩ := hV t ht; rfl
    · obtain ⟨i, l, j, rfl⟩ := hE t ht; rfl
  · simp only [SGR, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl
    · exact eval_c1.2 hF
    · exact eval_c2.2 hEn

theorem ents_iff {s : SSt} (hs : SGR.Sigma s) {x : Nat} : x ∈ gEnts s ↔ ∃ l, [Val.id x, l] ∈ s VTX := by
  rw [mem_gEnts]
  constructor
  · rintro ⟨t, ht, h0⟩
    obtain ⟨i, l, rfl⟩ := sigma_typedV hs t ht
    simp at h0; subst h0
    exact ⟨_, ht⟩
  · rintro ⟨l, h⟩
    exact ⟨_, h, rfl⟩

/-! ## FS-13 obligations -/

theorem frame_nil {s s' : SSt} {rs : List Nat} (hs : ∀ r, r ∉ [VTX, EDGE] → s r = []) (hf : frame s s' rs)
    (hsub : ∀ r ∈ rs, r ∈ [VTX, EDGE]) : ∀ r, r ∉ [VTX, EDGE] → s' r = [] := by
  intro r hr
  have h1 : r ∉ rs := fun h => hr (hsub r h)
  exact setEq_nil ((hf r h1).trans (by rw [hs r hr]; exact SetEq.refl _))

/-- **FS-13 Closure for `S_GR`** (`Arg_o`-repaired statement). -/
theorem SGR_closedA : SGR.closedA := by
  intro s hs o arg hsort s' ret hop
  have hV := sigma_typedV hs
  have hE := sigma_typedE hs
  have hF := sigma_fn hs
  have hEn := sigma_ends hs
  cases o with
  | addVertex =>
    obtain ⟨l, rfl, z, hz, s'', hout, hm, hfr⟩ := hop
    cases hout
    have hEq : SetEq (s' EDGE) (s EDGE) := hfr EDGE (by simp [VTX, EDGE])
    refine sigma_of (frame_nil hs.1 hfr (by simp)) (fun t ht => ?_) (fun t ht => hE t ((hEq t).1 ht))
      (fun a b b' ha hb hb' h1 h2 => ?_) (fun u l' w hu hl hw h => ?_)
    · rcases (hm t).1 ht with h | rfl
      · exact hV t h
      · exact ⟨z, l, rfl⟩
    · rcases (hm _).1 h1 with h1 | h1 <;> rcases (hm _).1 h2 with h2 | h2
      · exact hF a b b' ha hb hb' h1 h2
      · simp at h2; obtain ⟨rfl, rfl⟩ := h2
        exact absurd ((ents_iff hs).2 ⟨_, h1⟩) hz
      · simp at h1; obtain ⟨rfl, rfl⟩ := h1
        exact absurd ((ents_iff hs).2 ⟨_, h2⟩) hz
      · simp at h1 h2; rw [h1.2, h2.2]
    · obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := hEn u l' w hu hl hw ((hEq _).1 h)
      exact ⟨⟨a, ha, (hm _).2 (Or.inl h1)⟩, ⟨b, hb, (hm _).2 (Or.inl h2)⟩⟩
  | removeVertex =>
    obtain ⟨x, rfl, h⟩ := hop
    rcases h with ⟨_, h⟩ | ⟨_, s'', hout, hmV, hmE, hfr⟩
    · cases h
    cases hout
    refine sigma_of (frame_nil hs.1 hfr (by simp)) (fun t ht => hV t ((hmV t).1 ht).1)
      (fun t ht => hE t ((hmE t).1 ht).1)
      (fun a b b' ha hb hb' h1 h2 => hF a b b' ha hb hb' ((hmV _).1 h1).1 ((hmV _).1 h2).1)
      (fun u l w hu hl hw h => ?_)
    obtain ⟨h, h0, h2⟩ := (hmE _).1 h
    obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h3⟩⟩ := hEn u l w hu hl hw h
    exact ⟨⟨a, ha, (hmV _).2 ⟨h1, by simpa using h0⟩⟩, ⟨b, hb, (hmV _).2 ⟨h3, by simpa using h2⟩⟩⟩
  | addEdge =>
    obtain ⟨a, l, b, rfl, h⟩ := hop
    rcases h with ⟨_, h⟩ | ⟨ha, hb, s'', hout, hm, hfr⟩
    · cases h
    cases hout
    have hEq : SetEq (s' VTX) (s VTX) := hfr VTX (by simp [VTX, EDGE])
    refine sigma_of (frame_nil hs.1 hfr (by simp)) (fun t ht => hV t ((hEq t).1 ht)) (fun t ht => ?_)
      (fun a' b' b'' ha' hb' hb'' h1 h2 => hF a' b' b'' ha' hb' hb'' ((hEq _).1 h1) ((hEq _).1 h2))
      (fun u l' w hu hl hw h => ?_)
    · rcases (hm t).1 ht with h | rfl
      · exact hE t h
      · exact ⟨a, l, b, rfl⟩
    · rcases (hm _).1 h with h | h
      · obtain ⟨⟨c, hc, h1⟩, ⟨d, hd, h3⟩⟩ := hEn u l' w hu hl hw h
        exact ⟨⟨c, hc, (hEq _).2 h1⟩, ⟨d, hd, (hEq _).2 h3⟩⟩
      · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨l1, h1⟩ := (ents_iff hs).1 ha
        obtain ⟨l2, h2⟩ := (ents_iff hs).1 hb
        obtain ⟨_, l1', e1⟩ := hV _ h1
        obtain ⟨_, l2', e2⟩ := hV _ h2
        simp only [List.cons.injEq] at e1 e2
        obtain ⟨_, rfl, _⟩ := e1
        obtain ⟨_, rfl, _⟩ := e2
        exact ⟨⟨_, rfl, (hEq _).2 h1⟩, ⟨_, rfl, (hEq _).2 h2⟩⟩
  | removeEdge =>
    obtain ⟨a, l, b, rfl, h⟩ := hop
    rcases h with ⟨_, h⟩ | ⟨_, s'', hout, hm, hfr⟩
    · cases h
    cases hout
    have hEq : SetEq (s' VTX) (s VTX) := hfr VTX (by simp [VTX, EDGE])
    refine sigma_of (frame_nil hs.1 hfr (by simp)) (fun t ht => hV t ((hEq t).1 ht)) (fun t ht => hE t ((hm t).1 ht).1)
      (fun a' b' b'' ha' hb' hb'' h1 h2 => hF a' b' b'' ha' hb' hb'' ((hEq _).1 h1) ((hEq _).1 h2))
      (fun u l' w hu hl hw h => ?_)
    obtain ⟨⟨c, hc, h1⟩, ⟨d, hd, h3⟩⟩ := hEn u l' w hu hl hw ((hm _).1 h).1
    exact ⟨⟨c, hc, (hEq _).2 h1⟩, ⟨d, hd, (hEq _).2 h3⟩⟩

theorem fresh_nat (l : List Nat) : sumN l + 1 ∉ l := fun h => by
  have := le_sumN h; omega

/-- **FS-13 Totality for `S_GR`.** -/
theorem SGR_total : SGR.total := by
  intro s hs o arg hsort
  cases o with
  | addVertex =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨l, rfl⟩ := srt_str ha
    refine ⟨.ok (fun r => if r = VTX then s VTX ++ [[.id (sumN (gEnts s) + 1), .str l]] else s r)
      (.val (.id (sumN (gEnts s) + 1))), l, rfl, _, fresh_nat _, _, rfl, fun t => ?_, fun r hr => ?_⟩
    · simp
    · simp only [List.mem_singleton] at hr; simp only [hr, ↓reduceIte]; exact SetEq.refl _
  | removeVertex =>
    obtain ⟨a, rfl, ha⟩ := sm1 hsort
    obtain ⟨x, rfl⟩ := srt_id ha
    by_cases hx : x ∈ gEnts s
    · refine ⟨.ok (fun r => if r = VTX then (s VTX).filter (fun t => decide (t[0]? ≠ some (.id x)))
        else if r = EDGE then (s EDGE).filter (fun t => decide (t[0]? ≠ some (.id x)) && decide (t[2]? ≠ some (.id x)))
        else s r) .unit, x, rfl, Or.inr ⟨hx, _, rfl, fun t => ?_, fun t => ?_, fun r hr => ?_⟩⟩
      · simp [VTX]
      · simp [VTX, EDGE]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [hr.1, hr.2, ↓reduceIte]; exact SetEq.refl _
    · exact ⟨.fail 0, x, rfl, Or.inl ⟨hx, rfl⟩⟩
  | addEdge =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 hsort
    obtain ⟨a', rfl⟩ := srt_id ha
    obtain ⟨l, rfl⟩ := srt_str hb
    obtain ⟨b', rfl⟩ := srt_id hc
    by_cases h : a' ∈ gEnts s ∧ b' ∈ gEnts s
    · refine ⟨.ok (fun r => if r = EDGE then s EDGE ++ [[.id a', .str l, .id b']] else s r) .unit,
        a', l, b', rfl, Or.inr ⟨h.1, h.2, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩
      · simp
      · simp only [List.mem_singleton] at hr; simp only [hr, ↓reduceIte]; exact SetEq.refl _
    · exact ⟨.fail 0, a', l, b', rfl, Or.inl ⟨h, rfl⟩⟩
  | removeEdge =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := sm3 hsort
    obtain ⟨a', rfl⟩ := srt_id ha
    obtain ⟨l, rfl⟩ := srt_str hb
    obtain ⟨b', rfl⟩ := srt_id hc
    by_cases h : [Val.id a', .str l, .id b'] ∈ s EDGE
    · refine ⟨.ok (fun r => if r = EDGE then (s EDGE).filter (fun t => decide (t ≠ [.id a', .str l, .id b']))
        else s r) .unit, a', l, b', rfl, Or.inr ⟨h, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩
      · simp
      · simp only [List.mem_singleton] at hr; simp only [hr, ↓reduceIte]; exact SetEq.refl _
    · exact ⟨.fail 0, a', l, b', rfl, Or.inl ⟨h, rfl⟩⟩

/-- **FS-13 Deterministic failure for `S_GR`.** -/
theorem SGR_detFail : SGR.detFail := by
  intro s o arg ℓ out h1 h2
  cases o with
  | addVertex => obtain ⟨_, _, _, _, _, h, _⟩ := h1; cases h
  | removeVertex =>
    obtain ⟨x, rfl, h1⟩ := h1
    obtain ⟨x', he, h2⟩ := h2
    simp only [List.cons.injEq, Val.id.injEq, and_true] at he; subst he
    rcases h1 with ⟨hx, h1⟩ | ⟨_, _, h1, _⟩
    · cases h1
      rcases h2 with ⟨_, rfl⟩ | ⟨hx', _⟩
      · rfl
      · exact absurd hx' hx
    · cases h1
  | addEdge =>
    obtain ⟨a, l, b, rfl, h1⟩ := h1
    obtain ⟨a', l', b', he, h2⟩ := h2
    simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases h1 with ⟨hx, h1⟩ | ⟨_, _, _, h1, _⟩
    · cases h1
      rcases h2 with ⟨_, rfl⟩ | ⟨ha, hb, _⟩
      · rfl
      · exact absurd ⟨ha, hb⟩ hx
    · cases h1
  | removeEdge =>
    obtain ⟨a, l, b, rfl, h1⟩ := h1
    obtain ⟨a', l', b', he, h2⟩ := h2
    simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases h1 with ⟨hx, h1⟩ | ⟨_, _, h1, _⟩
    · cases h1
      rcases h2 with ⟨_, rfl⟩ | ⟨hm, _⟩
      · rfl
      · exact absurd hm hx
    · cases h1

/-- **FS-13 entity columns for `S_GR`**: every Ident in an entity column is a vertex. -/
theorem SGR_entsOK : SGR.entsOK := by
  intro s hs r hr t ht i hi
  simp only [SGR, List.mem_cons, List.not_mem_nil, or_false] at hr
  show i ∈ gEnts s
  rcases hr with rfl | rfl
  · obtain ⟨j, l, rfl⟩ := sigma_typedV hs t ht
    simp at hi; subst hi
    exact (ents_iff hs).2 ⟨_, ht⟩
  · obtain ⟨u, l, w, rfl⟩ := sigma_typedE hs t ht
    obtain ⟨⟨a, _, h1⟩, ⟨b, _, h2⟩⟩ := sigma_ends hs _ _ _ rfl rfl rfl ht
    simp at hi
    rcases hi with rfl | rfl
    · exact (ents_iff hs).2 ⟨_, h1⟩
    · exact (ents_iff hs).2 ⟨_, h2⟩

theorem mem_renLL {π : Nat → Nat} {R : List (List Val)} {t : List Val} :
    t ∈ renLL π R ↔ ∃ t0 ∈ R, t = t0.map (Val.ren π) := by
  unfold renLL; rw [List.mem_map]
  constructor
  · rintro ⟨t0, h, rfl⟩; exact ⟨t0, h, rfl⟩
  · rintro ⟨t0, h, rfl⟩; exact ⟨t0, h, rfl⟩

/-- **FS-13: `Σ_GR` is closed under Ident permutations** (any injective renaming). -/
theorem SGR_permClosed : SGR.permClosed := by
  intro π hπ s hs
  have hV := sigma_typedV hs
  have hE := sigma_typedE hs
  have hF := sigma_fn hs
  have hEn := sigma_ends hs
  refine sigma_of (fun r hr => by show renLL π (s r) = []; rw [hs.1 r hr]; rfl) (fun t ht => ?_) (fun t ht => ?_)
    (fun a b b' ha hb hb' h1 h2 => ?_) (fun u l w hu hl hw h => ?_)
  · obtain ⟨t0, h0, rfl⟩ := mem_renLL.1 ht
    obtain ⟨i, l, rfl⟩ := hV t0 h0
    exact ⟨π i, l, rfl⟩
  · obtain ⟨t0, h0, rfl⟩ := mem_renLL.1 ht
    obtain ⟨i, l, j, rfl⟩ := hE t0 h0
    exact ⟨π i, l, π j, rfl⟩
  · obtain ⟨t1, h1', e1⟩ := mem_renLL.1 h1
    obtain ⟨t2, h2', e2⟩ := mem_renLL.1 h2
    obtain ⟨i1, l1, rfl⟩ := hV t1 h1'
    obtain ⟨i2, l2, rfl⟩ := hV t2 h2'
    simp only [List.map_cons, List.map_nil, Val.ren, List.cons.injEq, and_true] at e1 e2
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨he, rfl⟩ := e2
    simp only [Val.id.injEq] at he
    have := hπ _ _ he; subst this
    exact hF _ _ _ rfl rfl rfl h1' h2'
  · obtain ⟨t0, h0, e0⟩ := mem_renLL.1 h
    obtain ⟨i, l', j, rfl⟩ := hE t0 h0
    simp only [List.map_cons, List.map_nil, Val.ren, List.cons.injEq, and_true] at e0
    obtain ⟨rfl, rfl, rfl⟩ := e0
    obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := hEn _ _ _ rfl rfl rfl h0
    obtain ⟨_, a', e1⟩ := hV _ h1
    obtain ⟨_, b', e2⟩ := hV _ h2
    simp only [List.cons.injEq] at e1 e2
    obtain ⟨_, rfl, _⟩ := e1
    obtain ⟨_, rfl, _⟩ := e2
    exact ⟨⟨_, rfl, mem_renLL.2 ⟨_, h1, rfl⟩⟩, ⟨_, rfl, mem_renLL.2 ⟨_, h2, rfl⟩⟩⟩

theorem SGR_init : SGR.Sigma SGR.init :=
  sigma_of (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)

end Quintessence.C44.AccGR
