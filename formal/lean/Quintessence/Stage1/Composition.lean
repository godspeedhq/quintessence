import Quintessence.Stage1.Context

/-!
# Stage 1: vertical composition

Status: **Machine-checked theorems.**

If `S` is accommodated by `F` and `U` is accommodated by `S` *viewed as a
foundation* (its operations are the primitives of `U`'s programs), then `U` is
accommodated by `F`:

* programs over `S` are compiled to programs over `F` by `Translation.subst`
  (each `S`-primitive is replaced by its `F`-program; each test/read over
  `S`-observations becomes a test/read over the concatenated `F`-observations,
  decoded chunk-wise by `decChunks`);
* `Simulates.comp`: the composite translation simulates `U` on `F`;
* `Acc.comp`: generic composition, with the **explicit side condition** that
  the composite translation is admissible for the target mechanism class;
* `Acc.comp_bounded`: the side condition is discharged for cost classes:
  `bounded ka` after `bounded kb` is inside `bounded (kb * ka)`.

**Side condition on contexts (explicit in the types):** both accommodations
are in the *empty* context. With guards, commit points differ: the composite
runs a whole `U`-operation as one commit, whereas the `S`-level guards were
checked after each `S`-operation. Guards may be (re)installed on the composite
afterwards with `Acc.extend`, under the exact `NoVeto` condition
(`Stage1/Context.lean`). Composition with per-level contexts is left open.
-/

namespace Quintessence
namespace Stage1

open Prog

namespace Translation

variable {F S U : Spec} (A : Translation F S)

/-- Split concatenated `F`-observation results back into per-`S`-observation
chunks and decode each. -/
def decChunks : List S.Obs → List F.Out → List S.Out
  | [], _ => []
  | q :: qs, outs =>
    A.dec q (outs.take (A.obsMap q).length) ::
      decChunks qs (outs.drop (A.obsMap q).length)

/-- Compile a program over `S`'s primitives into a program over `F`'s. -/
def subst : Prog S → Prog F
  | .skip => .skip
  | .abort => .abort
  | .act o k => Prog.seq (A.opMap o) (subst k)
  | .test qs c kt kf =>
    .test (qs.flatMap A.obsMap) (fun outs => c (A.decChunks qs outs)) (subst kt) (subst kf)
  | .read qs f =>
    .read (qs.flatMap A.obsMap) (fun outs => subst (f (A.decChunks qs outs)))

/-- The composite translation of `U` into `F` through `S`. -/
def compose (B : Translation S U) : Translation F U where
  opMap u := A.subst (B.opMap u)
  obsMap u := (B.obsMap u).flatMap A.obsMap
  dec u outs := B.dec u (A.decChunks (B.obsMap u) outs)

end Translation

variable {F S U : Spec}

theorem OptRel.isNone_iff {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β}
    (h : OptRel R x y) : (x.isNone ↔ y.isNone) := by
  cases x <;> cases y <;> simp_all [OptRel]

theorem decChunks_obs {Γ : Ctx F} {A : Translation F S} {R : S.State → F.State → Prop}
    (hA : Simulates F Γ S A R) {s : S.State} {t : F.State} (hR : R s t) :
    ∀ qs, A.decChunks qs (obsAll F t (qs.flatMap A.obsMap)) = obsAll S s qs := by
  intro qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hlen : ((A.obsMap q).map (F.observe t)).length = (A.obsMap q).length :=
      List.length_map ..
    simp only [obsAll, List.flatMap_cons, List.map_append, Translation.decChunks,
      List.take_left' hlen, List.drop_left' hlen, List.map_cons]
    exact congr (congrArg List.cons (hA.obs_rel s t q hR)) ih

/-- **Lemma.** Compiled programs simulate source programs from related states. -/
theorem subst_exec {A : Translation F S} {R : S.State → F.State → Prop}
    (hA : Simulates F [] S A R) :
    ∀ (P : Prog S) (s : S.State) (t : F.State), R s t →
      OptRel R (P.exec s) ((A.subst P).exec t) := by
  intro P
  induction P with
  | skip => intro s t h; exact h
  | abort => intro s t _; trivial
  | act o k ih =>
    intro s t h
    simp only [Prog.exec, Translation.subst, exec_seq]
    have hf := hA.step_fail s t o h
    rw [execIn_nil] at hf
    cases hs : S.step s o with
    | none =>
      rw [hs] at hf
      cases ht : (A.opMap o).exec t with
      | none => trivial
      | some _ => rw [ht] at hf; simp at hf
    | some s' =>
      rw [hs] at hf
      cases ht : (A.opMap o).exec t with
      | none => rw [ht] at hf; simp at hf
      | some t' =>
        have hr := hA.step_rel s t o s' t' h hs (by rw [execIn_nil]; exact ht)
        exact ih s' t' hr
  | test qs c kt kf ih1 ih2 =>
    intro s t h
    simp only [Prog.exec, Translation.subst]
    rw [decChunks_obs hA h qs]
    split
    · exact ih1 s t h
    · exact ih2 s t h
  | read qs f ih =>
    intro s t h
    simp only [Prog.exec, Translation.subst]
    rw [decChunks_obs hA h qs]
    exact ih _ s t h

/-- **Theorem (composition of simulations, empty contexts).** -/
theorem Simulates.comp {A : Translation F S} {B : Translation S U}
    {RA : S.State → F.State → Prop} {RB : U.State → S.State → Prop}
    (hA : Simulates F [] S A RA) (hB : Simulates S [] U B RB) :
    Simulates F [] U (A.compose B) (fun u t => ∃ s, RB u s ∧ RA s t) := by
  refine ⟨⟨S.init, hB.init_rel, hA.init_rel⟩, ?_, ?_, ?_⟩
  · intro u t o ⟨s, hus, hst⟩
    have h1 := hB.step_fail u s o hus
    rw [execIn_nil] at h1
    rw [execIn_nil]
    exact h1.trans (OptRel.isNone_iff (subst_exec hA (B.opMap o) s t hst))
  · intro u t o u' t' ⟨s, hus, hst⟩ hu ht
    rw [execIn_nil] at ht
    have hf := hB.step_fail u s o hus
    rw [hu, execIn_nil] at hf
    have hx := subst_exec hA (B.opMap o) s t hst
    change OptRel RA ((B.opMap o).exec s) ((A.subst (B.opMap o)).exec t) at hx
    cases hs : (B.opMap o).exec s with
    | none => rw [hs] at hf; simp at hf
    | some s' =>
      rw [hs] at hx
      change OptRel RA (some s') ((A.subst (B.opMap o)).exec t) at hx
      have ht' : (A.subst (B.opMap o)).exec t = some t' := ht
      rw [ht'] at hx
      exact ⟨s', hB.step_rel u s o u' s' hus hu (by rw [execIn_nil]; exact hs), hx⟩
  · intro u t q ⟨s, hus, hst⟩
    show B.dec q (A.decChunks (B.obsMap q) (obsAll F t ((B.obsMap q).flatMap A.obsMap))) = _
    rw [decChunks_obs hA hst]
    exact hB.obs_rel u s q hus

/-- **Theorem (generic composition).** The side condition `hC` — the composite
translation is admissible for the target mechanism class — is explicit. -/
def Acc.comp {MA : Mech F} {MB : Mech S} (A : Acc F MA [] S) (B : Acc S MB [] U)
    (MC : Mech F) (hC : Admits MC (A.tr.compose B.tr)) : Acc F MC [] U where
  tr := A.tr.compose B.tr
  R u t := ∃ s, B.R u s ∧ A.R s t
  admits := hC
  sim := Simulates.comp A.sim B.sim

/-! ## Cost classes are closed under composition -/

theorem noRead_subst {A : Translation F S} (hA : ∀ o, (A.opMap o).NoRead) :
    ∀ P : Prog S, P.NoRead → (A.subst P).NoRead := by
  intro P
  induction P with
  | skip => intro _; trivial
  | abort => intro _; trivial
  | act o k ih => intro h; exact noRead_seq (hA o) (ih h)
  | test qs c kt kf ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | read qs f _ => intro h; exact absurd h id

theorem depth_subst {A : Translation F S} {ka : Nat} (hka : 1 ≤ ka)
    (hA : ∀ o, (A.opMap o).depth ≤ ka) :
    ∀ P : Prog S, (A.subst P).depth ≤ P.depth * ka := by
  intro P
  induction P with
  | skip => simp [Translation.subst, depth]
  | abort => simp [Translation.subst, depth]
  | act o k ih =>
    simp only [Translation.subst, depth]
    have h1 := depth_seq (A.opMap o) (A.subst k)
    have h2 := hA o
    rw [Nat.succ_mul]
    omega
  | test qs c kt kf ih1 ih2 =>
    simp only [Translation.subst, depth]
    rw [Nat.succ_mul]
    have h1 : kt.depth * ka ≤ max kt.depth kf.depth * ka :=
      Nat.mul_le_mul_right ka (Nat.le_max_left _ _)
    have h2 : kf.depth * ka ≤ max kt.depth kf.depth * ka :=
      Nat.mul_le_mul_right ka (Nat.le_max_right _ _)
    omega
  | read qs f _ => simp [Translation.subst, depth]

theorem length_flatMap_le {A : Translation F S} {ka : Nat}
    (hA : ∀ q, (A.obsMap q).length ≤ ka) :
    ∀ qs : List S.Obs, (qs.flatMap A.obsMap).length ≤ qs.length * ka := by
  intro qs
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hA q
    omega

theorem width_subst {A : Translation F S} {ka wb W : Nat}
    (hAw : ∀ o, (A.opMap o).Width W) (hAo : ∀ q, (A.obsMap q).length ≤ ka)
    (hW : wb * ka ≤ W) :
    ∀ P : Prog S, P.Width wb → (A.subst P).Width W := by
  intro P
  induction P with
  | skip => intro _; trivial
  | abort => intro _; trivial
  | act o k ih => intro h; exact width_seq (hAw o) (ih h)
  | test qs c kt kf ih1 ih2 =>
    intro h
    refine ⟨?_, ih1 h.2.1, ih2 h.2.2⟩
    have := length_flatMap_le hAo qs
    have := Nat.mul_le_mul_right ka h.1
    omega
  | read qs f ih =>
    intro h
    refine ⟨?_, fun x => ih _ (h.2 _)⟩
    have := length_flatMap_le hAo qs
    have := Nat.mul_le_mul_right ka h.1
    omega

/-- **Theorem (composition within cost bounds).** -/
def Acc.comp_bounded {ka kb : Nat} (hka : 1 ≤ ka) (hkb : 1 ≤ kb)
    (A : Acc F (Mech.bounded F ka) [] S) (B : Acc S (Mech.bounded S kb) [] U) :
    Acc F (Mech.bounded F (kb * ka)) [] U :=
  Acc.comp A B _ <| by
    have hAops := A.admits.ops
    have hAobs := A.admits.obs
    have hBops := B.admits.ops
    have hBobs := B.admits.obs
    have hka' : ka ≤ kb * ka := Nat.le_mul_of_pos_left ka hkb
    refine ⟨?_, ?_, fun _ => trivial⟩
    · intro o
      have hb := hBops o
      refine ⟨noRead_subst (fun o' => (hAops o').1) _ hb.1, ?_, ?_⟩
      · have := depth_subst hka (fun o' => (hAops o').2.1) (B.tr.opMap o)
        have := Nat.mul_le_mul_right ka hb.2.1
        exact Nat.le_trans ‹_› this
      · exact width_subst (fun o' => width_mono hka' (hAops o').2.2) hAobs
          (Nat.le_refl _) _ hb.2.2
    · intro q
      have := length_flatMap_le hAobs (B.tr.obsMap q)
      have := Nat.mul_le_mul_right ka (hBobs q)
      exact Nat.le_trans ‹(List.flatMap _ _).length ≤ _› this

end Stage1
end Quintessence
