import Quintessence.C44.Accommodation2.TREvalI
import Quintessence.C44.Accommodation2.TRSpec

/-!
# `S_TR`: FS-13 obligations (F-015, MC-T24)

Status: **Machine-checked.**

* `sigma_iff`: `Σ_TR` (the eight L₀ sentences of `Inv_TR` on typed rows) is exactly
  the semantic invariant `TInv` plus the frame (`evals_iff`, through `tc_anc`).
* `STR_closedA` (FS-13 Closure, `Arg_o`-repaired `Spec.closedA` of F-013), from
  `tinv_ins`/`tinv_del`/`tinv_mv`; `STR_entsOK`; `STR_permClosed`; `STR_init`.
* `STR_total` and `STR_detFail` are in `TRSpec.lean`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc (setEq_nil)

/-! ## `TInv` respects set equality of rows -/

theorem tinv_congr {N R C N' R' C' : List (List Val)} (hN : SetEq N N') (hR : SetEq R R') (hC : SetEq C C')
    (T : TInv N R C) : TInv N' R' C' := by
  have iN : ∀ x, isN N x ↔ isN N' x := fun x => ⟨fun ⟨l, h⟩ => ⟨l, (hN _).1 h⟩, fun ⟨l, h⟩ => ⟨l, (hN _).2 h⟩⟩
  have mono : ∀ {b a}, AncR C b a → AncR C' b a :=
    fun h => ancR_mono (fun P j y hm => ⟨j, (hC _).1 hm⟩) h
  refine ⟨fun t ht => T.tyN t ((hN t).2 ht), fun t ht => T.tyR t ((hR t).2 ht),
    ⟨fun t ht => T.ci.ty t ((hC t).2 ht),
     fun p i x p' i' h1 h2 => T.ci.s6 p i x p' i' ((hC _).2 h1) ((hC _).2 h2),
     fun p i x y h1 h2 => T.ci.s7a p i x y ((hC _).2 h1) ((hC _).2 h2),
     fun p i x h => ?_⟩,
    fun x l l' h1 h2 => T.s1 x l l' ((hN _).2 h1) ((hN _).2 h2),
    (let ⟨x, h⟩ := T.s2a; ⟨x, (hR _).1 h⟩),
    fun x y h1 h2 => T.s2b x y ((hR _).2 h1) ((hR _).2 h2),
    fun x h => (iN x).1 (T.s3 x ((hR _).2 h)),
    fun p i x h => let ⟨a, b⟩ := T.s4 p i x ((hC _).2 h); ⟨(iN _).1 a, (iN _).1 b⟩,
    fun x hx hxR => ?_, fun x hx p i h => T.s5b x ((hR _).2 hx) p i ((hC _).2 h), fun x hx hxR => ?_⟩
  · obtain ⟨h0, h1⟩ := T.ci.s7b p i x ((hC _).2 h)
    refine ⟨h0, h1.imp id fun ⟨y, hy⟩ => ⟨y, (hC _).1 hy⟩⟩
  · obtain ⟨p, i, h⟩ := T.s5a x ((iN x).2 hx) (fun h => hxR ((hR _).1 h))
    exact ⟨p, i, (hC _).1 h⟩
  · obtain ⟨r, hr, ha⟩ := T.s8 x ((iN x).2 hx) (fun h => hxR ((hR _).1 h))
    exact ⟨r, (hR _).1 hr, mono ha⟩

/-! ## `Σ_TR` -/

theorem sm2 {s1 s2 : Srt} {args : List Val} (h : sortsMatch [s1, s2] args = true) :
    ∃ a b, args = [a, b] ∧ a.srt? = some s1 ∧ b.srt? = some s2 := by
  match args, h with
  | [a, b], h => simp [sortsMatch] at h; exact ⟨a, b, rfl, h.1, h.2⟩
  | [], h => simp [sortsMatch] at h
  | [_], h => simp [sortsMatch] at h
  | _ :: _ :: _ :: _, h => simp [sortsMatch] at h

theorem tyN_iff {N : List (List Val)} : (∀ t ∈ N, sortsMatch [.ident, .str] t = true) ↔ TyN N := by
  constructor
  · intro h t ht
    obtain ⟨a, b, rfl, ha, hb⟩ := sm2 (h t ht)
    obtain ⟨x, rfl⟩ := trSrtId ha
    obtain ⟨l, rfl⟩ := trSrtStr hb
    exact ⟨x, l, rfl⟩
  · intro h t ht; obtain ⟨x, l, rfl⟩ := h t ht; rfl
theorem tyR_iff {R : List (List Val)} : (∀ t ∈ R, sortsMatch [.ident] t = true) ↔ TyR R := by
  constructor
  · intro h t ht
    obtain ⟨a, rfl, ha⟩ := trSm1 (h t ht)
    obtain ⟨x, rfl⟩ := trSrtId ha
    exact ⟨x, rfl⟩
  · intro h t ht; obtain ⟨x, rfl⟩ := h t ht; rfl
theorem tyC_iff {C : List (List Val)} : (∀ t ∈ C, sortsMatch [.ident, .int, .ident] t = true) ↔ TyC C := by
  constructor
  · intro h t ht
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := trSm3 (h t ht)
    obtain ⟨x, rfl⟩ := trSrtId ha
    obtain ⟨i, rfl⟩ := trSrtInt hb
    obtain ⟨y, rfl⟩ := trSrtId hc
    exact ⟨x, i, y, rfl⟩
  · intro h t ht; obtain ⟨x, i, y, rfl⟩ := h t ht; rfl

def Frame (s : SSt) : Prop := ∀ r, r ≠ NODE → r ≠ ROOT → r ≠ CHILD → s r = []

/-- **`Σ_TR` is the frame plus the semantic invariant.** -/
theorem sigma_iff {s : SSt} : STR.Sigma s ↔ Frame s ∧ TInv (s NODE) (s ROOT) (s CHILD) := by
  constructor
  · rintro ⟨hf, ht, hi⟩
    have hN : TyN (s NODE) := tyN_iff.1 (ht NODE (by simp [STR]))
    have hR : TyR (s ROOT) := tyR_iff.1 (ht ROOT (by simp [STR]))
    have hC : TyC (s CHILD) := tyC_iff.1 (ht CHILD (by simp [STR]))
    refine ⟨fun r h0 h1 h2 => hf r (by simp [STR, h0, h1, h2]), ?_⟩
    exact (evals_iff (mk := .pre) (S := sStruct s) (P := p0) hN hR hC).1
      ⟨hi _ (by simp [STR, invTR]), hi _ (by simp [STR, invTR]), hi _ (by simp [STR, invTR]),
       hi _ (by simp [STR, invTR]), hi _ (by simp [STR, invTR]), hi _ (by simp [STR, invTR]),
       hi _ (by simp [STR, invTR]), hi _ (by simp [STR, invTR])⟩
  · rintro ⟨hf, T⟩
    refine ⟨fun r hr => hf r (fun e => hr (by simp [STR, e])) (fun e => hr (by simp [STR, e]))
      (fun e => hr (by simp [STR, e])), ?_, ?_⟩
    · intro r hr t ht
      simp only [STR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact tyN_iff.2 T.tyN t ht
      · exact tyR_iff.2 T.tyR t ht
      · exact tyC_iff.2 T.ci.ty t ht
    · have := (evals_iff (mk := .pre) (S := sStruct s) (P := p0) T.tyN T.tyR T.ci.ty).2 T
      intro I hI
      simp only [STR, invTR, List.mem_cons, List.not_mem_nil, or_false] at hI
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := this
      rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact e3
      · exact e4
      · exact e5
      · exact e6
      · exact e7
      · exact e8

theorem frame_seq {s t : SSt} (hf : Frame t) (h : SEq s t) : Frame s :=
  fun r h0 h1 h2 => setEq_nil ((h r).trans (by rw [hf r h0 h1 h2]; exact SetEq.refl _))

theorem frame_upd {s : SSt} (hf : Frame s) {k : Nat} (hk : k = NODE ∨ k = ROOT ∨ k = CHILD) (R : List (List Val)) :
    Frame (upd s k R) := by
  intro r h0 h1 h2
  have : r ≠ k := by rcases hk with rfl | rfl | rfl <;> assumption
  simp only [upd, this, ↓reduceIte]; exact hf r h0 h1 h2

theorem not_lt_iff {i : Int} {d : Nat} : ¬ (i < 0 ∨ (d : Int) < i) ↔ 0 ≤ i ∧ i ≤ d := by omega

/-- **FS-13 Closure for `S_TR`** (`Arg_o`-repaired statement `Spec.closedA`). -/
theorem STR_closedA : STR.closedA := by
  intro s hs o arg _ s' ret hop
  obtain ⟨hf, T⟩ := sigma_iff.1 hs
  have hE := fun {x : Nat} => ents_isN (s := s) T.tyN (x := x)
  have n01 : NODE ≠ ROOT := by decide
  have n02 : NODE ≠ CHILD := by decide
  have n12 : ROOT ≠ CHILD := by decide
  cases o with
  | insertChild =>
    obtain ⟨p, i, l, rfl, h⟩ := hop
    rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hp, hb, x, s'', hx, hout, hseq⟩
    · cases h
    · cases h
    cases hout
    obtain ⟨hi, hd⟩ := not_lt_iff.1 hb
    have T' := tinv_ins T l (fun h => hx (hE.2 h)) (hE.1 hp) hi hd
    refine sigma_iff.2 ⟨frame_seq (frame_upd (frame_upd hf (Or.inl rfl) _) (Or.inr (Or.inr rfl)) _) hseq,
      tinv_congr ((hseq _).symm) ((hseq _).symm) ((hseq _).symm) ?_⟩
    simpa [upd, n01, n02, n12, n01.symm, n02.symm, n12.symm] using T'
  | deleteLeaf =>
    obtain ⟨x, rfl, h⟩ := hop
    rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨hx, hxR, hd, s'', hout, hseq⟩
    · cases h
    · cases h
    · cases h
    cases hout
    have T' := tinv_del T (hE.1 hx) hxR hd
    refine sigma_iff.2 ⟨frame_seq (frame_upd (frame_upd hf (Or.inl rfl) _) (Or.inr (Or.inr rfl)) _) hseq,
      tinv_congr ((hseq _).symm) ((hseq _).symm) ((hseq _).symm) ?_⟩
    simpa [upd, n01, n02, n12, n01.symm, n02.symm, n12.symm] using T'
  | move =>
    obtain ⟨x, p, i, rfl, h⟩ := hop
    rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨hx, hp, hxR, hc, hb, s'', hout, hseq⟩
    · cases h
    · cases h
    · cases h
    · cases h
    cases hout
    obtain ⟨hi, hd⟩ := not_lt_iff.1 hb
    have T' := tinv_mv T (hE.1 hx) (hE.1 hp) hxR hc hi hd
    refine sigma_iff.2 ⟨frame_seq (frame_upd hf (Or.inr (Or.inr rfl)) _) hseq,
      tinv_congr ((hseq _).symm) ((hseq _).symm) ((hseq _).symm) ?_⟩
    simpa [upd, n01, n02, n12, n01.symm, n02.symm, n12.symm] using T'

/-- **FS-13 entity columns for `S_TR`**: every Ident in `Node`, `Root` or `Child` is a node. -/
theorem STR_entsOK : STR.entsOK := by
  intro s hs r hr t ht i hi
  obtain ⟨_, T⟩ := sigma_iff.1 hs
  show i ∈ entsTR s
  rw [ents_isN T.tyN]
  simp only [STR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨x, l, rfl⟩ := T.tyN t ht
    simp at hi; subst hi; exact ⟨l, ht⟩
  · obtain ⟨x, rfl⟩ := T.tyR t ht
    simp at hi; subst hi; exact T.s3 _ ht
  · obtain ⟨p, j, x, rfl⟩ := T.ci.ty t ht
    simp at hi
    rcases hi with rfl | rfl
    · exact (T.s4 _ _ _ ht).1
    · exact (T.s4 _ _ _ ht).2

/-! ## Renaming -/

section Ren
variable {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b)

theorem mem_renLL' {R : List (List Val)} {t : List Val} :
    t ∈ renLL π R ↔ ∃ t0 ∈ R, t = t0.map (Val.ren π) := by
  unfold renLL; rw [List.mem_map]
  constructor
  · rintro ⟨t0, h, rfl⟩; exact ⟨t0, h, rfl⟩
  · rintro ⟨t0, h, rfl⟩; exact ⟨t0, h, rfl⟩

include hπ

theorem renN {N : List (List Val)} (hT : TyN N) {x : Nat} {l : Str} :
    [Val.id x, Val.str l] ∈ renLL π N ↔ ∃ x0, x = π x0 ∧ [Val.id x0, Val.str l] ∈ N := by
  rw [mem_renLL']
  constructor
  · rintro ⟨t0, h0, e⟩
    obtain ⟨x0, l0, rfl⟩ := hT t0 h0
    simp [Val.ren] at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨x0, rfl, h0⟩
  · rintro ⟨x0, rfl, h⟩; exact ⟨_, h, rfl⟩

theorem renR {R : List (List Val)} (hT : TyR R) {x : Nat} :
    [Val.id x] ∈ renLL π R ↔ ∃ x0, x = π x0 ∧ [Val.id x0] ∈ R := by
  rw [mem_renLL']
  constructor
  · rintro ⟨t0, h0, e⟩
    obtain ⟨x0, rfl⟩ := hT t0 h0
    simp [Val.ren] at e; subst e
    exact ⟨x0, rfl, h0⟩
  · rintro ⟨x0, rfl, h⟩; exact ⟨_, h, rfl⟩

theorem renC {C : List (List Val)} (hT : TyC C) {p x : Nat} {i : Int} :
    [Val.id p, Val.int i, Val.id x] ∈ renLL π C ↔
      ∃ p0 x0, p = π p0 ∧ x = π x0 ∧ [Val.id p0, Val.int i, Val.id x0] ∈ C := by
  rw [mem_renLL']
  constructor
  · rintro ⟨t0, h0, e⟩
    obtain ⟨p0, i0, x0, rfl⟩ := hT t0 h0
    simp [Val.ren] at e; obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨p0, x0, rfl, rfl, h0⟩
  · rintro ⟨p0, x0, rfl, rfl, h⟩; exact ⟨_, h, rfl⟩

theorem renR0 {R : List (List Val)} (hT : TyR R) {x : Nat} : [Val.id (π x)] ∈ renLL π R ↔ [Val.id x] ∈ R := by
  rw [renR hπ hT]
  constructor
  · rintro ⟨x0, e, h⟩; rw [hπ _ _ e]; exact h
  · intro h; exact ⟨x, rfl, h⟩

theorem isN_ren {N : List (List Val)} (hT : TyN N) {x : Nat} : isN (renLL π N) (π x) ↔ isN N x := by
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨x0, e, h⟩ := (renN hπ hT).1 h
    rw [hπ _ _ e]; exact ⟨l, h⟩
  · rintro ⟨l, h⟩; exact ⟨l, (renN hπ hT).2 ⟨x, rfl, h⟩⟩

theorem ancR_ren {C : List (List Val)} (hT : TyC C) {b a : Nat} (h : AncR C b a) : AncR (renLL π C) (π b) (π a) := by
  induction h with
  | par hm => exact .par ((renC hπ hT).2 ⟨_, _, rfl, rfl, hm⟩)
  | up _ hm ih => exact .up ih ((renC hπ hT).2 ⟨_, _, rfl, rfl, hm⟩)

theorem tinv_ren {N R C : List (List Val)} (T : TInv N R C) : TInv (renLL π N) (renLL π R) (renLL π C) := by
  have hN := T.tyN
  have hR := T.tyR
  have hC := T.ci.ty
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨t0, h0, rfl⟩ := mem_renLL'.1 ht
    obtain ⟨x, l, rfl⟩ := hN t0 h0; exact ⟨π x, l, rfl⟩
  · intro t ht; obtain ⟨t0, h0, rfl⟩ := mem_renLL'.1 ht
    obtain ⟨x, rfl⟩ := hR t0 h0; exact ⟨π x, rfl⟩
  · intro t ht; obtain ⟨t0, h0, rfl⟩ := mem_renLL'.1 ht
    obtain ⟨p, i, x, rfl⟩ := hC t0 h0; exact ⟨π p, i, π x, rfl⟩
  · intro p i x p' i' m1 m2
    obtain ⟨p0, x0, rfl, rfl, g1⟩ := (renC hπ hC).1 m1
    obtain ⟨p1, x1, rfl, e, g2⟩ := (renC hπ hC).1 m2
    rw [← hπ _ _ e] at g2
    obtain ⟨rfl, rfl⟩ := T.ci.s6 _ _ _ _ _ g1 g2
    exact ⟨rfl, rfl⟩
  · intro p i x y m1 m2
    obtain ⟨p0, x0, rfl, rfl, g1⟩ := (renC hπ hC).1 m1
    obtain ⟨p1, y1, e, rfl, g2⟩ := (renC hπ hC).1 m2
    rw [← hπ _ _ e] at g2
    rw [T.ci.s7a _ _ _ _ g1 g2]
  · intro p i x m
    obtain ⟨p0, x0, rfl, rfl, g⟩ := (renC hπ hC).1 m
    obtain ⟨h0, h1⟩ := T.ci.s7b _ _ _ g
    refine ⟨h0, h1.imp id fun ⟨y, hy⟩ => ⟨π y, (renC hπ hC).2 ⟨_, _, rfl, rfl, hy⟩⟩⟩
  · intro x l l' m1 m2
    obtain ⟨x0, rfl, g1⟩ := (renN hπ hN).1 m1
    obtain ⟨x1, e, g2⟩ := (renN hπ hN).1 m2
    rw [← hπ _ _ e] at g2
    exact T.s1 _ _ _ g1 g2
  · obtain ⟨x, g⟩ := T.s2a; exact ⟨π x, (renR0 hπ hR).2 g⟩
  · intro x y m1 m2
    obtain ⟨x0, rfl, g1⟩ := (renR hπ hR).1 m1
    obtain ⟨y0, rfl, g2⟩ := (renR hπ hR).1 m2
    rw [T.s2b _ _ g1 g2]
  · intro x m
    obtain ⟨x0, rfl, g⟩ := (renR hπ hR).1 m
    exact (isN_ren hπ hN).2 (T.s3 _ g)
  · intro p i x m
    obtain ⟨p0, x0, rfl, rfl, g⟩ := (renC hπ hC).1 m
    obtain ⟨a, b⟩ := T.s4 _ _ _ g
    exact ⟨(isN_ren hπ hN).2 a, (isN_ren hπ hN).2 b⟩
  · intro x hx hxR
    obtain ⟨l, hl⟩ := hx
    obtain ⟨x0, rfl, gl⟩ := (renN hπ hN).1 hl
    obtain ⟨p, i, g⟩ := T.s5a x0 ⟨l, gl⟩ (fun g => hxR ((renR0 hπ hR).2 g))
    exact ⟨π p, i, (renC hπ hC).2 ⟨_, _, rfl, rfl, g⟩⟩
  · intro x hx p i m
    obtain ⟨x0, rfl, gx⟩ := (renR hπ hR).1 hx
    obtain ⟨p0, x1, rfl, e, g⟩ := (renC hπ hC).1 m
    rw [← hπ _ _ e] at g
    exact T.s5b _ gx _ _ g
  · intro x hx hxR
    obtain ⟨l, hl⟩ := hx
    obtain ⟨x0, rfl, gl⟩ := (renN hπ hN).1 hl
    obtain ⟨r, hr, ha⟩ := T.s8 x0 ⟨l, gl⟩ (fun g => hxR ((renR0 hπ hR).2 g))
    exact ⟨π r, (renR0 hπ hR).2 hr, ancR_ren hπ hC ha⟩

end Ren

/-- **FS-13: `Σ_TR` is closed under Ident permutations.** -/
theorem STR_permClosed : STR.permClosed := by
  intro π hπ s hs
  obtain ⟨hf, T⟩ := sigma_iff.1 hs
  refine sigma_iff.2 ⟨fun r h0 h1 h2 => ?_, tinv_ren hπ T⟩
  show renLL π (s r) = []
  rw [hf r h0 h1 h2]; rfl

/-- `init ∈ Σ_TR`: one node, the root. -/
theorem STR_init : STR.Sigma STR.init := by
  refine sigma_iff.2 ⟨fun r h0 h1 h2 => by simp [STR, initTR, h0, h1], ?_⟩
  have e0 : STR.init NODE = [[.id rootP, .str []]] := rfl
  have e1 : STR.init ROOT = [[.id rootP]] := rfl
  have e2 : STR.init CHILD = [] := rfl
  rw [e0, e1, e2]
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨rootP, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; simp at ht; subst ht; exact ⟨_, _, rfl⟩
  · intro t ht; simp at ht; subst ht; exact ⟨_, rfl⟩
  · intro _ h; cases h
  · intro _ _ _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro x l l' h1 h2; simp at h1 h2; rw [h1.2, h2.2]
  · intro x y h1 h2; simp at h1 h2; rw [h1, h2]
  · intro x h; simp at h; subst h; exact ⟨[], by simp⟩
  · intro _ _ _ h; cases h
  · rintro x ⟨l, hl⟩ hxR; simp at hl; rw [hl.1] at hxR; simp at hxR
  · intro _ _ _ _ h; cases h
  · rintro x ⟨l, hl⟩ hxR; simp at hl; rw [hl.1] at hxR; simp at hxR

end Quintessence.C44.AccTR
