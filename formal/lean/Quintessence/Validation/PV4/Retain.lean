/-!
# Stage D round 2, blind invention B2-4 (LCA-closed retention): the invention's own theorems

Status: **machine-checked for every finite version graph** (general theorems over an arbitrary
partial order, and over concrete parent maps for `commit`), plus the invention's small model.
No imports beyond Lean core. No `sorry`, `admit`, `axiom` or `native_decide`.
Result file: `validation/results/round2/PB2-4.md`.

This file checks the *subject*, not the foundation:
* **(L2) preservation.** `reclaim_closed` (reclaim) and `commit_closed` (commit, on a concrete
  parent map where the new version is fresh), with (L1) carried along.
* **Characterisation theorem** (the invention's "reclaimable-to-minimum"):
  1. `cl_least`: `cl(Hd ∪ P) ⊆ R`;
  2. `cl_not_reclaimable`: no `v ∈ cl(Hd ∪ P)` is reclaimable;
  3. `maximal_reclaimable`: every maximal element of `R − cl(Hd ∪ P)` is reclaimable;
  and the consequence `reach_cl` / `reach_above_cl`: from every state, repeated reclamation can reach
  **exactly** `cl(Hd ∪ P)`, and no sequence of reclamations goes below it.
* **Skeleton-contraction corollary** (the invention's flag, "sketched, not verified"):
  `lca_contract`: for `a, b ∈ R` with `R` LCA-closed, `LCA(a, b)` in the full order equals `LCA`
  in the induced subposet on `R`, given finitely many ancestors (true of every finite version graph).
  `commit_anc_contract`: after a commit, the new version's ancestors in `R ∪ {v}` are
  `{v} ∪ (↓ps ∩ R)`, so the contracted order evolves by the same rule.

`cl` is the least LCA-closed superset, defined impredicatively (the intersection of all closed
supersets); the invention's iteration reaches the same set on a finite graph, but no step below
needs the iteration.
-/

namespace Quintessence.Validation.PV4

open Classical

section Order

variable {α : Type} (le : α → α → Prop)

/-- A partial order (reflexive, transitive, antisymmetric): the ancestry order of an acyclic graph. -/
structure PO : Prop where
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  antisymm : ∀ a b, le a b → le b a → a = b

/-- `v ∈ LCA(a, b) = max(anc*(a) ∩ anc*(b))`. -/
def LCA (a b v : α) : Prop := le v a ∧ le v b ∧ ∀ w, le w a → le w b → le v w → w = v

/-- (L2) LCA-closure of a set of versions. -/
def Closed (R : α → Prop) : Prop := ∀ a b v, R a → R b → LCA le a b v → R v

/-- `cl(X)`: the least LCA-closed superset of `X`. -/
def cl (X : α → Prop) (v : α) : Prop := ∀ Y : α → Prop, (∀ x, X x → Y x) → Closed le Y → Y v

/-- `reclaim(v)`'s precondition with `X = Hd ∪ P`: `v ∈ R − X` and `v ∉ LCA(a, b)` for all
`a, b ∈ R − {v}`. -/
def Reclaimable (R X : α → Prop) (v : α) : Prop :=
  R v ∧ ¬ X v ∧ ∀ a b, R a → R b → a ≠ v → b ≠ v → ¬ LCA le a b v

variable {le}

theorem sub_cl {X : α → Prop} {x : α} (h : X x) : cl le X x := fun _ hY _ => hY x h

theorem cl_closed (X : α → Prop) : Closed le (cl le X) :=
  fun a b v ha hb hv Y hXY hY => hY a b v (ha Y hXY hY) (hb Y hXY hY) hv

/-- **Characterisation, part 1:** `cl(Hd ∪ P) ⊆ R` for every closed `R ⊇ Hd ∪ P`. -/
theorem cl_least {X R : α → Prop} (hX : ∀ x, X x → R x) (hR : Closed le R) {v : α}
    (h : cl le X v) : R v := h R hX hR

/-- **(L2) is preserved by `reclaim`**, and (L1) too: `R − {v}` is closed and still contains `X`. -/
theorem reclaim_closed {R X : α → Prop} {v : α} (hR : Closed le R) (hX : ∀ x, X x → R x)
    (hv : Reclaimable le R X v) :
    Closed le (fun u => R u ∧ u ≠ v) ∧ ∀ x, X x → R x ∧ x ≠ v := by
  refine ⟨fun a b w ha hb hw => ⟨hR a b w ha.1 hb.1 hw, ?_⟩, fun x hx => ⟨hX x hx, ?_⟩⟩
  · intro e; subst e; exact hv.2.2 a b ha.1 hb.1 ha.2 hb.2 hw
  · intro e; subst e; exact hv.2.1 hx

/-- **Characterisation, part 2:** no `v ∈ cl(Hd ∪ P)` is reclaimable. -/
theorem cl_not_reclaimable {R X : α → Prop} (hR : Closed le R) (hX : ∀ x, X x → R x) {v : α}
    (hv : cl le X v) : ¬ Reclaimable le R X v := by
  intro hrec
  have hY : Closed le (fun u => cl le X u ∧ u ≠ v) := by
    intro a b w ha hb hw
    refine ⟨cl_closed X a b w ha.1 hb.1 hw, ?_⟩
    intro e; subst e
    exact hrec.2.2 a b (cl_least hX hR ha.1) (cl_least hX hR hb.1) ha.2 hb.2 hw
  have hXY : ∀ x, X x → cl le X x ∧ x ≠ v := fun x hx =>
    ⟨sub_cl hx, fun e => hrec.2.1 (e ▸ hx)⟩
  exact (hv _ hXY hY).2 rfl

/-- **Characterisation, part 3:** every maximal element of `R − cl(Hd ∪ P)` is reclaimable.
(No order axiom is needed.) -/
theorem maximal_reclaimable {R X : α → Prop} {v : α} (hRv : R v) (hcl : ¬ cl le X v)
    (hmax : ∀ w, R w → ¬ cl le X w → le v w → w = v) : Reclaimable le R X v := by
  refine ⟨hRv, fun hx => hcl (sub_cl hx), ?_⟩
  intro a b ha hb hav hbv hl
  have hca : cl le X a := by
    by_cases h : cl le X a
    · exact h
    · exact absurd (hmax a ha h hl.1) hav
  have hcb : cl le X b := by
    by_cases h : cl le X b
    · exact h
    · exact absurd (hmax b hb h hl.2.1) hbv
  exact hcl (cl_closed X a b v hca hcb hl)

/-- A finite non-empty list has a maximal element under a partial order. -/
theorem exists_max (hPO : PO le) : ∀ (l : List α), l ≠ [] → ∃ m ∈ l, ∀ w ∈ l, le m w → w = m
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, fun w hw _ => by simpa using hw⟩
  | x :: y :: l, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max hPO (y :: l) (by simp)
    by_cases hmx : le m x
    · refine ⟨x, by simp, fun w hw hxw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · rfl
      · have hwm := hmax w hw (hPO.trans _ _ _ hmx hxw)
        rw [hwm] at hxw ⊢
        exact hPO.antisymm _ _ hmx hxw
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun w hw hmw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd hmw hmx
      · exact hmax w hw hmw

/-! ## Reclamation sequences -/

variable [DecidableEq α]

/-- One successful `reclaim(v)` on a finite retained set (a list). -/
def RStep (X : α → Prop) (l l' : List α) : Prop :=
  ∃ v, Reclaimable le (· ∈ l) X v ∧ l' = l.filter (fun u => decide (u ≠ v))

/-- Reflexive-transitive closure. -/
inductive RTC {β : Type} (r : β → β → Prop) : β → β → Prop
  | refl (x : β) : RTC r x x
  | step {x y z : β} : r x y → RTC r y z → RTC r x z

theorem mem_filter_ne {l : List α} {v u : α} : u ∈ l.filter (fun u => decide (u ≠ v)) ↔ u ∈ l ∧ u ≠ v := by
  simp [List.mem_filter]

/-- Every state reached by reclamations is still closed, still contains `Hd ∪ P`, and hence
contains `cl(Hd ∪ P)`: **nothing below `cl(Hd ∪ P)` is ever reached.** -/
theorem reach_above_cl {X : α → Prop} {l l' : List α} (h : RTC (RStep (le := le) X) l l')
    (hR : Closed le (· ∈ l)) (hX : ∀ x, X x → x ∈ l) :
    Closed le (· ∈ l') ∧ (∀ x, X x → x ∈ l') ∧ ∀ v, cl le X v → v ∈ l' := by
  induction h with
  | refl => exact ⟨hR, hX, fun v hv => cl_least hX hR hv⟩
  | step hs _ ih =>
    obtain ⟨v, hv, rfl⟩ := hs
    obtain ⟨hc, hx⟩ := reclaim_closed hR hX hv
    apply ih
    · intro a b w ha hb hw
      rw [mem_filter_ne] at ha hb ⊢
      exact hc a b w ha hb hw
    · intro x hx'
      rw [mem_filter_ne]
      exact hx x hx'

theorem length_filter_lt' (p : α → Bool) : ∀ (l : List α) (v : α), v ∈ l → p v = false →
    (l.filter p).length < l.length
  | [], v, hv, _ => by simp at hv
  | x :: l, v, hv, hp => by
    rw [List.filter_cons]
    rcases List.mem_cons.mp hv with rfl | hv'
    · rw [hp]
      have := List.length_filter_le p l
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have := length_filter_lt' p l v hv' hp
      split <;> simp only [List.length_cons] <;> omega

theorem length_filter_lt {l : List α} {v : α} (hv : v ∈ l) :
    (l.filter (fun u => decide (u ≠ v))).length < l.length :=
  length_filter_lt' _ l v hv (by simp)

/-- **Reclaimable-to-minimum:** from every closed `R ⊇ Hd ∪ P`, a sequence of reclamations
reaches a retained set equal to `cl(Hd ∪ P)` (taking a maximal element of `R − cl` each time). -/
theorem reach_cl (hPO : PO le) (X : α → Prop) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → Closed le (· ∈ l) → (∀ x, X x → x ∈ l) →
      ∃ l', RTC (RStep (le := le) X) l l' ∧ ∀ u, u ∈ l' ↔ cl le X u
  | 0, l, hn, hR, hX => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], RTC.refl _, fun u => ⟨fun h => by simp at h, fun h => cl_least hX hR h⟩⟩
  | n + 1, l, hn, hR, hX => by
    by_cases hall : ∀ u, u ∈ l → cl le X u
    · exact ⟨l, RTC.refl _, fun u => ⟨hall u, fun h => cl_least hX hR h⟩⟩
    · have hne : l.filter (fun u => !decide (cl le X u)) ≠ [] := by
        intro he
        apply hall
        intro u hu
        by_cases hc : cl le X u
        · exact hc
        · exact absurd he (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hu, by simp [hc]⟩))
      obtain ⟨v, hvf, hmax⟩ := exists_max hPO _ hne
      have hv := List.mem_filter.mp hvf
      have hvl : v ∈ l := hv.1
      have hvc : ¬ cl le X v := by simpa using hv.2
      have hrec : Reclaimable le (· ∈ l) X v :=
        maximal_reclaimable hvl hvc (fun w hw hwc hvw =>
          hmax w (List.mem_filter.mpr ⟨hw, by simp [hwc]⟩) hvw)
      obtain ⟨hc, hx⟩ := reclaim_closed hR hX hrec
      have hlen := length_filter_lt hvl
      obtain ⟨l', hreach, hl'⟩ := reach_cl hPO X n (l.filter (fun u => decide (u ≠ v))) (by omega)
        (by
          intro a b w ha hb hw
          rw [mem_filter_ne] at ha hb ⊢
          exact hc a b w ha hb hw)
        (by intro x hx'; rw [mem_filter_ne]; exact hx x hx')
      exact ⟨l', RTC.step ⟨v, hrec, rfl⟩ hreach, hl'⟩

end Order

/-! ## Skeleton contraction (the invention's corollary) -/

section Contract

variable {α : Type} {le : α → α → Prop}

/-- `LCA` computed in the induced subposet `(R, ≤|R)`. -/
def LCAin (le : α → α → Prop) (R : α → Prop) (a b v : α) : Prop :=
  R v ∧ le v a ∧ le v b ∧ ∀ w, R w → le w a → le w b → le v w → w = v

/-- **Skeleton contraction:** for `a, b ∈ R` and `R` LCA-closed, `LCA(a, b)` in the full order
equals `LCA(a, b)` in the induced order on `R`. The hypothesis `fin` (every version has finitely
many ancestors) holds in every finite version graph. -/
theorem lca_contract (hPO : PO le) {R : α → Prop} (hR : Closed le R)
    (fin : ∀ a, ∃ L : List α, ∀ w, le w a → w ∈ L) {a b v : α} (ha : R a) (hb : R b) :
    LCA le a b v ↔ LCAin le R a b v := by
  constructor
  · intro h
    exact ⟨hR a b v ha hb h, h.1, h.2.1, fun w _ hwa hwb hvw => h.2.2 w hwa hwb hvw⟩
  · intro h
    refine ⟨h.2.1, h.2.2.1, fun w hwa hwb hvw => ?_⟩
    obtain ⟨L, hL⟩ := fin a
    let Lw := L.filter (fun u => decide (le u a ∧ le u b ∧ le w u))
    have hwLw : w ∈ Lw := List.mem_filter.mpr ⟨hL w hwa, by simp [hwa, hwb, hPO.refl w]⟩
    obtain ⟨m, hm, hmax⟩ := exists_max hPO Lw (List.ne_nil_of_mem hwLw)
    have hm' := List.mem_filter.mp hm
    simp only [decide_eq_true_eq] at hm'
    obtain ⟨_, hma, hmb, hwm⟩ := hm'
    have hlcam : LCA le a b m := by
      refine ⟨hma, hmb, fun u hua hub hmu => hmax u ?_ hmu⟩
      exact List.mem_filter.mpr ⟨hL u hua, by simp [hua, hub, hPO.trans _ _ _ hwm hmu]⟩
    have hRm := hR a b m ha hb hlcam
    have hmv : m = v := h.2.2.2 m hRm hma hmb (hPO.trans _ _ _ hvw hwm)
    subst hmv
    exact hPO.antisymm _ _ hwm hvw

end Contract

/-! ## `commit` on a concrete parent map -/

section Graph

/-- Ancestry `u ≤ w` in the graph `par` (reflexive-transitive closure of the parent relation). -/
inductive Anc (par : Nat → List Nat) : Nat → Nat → Prop
  | refl (u : Nat) : Anc par u u
  | step {u p w : Nat} : p ∈ par w → Anc par u p → Anc par u w

/-- Versions are numbered in creation order: every parent is older than its child. -/
def WF (par : Nat → List Nat) : Prop := ∀ w p, p ∈ par w → p < w

theorem anc_le {par : Nat → List Nat} (hwf : WF par) {u w : Nat} (h : Anc par u w) : u ≤ w := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hp _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (hwf _ _ hp))

theorem anc_trans {par : Nat → List Nat} {a b c : Nat} (h1 : Anc par a b) (h2 : Anc par b c) :
    Anc par a c := by
  induction h2 with
  | refl => exact h1
  | step hp _ ih => exact Anc.step hp ih

/-- On an acyclic graph, ancestry is a partial order. -/
theorem anc_po {par : Nat → List Nat} (hwf : WF par) : PO (Anc par) :=
  ⟨Anc.refl, fun _ _ _ => anc_trans, fun _ _ h1 h2 => Nat.le_antisymm (anc_le hwf h1) (anc_le hwf h2)⟩

/-- Every version has finitely many ancestors (all are `≤` it). -/
theorem anc_fin {par : Nat → List Nat} (hwf : WF par) (a : Nat) :
    ∃ L : List Nat, ∀ w, Anc par w a → w ∈ L :=
  ⟨List.range (a + 1), fun w h => List.mem_range.mpr (Nat.lt_succ_of_le (anc_le hwf h))⟩

/-- The parent map after `commit(ps, ·)` creates version `n`. -/
def addV (par : Nat → List Nat) (n : Nat) (ps : List Nat) : Nat → List Nat :=
  fun x => if x = n then ps else par x

section
variable {par : Nat → List Nat} {n : Nat} {ps : List Nat}

theorem wf_addV (hwf : WF par) (hps : ∀ p ∈ ps, p < n) : WF (addV par n ps) := by
  intro w p hp
  unfold addV at hp
  by_cases hw : w = n
  · subst hw; simp at hp; exact hps p hp
  · simp [hw] at hp; exact hwf w p hp

/-- Ancestry of an old version is unchanged by the commit. -/
theorem anc_addV_old (hwf : WF par) (hn : par n = []) {u w : Nat} (hw : w < n) :
    Anc (addV par n ps) u w ↔ Anc par u w := by
  constructor
  · intro h
    induction h with
    | refl => exact Anc.refl _
    | @step p w' hp _ ih =>
      have hw' : w' ≠ n := Nat.ne_of_lt hw
      have hp' : p ∈ par w' := by simpa [addV, hw'] using hp
      exact Anc.step hp' (ih (Nat.lt_trans (hwf _ _ hp') hw))
  · intro h
    induction h with
    | refl => exact Anc.refl _
    | @step p w' hp _ ih =>
      have hw' : w' ≠ n := by intro e; subst e; simp [hn] at hp
      exact Anc.step (by simpa [addV, hw'] using hp) (ih (Nat.lt_trans (hwf _ _ hp) hw))

/-- The new version's ancestors: `anc*(v) = {v} ∪ ⋃_{p ∈ ps} anc*(p)`. -/
theorem anc_addV_new (hwf : WF par) (hn : par n = []) (hps : ∀ p ∈ ps, p < n) {u : Nat} :
    Anc (addV par n ps) u n ↔ u = n ∨ ∃ p ∈ ps, Anc par u p := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hp hu =>
      rename_i p
      have hp' : p ∈ ps := by simpa [addV] using hp
      exact Or.inr ⟨p, hp', (anc_addV_old hwf hn (hps p hp')).mp hu⟩
  · rintro (rfl | ⟨p, hp, hu⟩)
    · exact Anc.refl _
    · exact Anc.step (by simp [addV, hp]) ((anc_addV_old hwf hn (hps p hp)).mpr hu)

/-- **(L2) is preserved by `commit`**: if `R` is closed, every retained version is older than the
fresh `n`, and `ps ⊆ R`, then `R ∪ {n}` is closed in the new graph. -/
theorem commit_closed (hwf : WF par) (hn : par n = []) {R : Nat → Prop}
    (hR : Closed (Anc par) R) (hRn : ∀ x, R x → x < n) (hps : ∀ p ∈ ps, R p) :
    Closed (Anc (addV par n ps)) (fun x => R x ∨ x = n) := by
  have hpsn : ∀ p ∈ ps, p < n := fun p hp => hRn p (hps p hp)
  have hwf' := wf_addV hwf hpsn
  -- the new version is an ancestor of no old version
  have hnot : ∀ x, x < n → ¬ Anc (addV par n ps) n x := fun x hx h =>
    Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (anc_le hwf' h) hx)
  -- LCA(n, x) for an old x lies in some LCA(p, x)
  have hmix : ∀ x v, R x → LCA (Anc (addV par n ps)) n x v → R v := by
    intro x v hx hl
    have hxn := hRn x hx
    have hvn : v ≠ n := by intro e; subst e; exact hnot x hxn hl.2.1
    obtain ⟨p, hp, hvp⟩ : ∃ p ∈ ps, Anc par v p := by
      rcases (anc_addV_new hwf hn hpsn).mp hl.1 with e | h
      · exact absurd e hvn
      · exact h
    have hvx : Anc par v x := (anc_addV_old hwf hn hxn).mp hl.2.1
    apply hR p x v (hps p hp) hx
    refine ⟨hvp, hvx, fun w hwp hwx hvw => ?_⟩
    have hwn : w < n := Nat.lt_of_le_of_lt (anc_le hwf hwx) hxn
    exact hl.2.2 w ((anc_addV_new hwf hn hpsn).mpr (Or.inr ⟨p, hp, hwp⟩))
      ((anc_addV_old hwf hn hxn).mpr hwx) ((anc_addV_old hwf hn hwn).mpr hvw)
  intro a b v ha hb hl
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · -- both old: the LCA is the old one
    have han := hRn a ha
    have hbn := hRn b hb
    have hva : Anc par v a := (anc_addV_old hwf hn han).mp hl.1
    have hvn : v < n := Nat.lt_of_le_of_lt (anc_le hwf hva) han
    refine Or.inl (hR a b v ha hb ⟨hva, (anc_addV_old hwf hn hbn).mp hl.2.1, fun w hwa hwb hvw => ?_⟩)
    have hwn : w < n := Nat.lt_of_le_of_lt (anc_le hwf hwa) han
    exact hl.2.2 w ((anc_addV_old hwf hn han).mpr hwa) ((anc_addV_old hwf hn hbn).mpr hwb)
      ((anc_addV_old hwf hn hwn).mpr hvw)
  · -- LCA(a, n) = LCA(n, a)
    exact Or.inl (hmix a v ha ⟨hl.2.1, hl.1, fun w h1 h2 h3 => hl.2.2 w h2 h1 h3⟩)
  · exact Or.inl (hmix b v hb hl)
  · -- LCA(n, n) = {n}
    exact Or.inr (hl.2.2 _ (Anc.refl _) (Anc.refl _) hl.1).symm

/-- **(L1) is preserved by `commit`**: the new head is retained, and `Hd − ps + {n} ∪ P ⊆ R ∪ {n}`. -/
theorem commit_L1 {R Hd P : Nat → Prop} (h1 : ∀ x, Hd x ∨ P x → R x) :
    ∀ x, ((Hd x ∧ x ∉ ps) ∨ x = n) ∨ P x → R x ∨ x = n := by
  intro x hx
  rcases hx with (⟨h, _⟩ | h) | h
  · exact Or.inl (h1 x (Or.inl h))
  · exact Or.inr h
  · exact Or.inl (h1 x (Or.inr h))

/-- **Contraction is stable under `commit`:** the new version's ancestors inside `R ∪ {n}` are
`{n} ∪ (↓ps ∩ R)`, computed from the induced order on `R` alone. -/
theorem commit_anc_contract (hwf : WF par) (hn : par n = []) {R : Nat → Prop}
    (hRn : ∀ x, R x → x < n) (hps : ∀ p ∈ ps, R p) {u : Nat} (hu : R u ∨ u = n) :
    Anc (addV par n ps) u n ↔ u = n ∨ (R u ∧ ∃ p ∈ ps, R p ∧ Anc par u p) := by
  have hpsn : ∀ p ∈ ps, p < n := fun p hp => hRn p (hps p hp)
  rw [anc_addV_new hwf hn hpsn]
  constructor
  · rintro (h | ⟨p, hp, hup⟩)
    · exact Or.inl h
    · rcases hu with hu | rfl
      · exact Or.inr ⟨hu, p, hp, hps p hp, hup⟩
      · exact Or.inl rfl
  · rintro (h | ⟨_, p, hp, _, hup⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, hup⟩

end

end Graph

/-! ## The invention's small model -/

section Small

/-- Root `o = 0`; `a = 1`, `b = 2` with parent `o`; `m = 3` with parents `{a, b}`. -/
def parSm : Nat → List Nat
  | 1 => [0]
  | 2 => [0]
  | 3 => [1, 2]
  | _ => []

/-- A criss-cross history: `c = 3` and `d = 4` each with parents `{a, b}`; `LCA(c, d) = {a, b}`. -/
def parCC : Nat → List Nat
  | 1 => [0]
  | 2 => [0]
  | 3 => [1, 2]
  | 4 => [1, 2]
  | _ => []

/-- Decidable ancestry for small graphs (bounded search). -/
def ancB (par : Nat → List Nat) : Nat → Nat → Nat → Bool
  | 0, u, w => u == w
  | f + 1, u, w => u == w || (par w).any (fun p => ancB par f u p)

theorem ancB_sound (par : Nat → List Nat) : ∀ f u w, ancB par f u w = true → Anc par u w
  | 0, u, w, h => by simp [ancB] at h; subst h; exact Anc.refl _
  | f + 1, u, w, h => by
    simp only [ancB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨p, hp, hr⟩
    · exact Anc.refl _
    · exact Anc.step hp (ancB_sound par f u p hr)

theorem ancB_complete (par : Nat → List Nat) (hwf : WF par) :
    ∀ f u w, w < f → Anc par u w → ancB par f u w = true
  | 0, _, _, hw, _ => absurd hw (Nat.not_lt_zero _)
  | f + 1, u, w, hw, h => by
    cases h with
    | refl => simp [ancB]
    | step hp hu =>
      rename_i p
      simp only [ancB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
      exact Or.inr ⟨p, hp, ancB_complete par hwf f u p (by have := hwf _ _ hp; omega) hu⟩

/-- `LCA` decided on versions `< N` by exhaustive search. -/
def lcaB (par : Nat → List Nat) (N a b v : Nat) : Bool :=
  ancB par N v a && ancB par N v b &&
    (List.range N).all (fun w => !(ancB par N w a && ancB par N w b && ancB par N v w) || w == v)

theorem wf_parSm : WF parSm := by
  intro w p hp
  match w, hp with
  | 1, hp => simp [parSm] at hp; omega
  | 2, hp => simp [parSm] at hp; omega
  | 3, hp => simp [parSm] at hp; omega
  | 0, hp => simp [parSm] at hp
  | n + 4, hp => simp [parSm] at hp

theorem lcaB_iff (par : Nat → List Nat) (hwf : WF par) (N a b v : Nat) (ha : a < N) (hb : b < N) :
    lcaB par N a b v = true ↔ LCA (Anc par) a b v := by
  unfold lcaB LCA
  constructor
  · intro h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hva, hvb⟩, hall⟩ := h
    refine ⟨ancB_sound par N v a hva, ancB_sound par N v b hvb, fun w hwa hwb hvw => ?_⟩
    have hwN : w < N := Nat.lt_of_le_of_lt (anc_le hwf hwa) ha
    have h1 := ancB_complete par hwf N w a ha hwa
    have h2 := ancB_complete par hwf N w b hb hwb
    have h3 := ancB_complete par hwf N v w hwN hvw
    have := hall w (List.mem_range.mpr hwN)
    rw [h1, h2, h3] at this
    simpa using this
  · rintro ⟨hva, hvb, hmax⟩
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨ancB_complete par hwf N v a ha hva, ancB_complete par hwf N v b hb hvb⟩, fun w _ => ?_⟩
    cases hA : ancB par N w a <;> cases hB : ancB par N w b <;> cases hC : ancB par N v w <;> simp
    exact hmax w (ancB_sound _ _ _ _ hA) (ancB_sound _ _ _ _ hB) (ancB_sound _ _ _ _ hC)

/-- With heads `{a, b}`, `o` is required (`o ∈ LCA(a, b)`): `cl({a, b}) ∋ o`. -/
theorem sm_o_required : LCA (Anc parSm) 1 2 0 :=
  (lcaB_iff parSm wf_parSm 4 1 2 0 (by decide) (by decide)).mp (by decide)

theorem sm_o_in_cl : cl (Anc parSm) (fun x => x = 1 ∨ x = 2) 0 :=
  cl_closed _ 1 2 0 (sub_cl (Or.inl rfl)) (sub_cl (Or.inr rfl)) sm_o_required

/-- After `commit({a, b}) = m`, `LCA(b, m) = {b}` and `LCA(o, m) = {o}`: `a` is reclaimable from
`R = {o, a, b, m}`, `Hd = {m}`. -/
theorem sm_lca_bm : LCA (Anc parSm) 2 3 2 ∧ LCA (Anc parSm) 0 3 0 ∧ LCA (Anc parSm) 0 2 0 ∧
    ¬ LCA (Anc parSm) 2 3 1 ∧ ¬ LCA (Anc parSm) 0 3 1 ∧ ¬ LCA (Anc parSm) 0 2 1 := by
  refine ⟨(lcaB_iff parSm wf_parSm 4 2 3 2 (by decide) (by decide)).mp (by decide),
    (lcaB_iff parSm wf_parSm 4 0 3 0 (by decide) (by decide)).mp (by decide),
    (lcaB_iff parSm wf_parSm 4 0 2 0 (by decide) (by decide)).mp (by decide), ?_, ?_, ?_⟩ <;>
  intro h
  · exact absurd ((lcaB_iff parSm wf_parSm 4 2 3 1 (by decide) (by decide)).mpr h) (by decide)
  · exact absurd ((lcaB_iff parSm wf_parSm 4 0 3 1 (by decide) (by decide)).mpr h) (by decide)
  · exact absurd ((lcaB_iff parSm wf_parSm 4 0 2 1 (by decide) (by decide)).mpr h) (by decide)

theorem wf_parCC : WF parCC := by
  intro w p hp
  match w, hp with
  | 1, hp => simp [parCC] at hp; omega
  | 2, hp => simp [parCC] at hp; omega
  | 3, hp => simp [parCC] at hp; omega
  | 4, hp => simp [parCC] at hp; omega
  | 0, hp => simp [parCC] at hp
  | n + 5, hp => simp [parCC] at hp

/-- Criss-cross: `LCA(c, d) = {a, b}` has two elements and excludes `o`. -/
theorem cc_two_lcas : LCA (Anc parCC) 3 4 1 ∧ LCA (Anc parCC) 3 4 2 ∧ ¬ LCA (Anc parCC) 3 4 0 := by
  refine ⟨(lcaB_iff parCC wf_parCC 5 3 4 1 (by decide) (by decide)).mp (by decide),
    (lcaB_iff parCC wf_parCC 5 3 4 2 (by decide) (by decide)).mp (by decide), fun h => ?_⟩
  exact absurd ((lcaB_iff parCC wf_parCC 5 3 4 0 (by decide) (by decide)).mpr h) (by decide)

end Small

#print axioms cl_not_reclaimable
#print axioms maximal_reclaimable
#print axioms reclaim_closed
#print axioms reach_cl
#print axioms reach_above_cl
#print axioms lca_contract
#print axioms commit_closed
#print axioms commit_anc_contract
#print axioms sm_o_in_cl
#print axioms sm_lca_bm
#print axioms cc_two_lcas

end Quintessence.Validation.PV4
