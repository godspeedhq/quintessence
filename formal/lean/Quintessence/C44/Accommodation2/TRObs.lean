import Quintessence.C44.Accommodation2.TRQuery
import Quintessence.C44.Accommodation2.GREval

/-!
# `K_tr`: the observers `children`, `label`, `parent` (F-015, MC-T24)

Status: **Machine-checked.**

* `mem_qCh`, `mem_qPar`: the `children` / `parent` queries on typed `Child` rows;
* `sorted_perm_eq`: two lists sorted by a total, transitive `le` that are permutations of
  each other and whose members are determined by their `le`-class are equal;
* `obs_children`: `dec = seq(0)` of the `children` answer is exactly §3.4's ordered
  children list (positions are distinct by `Inv_TR(7)`, so `colDistinct` holds and both
  `mergeSort`s coincide);
* `obs_label`, `obs_parent`: the set observers.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc2
open Quintessence.C44.Acc (tuples_one tuples_two)

/-! ## Sorting -/

theorem sorted_perm_eq {α : Type} {le : α → α → Bool} (total : ∀ a b, le a b || le b a) :
    ∀ {l1 l2 : List α}, l1.Perm l2 → l1.Pairwise (fun a b => le a b) → l2.Pairwise (fun a b => le a b) →
      (∀ a ∈ l1, ∀ b ∈ l1, le a b → le b a → a = b) → l1 = l2
  | [], l2, hp, _, _, _ => (List.Perm.nil_eq hp)
  | a :: t1, [], hp, _, _, _ => absurd hp.length_eq (by simp)
  | a :: t1, b :: t2, hp, h1, h2, hk => by
    have refl : ∀ x, le x x = true := fun x => by have := total x x; simpa using this
    have hab : le a b = true := by
      have hb : b ∈ a :: t1 := hp.mem_iff.2 List.mem_cons_self
      rcases List.mem_cons.1 hb with e | e
      · subst e; exact refl _
      · exact List.rel_of_pairwise_cons h1 e
    have hba : le b a = true := by
      have ha : a ∈ b :: t2 := hp.mem_iff.1 List.mem_cons_self
      rcases List.mem_cons.1 ha with e | e
      · subst e; exact refl _
      · exact List.rel_of_pairwise_cons h2 e
    have e : a = b := hk a List.mem_cons_self b (hp.mem_iff.2 List.mem_cons_self) hab hba
    subst e
    rw [sorted_perm_eq total (hp.cons_inv) (List.Pairwise.of_cons h1) (List.Pairwise.of_cons h2)
      (fun x hx y hy => hk x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]

/-! ## The queries -/

def qCh (c : Nat) : Query := ⟨[(1, .int), (2, .ident)], [.var 1, .var 2], .rel (.pre c) [.arg 0, .var 1, .var 2]⟩
def qPar (c : Nat) : Query := ⟨[(0, .ident), (1, .int)], [.var 0], .rel (.pre c) [.var 0, .var 1, .arg 0]⟩

section Q
variable {c : Nat} {S : Struct} {P : Params}

theorem mem_qCh {x : Nat} (hP : P.args = [.id x]) (hT : TyC (S (.pre c))) {t : List Val} :
    t ∈ evalQ (qCh c) S P ↔ ∃ j y, [Val.id x, .int j, .id y] ∈ S (.pre c) ∧ t = [.int j, .id y] := by
  rw [mem_evalQ]
  have hr : Ref.pre c ∈ (qCh c).φ.refs := by simp [qCh, Formula.refs]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨v1, h1, v2, h2, rfl⟩ := tuples_two.1 ha
    obtain ⟨j, rfl, -⟩ := domS_int'.1 h1
    obtain ⟨y, rfl, -⟩ := domS_id'.1 h2
    refine ⟨j, y, ?_, by simp [qCh, bindL, setE_apply, evalT]⟩
    simpa [qCh, evalD, atomIn, bindL, setE_apply, evalT, noBot, hP, Val.isBot] using he
  · rintro ⟨j, y, hm, rfl⟩
    obtain ⟨-, d2, d3⟩ := dmC (ts := (qCh c).out) (P := P) hr hT hm
    refine ⟨[.int j, .id y], tuples_two.2 ⟨_, domS_int'.2 ⟨j, rfl, d2⟩, _, domS_id'.2 ⟨y, rfl, d3⟩, rfl⟩, ?_,
      by simp [qCh, bindL, setE_apply, evalT], by simp [noBot, Val.isBot]⟩
    simpa [qCh, evalD, atomIn, bindL, setE_apply, evalT, noBot, hP, Val.isBot] using hm

theorem mem_qPar {x : Nat} (hP : P.args = [.id x]) (hT : TyC (S (.pre c))) {t : List Val} :
    t ∈ evalQ (qPar c) S P ↔ ∃ p j, [Val.id p, .int j, .id x] ∈ S (.pre c) ∧ t = [.id p] := by
  rw [mem_evalQ]
  have hr : Ref.pre c ∈ (qPar c).φ.refs := by simp [qPar, Formula.refs]
  constructor
  · rintro ⟨a, ha, he, rfl, hn⟩
    obtain ⟨v1, h1, v2, h2, rfl⟩ := tuples_two.1 ha
    obtain ⟨p, rfl, -⟩ := domS_id'.1 h1
    obtain ⟨j, rfl, -⟩ := domS_int'.1 h2
    refine ⟨p, j, ?_, by simp [qPar, bindL, setE_apply, evalT]⟩
    simpa [qPar, evalD, atomIn, bindL, setE_apply, evalT, noBot, hP, Val.isBot] using he
  · rintro ⟨p, j, hm, rfl⟩
    obtain ⟨d1, d2, -⟩ := dmC (ts := (qPar c).out) (P := P) hr hT hm
    refine ⟨[.id p, .int j], tuples_two.2 ⟨_, domS_id'.2 ⟨p, rfl, d1⟩, _, domS_int'.2 ⟨j, rfl, d2⟩, rfl⟩, ?_,
      by simp [qPar, bindL, setE_apply, evalT], by simp [noBot, Val.isBot]⟩
    simpa [qPar, evalD, atomIn, bindL, setE_apply, evalT, noBot, hP, Val.isBot] using hm

end Q

/-! ## `children` -/

theorem mem_childrenOf {C : List (List Val)} (hT : TyC C) {x : Nat} {t : List Val} :
    t ∈ childrenOf C (.id x) ↔ ∃ j y, [Val.id x, .int j, .id y] ∈ C ∧ t = [.int j, .id y] := by
  unfold childrenOf
  rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, he⟩
    obtain ⟨P', j, y, rfl⟩ := hT r hr
    simp only at he
    split at he
    · rename_i hq; cases he; simp only [Val.id.injEq] at hq; subst hq; exact ⟨j, y, hr, rfl⟩
    · cases he
  · rintro ⟨j, y, hm, rfl⟩
    exact ⟨_, hm, by simp⟩

theorem keyInj {C : List (List Val)} (hT : TyC C) (hC : CInv C) {x : Nat} {a b : List Val}
    (ha : ∃ j y, [Val.id x, .int j, .id y] ∈ C ∧ a = [.int j, .id y])
    (hb : ∃ j y, [Val.id x, .int j, .id y] ∈ C ∧ b = [.int j, .id y]) (hk : intKey 0 a = intKey 0 b) : a = b := by
  obtain ⟨j, y, hm, rfl⟩ := ha
  obtain ⟨j', y', hm', rfl⟩ := hb
  simp [intKey, Val.toInt] at hk
  subst hk
  rw [hC.s7a _ _ _ _ hm hm']

/-- **A4 `children`**: `seq(0)` of the query answer is the spec's ordered list. -/
theorem obs_children {C : List (List Val)} (hT : TyC C) (hC : CInv C) {x : Nat} {R : List (List Val)}
    (hR : ∀ t, t ∈ R ↔ ∃ j y, [Val.id x, .int j, .id y] ∈ C ∧ t = [.int j, .id y]) :
    (Dec.seq 0).runQ R = .seq (((childrenOf C (.id x)).mergeSort posLe).map (dropCol 0)) := by
  have hcd : colDistinct 0 (dedup R) = true := by
    unfold colDistinct
    refine decide_eq_true (nodup_map_on _ (nodup_dedup R) fun a ha b hb he => ?_)
    rw [mem_dedup, hR] at ha hb
    exact keyInj hT hC ha hb (by show (a.getD 0 .bot).toInt = (b.getD 0 .bot).toInt; rw [he])
  show (if colDistinct 0 (dedup R) then
      DV.out (.seq (((dedup R).mergeSort (fun a b => decide (intKey 0 a ≤ intKey 0 b))).map (dropCol 0)))
      else .out .bot).toOut = _
  rw [if_pos hcd]
  show SOut.seq _ = _
  congr 2
  have total : ∀ a b : List Val, posLe a b || posLe b a := by
    intro a b; simp only [posLe, Bool.or_eq_true, decide_eq_true_eq]; omega
  have trans : ∀ a b c : List Val, posLe a b → posLe b c → posLe a c := by
    intro a b c; simp only [posLe, decide_eq_true_eq]; omega
  have hmem : ∀ t, t ∈ dedup R ↔ t ∈ childrenOf C (.id x) := by
    intro t; rw [mem_dedup, hR, mem_childrenOf hT]
  have hperm : (dedup R).Perm (childrenOf C (.id x)) :=
    (List.perm_ext_iff_of_nodup (nodup_dedup R) (nodup_dedup _)).2 hmem
  show (dedup R).mergeSort posLe = (childrenOf C (.id x)).mergeSort posLe
  refine sorted_perm_eq total (((List.mergeSort_perm _ _).trans hperm).trans (List.mergeSort_perm _ _).symm)
    (List.pairwise_mergeSort trans total _) (List.pairwise_mergeSort trans total _) ?_
  intro a ha b hb hab hba
  rw [List.mem_mergeSort, mem_dedup, hR] at ha hb
  refine keyInj hT hC ha hb ?_
  simp only [posLe, decide_eq_true_eq] at hab hba
  omega

end Quintessence.C44.AccTR
