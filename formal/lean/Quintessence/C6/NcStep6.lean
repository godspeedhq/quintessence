import Quintessence.C6.NcCong6

/-!
# C6-K3 (positive half), piece 2c: one honest `K_map` event on two `Map`-agreeing states

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3) FS-12.6, FS-12.9
(the coop event `coopStep6`, its charges `evCharges6`, `space_H`, `size(α)`), as in `Coop6.lean`.

For `K_map`'s coop data `KMapT6` on Core6, and **any** S-step `s` (not only `S_KV`'s): two Core6
states that satisfy `KF6` with one `T_KV` guard fact and agree on `Map`'s rows as sets

* `coopStep6_cong` — realise an induced step together or not at all, and their post-states agree
  on `Map` again;
* **`evCharges6_cong`** — get **equal** charges (`work_H`, `wbits_H`, `space_H`, `wit_H`, `obs_H`
  with the decoder charge, `‖in(ā)‖`), for every `u`;
* `spaceH6_cong`, `kvSize6_cong` — `space_H` and `size(α)` read only `Map`'s rows as a set;
* `coopStep6_steps` — a coop event is zero or one Core6 step.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq SELF cellsT cellsV mem_dedup)
open Quintessence.C5
open Quintessence.C5.Coop
open Quintessence.C5.KM (codePut5 codeRemove5 TKV5 gAbs5 argsPut argsRem)
open Quintessence.C45Cost (SStep SRun argVals zf0 witH)

/-! ## `K_map`'s coop data, field by field -/

section KT
variable (H : Str → Str) (m o1 o2 c : Nat)

theorem kT_tau (o : Nat) : (KMapT6 H m o1 o2 c).tau o = if o = 0 then some o1 else if o = 1 then some o2 else none := rfl
theorem kT_p : (KMapT6 H m o1 o2 c).p = 2 := rfl
theorem kT_inp (o : Nat) (a : List Val) : (KMapT6 H m o1 o2 c).inp o a = a.map AVal.atom := rfl
theorem kT_WK (σ : State Formula6 Query6) (o : Nat) (a : List Val) : (KMapT6 H m o1 o2 c).WK σ o a = [] := rfl
theorem kT_VK : (KMapT6 H m o1 o2 c).VK = [m] := rfl
theorem kT_aSize (σ : State Formula6 Query6) : (KMapT6 H m o1 o2 c).aSize σ = kvSize6 σ.F m := rfl
theorem kT_lab : (KMapT6 H m o1 o2 c).labelIn = kLab6 := rfl

theorem kT_obs {o : Nat} {q : Query6} {d : C43.P2.Dec} (h : (KMapT6 H m o1 o2 c).obsQ o = some (q, d)) :
    d = .proj 0 := by
  unfold KMapT6 upK6 KMapT5 upK C49.KMapTA at h
  simp only at h
  by_cases h2 : o = 2
  · simp [h2] at h; exact h.2.symm
  · by_cases h3 : o = 3
    · simp [h3] at h; exact h.2.symm
    · simp [h2, h3] at h

end KT

/-! ## Reading only `Map` -/

theorem spaceH6_cong (u m : Nat) {Fa Fb : List (Fact Formula6 Query6)} (hag : AgreeM m Fa Fb) :
    spaceH6 u [m] Fa = spaceH6 u [m] Fb := by
  unfold spaceH6
  apply sum_dedup_congr
  intro f
  cases f with
  | user h vs =>
    simp only [List.mem_filter, Fact.isUser, Fact.head, List.mem_singleton, Bool.true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨(hag _).1 h1, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨(hag _).2 h1, rfl⟩
  | _ => simp [Fact.isUser]

theorem kvSize6_cong {m : Nat} {Fa Fb : List (Fact Formula6 Query6)} (hag : AgreeM m Fa Fb) :
    kvSize6 Fa m = kvSize6 Fb m := by
  unfold kvSize6
  exact sum_dedup_congr _ (agree_rows hag)

theorem coopStep6_steps (H : Str → Str) (K : CoopT6) (σ : State Formula6 Query6) (s : SStep) :
    Steps (L6K H) σ (coopStep6 H K σ s).1 := by
  unfold coopStep6
  split
  · split
    · next σ' Z outs h => exact Steps.tail (Steps.refl _) (Step.inv _ _ _ _ _ _ _ h)
    · exact Steps.refl _
  · exact Steps.refl _

theorem invoke_mal6 {H : Str → Str} {σ : State Formula6 Query6} {p o : Nat} {args : List AVal}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {code : Code Formula6 Query6}
    (hop : findOp σ.F o = some code) (h : wellShaped code args w = false) :
    invoke (L6K H) σ p o args w zf = .malformed := by
  rw [invoke_core (L6K H) code p o args w zf σ hop, h]; rfl

/-! ## One event -/

section Event
variable (H : Str → Str) {m o1 o2 c : Nat} {Fa Fb : List (Fact Formula6 Query6)} {al bl : List Nat}
  (hKa : KF6 H m o1 o2 c Fa) (hKb : KF6 H m o1 o2 c Fb) (hag : AgreeM m Fa Fb) (s : SStep)
include hKa hKb hag

theorem coopStep6_cong :
    (coopStep6 H (KMapT6 H m o1 o2 c) ⟨Fa, al⟩ s).2 = (coopStep6 H (KMapT6 H m o1 o2 c) ⟨Fb, bl⟩ s).2 ∧
      AgreeM m (coopStep6 H (KMapT6 H m o1 o2 c) ⟨Fa, al⟩ s).1.F (coopStep6 H (KMapT6 H m o1 o2 c) ⟨Fb, bl⟩ s).1.F := by
  unfold coopStep6
  rw [kT_tau, kT_inp, kT_WK, kT_WK, kT_p]
  by_cases h0 : s.op = 0
  · simp only [h0, if_true]
    cases hw : wellShaped (codePut5 m) ((argVals s).map AVal.atom) []
    · rw [invoke_mal6 (σ := ⟨Fa, al⟩) hKa.op1 (by rw [wellShaped_put6]; exact hw),
        invoke_mal6 (σ := ⟨Fb, bl⟩) hKb.op1 (by rw [wellShaped_put6]; exact hw)]
      exact ⟨rfl, hag⟩
    · obtain ⟨⟨k, v, hkv⟩, -⟩ := KM.shape_put5 hw
      rw [hkv, invoke_put6 H 2 zf0 Fa hKa al k v, invoke_put6 H 2 zf0 Fb hKb bl k v]
      exact ⟨rfl, post_put_agree H hKa hKb hag 2 zf0 k v⟩
  · by_cases h1 : s.op = 1
    · simp only [h1, if_true, if_false, show (1 : Nat) ≠ 0 from by decide]
      cases hw : wellShaped (codeRemove5 m) ((argVals s).map AVal.atom) []
      · rw [invoke_mal6 (σ := ⟨Fa, al⟩) hKa.op2 (by rw [wellShaped_rem6]; exact hw),
          invoke_mal6 (σ := ⟨Fb, bl⟩) hKb.op2 (by rw [wellShaped_rem6]; exact hw)]
        exact ⟨rfl, hag⟩
      · obtain ⟨⟨k, hk⟩, -⟩ := KM.shape_remove5 hw
        rw [hk]
        by_cases hp : ∃ x, [.str k, x] ∈ rows Fa m
        · have hp' : ∃ x, [.str k, x] ∈ rows Fb m := by
            obtain ⟨x, hx⟩ := hp; exact ⟨x, (agree_rows hag _).1 hx⟩
          rw [invoke_remove_present6 H 2 zf0 Fa hKa al k hp, invoke_remove_present6 H 2 zf0 Fb hKb bl k hp']
          exact ⟨rfl, post_rem_agree H hKa hKb hag 2 zf0 k⟩
        · have hp' : ¬ ∃ x, [.str k, x] ∈ rows Fb m := by
            rintro ⟨x, hx⟩; exact hp ⟨x, (agree_rows hag _).2 hx⟩
          rw [invoke_remove_absent6 H 2 zf0 Fa hKa al k hp, invoke_remove_absent6 H 2 zf0 Fb hKb bl k hp']
          exact ⟨rfl, hag⟩
    · simp only [h0, h1, if_false]
      exact ⟨by first | rfl | trivial, hag⟩

variable (hca : Fa.count (gK m c) = 1) (hcb : Fb.count (gK m c) = 1)
include hca hcb

/-- **Equal charges** for one event of `K_map`'s coop data on two `Map`-agreeing states. -/
theorem evCharges6_cong (u : Nat) :
    evCharges6 H (KMapT6 H m o1 o2 c) u ⟨Fa, al⟩ s = evCharges6 H (KMapT6 H m o1 o2 c) u ⟨Fb, bl⟩ s := by
  have hsp : spaceH6 u (KMapT6 H m o1 o2 c).VK (coopStep6 H (KMapT6 H m o1 o2 c) ⟨Fa, al⟩ s).1.F =
      spaceH6 u (KMapT6 H m o1 o2 c).VK (coopStep6 H (KMapT6 H m o1 o2 c) ⟨Fb, bl⟩ s).1.F :=
    spaceH6_cong u m (coopStep6_cong H hKa hKb hag s).2
  unfold evCharges6
  rw [hsp]
  rw [kT_tau]
  by_cases h0 : s.op = 0
  · simp only [h0, if_true, kT_inp, kT_WK, kT_p]
    cases hw : wellShaped (codePut5 m) ((argVals s).map AVal.atom) []
    · have hwa : wellShaped (codePut6 H m) ((argVals s).map AVal.atom) [] = false := by rw [wellShaped_put6]; exact hw
      rw [workH6_malformed u H false ⟨Fa, al⟩ 2 o1 _ [] zf0 _ hKa.op1 hwa,
        workH6_malformed u H false ⟨Fb, bl⟩ 2 o1 _ [] zf0 _ hKb.op1 hwa]
      unfold wbitsH6
      rw [show (⟨Fa, al⟩ : State Formula6 Query6).F = Fa from rfl, show (⟨Fb, bl⟩ : State Formula6 Query6).F = Fb from rfl,
        hKa.op1, hKb.op1, invoke_mal6 (σ := ⟨Fa, al⟩) hKa.op1 hwa, invoke_mal6 (σ := ⟨Fb, bl⟩) hKb.op1 hwa]
    · obtain ⟨⟨k, v, hkv⟩, -⟩ := KM.shape_put5 hw
      rw [hkv]
      rw [workH6_ok u H false ⟨Fa, al⟩ 2 o1 _ [] zf0 _ hKa.op1 (invoke_put6 H 2 zf0 Fa hKa al k v),
        workH6_ok u H false ⟨Fb, bl⟩ 2 o1 _ [] zf0 _ hKb.op1 (invoke_put6 H 2 zf0 Fb hKb bl k v),
        workOk_put_cong H hKa hKb hca hcb hag u false 2 o1 zf0 k v]
      unfold wbitsH6
      rw [show (⟨Fa, al⟩ : State Formula6 Query6).F = Fa from rfl, show (⟨Fb, bl⟩ : State Formula6 Query6).F = Fb from rfl,
        hKa.op1, hKb.op1, invoke_put6 H 2 zf0 Fa hKa al k v, invoke_put6 H 2 zf0 Fb hKb bl k v]
      simp only
      unfold deltaOf6
      have hdm := dm_put_agree H hKa hKb hag 2 zf0 k v
      have hdp := dp_put_agree H hKa hKb hag 2 zf0 k v
      have hs1 : SetEq (dpOf (L6K H) (codePut6 H m) 2 (argsPut k v) [] zf0 Fa)
          (dpOf (L6K H) (codePut6 H m) 2 (argsPut k v) [] zf0 Fb) := hdp
      have hs2 : SetEq (dmOf (L6K H) (codePut6 H m) 2 (argsPut k v) [] zf0 Fa ++
          dpOf (L6K H) (codePut6 H m) 2 (argsPut k v) [] zf0 Fa)
          (dmOf (L6K H) (codePut6 H m) 2 (argsPut k v) [] zf0 Fb ++
          dpOf (L6K H) (codePut6 H m) 2 (argsPut k v) [] zf0 Fb) := fun f => by
        simp only [List.mem_append]; rw [hdm f, hdp f]
      rw [sum_dedup_congr (cellsF6 u) hs1, sum_dedup_congr (fun f => 2 ^ arityF6 f) hs2]
  · by_cases h1 : s.op = 1
    · simp only [h1, if_true, if_false, show (1 : Nat) ≠ 0 from by decide, kT_inp, kT_WK, kT_p]
      cases hw : wellShaped (codeRemove5 m) ((argVals s).map AVal.atom) []
      · have hwa : wellShaped (codeRemove6 H m) ((argVals s).map AVal.atom) [] = false := by
          rw [wellShaped_rem6]; exact hw
        rw [workH6_malformed u H false ⟨Fa, al⟩ 2 o2 _ [] zf0 _ hKa.op2 hwa,
          workH6_malformed u H false ⟨Fb, bl⟩ 2 o2 _ [] zf0 _ hKb.op2 hwa]
        unfold wbitsH6
        rw [show (⟨Fa, al⟩ : State Formula6 Query6).F = Fa from rfl, show (⟨Fb, bl⟩ : State Formula6 Query6).F = Fb from rfl,
          hKa.op2, hKb.op2, invoke_mal6 (σ := ⟨Fa, al⟩) hKa.op2 hwa, invoke_mal6 (σ := ⟨Fb, bl⟩) hKb.op2 hwa]
      · obtain ⟨⟨k, hk⟩, -⟩ := KM.shape_remove5 hw
        rw [hk]
        by_cases hp : ∃ x, [.str k, x] ∈ rows Fa m
        · have hp' : ∃ x, [.str k, x] ∈ rows Fb m := by
            obtain ⟨x, hx⟩ := hp; exact ⟨x, (agree_rows hag _).1 hx⟩
          rw [workH6_ok u H false ⟨Fa, al⟩ 2 o2 _ [] zf0 _ hKa.op2 (invoke_remove_present6 H 2 zf0 Fa hKa al k hp),
            workH6_ok u H false ⟨Fb, bl⟩ 2 o2 _ [] zf0 _ hKb.op2 (invoke_remove_present6 H 2 zf0 Fb hKb bl k hp'),
            workOk_rem_cong H hKa hKb hca hcb hag u false 2 o2 zf0 k]
          unfold wbitsH6
          rw [show (⟨Fa, al⟩ : State Formula6 Query6).F = Fa from rfl,
            show (⟨Fb, bl⟩ : State Formula6 Query6).F = Fb from rfl, hKa.op2, hKb.op2,
            invoke_remove_present6 H 2 zf0 Fa hKa al k hp, invoke_remove_present6 H 2 zf0 Fb hKb bl k hp']
          simp only
          unfold deltaOf6
          have hdm := dm_rem_agree H hKa hKb hag 2 zf0 k
          have hs2 : SetEq (dmOf (L6K H) (codeRemove6 H m) 2 (argsRem k) [] zf0 Fa ++ [])
              (dmOf (L6K H) (codeRemove6 H m) 2 (argsRem k) [] zf0 Fb ++ []) := fun f => by
            simp only [List.append_nil]; exact hdm f
          rw [dp_rem6 H 2 zf0 hKa.typed k, dp_rem6 H 2 zf0 hKb.typed k,
            sum_dedup_congr (fun f => 2 ^ arityF6 f) hs2]
        · have hp' : ¬ ∃ x, [.str k, x] ∈ rows Fb m := by
            rintro ⟨x, hx⟩; exact hp ⟨x, (agree_rows hag _).2 hx⟩
          have hwa : wellShaped (codeRemove6 H m) (argsRem k) [] = true := by
            rw [wellShaped_rem6, ← hk]; exact hw
          have htb : ∀ F : List (Fact Formula6 Query6), tooBig (codeRemove6 H m) F (argsRem k) [] = false := by
            intro F; simp [tooBig, codeRemove6, codeRemove5, Mor.codeUp, wCells, dedup]
          have hall : ∀ al : List Nat, (argIdents (argsRem k) []).all (fun i => decide (i ∈ al)) = true := by
            intro al; simp [argIdents, argsRem, AVal.idents, C43.Val.ident?]
          rw [workH6_fail u H false ⟨Fa, al⟩ 2 o2 _ [] zf0 _ hKa.op2 hwa (htb Fa) (hall al)
              (firstFail_rem_absent6 H 2 Fa hKa.typed k hp),
            workH6_fail u H false ⟨Fb, bl⟩ 2 o2 _ [] zf0 _ hKb.op2 hwa (htb Fb) (hall bl)
              (firstFail_rem_absent6 H 2 Fb hKb.typed k hp'),
            w5_rem6, w5_rem6, costU6_congr u H _ (fun r _ => progS_agree hag r)
              (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)]
          unfold wbitsH6
          rw [show (⟨Fa, al⟩ : State Formula6 Query6).F = Fa from rfl,
            show (⟨Fb, bl⟩ : State Formula6 Query6).F = Fb from rfl, hKa.op2, hKb.op2,
            invoke_remove_absent6 H 2 zf0 Fa hKa al k hp, invoke_remove_absent6 H 2 zf0 Fb hKb bl k hp']
    · simp only [h0, h1, if_false]
      cases hq : (KMapT6 H m o1 o2 c).obsQ s.op with
      | none => rfl
      | some qd =>
        obtain ⟨q, d⟩ := qd
        have hd := kT_obs H m o1 o2 c hq
        subst hd
        simp only [kT_VK, kT_inp]
        unfold obsH6
        rw [costQU6_congr u H q (fun r _ => progS_agree hag r)
          (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl)]
        simp only [C43.P2.Dec.charge, C43.P2.cellsR]
        rw [show (L6K H).evalQ = evalQ6 H from rfl, sum_dedup_congr (cellsT u) (evalQ6_congr H q (fun r _ => progS_agree hag r)
          (C5.PRelS.ofSetArgs (fun _ => rfl) (fun _ => SetEq.refl _) rfl rfl rfl rfl))]

end Event

end Quintessence.C6.Coop
