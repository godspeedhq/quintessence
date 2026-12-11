import Quintessence.C45.Checks
import Quintessence.C43.EquivMint
import Quintessence.C43.Phase2.FrozenLit

/-!
# MC-T28 on Model-C4.5: released responses (F-014)

Status: **Machine-checked** except the meta half of (b) (OPEN, as C-4.5 says: it
waits on `resolveR_slot_alpha`).

* `invoke_zf_congr`: an invocation depends on the allocator choice only through
  its values on the mint requests.
* `invoke_label_generic` (genericity): every Ident of an invocation response lies
  in `Gen ∪ Alloc ∪ live(F) ∪ lits(κ) ∪ zs`, in **every** state. Route: if `x` is
  outside that set, swap it with a fresh `y`; MC-T2b(a) (`mintRenaming`) and
  `invoke_zf_congr` give `r ≈ ren (x y) r`, so `y` would occur in `r` too.
* **MC-T28(a) `resp_idents_alloc`** (invocations and meta-commits, reachable σ):
  every Ident of a failure response is in `Alloc_σ`; of an `ok` response, in
  `Alloc_σ′`.
* **MC-T28(b) `fail_label_choice_indep`** (invocations): for every state with
  `Gen ⊆ Alloc`, two admissible choices give `ResEquiv` failure labels.
* **Observer clause of MC-T28(a): false as stated** (`Cex.observer_const_not_alloc`):
  a query may name an Ident constant not in `Alloc`. Minimal repair: add the
  premise `idents(Q) ⊆ Alloc_σ` (the repaired clause is OPEN here; route as for
  `invoke_label_generic`, through `evalQ_ren`).
* (c) audit `resp-no-alloc`: `MResp` and `Resp` have no field of type `St` and no
  `alloc` list (inspection of `C45/Model.lean`; `Resp.idents`, `MResp.idents`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Quintessence.C45

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2

/-! ## Small lemmas -/

theorem le_foldr_max : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.foldr max 0
  | [], _, h => by cases h
  | b :: l, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max l a h) (Nat.le_max_right _ _)

theorem exists_fresh (l : List Nat) : ∃ y, y ∉ l :=
  ⟨l.foldr max 0 + 1, fun h => by have := le_foldr_max l _ h; omega⟩

theorem mem_valIds {x : Nat} {vs : List Val} : x ∈ valIds vs ↔ Val.id x ∈ vs := by
  unfold valIds
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a <;> simp [Val.ident?] at he
    subst he; exact ha
  · intro h; exact ⟨_, h, rfl⟩

theorem valIds_ren {ζ : Nat → Nat} {x : Nat} {vs : List Val} (h : x ∈ valIds vs) :
    ζ x ∈ valIds (vs.map (Val.ren ζ)) :=
  mem_valIds.2 (List.mem_map.2 ⟨_, mem_valIds.1 h, rfl⟩)

theorem lrel_seteq_mem {l : List (List (List Val))} {g : List (List Val) → List (List Val)} :
    LRel SetEq l (l.map g) → ∀ R ∈ l, SetEq R (g R) := by
  induction l with
  | nil => intro _ R h; cases h
  | cons a l ih =>
    intro h R hR
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.1 hR with rfl | hR
      · exact h1
      · exact ih h2 R hR

theorem head_mem_idents (f : FactL) : f.head ∈ Fact.idents L0 f := by
  cases f <;> simp [Fact.head, Fact.idents]

theorem op_idents_live {F : List FactL} {o : Nat} {code : Code Formula Query} (h : findOp F o = some code) :
    o ∈ live L0 F ∧ ∀ x ∈ code.W, x ∈ live L0 F := by
  obtain ⟨q, hq⟩ := findOp_mem h
  refine ⟨List.mem_flatMap.2 ⟨_, hq, by simp [Fact.idents]⟩, fun x hx => ?_⟩
  exact List.mem_flatMap.2 ⟨_, hq, by simp [Fact.idents, Code.idents, hx]⟩

/-! ## Choice congruence -/

theorem zsOf_eq (code : Code Formula Query) (p : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (F : List FactL) : zsOf code p args w zf F = (Tof code p args w F).map zf := by
  simp [zsOf, Zof]

/-- **`invoke_zf_congr`**: the result depends on the choice only on the requests. -/
theorem invoke_zf_congr {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf zf' : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    (h : ∀ e ∈ Tof code p args w σ.F, zf e = zf' e) :
    invoke L0 σ p o args w zf = invoke L0 σ p o args w zf' := by
  have hZ : Zof code p args w zf σ.F = Zof code p args w zf' σ.F := by
    unfold Zof; exact List.map_congr_left (fun e he => by rw [h e he])
  have hzs : zsOf code p args w zf σ.F = zsOf code p args w zf' σ.F := by unfold zsOf; rw [hZ]
  have hP1 : P1of code p args w zf σ.F = P1of code p args w zf' σ.F := by unfold P1of; rw [hZ]
  have hdel : delOf code p args w zf σ.F = delOf code p args w zf' σ.F := by unfold delOf; rw [hP1]
  have hins : insOf code p args w zf σ.F = insOf code p args w zf' σ.F := by unfold insOf; rw [hP1]
  have hFp : FpOf code p args w zf σ.F = FpOf code p args w zf' σ.F := by unfold FpOf; rw [hdel, hins]
  have hdm : dmOf code p args w zf σ.F = dmOf code p args w zf' σ.F := by unfold dmOf; rw [hFp]
  have hdp : dpOf code p args w zf σ.F = dpOf code p args w zf' σ.F := by unfold dpOf; rw [hFp]
  have hH : HOf code p o args w zf σ.F = HOf code p o args w zf' σ.F := by unfold HOf; rw [hdm, hdp]
  have hI : IOf code p args w zf σ.F = IOf code p args w zf' σ.F := by unfold IOf; rw [hdp, hzs]
  have hB : BOf code p o args w zf σ.F = BOf code p o args w zf' σ.F := by unfold BOf; rw [hFp, hdm, hdp]
  have hV : VOf code p o args w zf σ.F = VOf code p o args w zf' σ.F := by unfold VOf; rw [hFp, hdm, hdp]
  have ho : outsOf code p args w zf σ.F = outsOf code p args w zf' σ.F := by unfold outsOf; rw [hFp, hP1]
  rw [invoke_core code p o args w zf σ hop, invoke_core code p o args w zf' σ hop, hzs, hH, hI, hB, hV, hFp,
    hZ, ho]

/-! ## Shapes of `core9` results -/

section Core9
variable {wsh tb allA : Bool} {ff : Option Str} {fr : Bool} {H I B V : List Nat} {F' : List FactL}
  {al : List Nat} {Z : List (Nat × List Val × Nat)} {o : List (List (List Val))}

theorem core9_allA (h : (respOfI (core9 wsh tb allA ff fr H I B V F' al Z o)).idents ≠ []) : allA = true := by
  cases allA
  · exfalso; apply h; unfold core9; cases wsh <;> cases tb <;> rfl
  · rfl

theorem core9_sealed {H' : List Nat} (h : core9 wsh tb allA ff fr H I B V F' al Z o = .sealed H') : H' = H := by
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem core9_dead {I' : List Nat} (h : core9 wsh tb allA ff fr H I B V F' al Z o = .dead I') : I' = I := by
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem core9_veto {B' V' : List Nat} (h : core9 wsh tb allA ff fr H I B V F' al Z o = .veto B' V') :
    B' = B ∧ V' = V := by
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, rfl⟩) | cases h

theorem core9_ok {σ' : St} {Z' : List (Nat × List Val × Nat)} {o' : List (List (List Val))}
    (h : core9 wsh tb allA ff fr H I B V F' al Z o = .ok σ' Z' o') : σ'.alloc = al ∧ Z' = Z ∧ o' = o := by
  unfold core9 at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨rfl, rfl, rfl⟩) | cases h

end Core9

/-! ## Direct bounds for `sealed` and `veto` -/

theorem HOf_live {σ : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} (hop : findOp σ.F o = some code) :
    ∀ x ∈ HOf code p o args w zf σ.F, x ∈ live L0 σ.F := by
  intro x hx
  unfold HOf at hx
  obtain ⟨hx, _⟩ := List.mem_filter.1 (mem_dedup.1 hx)
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_append.1 hf with hf | hf
  · exact List.mem_flatMap.2 ⟨f, (List.mem_filter.1 hf).1, head_mem_idents f⟩
  · obtain ⟨hf1, hf2⟩ := List.mem_filter.1 hf
    unfold FpOf at hf1
    rcases mem_applyΔ.1 hf1 with ⟨h1, _⟩ | h1
    · exact absurd h1 (by simpa using hf2)
    · unfold insOf at h1
      obtain ⟨e, _, hw, _, vs, _, rfl⟩ := mem_deltaFacts.1 h1
      exact (op_idents_live hop).2 _ hw

theorem veto_live {F F' dm dp : List FactL} {p o c : Nat}
    (h : c ∈ vetoB L0 F F' dm dp p o ∨ c ∈ vetoV L0 F F' dm dp p o) : c ∈ live L0 F := by
  obtain ⟨q, g, κ, hm⟩ : ∃ q g κ, Fact.guard c q g κ ∈ F := by
    rcases h with h | h
    · exact vetoB_sub h
    · exact vetoV_sub h
  exact List.mem_flatMap.2 ⟨_, hm, by simp [Fact.idents]⟩

theorem IOf_not_zs {σ : St} {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query} :
    ∀ x ∈ IOf code p args w zf σ.F, x ∉ zsOf code p args w zf σ.F := by
  intro x hx
  unfold IOf at hx
  have := (List.mem_filter.1 (mem_dedup.1 hx)).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-! ## Genericity -/

/-- **`invoke_label_generic`.** In **every** state, every Ident of an invocation
response is in `Gen ∪ Alloc ∪ live(F) ∪ lits(κ) ∪ zs`. -/
theorem invoke_label_generic (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (code : Code Formula Query) (hop : findOp σ.F o = some code) :
    ∀ x ∈ (respOfI (invoke L0 σ p o args w zf)).idents,
      x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w ++ zsOf code p args w zf σ.F := by
  intro x hx
  refine Classical.byContradiction (fun hxA => ?_)
  generalize hr : invoke L0 σ p o args w zf = r at hx
  generalize hA : genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w ++ zsOf code p args w zf σ.F = A at hxA
  obtain ⟨y, hy⟩ := exists_fresh (A ++ (respOfI r).idents ++ [x])
  have hyA : y ∉ A := fun h => hy (List.mem_append_left _ (List.mem_append_left _ h))
  have hyr : y ∉ (respOfI r).idents := fun h => hy (List.mem_append_left _ (List.mem_append_right _ h))
  have hyx : y ≠ x := fun h => hy (List.mem_append_right _ (by simp [h]))
  have hxg : x ∉ genesisIds := fun h => hxA (by rw [← hA]; simp [h])
  have hyg : y ∉ genesisIds := fun h => hyA (by rw [← hA]; simp [h])
  have hfixA : ∀ i ∈ A, swapF x y i = i := by
    intro i hi
    have h1 : i ≠ x := fun e => hxA (e ▸ hi)
    have h2 : i ≠ y := fun e => hyA (e ▸ hi)
    simp [swapF, h1, h2]
  have hfix : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, swapF x y i = i := by
    intro i hi; apply hfixA; rw [← hA]; simp only [List.mem_append] at hi ⊢
    rcases hi with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
  have hm := mintRenaming (swapF x y) (swapF_perm hxg hyg) σ p o args w zf (fun e => swapF x y (zf e))
    hfix (fun e => rfl)
  have hc : invoke L0 σ p o args w (fun e => swapF x y (zf e)) = r := by
    rw [← hr]; refine invoke_zf_congr hop (fun e he => ?_)
    apply hfixA
    rw [← hA]
    refine List.mem_append_right _ ?_
    rw [zsOf_eq]; exact List.mem_map.2 ⟨e, he, rfl⟩
  rw [hc, hr] at hm
  simp only [Res.ren, ResEquiv] at hm
  have hxy : swapF x y x = y := by simp [swapF]
  apply hyr
  cases r with
  | ok σ' Z outs =>
    obtain ⟨_, _, hZ, ho⟩ := hm
    simp only [respOfI, Resp.idents, List.mem_append, List.mem_flatMap] at hx ⊢
    rcases hx with ⟨e, he, hxe⟩ | ⟨R, hR, vs, hvs, hxv⟩
    · have he' := (hZ _).2 (List.mem_map.2 ⟨e, he, rfl⟩)
      refine Or.inl ⟨_, he', ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hxe ⊢
      rcases hxe with h | h
      · have := valIds_ren (ζ := swapF x y) h; rw [hxy] at this; exact Or.inl this
      · exact Or.inr (by rw [← h, hxy])
    · have hR' := (lrel_seteq_mem ho R hR _).2 (List.mem_map.2 ⟨vs, hvs, rfl⟩)
      have := valIds_ren (ζ := swapF x y) hxv; rw [hxy] at this
      exact Or.inr ⟨R, hR, _, hR', this⟩
  | sealed H =>
    simp only [respOfI, Resp.idents] at hx ⊢
    exact (hm _).2 (List.mem_map.2 ⟨x, hx, hxy⟩)
  | dead I =>
    simp only [respOfI, Resp.idents] at hx ⊢
    exact (hm _).2 (List.mem_map.2 ⟨x, hx, hxy⟩)
  | veto B V =>
    obtain ⟨hB, hV⟩ := hm
    simp only [respOfI, Resp.idents, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact Or.inl ((hB _).2 (List.mem_map.2 ⟨x, h, hxy⟩))
    · exact Or.inr ((hV _).2 (List.mem_map.2 ⟨x, h, hxy⟩))
  | _ => simp [respOfI, Resp.idents] at hx

/-- Failure labels in every state: Idents in `Gen ∪ Alloc ∪ live(F) ∪ lits(κ)`
(no minted Ident: `dead` excludes `zs`; `sealed`/`veto` lie in `live(F)`). -/
theorem invoke_fail_label_bound (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) (hf : (respOfI (invoke L0 σ p o args w zf)).isFail = true) :
    ∀ x ∈ (respOfI (invoke L0 σ p o args w zf)).idents,
      x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w := by
  intro x hx
  cases hop : findOp σ.F o with
  | none =>
    have : invoke L0 σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    rw [this] at hx; simp [respOfI, Resp.idents] at hx
  | some code =>
    have hg := invoke_label_generic σ p o args w zf code hop x hx
    have hcore := invoke_core code p o args w zf σ hop
    cases hr : invoke L0 σ p o args w zf with
    | ok => rw [hr] at hf; simp [respOfI, Resp.isFail] at hf
    | sealed H =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      rw [core9_sealed hcore.symm] at hx
      simp only [List.mem_append]; exact Or.inl (Or.inr (HOf_live hop x hx))
    | veto B V =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      obtain ⟨rfl, rfl⟩ := core9_veto hcore.symm
      simp only [List.mem_append]
      exact Or.inl (Or.inr (veto_live (List.mem_append.1 hx)))
    | dead I =>
      rw [hr] at hx hcore; simp only [respOfI, Resp.idents] at hx
      have hI := core9_dead hcore.symm
      have hz := IOf_not_zs (σ := σ) x (hI ▸ hx)
      rcases List.mem_append.1 hg with h | h
      · exact h
      · exact absurd h hz
    | _ => rw [hr] at hx; simp [respOfI, Resp.idents] at hx

/-! ## MC-T28(a) -/

/-- **MC-T28(a), invocations (`resp_idents_alloc`).** For every reachable σ and every
choice: every Ident of a failure response is in `Alloc_σ`; every Ident of an `ok`
response is in `Alloc_σ′`. -/
theorem resp_idents_alloc {σ : St} (hR : Reachable σ) (p o : Nat) (args : List Val)
    (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    (∀ x ∈ (respOfI (invoke L0 σ p o args w zf)).idents,
      (respOfI (invoke L0 σ p o args w zf)).isFail = true → x ∈ σ.alloc) ∧
    (∀ σ' Z outs, invoke L0 σ p o args w zf = .ok σ' Z outs →
      ∀ x ∈ (respOfI (invoke L0 σ p o args w zf)).idents, x ∈ σ'.alloc) := by
  have hG := good_of_reach hR
  cases hop : findOp σ.F o with
  | none =>
    have : invoke L0 σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    rw [this]; exact ⟨fun x hx => by simp [respOfI, Resp.idents] at hx, fun _ _ _ h => by cases h⟩
  | some code =>
    have hcore := invoke_core code p o args w zf σ hop
    -- the base set lies in Alloc once the forged check has passed
    have hbase : ∀ x ∈ (respOfI (invoke L0 σ p o args w zf)).idents,
        x ∈ genesisIds ++ σ.alloc ++ live L0 σ.F ++ litsI o args w → x ∈ σ.alloc := by
      intro x hx hxA
      have hall : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true := by
        rw [hcore] at hx; exact core9_allA (List.ne_nil_of_mem hx)
      simp only [List.mem_append] at hxA
      rcases hxA with ((h | h) | h) | h
      · exact hG.gen x h
      · exact h
      · exact inv_id hR x h
      · rcases List.mem_cons.1 h with rfl | h
        · exact inv_id hR _ (op_idents_live hop).1
        · simpa using List.all_eq_true.1 hall x h
    refine ⟨fun x hx hf => hbase x hx (invoke_fail_label_bound σ p o args w zf hf x hx), ?_⟩
    intro σ' Z outs hok x hx
    have hg := invoke_label_generic σ p o args w zf code hop x hx
    have hal := (core9_ok (hok ▸ hcore).symm).1
    rw [hal]
    rcases List.mem_append.1 hg with h | h
    · exact List.mem_append_left _ (hbase x hx h)
    · exact List.mem_append_right _ h

/-- **MC-T28(a), meta-commits.** The only response carrying Idents is `ok(M)`, and
`M ⊆ Alloc_σ′`; failure labels carry none. Every state. -/
theorem resp_idents_alloc_meta (σ : St) (p : Nat) (ops : List MetaOpR) (M : List Nat) :
    (∀ x ∈ (respOf (metaCommitR5 σ p ops M)).idents, (respOf (metaCommitR5 σ p ops M)).isFail = true → False) ∧
    (∀ σ' M', metaCommitR5 σ p ops M = .ok σ' M' →
      ∀ x ∈ (respOf (metaCommitR5 σ p ops M)).idents, x ∈ σ'.alloc) := by
  refine ⟨fun x hx hf => ?_, fun σ' M' h x hx => ?_⟩
  · cases hr : metaCommitR5 σ p ops M <;> rw [hr] at hx hf <;> simp [respOf, MResp.idents, MResp.isFail] at hx hf
  · rw [h] at hx
    exact ((minted_once_meta h).2 x hx).2

/-! ## MC-T28(b), invocations -/

/-- Product of transpositions `(a₁ b₁)…(a_n b_n)`. -/
def permOf : List Nat → List Nat → Nat → Nat
  | a :: as, b :: bs => fun i => swapF a b (permOf as bs i)
  | _, _ => id

theorem permOf_fix : ∀ (as bs : List Nat) (i : Nat), i ∉ as → i ∉ bs → permOf as bs i = i
  | a :: as, b :: bs, i, h1, h2 => by
    have ha : i ≠ a := fun e => h1 (e ▸ List.mem_cons_self)
    have hb : i ≠ b := fun e => h2 (e ▸ List.mem_cons_self)
    simp only [permOf]
    rw [permOf_fix as bs i (fun h => h1 (List.mem_cons_of_mem _ h)) (fun h => h2 (List.mem_cons_of_mem _ h))]
    simp [swapF, ha, hb]
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl

theorem permFixGen_comp {f g : Nat → Nat} (hf : PermFixGen f) (hg : PermFixGen g) : PermFixGen (f ∘ g) := by
  refine ⟨fun a b h => hg.1 _ _ (hf.1 _ _ h), fun b => ?_, fun i hi => ?_⟩
  · obtain ⟨c, hc⟩ := hf.2.1 b; obtain ⟨a, ha⟩ := hg.2.1 c; exact ⟨a, by simp [ha, hc]⟩
  · simp [hg.2.2 i hi, hf.2.2 i hi]

theorem permOf_perm : ∀ (as bs : List Nat), (∀ a ∈ as, a ∉ genesisIds) → (∀ b ∈ bs, b ∉ genesisIds) →
    PermFixGen (permOf as bs)
  | a :: as, b :: bs, h1, h2 => by
    have := permFixGen_comp (swapF_perm (h1 a List.mem_cons_self) (h2 b List.mem_cons_self))
      (permOf_perm as bs (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx)))
    exact this
  | [], _, _, _ => ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩, fun _ _ => rfl⟩
  | _ :: _, [], _, _ => ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩, fun _ _ => rfl⟩

theorem permOf_map {E : Type} : ∀ (T : List E) (f g : E → Nat), (T.map f).Nodup → (T.map g).Nodup →
    (∀ e ∈ T, ∀ e' ∈ T, f e ≠ g e') → ∀ e ∈ T, permOf (T.map f) (T.map g) (f e) = g e
  | [], _, _, _, _, _, e, he => by cases he
  | e0 :: T, f, g, hf, hg, hd, e, he => by
    simp only [List.map_cons, permOf]
    have hf0 : f e0 ∉ T.map f := (List.nodup_cons.1 hf).1
    have hg0 : g e0 ∉ T.map g := (List.nodup_cons.1 hg).1
    rcases List.mem_cons.1 he with rfl | he
    · rw [permOf_fix _ _ _ hf0 (fun h => by
        obtain ⟨e', he', hee⟩ := List.mem_map.1 h
        exact hd e List.mem_cons_self e' (List.mem_cons_of_mem _ he') hee.symm)]
      simp [swapF]
    · rw [permOf_map T f g (List.nodup_cons.1 hf).2 (List.nodup_cons.1 hg).2
        (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) e he]
      have h1 : g e ≠ f e0 := fun h => hd e0 List.mem_cons_self e (List.mem_cons_of_mem _ he) h.symm
      have h2 : g e ≠ g e0 := fun h => hg0 (h ▸ List.mem_map.2 ⟨e, he, rfl⟩)
      simp [swapF, h1, h2]

/-- A permutation fixing every Ident of a failure label leaves it unchanged. -/
theorem ren_fail_fix {ζ : Nat → Nat} {r : Res Formula Query} (hf : (respOfI r).isFail = true)
    (hfix : ∀ x ∈ (respOfI r).idents, ζ x = x) : Res.ren ζ r = r := by
  cases r with
  | ok => simp [respOfI, Resp.isFail] at hf
  | sealed H =>
    simp only [Res.ren]; congr 1
    exact (List.map_congr_left (fun x hx => hfix x hx)).trans (List.map_id _)
  | dead I =>
    simp only [Res.ren]; congr 1
    exact (List.map_congr_left (fun x hx => hfix x hx)).trans (List.map_id _)
  | veto B V =>
    simp only [Res.ren]; congr 1
    · exact (List.map_congr_left (fun x hx => hfix x (List.mem_append_left _ hx))).trans (List.map_id _)
    · exact (List.map_congr_left (fun x hx => hfix x (List.mem_append_right _ hx))).trans (List.map_id _)
  | _ => rfl

/-- `ResEquiv` with a failure on one side forces the same constructor. -/
theorem resEquiv_fail {r1 r2 : Res Formula Query} (h : ResEquiv r1 r2) (hf : (respOfI r2).isFail = true) :
    (respOfI r1).isFail = true := by
  cases r1 <;> cases r2 <;> simp_all [ResEquiv, respOfI, Resp.isFail]

theorem resEquiv_fail' {r1 r2 : Res Formula Query} (h : ResEquiv r1 r2) (hf : (respOfI r1).isFail = true) :
    (respOfI r2).isFail = true := by
  cases r1 <;> cases r2 <;> simp_all [ResEquiv, respOfI, Resp.isFail]

theorem ren_isFail {ζ : Nat → Nat} {r : Res Formula Query} :
    (respOfI (Res.ren ζ r)).isFail = (respOfI r).isFail := by
  cases r <;> rfl

theorem resEquiv_fail_symm {r1 r2 : Res Formula Query} (h : ResEquiv r1 r2) (hf : (respOfI r1).isFail = true) :
    ResEquiv r2 r1 := by
  cases r1 <;> cases r2 <;> simp_all [ResEquiv, respOfI, Resp.isFail] <;>
    first | exact SetEq.symm h | exact ⟨h.1.symm, h.2.symm⟩ | trivial

theorem resEquiv_fail_trans {r1 r2 r3 : Res Formula Query} (h1 : ResEquiv r1 r2) (h2 : ResEquiv r2 r3)
    (hf : (respOfI r2).isFail = true) : ResEquiv r1 r3 := by
  cases r2 <;> simp [respOfI, Resp.isFail] at hf <;> cases r1 <;> simp [ResEquiv] at h1 <;>
    cases r3 <;> simp [ResEquiv] at h2 ⊢ <;>
    first | exact h1.trans h2 | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩ | exact h1.trans h2 | skip

/-- The choice is admissible (FS-0) for an invocation. -/
def AdmChoice (σ : St) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) : Prop :=
  ∀ code, findOp σ.F o = some code → admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) = true

/-- Relabel an admissible choice onto the canonical fresh choice `g`. -/
theorem relabel {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {code : Code Formula Query} (hop : findOp σ.F o = some code)
    {zf g : Nat × List Val → Nat} (hadm : admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) = true)
    (hgN : ((Tof code p args w σ.F).map g).Nodup)
    (hgA : ∀ e ∈ Tof code p args w σ.F, g e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w)
    (hgz : ∀ e ∈ Tof code p args w σ.F, ∀ e' ∈ Tof code p args w σ.F, zf e ≠ g e')
    (hf : (respOfI (invoke L0 σ p o args w zf)).isFail = true) :
    ResEquiv (invoke L0 σ p o args w g) (invoke L0 σ p o args w zf) := by
  let T := Tof code p args w σ.F
  obtain ⟨hN, hA⟩ := admissible_iff.1 hadm
  rw [zsOf_eq] at hN hA
  have hzA : ∀ e ∈ T, zf e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w := by
    intro e he h
    obtain ⟨h1, h2, h3⟩ := hA _ (List.mem_map.2 ⟨e, he, rfl⟩)
    simp only [List.mem_append] at h
    rcases h with (h | h) | h <;> contradiction
  let ζ := permOf (T.map zf) (T.map g)
  have hP : PermFixGen ζ := permOf_perm _ _
    (fun a ha h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact hzA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
    (fun b hb h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      exact hgA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
  have hfixA : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i := by
    intro i hi
    refine permOf_fix _ _ _ (fun h => ?_) (fun h => ?_)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hzA e he hi
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hgA e he hi
  have hm := mintRenaming ζ hP σ p o args w zf (fun e => ζ (zf e)) hfixA (fun _ => rfl)
  have hc : invoke L0 σ p o args w (fun e => ζ (zf e)) = invoke L0 σ p o args w g :=
    invoke_zf_congr hop (fun e he => permOf_map T zf g hN hgN hgz e he)
  rw [hc, ren_fail_fix hf (fun x hx => hfixA x ?_)] at hm
  · exact hm
  · have := invoke_fail_label_bound σ p o args w zf hf x hx
    simp only [List.mem_append] at this ⊢
    rcases this with ((h | h) | h) | h
    · exact Or.inl (Or.inl (hGA _ h))
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- **MC-T28(b), invocations (`fail_label_choice_indep`).** For every state with
`Gen ⊆ Alloc` (every reachable state), every invocation and two admissible
choices: if the result with the first is a failure, the result with the second is
the same failure, with set-equal payload (`ResEquiv`). -/
theorem fail_label_choice_indep {σ : St} (hGA : ∀ i ∈ genesisIds, i ∈ σ.alloc) (p o : Nat)
    (args : List Val) (w : List (Nat × List Val)) {zf zf' : Nat × List Val → Nat}
    (h1 : AdmChoice σ p o args w zf) (h2 : AdmChoice σ p o args w zf')
    (hf : (respOfI (invoke L0 σ p o args w zf)).isFail = true) :
    ResEquiv (invoke L0 σ p o args w zf') (invoke L0 σ p o args w zf) := by
  cases hop : findOp σ.F o with
  | none =>
    have e1 : invoke L0 σ p o args w zf = .unknown := by unfold invoke; rw [hop]
    have e2 : invoke L0 σ p o args w zf' = .unknown := by unfold invoke; rw [hop]
    rw [e1, e2]; trivial
  | some code =>
    let T := Tof code p args w σ.F
    have hT : T.Nodup := by
      have := (admissible_iff.1 (h1 code hop)).1
      rw [zsOf_eq] at this
      exact (List.pairwise_map.1 this).imp (fun h e => h (by rw [e]))
    let B := σ.alloc ++ live L0 σ.F ++ litsI o args w ++ T.map zf ++ T.map zf'
    let N0 := B.foldr max 0 + 1
    have hB : ∀ a ∈ B, a < N0 := fun a ha => by
      have := le_foldr_max B a ha; simp only [N0]; omega
    let g : Nat × List Val → Nat := fun e => N0 + T.idxOf e
    have hgN : (T.map g).Nodup := nodup_map_idxOf N0 hT
    have hgB : ∀ e ∈ T, g e ∉ B := fun e _ h => by have := hB _ h; simp only [g] at this; omega
    have hgA : ∀ e ∈ T, g e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w :=
      fun e he h => hgB e he (List.mem_append_left _ (List.mem_append_left _ h))
    have hgz : ∀ (z : Nat × List Val → Nat), (∀ e ∈ T, z e ∈ B) → ∀ e ∈ T, ∀ e' ∈ T, z e ≠ g e' :=
      fun z hz e he e' he' h => hgB e' he' (h ▸ hz e he)
    have r1 := relabel hGA hop (h1 code hop) hgN hgA
      (hgz zf (fun e he => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)))) hf
    have hf' : (respOfI (invoke L0 σ p o args w zf')).isFail = true := by
      -- invoke g is a failure; relabelling zf' onto g gives a renamed copy
      have hfg := resEquiv_fail r1 hf
      let ζ := permOf (T.map zf') (T.map g)
      refine Classical.byContradiction (fun hn => ?_)
      have hok : (respOfI (invoke L0 σ p o args w zf')).isFail = false := by simpa using hn
      obtain ⟨hN', hA'⟩ := admissible_iff.1 (h2 code hop)
      rw [zsOf_eq] at hN' hA'
      have hzA : ∀ e ∈ T, zf' e ∉ σ.alloc ++ live L0 σ.F ++ litsI o args w := by
        intro e he h
        obtain ⟨a1, a2, a3⟩ := hA' _ (List.mem_map.2 ⟨e, he, rfl⟩)
        simp only [List.mem_append] at h
        rcases h with (h | h) | h <;> contradiction
      have hP : PermFixGen ζ := permOf_perm _ _
        (fun a ha h => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
          exact hzA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
        (fun b hb h => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
          exact hgA e he (List.mem_append_left _ (List.mem_append_left _ (hGA _ h))))
      have hfixA : ∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i := by
        intro i hi
        refine permOf_fix _ _ _ (fun h => ?_) (fun h => ?_)
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hzA e he hi
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hgA e he hi
      have hm := mintRenaming ζ hP σ p o args w zf' (fun e => ζ (zf' e)) hfixA (fun _ => rfl)
      rw [invoke_zf_congr hop (fun e he => permOf_map T zf' g hN' hgN
        (hgz zf' (fun e he => List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))) e he)] at hm
      have := resEquiv_fail' hm hfg
      rw [ren_isFail] at this
      rw [this] at hok; cases hok
    have r2 := relabel hGA hop (h2 code hop) hgN hgA
      (hgz zf' (fun e he => List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))) hf'
    exact resEquiv_fail_trans (resEquiv_fail_symm r2 (resEquiv_fail r2 hf')) r1 (resEquiv_fail r1 hf)

/-! ## The observer clause of MC-T28(a): counterexample and repair -/

namespace Cex

open Quintessence.C43.Cex

/-- A query whose output is the constant Ident `999`. -/
def qConst : Query := ⟨[], [.const (.id 999)], .eq (.const (.int 0)) (.const (.int 0))⟩

/-- **`Cex.observer_const_not_alloc` (MC-T28(a), observer clause, as stated: false).**
At the reachable `genesis` with `args = []` (so `idents(args) ⊆ Alloc` holds
vacuously), the observer answer `evalQ(Q, S, [])` contains the Ident `999`, which is
not in `Alloc`. -/
theorem observer_const_not_alloc :
    Reachable genesis ∧ [Val.id 999] ∈ evalQ qConst (stS (genesis : P2.St).F) ⟨[], [], [], .prin 1, none⟩ ∧
    999 ∉ (genesis : P2.St).alloc := by
  refine ⟨reachable_genesis, ?_, by decide⟩
  decide

end Cex

end Quintessence.C45
