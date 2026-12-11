import Quintessence.C44.Accommodation2.TRQuery
import Quintessence.C44.Accommodation2.GREval

/-!
# `K_tr`: `invoke` of the three programs on every state satisfying `TF` (F-015, MC-T24)

Status: **Machine-checked**, symbolic (every state, principal, allocator choice).
`TF n r c oI oS oD oM F`: the programs are installed and sealed, the `Node`/`Root`/`Child`
rows satisfy `TInv` (so are typed), and every guard whose scope meets `{n, r, c}` is an
own guard among `c₁, T_root, c₃, …, c₈`. Under `TF`:

* `tr_noveto`: an effect on `Node`/`Child` only whose post-rows satisfy `TInv` is not vetoed;
* `deleteLeaf`: `invoke_del_ok` (post-rows `Node ∖ {x}` and `detach(Child, x)`), and the
  three §3.4 failures in priority order (`invoke_del_absent`, `_isRoot`, `_notLeaf`);
* `insertChild`: `invoke_ins_ok` (minted `z`, post-rows `Node ∪ {(z, l)}`,
  `attach(Child, z, p, i)`, output `z`), `invoke_ins_inadm`, `_absent`, `_badPos`;
* `move`: `invoke_mv_ok` (`attach(detach(Child, x), x, p, i)`), `_absent`, `_isRoot`,
  `_cycle`, `_badPos`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Quintessence.C44.AccTR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc2

def grdTR (n r c : Nat) : List Formula :=
  [I1 .post n r c, TRoot r, I3 .post n r c, I4 .post n r c, I5 .post n r c, I6 .post n r c,
   I7 .post n r c, I8 .post n r c]

structure TF (n r c oI oS oD oM : Nat) (F : List FactL) : Prop where
  nr : n ≠ r
  nc : n ≠ c
  rc : r ≠ c
  opI : findOp F oI = some (codeInit n r)
  opS : findOp F oS = some (codeIns n c)
  opD : findOp F oD = some (codeDel n r c)
  opM : findOp F oM = some (codeMv n r c)
  sNS : Fact.seal n oS ∈ F
  sCS : Fact.seal c oS ∈ F
  sND : Fact.seal n oD ∈ F
  sCD : Fact.seal c oD ∈ F
  sCM : Fact.seal c oM ∈ F
  T : TInv (rows F n) (rows F r) (rows F c)
  guards : ∀ c' q g κ, Fact.guard c' q g κ ∈ F → (n ∈ scope L0 κ ∨ r ∈ scope L0 κ ∨ c ∈ scope L0 κ) →
    g = SELF ∧ κ ∈ grdTR n r c

/-! ## No veto -/

theorem tr_noveto {n r c oI oS oD oM : Nat} {F F' dm dp : List FactL} {p o : Nat} (hK : TF n r c oI oS oD oM F)
    (hd : ∀ f ∈ dm ++ dp, f.head = n ∨ f.head = c) (T' : TInv (rows F' n) (rows F' r) (rows F' c)) :
    vetoB L0 F F' dm dp p o = [] ∧ vetoV L0 F F' dm dp p o = [] := by
  have hsc : ∀ κ, touches (scope L0 κ) (dm ++ dp) = true → n ∈ scope L0 κ ∨ r ∈ scope L0 κ ∨ c ∈ scope L0 κ := by
    intro κ ht
    obtain ⟨f, hf, hs⟩ := touches_iff.1 ht
    rcases hd f hf with h | h <;> rw [h] at hs
    · exact Or.inl hs
    · exact Or.inr (Or.inr hs)
  have hev := (evals_iff (mk := .post) (S := conS F F' dm dp) (P := conParams p o) T'.tyN T'.tyR T'.ci.ty).2 T'
  have hroot : eval (TRoot r) (conS F F' dm dp) (conParams p o) = true := by
    refine eval_TRoot.2 (Or.inr ?_)
    rintro ⟨x, hx | hx⟩
    · have := hd _ (List.mem_append_right _ (mem_rows.1 hx))
      rcases this with h | h
      · exact hK.nr h.symm
      · exact hK.rc h
    · have := hd _ (List.mem_append_left _ (mem_rows.1 hx))
      rcases this with h | h
      · exact hK.nr h.symm
      · exact hK.rc h
  refine ⟨vetoB_nil' (fun c' q g κ hm ht => (hK.guards c' q g κ hm (hsc κ ht)).1),
    vetoV_nil' (fun c' q g κ hm ht => ?_)⟩
  obtain ⟨hg, hκ⟩ := hK.guards c' q g κ hm (hsc κ ht)
  refine ⟨hg, ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hev
  simp only [grdTR, List.mem_cons, List.not_mem_nil, or_false] at hκ
  rcases hκ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e1
  · exact hroot
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8

theorem firstFail_cons {l : Str} {G : Formula} {gs : List (Str × Formula)} {S : Struct} {P : Params} :
    firstFail L0 ((l, G) :: gs) S P = if eval G S P then firstFail L0 gs S P else some l := by
  simp only [firstFail, List.findSome?, L0]
  by_cases h : eval G S P = true <;> simp [h]

theorem beq_dec {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) : b = decide P := by
  cases b <;> by_cases hp : P <;> simp_all

theorem firstFail_nil {S : Struct} {P : Params} : firstFail L0 [] S P = none := rfl

theorem P1of_args' {code : Code Formula Query} {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {F : List FactL} : (P1of code p args w zf F).args = args := rfl

theorem Tof_nil' {code : Code Formula Query} (hN : code.N = []) {p : Nat} {args : List Val} {F : List FactL} :
    Tof code p args [] F = [] := by
  simp [Tof, mintReqs, hN, dedup]

theorem zsOf_nil' {code : Code Formula Query} (hN : code.N = []) {p : Nat} {args : List Val} {F : List FactL}
    {zf : Nat × List Val → Nat} : zsOf code p args [] zf F = [] := by
  simp [zsOf, Zof, Tof_nil' hN]

theorem Zof_nil' {code : Code Formula Query} (hN : code.N = []) {p : Nat} {args : List Val} {F : List FactL}
    {zf : Nat × List Val → Nat} : Zof code p args [] zf F = [] := by
  simp [Zof, Tof_nil' hN]

theorem adm_nil' {σ : St} {o : Nat} {args : List Val} : admissible L0 σ (litsI o args []) [] = true := by
  simp [admissible, fresh]

theorem live_of_row' {F : List FactL} {h z : Nat} {vs : List Val} (hf : Fact.user h vs ∈ F) (hz : Val.id z ∈ vs) :
    z ∈ live L0 F :=
  mem_live.2 ⟨_, hf, by simp only [Fact.idents, List.mem_cons, List.mem_filterMap]; exact Or.inr ⟨_, hz, rfl⟩⟩

/-! ## `deleteLeaf` -/

section Del
variable {n r c oI oS oD oM : Nat} {σ : St} (p x : Nat) (zf : Nat × List Val → Nat)

abbrev aD (x : Nat) : List Val := [.id x]

theorem progS_mem {F : List FactL} {H : List Nat} {h : Nat} (hh : h ∈ H) : progS F H (.pre h) = rows F h := by
  simp [progS, hh]

theorem mem_delOf_del (hK : TF n r c oI oS oD oM σ.F) {f : FactL} :
    f ∈ delOf (codeDel n r c) p (aD x) [] zf σ.F ↔
      (∃ l, [Val.id x, Val.str l] ∈ rows σ.F n ∧ f = .user n [.id x, .str l]) ∨
      (∃ t ∈ rows σ.F c, f = .user c t) := by
  unfold delOf
  rw [mem_deltaFacts, show (codeDel n r c).Dl = [(n, qDelN n), (c, qAllC c)] from rfl,
    show (codeDel n r c).Rd = [n, r, c] from rfl, show (codeDel n r c).W = [n, c] from rfl]
  have hN : TyN (progS σ.F [n, r, c] (.pre n)) := by rw [progS_mem (by simp [codeDel])]; exact hK.T.tyN
  have hC : TyC (progS σ.F [n, r, c] (.pre c)) := by rw [progS_mem (by simp [codeDel])]; exact hK.T.ci.ty
  constructor
  · rintro ⟨ent, hent, _, _, vs, hvs, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hent
    rcases hent with rfl | rfl
    · obtain ⟨l, hl, rfl⟩ := (mem_qDelN (P := P1of (codeDel n r c) p (aD x) [] zf σ.F) rfl hN).1 hvs
      rw [progS_mem (by simp [codeDel])] at hl
      exact Or.inl ⟨l, hl, rfl⟩
    · have := (mem_qAllC hC).1 hvs
      rw [progS_mem (by simp [codeDel])] at this
      exact Or.inr ⟨vs, this, rfl⟩
  · rintro (⟨l, hl, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨(n, qDelN n), by simp, by simp, by simp, _, (mem_qDelN rfl hN).2 ⟨l, ?_, rfl⟩, rfl⟩
      rw [progS_mem (by simp [codeDel])]; exact hl
    · refine ⟨(c, qAllC c), by simp, by simp, by simp, _, (mem_qAllC hC).2 ?_, rfl⟩
      rw [progS_mem (by simp [codeDel])]; exact ht

theorem mem_insOf_del (hK : TF n r c oI oS oD oM σ.F) {p0 : Nat} {i0 : Int}
    (hp : parOf (rows σ.F c) x = some (p0, i0)) {f : FactL} :
    f ∈ insOf (codeDel n r c) p (aD x) [] zf σ.F ↔ ∃ t ∈ detachL (rows σ.F c) x, f = .user c t := by
  unfold insOf
  rw [mem_deltaFacts, show (codeDel n r c).In = [(c, qDelC c)] from rfl,
    show (codeDel n r c).Rd = [n, r, c] from rfl, show (codeDel n r c).W = [n, c] from rfl]
  have hC : CInv (progS σ.F [n, r, c] (.pre c)) := by rw [progS_mem (by simp [codeDel])]; exact hK.T.ci
  have hp' : parOf (progS σ.F [n, r, c] (.pre c)) x = some (p0, i0) := by rw [progS_mem (by simp [codeDel])]; exact hp
  have key := fun {t : List Val} => mem_qDelC (P := P1of (codeDel n r c) p (aD x) [] zf σ.F) rfl hC hp' (t := t)
  rw [progS_mem (by simp [codeDel])] at key
  constructor
  · rintro ⟨ent, hent, _, _, vs, hvs, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hent
    subst hent
    exact ⟨vs, key.1 hvs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(c, qDelC c), by simp, by simp, by simp, _, key.2 ht, rfl⟩

variable {p0 : Nat} {i0 : Int}

theorem rows_del_n (hK : TF n r c oI oS oD oM σ.F) (hp : parOf (rows σ.F c) x = some (p0, i0)) {t : List Val} :
    t ∈ rows (FpOf (codeDel n r c) p (aD x) [] zf σ.F) n ↔ t ∈ rows σ.F n ∧ t.head? ≠ some (.id x) := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, mem_delOf_del p x zf hK, mem_insOf_del p x zf hK hp, ← mem_rows]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨t', _, he⟩)
    · refine ⟨h1, fun h0 => h2 (Or.inl ?_)⟩
      obtain ⟨y, l, rfl⟩ := hK.T.tyN t h1
      simp at h0; subst h0
      exact ⟨l, h1, rfl⟩
    · simp only [Fact.user.injEq] at he; exact absurd he.1 hK.nc
  · rintro ⟨h1, h0⟩
    refine Or.inl ⟨h1, ?_⟩
    rintro (⟨l, _, he⟩ | ⟨_, _, he⟩)
    · simp only [Fact.user.injEq, true_and] at he; subst he; exact h0 rfl
    · simp only [Fact.user.injEq] at he; exact hK.nc he.1

theorem rows_del_c (hK : TF n r c oI oS oD oM σ.F) (hp : parOf (rows σ.F c) x = some (p0, i0)) {t : List Val} :
    t ∈ rows (FpOf (codeDel n r c) p (aD x) [] zf σ.F) c ↔ t ∈ detachL (rows σ.F c) x := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, mem_delOf_del p x zf hK, mem_insOf_del p x zf hK hp, ← mem_rows]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨t', ht', he⟩)
    · exact absurd (Or.inr ⟨t, h1, rfl⟩) h2
    · simp only [Fact.user.injEq, true_and] at he; subst he; exact ht'
  · intro h1; exact Or.inr ⟨t, h1, rfl⟩

theorem rows_del_o (hK : TF n r c oI oS oD oM σ.F) (hp : parOf (rows σ.F c) x = some (p0, i0)) {h : Nat}
    (hn : h ≠ n) (hc : h ≠ c) {t : List Val} :
    t ∈ rows (FpOf (codeDel n r c) p (aD x) [] zf σ.F) h ↔ t ∈ rows σ.F h := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, mem_delOf_del p x zf hK, mem_insOf_del p x zf hK hp, ← mem_rows]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, _, he⟩)
    · exact h1
    · simp only [Fact.user.injEq] at he; exact absurd he.1 hc
  · intro h1
    refine Or.inl ⟨h1, ?_⟩
    rintro (⟨_, _, he⟩ | ⟨_, _, he⟩) <;> simp only [Fact.user.injEq] at he
    · exact hn he.1
    · exact hc he.1

open Classical in
theorem guards_del (hK : TF n r c oI oS oD oM σ.F) :
    firstFail L0 (codeDel n r c).G (progS σ.F (codeDel n r c).Rd) (P0of p (aD x) []) =
      if ¬ isN (rows σ.F n) x then some absentL
      else if [Val.id x] ∈ rows σ.F r then some isRootL
      else if ¬ ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ rows σ.F c then some notLeafL else none := by
  have hN : TyN (progS σ.F (codeDel n r c).Rd (.pre n)) := by rw [progS_mem (by simp [codeDel])]; exact hK.T.tyN
  have hC : TyC (progS σ.F (codeDel n r c).Rd (.pre c)) := by rw [progS_mem (by simp [codeDel])]; exact hK.T.ci.ty
  have e1 := eval_exNode (P := P0of p (aD x) []) (k := 0) (x := x) rfl hN
  have e2 := eval_isRoot (S := progS σ.F (codeDel n r c).Rd) (r := r) (P := P0of p (aD x) []) (x := x) rfl
  have e3 := eval_gLeaf (P := P0of p (aD x) []) (x := x) rfl hC
  rw [progS_mem (by simp [codeDel])] at e1 e2 e3
  show firstFail L0 [(absentL, exNode .pre n (.arg 0) 0), (isRootL, .neg (.rel (.pre r) [.arg 0])),
    (notLeafL, gLeaf c)] _ _ = _
  rw [firstFail_cons, firstFail_cons, firstFail_cons, firstFail_nil, beq_dec e1, beq_dec e2, beq_dec e3]
  by_cases h1 : isN (rows σ.F n) x <;> by_cases h2 : [Val.id x] ∈ rows σ.F r <;>
    by_cases h3 : ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ rows σ.F c <;> simp [h1, h2, h3]

theorem argIds_del {σ : St} (hx : x ∈ σ.alloc) : (argIdents (aD x) []).all (fun i => decide (i ∈ σ.alloc)) = true := by
  simp [argIdents, Val.ident?, hx]

theorem invoke_del_ok (hK : TF n r c oI oS oD oM σ.F) (hx : isN (rows σ.F n) x) (hxR : [Val.id x] ∉ rows σ.F r)
    (hleaf : ∀ j y, [Val.id x, Val.int j, Val.id y] ∉ rows σ.F c) (hxa : x ∈ σ.alloc) :
    invoke L0 σ p oD (aD x) [] zf = .ok ⟨FpOf (codeDel n r c) p (aD x) [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  obtain ⟨p0, i0, hrow⟩ := hK.T.s5a x hx hxR
  have hp := parOf_eq hK.T.ci hrow
  have hdeg : degS (rows σ.F c) x = 0 := deg_zero.2 (fun t ht h0 => by
    obtain ⟨a, j, y, rfl⟩ := hK.T.ci.ty t ht
    simp at h0; subst h0; exact hleaf j y ht)
  have T0 := tinv_del hK.T hx hxR hdeg
  have T' : TInv (rows (FpOf (codeDel n r c) p (aD x) [] zf σ.F) n) (rows (FpOf (codeDel n r c) p (aD x) [] zf σ.F) r)
      (rows (FpOf (codeDel n r c) p (aD x) [] zf σ.F) c) := by
    refine tinv_congr (fun t => ?_) (fun t => ?_) (fun t => ?_) T0
    · rw [rows_del_n p x zf hK hp]
      simp only [List.mem_filter, bne_iff_ne, ne_eq]
    · rw [rows_del_o p x zf hK hp hK.nr.symm hK.rc]
    · rw [rows_del_c p x zf hK hp]
  have hd : ∀ f ∈ dmOf (codeDel n r c) p (aD x) [] zf σ.F ++ dpOf (codeDel n r c) p (aD x) [] zf σ.F,
      f.head = n ∨ f.head = c := by
    intro f hf
    rcases Acc.dmdp_sub _ _ _ _ _ _ hf with h | h
    · rcases (mem_delOf_del p x zf hK).1 h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨_, _, rfl⟩ := (mem_insOf_del p x zf hK hp).1 h
      exact Or.inr rfl
  have hnv := tr_noveto (p := p) (o := oD) hK hd T'
  rw [invoke_eq_ok hK.opD rfl (tooBig_zero rfl _) (argIds_del x hxa)
    (by rw [guards_del p x hK, if_neg (fun h => h hx), if_neg hxR, if_neg (fun h => h hleaf)])
    (by rw [zsOf_nil' rfl]; exact adm_nil')
    (Acc.HOf_nil _ _ _ _ _ _ _ (fun f hf => by
      rcases hd f hf with h | h <;> rw [h]
      · simp [sealedBy, hK.sND]
      · simp [sealedBy, hK.sCD]))
    (IOf_nil' (fun f hf i hi => by
      obtain ⟨t, ht, rfl⟩ := (mem_insOf_del p x zf hK hp).1 (Acc.dp_sub _ _ _ _ _ _ hf)
      obtain ⟨P', j, y, rfl⟩ := tyC_detach hK.T.ci.ty t ht
      obtain ⟨j0, hm, _, _⟩ := (mem_detach' hK.T.ci hp).1 ht
      refine Or.inl (mem_liveRd.2 (Or.inr ⟨_, mem_rows.1 hm, rfl, by simp [codeDel, Fact.head], ?_⟩))
      simp [Fact.vals, Val.ident?] at hi ⊢
      exact hi))
    hnv.1 hnv.2, zsOf_nil' rfl, Zof_nil' rfl]
  simp [outsOf, codeDel]

theorem invoke_del_fail (hK : TF n r c oI oS oD oM σ.F) (hxa : x ∈ σ.alloc) {l : Str}
    (hf : firstFail L0 (codeDel n r c).G (progS σ.F (codeDel n r c).Rd) (P0of p (aD x) []) = some l) :
    invoke L0 σ p oD (aD x) [] zf = .fail l :=
  invoke_eq_fail hK.opD rfl (tooBig_zero rfl _) (argIds_del x hxa) hf

end Del

/-! ## `insertChild` -/

section Ins
variable {n r c oI oS oD oM : Nat} {σ : St} (q p : Nat) (i : Int) (l : Str) (zf : Nat × List Val → Nat)

abbrev aI (p : Nat) (i : Int) (l : Str) : List Val := [.id p, .int i, .str l]

theorem Tof_ins : Tof (codeIns n c) q (aI p i l) [] σ.F = [(0, [])] := by
  simp [Tof, mintReqs, codeIns, List.zipIdx, dedup,
    AccGR.evalQ_qNew (P := P0of q (aI p i l) []) (by rfl), show
      (⟨[], [], .eq (.arg 0) (.arg 0)⟩ : Query) = AccGR.qNew from rfl]

theorem Zof_ins : Zof (codeIns n c) q (aI p i l) [] zf σ.F = [(0, [], zf (0, []))] := by
  simp [Zof, Tof_ins q p i l]

theorem zsOf_ins : zsOf (codeIns n c) q (aI p i l) [] zf σ.F = [zf (0, [])] := by
  simp [zsOf, Zof_ins q p i l zf]

theorem P1_ins_minted : (P1of (codeIns n c) q (aI p i l) [] zf σ.F).minted = [(0, [], zf (0, []))] :=
  Zof_ins q p i l zf

theorem evalQ_insN {S : Struct} {P : Params} (hP : P.args = aI p i l) {z : Nat} (hm : P.minted = [(0, [], z)]) :
    evalQ ⟨[], [.mint 0 [], .arg 2], .eq (.arg 0) (.arg 0)⟩ S P = [[.id z, .str l]] := by
  rw [AccGR.evalQ_closed rfl]
  simp [evalD, evalT, hP, noBot, AccGR.mintLookup0 hm, Val.isBot]

theorem mem_insOf_ins (hK : TF n r c oI oS oD oM σ.F) {f : FactL} :
    f ∈ insOf (codeIns n c) q (aI p i l) [] zf σ.F ↔
      f = .user n [.id (zf (0, [])), .str l] ∨ ∃ t ∈ attachL (rows σ.F c) (zf (0, [])) p i, f = .user c t := by
  unfold insOf
  rw [mem_deltaFacts, show (codeIns n c).Rd = [n, c] from rfl, show (codeIns n c).W = [n, c] from rfl]
  have hC : TyC (progS σ.F [n, c] (.pre c)) := by rw [progS_mem (by simp)]; exact hK.T.ci.ty
  have key := fun {t : List Val} => mem_qInsC (P := P1of (codeIns n c) q (aI p i l) [] zf σ.F) (c := c)
    rfl (P1_ins_minted q p i l zf) hC (t := t)
  rw [progS_mem (by simp)] at key
  have kN := evalQ_insN p i l (S := progS σ.F [n, c]) (P := P1of (codeIns n c) q (aI p i l) [] zf σ.F) rfl
    (P1_ins_minted q p i l zf)
  simp only [codeIns, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨ent, hent, _, _, vs, hvs, rfl⟩
    rcases hent with rfl | rfl
    · change vs ∈ evalQ ⟨[], [.mint 0 [], .arg 2], .eq (.arg 0) (.arg 0)⟩ (progS σ.F [n, c]) _ at hvs
      have h2 : vs ∈ [[Val.id (zf (0, [])), Val.str l]] := kN ▸ hvs
      simp at h2; subst h2; exact Or.inl rfl
    · exact Or.inr ⟨vs, key.1 hvs, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · refine ⟨(n, ⟨[], [.mint 0 [], .arg 2], .eq (.arg 0) (.arg 0)⟩), Or.inl rfl, by simp, by simp, _, ?_, rfl⟩
      change _ ∈ evalQ ⟨[], [.mint 0 [], .arg 2], .eq (.arg 0) (.arg 0)⟩ (progS σ.F [n, c]) _
      exact kN ▸ (by simp : [Val.id (zf (0, [])), Val.str l] ∈ [[Val.id (zf (0, [])), Val.str l]])
    · exact ⟨(c, qInsC c), Or.inr rfl, by simp, by simp, _, key.2 ht, rfl⟩

theorem mem_delOf_ins (hK : TF n r c oI oS oD oM σ.F) {f : FactL} :
    f ∈ delOf (codeIns n c) q (aI p i l) [] zf σ.F ↔ ∃ t ∈ rows σ.F c, f = .user c t := by
  unfold delOf
  rw [mem_deltaFacts, show (codeIns n c).Rd = [n, c] from rfl, show (codeIns n c).W = [n, c] from rfl,
    show (codeIns n c).Dl = [(c, qAllC c)] from rfl]
  have hC : TyC (progS σ.F [n, c] (.pre c)) := by rw [progS_mem (by simp)]; exact hK.T.ci.ty
  have key := fun {t : List Val} => mem_qAllC (P := P1of (codeIns n c) q (aI p i l) [] zf σ.F) hC (t := t)
  rw [progS_mem (by simp)] at key
  constructor
  · rintro ⟨ent, hent, _, _, vs, hvs, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hent; subst hent
    exact ⟨vs, key.1 hvs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(c, qAllC c), by simp, by simp, by simp, _, key.2 ht, rfl⟩

theorem rows_ins_n (hK : TF n r c oI oS oD oM σ.F) {t : List Val} :
    t ∈ rows (FpOf (codeIns n c) q (aI p i l) [] zf σ.F) n ↔ t ∈ rows σ.F n ∨ t = [.id (zf (0, [])), .str l] := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, mem_delOf_ins q p i l zf hK, mem_insOf_ins q p i l zf hK, ← mem_rows]
  constructor
  · rintro (⟨h1, _⟩ | h | ⟨_, _, he⟩)
    · exact Or.inl h1
    · simp only [Fact.user.injEq, true_and] at h; exact Or.inr h
    · simp only [Fact.user.injEq] at he; exact absurd he.1 hK.nc
  · rintro (h1 | rfl)
    · refine Or.inl ⟨h1, ?_⟩
      rintro ⟨_, _, he⟩; simp only [Fact.user.injEq] at he; exact hK.nc he.1
    · exact Or.inr (Or.inl rfl)

theorem rows_ins_c (hK : TF n r c oI oS oD oM σ.F) {t : List Val} :
    t ∈ rows (FpOf (codeIns n c) q (aI p i l) [] zf σ.F) c ↔ t ∈ attachL (rows σ.F c) (zf (0, [])) p i := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, mem_delOf_ins q p i l zf hK, mem_insOf_ins q p i l zf hK, ← mem_rows]
  constructor
  · rintro (⟨h1, h2⟩ | h | ⟨t', ht', he⟩)
    · exact absurd ⟨t, h1, rfl⟩ h2
    · simp only [Fact.user.injEq] at h; exact absurd h.1 hK.nc.symm
    · simp only [Fact.user.injEq, true_and] at he; subst he; exact ht'
  · intro h; exact Or.inr (Or.inr ⟨t, h, rfl⟩)

theorem rows_ins_o (hK : TF n r c oI oS oD oM σ.F) {h : Nat} (hn : h ≠ n) (hc : h ≠ c) {t : List Val} :
    t ∈ rows (FpOf (codeIns n c) q (aI p i l) [] zf σ.F) h ↔ t ∈ rows σ.F h := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, mem_delOf_ins q p i l zf hK, mem_insOf_ins q p i l zf hK, ← mem_rows]
  constructor
  · rintro (⟨h1, _⟩ | h | ⟨_, _, he⟩)
    · exact h1
    · simp only [Fact.user.injEq] at h; exact absurd h.1 hn
    · simp only [Fact.user.injEq] at he; exact absurd he.1 hc
  · intro h1
    refine Or.inl ⟨h1, ?_⟩
    rintro ⟨_, _, he⟩; simp only [Fact.user.injEq] at he; exact hc he.1

open Classical in
theorem guards_ins (hK : TF n r c oI oS oD oM σ.F) :
    firstFail L0 (codeIns n c).G (progS σ.F (codeIns n c).Rd) (P0of q (aI p i l) []) =
      if ¬ isN (rows σ.F n) p then some absentL
      else if ¬ (0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) p (i - 1))) then some badPosL else none := by
  have hN : TyN (progS σ.F (codeIns n c).Rd (.pre n)) := by rw [progS_mem (by simp [codeIns])]; exact hK.T.tyN
  have hC : TyC (progS σ.F (codeIns n c).Rd (.pre c)) := by rw [progS_mem (by simp [codeIns])]; exact hK.T.ci.ty
  have e1 := eval_exNode (P := P0of q (aI p i l) []) (k := 0) (x := p) rfl hN
  have e2 := eval_gIns (P := P0of q (aI p i l) []) (p := p) (i := i) (l := l) rfl hC
  rw [progS_mem (by simp [codeIns])] at e1 e2
  show firstFail L0 [(absentL, exNode .pre n (.arg 0) 0), (badPosL, gIns c)] _ _ = _
  rw [firstFail_cons, firstFail_cons, firstFail_nil, beq_dec e1, beq_dec e2]
  by_cases h1 : isN (rows σ.F n) p <;> by_cases h2 : (0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) p (i - 1))) <;>
    simp only [h1, h2, decide_true, decide_false, if_true, if_false, not_true, not_false_eq_true] <;> rfl

theorem argIds_ins {σ : St} (hp : p ∈ σ.alloc) : (argIdents (aI p i l) []).all (fun i => decide (i ∈ σ.alloc)) = true := by
  simp [argIdents, Val.ident?, hp]

theorem invoke_ins_ok (hK : TF n r c oI oS oD oM σ.F) (hp : isN (rows σ.F n) p)
    (hb : 0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) p (i - 1))) (hpa : p ∈ σ.alloc)
    (hadm : admissible L0 σ (litsI oS (aI p i l) []) [zf (0, [])] = true) :
    invoke L0 σ q oS (aI p i l) [] zf =
      .ok ⟨FpOf (codeIns n c) q (aI p i l) [] zf σ.F, σ.alloc ++ [zf (0, [])]⟩ [(0, [], zf (0, []))]
        [[[.id (zf (0, []))]]] := by
  have hzl : zf (0, []) ∉ live L0 σ.F := ((admissible_iff.1 hadm).2 _ (by simp)).2.1
  have hzN : ¬ isN (rows σ.F n) (zf (0, [])) := fun ⟨l', h⟩ => hzl (live_of_row' (mem_rows.1 h) (by simp))
  have hdeg : i ≤ (degS (rows σ.F c) p : Int) := (deg_iff hK.T.ci p hb.1).2 hb.2
  have T0 := tinv_ins hK.T l hzN hp hb.1 hdeg
  have T' : TInv (rows (FpOf (codeIns n c) q (aI p i l) [] zf σ.F) n) (rows (FpOf (codeIns n c) q (aI p i l) [] zf σ.F) r)
      (rows (FpOf (codeIns n c) q (aI p i l) [] zf σ.F) c) := by
    refine tinv_congr (fun t => ?_) (fun t => ?_) (fun t => ?_) T0
    · rw [rows_ins_n q p i l zf hK]; simp
    · rw [rows_ins_o q p i l zf hK hK.nr.symm hK.rc]
    · rw [rows_ins_c q p i l zf hK]
  have hd : ∀ f ∈ dmOf (codeIns n c) q (aI p i l) [] zf σ.F ++ dpOf (codeIns n c) q (aI p i l) [] zf σ.F,
      f.head = n ∨ f.head = c := by
    intro f hf
    rcases Acc.dmdp_sub _ _ _ _ _ _ hf with h | h
    · obtain ⟨_, _, rfl⟩ := (mem_delOf_ins q p i l zf hK).1 h; exact Or.inr rfl
    · rcases (mem_insOf_ins q p i l zf hK).1 h with rfl | ⟨_, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hnv := tr_noveto (p := q) (o := oS) hK hd T'
  have hout : outsOf (codeIns n c) q (aI p i l) [] zf σ.F = [[[.id (zf (0, []))]]] := by
    have hq : ∀ S, evalQ AccGR.qOutZ S (P1of (codeIns n c) q (aI p i l) [] zf σ.F) = [[.id (zf (0, []))]] := by
      intro S
      rw [AccGR.evalQ_closed rfl]
      simp [AccGR.qOutZ, evalD, evalT, noBot, AccGR.mintLookup0 (P1_ins_minted q p i l zf), Val.isBot, P1of_args']
    simp [outsOf, show (codeIns n c).Out = [AccGR.qOutZ] from rfl, hq]
  rw [invoke_eq_ok hK.opS rfl (tooBig_zero rfl _) (argIds_ins p i l hpa)
    (by rw [guards_ins q p i l hK, if_neg (fun h => h hp), if_neg (fun h => h hb)])
    (by rw [zsOf_ins]; exact hadm)
    (Acc.HOf_nil _ _ _ _ _ _ _ (fun f hf => by
      rcases hd f hf with h | h <;> rw [h]
      · simp [sealedBy, hK.sNS]
      · simp [sealedBy, hK.sCS]))
    (IOf_nil' (fun f hf j hj => by
      rcases (mem_insOf_ins q p i l zf hK).1 (Acc.dp_sub _ _ _ _ _ _ hf) with rfl | ⟨t, ht, rfl⟩
      · simp [Fact.vals, Val.ident?] at hj
        exact Or.inr (by rw [zsOf_ins]; simp [hj])
      · obtain ⟨P', J, y, rfl⟩ := tyC_attach hK.T.ci.ty t ht
        rcases (mem_attach' hK.T.ci.ty).1 ht with ⟨j0, hm, _⟩ | ⟨rfl, rfl, rfl⟩
        · refine Or.inl (mem_liveRd.2 (Or.inr ⟨_, mem_rows.1 hm, rfl, by simp [codeIns, Fact.head], ?_⟩))
          simp [Fact.vals, Val.ident?] at hj ⊢; exact hj
        · simp [Fact.vals, Val.ident?] at hj
          rcases hj with rfl | rfl
          · obtain ⟨l', hl'⟩ := hp
            exact Or.inl (mem_liveRd.2 (Or.inr ⟨_, mem_rows.1 hl', rfl, by simp [codeIns, Fact.head],
              by simp [Fact.vals, Val.ident?]⟩))
          · exact Or.inr (by rw [zsOf_ins]; simp)))
    hnv.1 hnv.2, zsOf_ins, Zof_ins, hout]

theorem invoke_ins_inadm (hK : TF n r c oI oS oD oM σ.F) (hp : isN (rows σ.F n) p)
    (hb : 0 ≤ i ∧ (i = 0 ∨ occ (rows σ.F c) p (i - 1))) (hpa : p ∈ σ.alloc)
    (hadm : admissible L0 σ (litsI oS (aI p i l) []) [zf (0, [])] = false) :
    invoke L0 σ q oS (aI p i l) [] zf = .inadmissible :=
  invoke_eq_inadm hK.opS rfl (tooBig_zero rfl _) (argIds_ins p i l hpa)
    (by rw [guards_ins q p i l hK, if_neg (fun h => h hp), if_neg (fun h => h hb)])
    (by rw [zsOf_ins]; exact hadm)

theorem invoke_ins_fail (hK : TF n r c oI oS oD oM σ.F) (hpa : p ∈ σ.alloc) {ℓ : Str}
    (hf : firstFail L0 (codeIns n c).G (progS σ.F (codeIns n c).Rd) (P0of q (aI p i l) []) = some ℓ) :
    invoke L0 σ q oS (aI p i l) [] zf = .fail ℓ :=
  invoke_eq_fail hK.opS rfl (tooBig_zero rfl _) (argIds_ins p i l hpa) hf

end Ins

/-! ## `move` -/

section Mv
variable {n r c oI oS oD oM : Nat} {σ : St} (q x p : Nat) (i : Int) (zf : Nat × List Val → Nat)

abbrev aM (x p : Nat) (i : Int) : List Val := [.id x, .id p, .int i]

theorem mem_delOf_mv (hK : TF n r c oI oS oD oM σ.F) {f : FactL} :
    f ∈ delOf (codeMv n r c) q (aM x p i) [] zf σ.F ↔ ∃ t ∈ rows σ.F c, f = .user c t := by
  unfold delOf
  rw [mem_deltaFacts, show (codeMv n r c).Rd = [n, r, c] from rfl, show (codeMv n r c).W = [c] from rfl,
    show (codeMv n r c).Dl = [(c, qAllC c)] from rfl]
  have hC : TyC (progS σ.F [n, r, c] (.pre c)) := by rw [progS_mem (by simp)]; exact hK.T.ci.ty
  have key := fun {t : List Val} => mem_qAllC (P := P1of (codeMv n r c) q (aM x p i) [] zf σ.F) hC (t := t)
  rw [progS_mem (by simp)] at key
  constructor
  · rintro ⟨ent, hent, _, _, vs, hvs, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hent; subst hent
    exact ⟨vs, key.1 hvs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(c, qAllC c), by simp, by simp, by simp, _, key.2 ht, rfl⟩

variable {p0 : Nat} {i0 : Int}

theorem mem_insOf_mv (hK : TF n r c oI oS oD oM σ.F) (hp : parOf (rows σ.F c) x = some (p0, i0)) {f : FactL} :
    f ∈ insOf (codeMv n r c) q (aM x p i) [] zf σ.F ↔
      ∃ t ∈ attachL (detachL (rows σ.F c) x) x p i, f = .user c t := by
  unfold insOf
  rw [mem_deltaFacts, show (codeMv n r c).Rd = [n, r, c] from rfl, show (codeMv n r c).W = [c] from rfl,
    show (codeMv n r c).In = [(c, qMvC c)] from rfl]
  have hC : CInv (progS σ.F [n, r, c] (.pre c)) := by rw [progS_mem (by simp)]; exact hK.T.ci
  have hp' : parOf (progS σ.F [n, r, c] (.pre c)) x = some (p0, i0) := by rw [progS_mem (by simp)]; exact hp
  have key := fun {t : List Val} => mem_qMvC (P := P1of (codeMv n r c) q (aM x p i) [] zf σ.F) rfl hC hp' (t := t)
  rw [progS_mem (by simp)] at key
  constructor
  · rintro ⟨ent, hent, _, _, vs, hvs, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hent; subst hent
    exact ⟨vs, key.1 hvs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(c, qMvC c), by simp, by simp, by simp, _, key.2 ht, rfl⟩

theorem rows_mv_c (hK : TF n r c oI oS oD oM σ.F) (hp : parOf (rows σ.F c) x = some (p0, i0)) {t : List Val} :
    t ∈ rows (FpOf (codeMv n r c) q (aM x p i) [] zf σ.F) c ↔ t ∈ attachL (detachL (rows σ.F c) x) x p i := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, mem_delOf_mv q x p i zf hK, mem_insOf_mv q x p i zf hK hp, ← mem_rows]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨t', ht', he⟩)
    · exact absurd ⟨t, h1, rfl⟩ h2
    · simp only [Fact.user.injEq, true_and] at he; subst he; exact ht'
  · intro h; exact Or.inr ⟨t, h, rfl⟩

theorem rows_mv_o (hK : TF n r c oI oS oD oM σ.F) (hp : parOf (rows σ.F c) x = some (p0, i0)) {h : Nat}
    (hc : h ≠ c) {t : List Val} :
    t ∈ rows (FpOf (codeMv n r c) q (aM x p i) [] zf σ.F) h ↔ t ∈ rows σ.F h := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, mem_delOf_mv q x p i zf hK, mem_insOf_mv q x p i zf hK hp, ← mem_rows]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, _, he⟩)
    · exact h1
    · simp only [Fact.user.injEq] at he; exact absurd he.1 hc
  · intro h1
    refine Or.inl ⟨h1, ?_⟩
    rintro ⟨_, _, he⟩; simp only [Fact.user.injEq] at he; exact hc he.1

def MvPos (C : List (List Val)) (x p : Nat) (i : Int) : Prop :=
  0 ≤ i ∧ (i = 0 ∨ (occ C p (i - 1) ∧ ¬ PP C p x) ∨ (occ C p i ∧ PP C p x))

open Classical in
theorem guards_mv (hK : TF n r c oI oS oD oM σ.F) :
    firstFail L0 (codeMv n r c).G (progS σ.F (codeMv n r c).Rd) (P0of q (aM x p i) []) =
      if ¬ (isN (rows σ.F n) x ∧ isN (rows σ.F n) p) then some absentL
      else if [Val.id x] ∈ rows σ.F r then some isRootL
      else if (p = x ∨ AncR (rows σ.F c) p x) then some cycleL
      else if ¬ MvPos (rows σ.F c) x p i then some badPosL else none := by
  have hN : TyN (progS σ.F (codeMv n r c).Rd (.pre n)) := by rw [progS_mem (by simp [codeMv])]; exact hK.T.tyN
  have hC : TyC (progS σ.F (codeMv n r c).Rd (.pre c)) := by rw [progS_mem (by simp [codeMv])]; exact hK.T.ci.ty
  have e1 := eval_absent2 (P := P0of q (aM x p i) []) (x := x) (p := p) (i := i) rfl hN
  have e2 := eval_isRoot (S := progS σ.F (codeMv n r c).Rd) (r := r) (P := P0of q (aM x p i) []) (x := x) rfl
  have e3 := eval_gCyc (P := P0of q (aM x p i) []) (x := x) (p := p) (i := i) rfl hC
  have e4 := eval_gMvPos (P := P0of q (aM x p i) []) (x := x) (p := p) (i := i) rfl hC
  rw [progS_mem (by simp [codeMv])] at e1 e2 e3 e4
  show firstFail L0 [(absentL, .conj (exNode .pre n (.arg 0) 0) (exNode .pre n (.arg 1) 0)),
    (isRootL, .neg (.rel (.pre r) [.arg 0])), (cycleL, gCyc c), (badPosL, gMvPos c)] _ _ = _
  rw [firstFail_cons, firstFail_cons, firstFail_cons, firstFail_cons, firstFail_nil, beq_dec e1, beq_dec e2,
    beq_dec e3, beq_dec e4]
  unfold MvPos
  by_cases h1 : (isN (rows σ.F n) x ∧ isN (rows σ.F n) p) <;> by_cases h2 : [Val.id x] ∈ rows σ.F r <;>
    by_cases h3 : (p = x ∨ AncR (rows σ.F c) p x) <;>
    by_cases h4 : (0 ≤ i ∧ (i = 0 ∨ (occ (rows σ.F c) p (i - 1) ∧ ¬ PP (rows σ.F c) p x) ∨
      (occ (rows σ.F c) p i ∧ PP (rows σ.F c) p x))) <;>
    simp only [h1, h2, h3, h4, decide_true, decide_false, if_true, if_false, not_true, not_false_eq_true,
      Bool.false_eq_true] <;> rfl

theorem argIds_mv {σ : St} (hx : x ∈ σ.alloc) (hp : p ∈ σ.alloc) :
    (argIdents (aM x p i) []).all (fun i => decide (i ∈ σ.alloc)) = true := by
  simp [argIdents, Val.ident?, hx, hp]

theorem invoke_mv_ok (hK : TF n r c oI oS oD oM σ.F) (hx : isN (rows σ.F n) x) (hpN : isN (rows σ.F n) p)
    (hxR : [Val.id x] ∉ rows σ.F r) (hcyc : ¬ (p = x ∨ AncR (rows σ.F c) p x)) (hb : MvPos (rows σ.F c) x p i)
    (hxa : x ∈ σ.alloc) (hpa : p ∈ σ.alloc) :
    invoke L0 σ q oM (aM x p i) [] zf = .ok ⟨FpOf (codeMv n r c) q (aM x p i) [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  obtain ⟨p0, i0, hrow⟩ := hK.T.s5a x hx hxR
  have hp := parOf_eq hK.T.ci hrow
  have hdeg := (mvpos_iff hK.T.ci hp hb.1).1 hb.2
  have T0 := tinv_mv hK.T hx hpN hxR hcyc hb.1 hdeg
  have T' : TInv (rows (FpOf (codeMv n r c) q (aM x p i) [] zf σ.F) n) (rows (FpOf (codeMv n r c) q (aM x p i) [] zf σ.F) r)
      (rows (FpOf (codeMv n r c) q (aM x p i) [] zf σ.F) c) := by
    refine tinv_congr (fun t => ?_) (fun t => ?_) (fun t => ?_) T0
    · rw [rows_mv_o q x p i zf hK hp hK.nc]
    · rw [rows_mv_o q x p i zf hK hp hK.rc]
    · rw [rows_mv_c q x p i zf hK hp]
  have hd : ∀ f ∈ dmOf (codeMv n r c) q (aM x p i) [] zf σ.F ++ dpOf (codeMv n r c) q (aM x p i) [] zf σ.F,
      f.head = n ∨ f.head = c := by
    intro f hf
    rcases Acc.dmdp_sub _ _ _ _ _ _ hf with h | h
    · obtain ⟨_, _, rfl⟩ := (mem_delOf_mv q x p i zf hK).1 h; exact Or.inr rfl
    · obtain ⟨_, _, rfl⟩ := (mem_insOf_mv q x p i zf hK hp).1 h; exact Or.inr rfl
  have hnv := tr_noveto (p := q) (o := oM) hK hd T'
  have hT1 := tyC_detach hK.T.ci.ty (x := x)
  rw [invoke_eq_ok hK.opM rfl (tooBig_zero rfl _) (argIds_mv x p i hxa hpa)
    (by rw [guards_mv q x p i hK, if_neg (fun h => h ⟨hx, hpN⟩), if_neg hxR, if_neg hcyc, if_neg (fun h => h hb)])
    (by rw [zsOf_nil' rfl]; exact adm_nil')
    (Acc.HOf_nil _ _ _ _ _ _ _ (fun f hf => by
      rcases hd f hf with h | h
      · rcases Acc.dmdp_sub _ _ _ _ _ _ hf with h' | h'
        · obtain ⟨_, _, rfl⟩ := (mem_delOf_mv q x p i zf hK).1 h'; exact absurd h hK.nc.symm
        · obtain ⟨_, _, rfl⟩ := (mem_insOf_mv q x p i zf hK hp).1 h'; exact absurd h hK.nc.symm
      · rw [h]; simp [sealedBy, hK.sCM]))
    (IOf_nil' (fun f hf j hj => by
      obtain ⟨t, ht, rfl⟩ := (mem_insOf_mv q x p i zf hK hp).1 (Acc.dp_sub _ _ _ _ _ _ hf)
      obtain ⟨P', J, y, rfl⟩ := tyC_attach hT1 t ht
      rcases (mem_attach' hT1).1 ht with ⟨j1, hm1, _⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨j0, hm, _, _⟩ := (mem_detach' hK.T.ci hp).1 hm1
        refine Or.inl (mem_liveRd.2 (Or.inr ⟨_, mem_rows.1 hm, rfl, by simp [codeMv, Fact.head], ?_⟩))
        simp [Fact.vals, Val.ident?] at hj ⊢; exact hj
      · simp [Fact.vals, Val.ident?] at hj
        rcases hj with rfl | rfl
        · obtain ⟨l', hl'⟩ := hpN
          exact Or.inl (mem_liveRd.2 (Or.inr ⟨_, mem_rows.1 hl', rfl, by simp [codeMv, Fact.head],
            by simp [Fact.vals, Val.ident?]⟩))
        · obtain ⟨l', hl'⟩ := hx
          exact Or.inl (mem_liveRd.2 (Or.inr ⟨_, mem_rows.1 hl', rfl, by simp [codeMv, Fact.head],
            by simp [Fact.vals, Val.ident?]⟩))))
    hnv.1 hnv.2, zsOf_nil' rfl, Zof_nil' rfl]
  simp [outsOf, codeMv]

theorem invoke_mv_fail (hK : TF n r c oI oS oD oM σ.F) (hxa : x ∈ σ.alloc) (hpa : p ∈ σ.alloc) {ℓ : Str}
    (hf : firstFail L0 (codeMv n r c).G (progS σ.F (codeMv n r c).Rd) (P0of q (aM x p i) []) = some ℓ) :
    invoke L0 σ q oM (aM x p i) [] zf = .fail ℓ :=
  invoke_eq_fail hK.opM rfl (tooBig_zero rfl _) (argIds_mv x p i hxa hpa) hf

end Mv

end Quintessence.C44.AccTR
