import Quintessence.C44.Accommodation2.TBSum

/-!
# `K_tb`: `invoke` of `code_insert`, `code_update`, `code_delete` (F-015)

Status: **Machine-checked**, symbolic (every state satisfying `TF`, every principal,
every allocator choice `zf`). `TF R T oI oU oD F` packages: the three programs and
their seals on `Row`, `Total`; typed rows; every guard whose scope meets `{Row, Total}`
is an own guard with constraint `C1`, `C2` or `C_tot`; and the three constraints
themselves (functional rows, unique keys, `Total = Σ val`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc2

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc

/-- The maintained-`Total` invariant (`C_tot` read on `F|Row`, `F|Total`). -/
def TotOK (X Y : List (List Val)) : Prop :=
  (X = [] ∧ Y = []) ∨ ∃ z, [Val.int z] ∈ Y ∧ (∀ z', [Val.int z'] ∈ Y → z' = z) ∧ z = sumSet vOf X

structure TF (R T oI oU oD : Nat) (F : List FactL) : Prop where
  RT : R ≠ T
  opI : findOp F oI = some (codeIns R T)
  opU : findOp F oU = some (codeUpd R T)
  opD : findOp F oD = some (codeDel R T)
  sI : Fact.seal R oI ∈ F ∧ Fact.seal T oI ∈ F
  sU : Fact.seal R oU ∈ F ∧ Fact.seal T oU ∈ F
  sD : Fact.seal R oD ∈ F ∧ Fact.seal T oD ∈ F
  typR : Typ3 (rows F R)
  typT : Typ1 (rows F T)
  guards : ∀ c q g κ, Fact.guard c q g κ ∈ F → (R ∈ scope L0 κ ∨ T ∈ scope L0 κ) →
    g = SELF ∧ (κ = C1 R ∨ κ = C2 R ∨ κ = cTotF R T)
  fn : Fn1s (rows F R)
  key : Key2s (rows F R)
  tot : TotOK (rows F R) (rows F T)

/-! ## Generic pieces -/

theorem L0_evalQ : L0.evalQ = evalQ := rfl

theorem rows_FpOf {code : Code Formula Query} {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {F : List FactL} {h : Nat} {t : List Val} :
    t ∈ rows (FpOf code p args w zf F) h ↔
      (t ∈ rows F h ∧ Fact.user h t ∉ delOf code p args w zf F) ∨ Fact.user h t ∈ insOf code p args w zf F := by
  rw [mem_rows, FpOf, mem_applyΔ, mem_rows]

theorem scope_C1 (R : Nat) : scope L0 (C1 R) = [R, R] := rfl
theorem scope_C2 (R : Nat) : scope L0 (C2 R) = [R, R] := rfl

theorem stateC_C1 (R : Nat) : L0.stateC (C1 R) = true := rfl
theorem stateC_C2 (R : Nat) : L0.stateC (C2 R) = true := rfl
theorem stateC_cTot (R T : Nat) : L0.stateC (cTotF R T) = true := rfl

theorem fn_of_typ {X : List (List Val)} (hT : Typ3 X)
    (h : ∀ i k v k' v', [Val.id i, .str k, .int v] ∈ X → [Val.id i, .str k', .int v'] ∈ X → k = k' ∧ v = v') :
    Fn1s X := by
  intro r k v k' v' sr sk sv sk' sv' h1 h2
  obtain ⟨i, rfl⟩ := srt_id sr
  obtain ⟨a, rfl⟩ := srt_str sk
  obtain ⟨b, rfl⟩ := srt_int sv
  obtain ⟨a', rfl⟩ := srt_str sk'
  obtain ⟨b', rfl⟩ := srt_int sv'
  obtain ⟨e1, e2⟩ := h i a b a' b' h1 h2
  subst e1; subst e2; exact ⟨rfl, rfl⟩

theorem key_of_typ {X : List (List Val)} (hT : Typ3 X)
    (h : ∀ i i' k v v', [Val.id i, .str k, .int v] ∈ X → [Val.id i', .str k, .int v'] ∈ X → i = i') :
    Key2s X := by
  intro r r' k v v' sr sr' sk sv sv' h1 h2
  obtain ⟨i, rfl⟩ := srt_id sr
  obtain ⟨i', rfl⟩ := srt_id sr'
  obtain ⟨a, rfl⟩ := srt_str sk
  obtain ⟨b, rfl⟩ := srt_int sv
  obtain ⟨b', rfl⟩ := srt_int sv'
  rw [h i i' a b b' h1 h2]

/-- No veto when the post-state satisfies the three constraints. -/
theorem vetoes_nil {R T oI oU oD : Nat} {F F' dm dp : List FactL} {p o : Nat} (hK : TF R T oI oU oD F)
    (hd : ∀ f ∈ dm ++ dp, f.head = R ∨ f.head = T)
    (h3 : Typ3 (rows F' R)) (h1 : Typ1 (rows F' T)) (hfn : Fn1s (rows F' R)) (hkey : Key2s (rows F' R))
    (htot : TotOK (rows F' R) (rows F' T)) :
    vetoB L0 F F' dm dp p o = [] ∧ vetoV L0 F F' dm dp p o = [] := by
  have hsc : ∀ κ, touches (scope L0 κ) (dm ++ dp) = true → R ∈ scope L0 κ ∨ T ∈ scope L0 κ := by
    intro κ ht
    obtain ⟨f, hf, hh⟩ := touches_iff.1 ht
    rcases hd f hf with e | e <;> rw [e] at hh
    · exact Or.inl hh
    · exact Or.inr hh
  refine ⟨vetoB_nil' fun c q g κ hm ht => (hK.guards c q g κ hm (hsc κ ht)).1,
    vetoV_nil' fun c q g κ hm ht => ?_⟩
  obtain ⟨hg, hκ⟩ := hK.guards c q g κ hm (hsc κ ht)
  refine ⟨hg, ?_⟩
  rcases hκ with rfl | rfl | rfl
  · exact eval_inv1F_iff.2 hfn
  · exact eval_inv2F_iff.2 hkey
  · exact (eval_cTot_iff (S := conS F F' dm dp) h3 h1).2 htot

theorem HOf_nil2 {code : Code Formula Query} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {F : List FactL} {R T : Nat}
    (hd : ∀ f ∈ dmOf code p args w zf F ++ dpOf code p args w zf F, f.head = R ∨ f.head = T)
    (s1 : Fact.seal R o ∈ F) (s2 : Fact.seal T o ∈ F) : HOf code p o args w zf F = [] :=
  HOf_nil _ _ _ _ _ _ _ fun f hf => by
    rcases hd f hf with e | e <;> rw [e] <;> simpa [sealedBy]

theorem heads_of {code : Code Formula Query} {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {F : List FactL} {R T : Nat}
    (hdel : ∀ f ∈ delOf code p args w zf F, f.head = R ∨ f.head = T)
    (hins : ∀ f ∈ insOf code p args w zf F, f.head = R ∨ f.head = T) :
    ∀ f ∈ dmOf code p args w zf F ++ dpOf code p args w zf F, f.head = R ∨ f.head = T := by
  intro f hf
  rcases dmdp_sub _ _ _ _ _ _ hf with h | h
  · exact hdel f h
  · exact hins f h

/-- `Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))` picks out exactly `Σ val`. -/
theorem totOr0_iff {X Y : List (List Val)} (hT : Typ1 Y) (htot : TotOK X Y) (z0 : Int) :
    ([Val.int z0] ∈ Y ∨ (z0 = 0 ∧ ¬ ∃ y, y.srt? = some .int ∧ [y] ∈ Y)) ↔ z0 = sumSet vOf X := by
  rcases htot with ⟨rfl, rfl⟩ | ⟨z, hz, hu, hzs⟩
  · simp [sumSet_nil]
  · constructor
    · rintro (h | ⟨_, h⟩)
      · rw [← hzs]; exact hu z0 h
      · exact absurd ⟨.int z, rfl, hz⟩ h
    · intro e; left; rw [e, ← hzs]; exact hz

theorem tot_some {X Y : List (List Val)} (htot : TotOK X Y) (hne : X ≠ []) :
    ∃ z, [Val.int z] ∈ Y ∧ (∀ z', [Val.int z'] ∈ Y → z' = z) ∧ z = sumSet vOf X := by
  rcases htot with ⟨h, _⟩ | h
  · exact absurd h hne
  · exact h

theorem P0_args0 {p : Nat} {a : Val} {as : List Val} : (P0of p (a :: as) []).args.getD 0 .bot = a := rfl
theorem P0_args1 {p : Nat} {a b : Val} {as : List Val} : (P0of p (a :: b :: as) []).args.getD 1 .bot = b := rfl

theorem progS_R {F : List FactL} {R T : Nat} : progS F [R, T] (.pre R) = rows F R := by simp [progS]
theorem progS_T {F : List FactL} {R T : Nat} : progS F [R, T] (.pre T) = rows F T := by simp [progS]

/-! ## `code_insert` -/

section Ins
variable {R T : Nat} (p : Nat) (k : Str) (d : Int) (zf : Nat × List Val → Nat) (F : List FactL)

theorem evalQ_qNew {P : Params} {S : Struct} (h0 : P.args.getD 0 .bot = .str k) : evalQ qNew S P = [[]] := by
  rw [show qNew = ⟨[], [], trueA⟩ from rfl, evalQ_trueA h0]; rfl

theorem Tof_ins : Tof (codeIns R T) p [.str k, .int d] [] F = [(0, [])] := by
  simp only [Tof, mintReqs, codeIns, List.zipIdx, List.zipIdx_cons, List.zipIdx_nil, List.map,
    evalQ_qNew k P0_args0]
  rw [show L0.evalQ qNew (progS F [R, T]) (P0of p [.str k, .int d] []) = [[]] from evalQ_qNew k P0_args0]
  rfl

theorem zs_ins : zsOf (codeIns R T) p [.str k, .int d] [] zf F = [zf (0, [])] := by
  simp [zsOf, Zof, Tof_ins]

theorem P1_ins : P1of (codeIns R T) p [.str k, .int d] [] zf F =
    ⟨[.str k, .int d], [], [(0, [], zf (0, []))], .prin p, none⟩ := by
  simp [P1of, Zof, Tof_ins, P0of]

theorem mem_delIns {f : FactL} : f ∈ delOf (codeIns R T) p [.str k, .int d] [] zf F ↔
    ∃ x, x.srt? = some .int ∧ [x] ∈ rows F T ∧ f = .user T [x] := by
  unfold delOf
  rw [mem_deltaFacts]
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codeIns, List.mem_singleton] at he; subst he
    obtain ⟨x, hx, hm, rfl⟩ := mem_qTotAll.1 hvs
    exact ⟨x, hx, by simpa [progS, codeIns] using hm, rfl⟩
  · rintro ⟨x, hx, hm, rfl⟩
    refine ⟨(T, qTotAll T), by simp [codeIns], by simp [codeIns], by simp [codeIns], [x], ?_, rfl⟩
    exact mem_qTotAll.2 ⟨x, hx, by simpa [progS, codeIns] using hm, rfl⟩

theorem mem_insIns {f : FactL} : f ∈ insOf (codeIns R T) p [.str k, .int d] [] zf F ↔
    f = .user R [.id (zf (0, [])), .str k, .int d] ∨
    ∃ z0, ([Val.int z0] ∈ rows F T ∨ (z0 = 0 ∧ ¬ ∃ y, y.srt? = some .int ∧ [y] ∈ rows F T)) ∧
      f = .user T [.int (z0 + d)] := by
  unfold insOf
  rw [mem_deltaFacts, P1_ins]
  have hR : L0.evalQ qInsR (progS F (codeIns R T).Rd) ⟨[.str k, .int d], [], [(0, [], zf (0, []))], .prin p, none⟩ =
      [[.id (zf (0, [])), .str k, .int d]] := by
    show evalQ _ _ _ = _
    rw [show qInsR = ⟨[], [.mint 0 [], .arg 0, .arg 1], trueA⟩ from rfl, evalQ_trueA (k := k) rfl]
    simp [evalT, mintLookup, noBot, Val.isBot]
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codeIns, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · dsimp only at hvs; rw [hR] at hvs; simp at hvs; subst hvs; exact Or.inl rfl
    · obtain ⟨z, hz, rfl⟩ := (mem_qTotIns rfl).1 hvs
      refine Or.inr ⟨z, ?_, rfl⟩
      simpa [progS, codeIns] using hz
  · rintro (rfl | ⟨z0, hz, rfl⟩)
    · exact ⟨(R, qInsR), by simp [codeIns], by simp [codeIns], by simp [codeIns], _, by dsimp only; rw [hR]; simp, rfl⟩
    · refine ⟨(T, qTotIns T), by simp [codeIns], by simp [codeIns], by simp [codeIns], _,
        (mem_qTotIns rfl).2 ⟨z0, by simpa [progS, codeIns] using hz, rfl⟩, rfl⟩

theorem outs_ins : outsOf (codeIns R T) p [.str k, .int d] [] zf F = [[[.id (zf (0, []))]]] := by
  unfold outsOf
  rw [P1_ins]
  simp only [codeIns, List.map]
  rw [show qOutZ = ⟨[], [.mint 0 []], trueA⟩ from rfl, evalQ_trueA rfl]
  simp [evalT, mintLookup, noBot, Val.isBot]

variable {oI oU oD : Nat}

theorem rowsR_ins (hK : TF R T oI oU oD F) (t : List Val) :
    t ∈ rows (FpOf (codeIns R T) p [.str k, .int d] [] zf F) R ↔
      t ∈ rows F R ∨ t = [.id (zf (0, [])), .str k, .int d] := by
  rw [rows_FpOf, mem_delIns, mem_insIns]
  have hRT := hK.RT
  constructor
  · rintro (⟨h, _⟩ | h | ⟨_, _, h⟩)
    · exact Or.inl h
    · simp at h; exact Or.inr h
    · simp at h; exact absurd h.1 hRT
  · rintro (h | rfl)
    · refine Or.inl ⟨h, ?_⟩
      rintro ⟨x, _, _, he⟩; simp at he; exact hRT he.1
    · exact Or.inr (Or.inl rfl)

theorem rowsT_ins (hK : TF R T oI oU oD F) (t : List Val) :
    t ∈ rows (FpOf (codeIns R T) p [.str k, .int d] [] zf F) T ↔
      t = [.int (sumSet vOf (rows F R) + d)] := by
  rw [rows_FpOf, mem_delIns, mem_insIns]
  have hRT := hK.RT
  constructor
  · rintro (⟨h, hn⟩ | h | ⟨z0, hz, h⟩)
    · obtain ⟨z, rfl⟩ := hK.typT t h
      exact absurd ⟨.int z, rfl, h, rfl⟩ hn
    · simp at h; exact absurd h.1.symm hRT
    · simp at h; subst h
      rw [(totOr0_iff hK.typT hK.tot z0).1 hz]
  · rintro rfl
    exact Or.inr (Or.inr ⟨_, (totOr0_iff hK.typT hK.tot _).2 rfl, rfl⟩)

theorem heads_ins (hK : TF R T oI oU oD F) :
    ∀ f ∈ dmOf (codeIns R T) p [.str k, .int d] [] zf F ++ dpOf (codeIns R T) p [.str k, .int d] [] zf F,
      f.head = R ∨ f.head = T :=
  heads_of (fun f hf => by obtain ⟨_, _, _, rfl⟩ := (mem_delIns p k d zf F).1 hf; exact Or.inr rfl)
    (fun f hf => by
      rcases (mem_insIns p k d zf F).1 hf with rfl | ⟨_, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl)

/-- A fresh Ident is not the entity of any row. -/
theorem fresh_not_row {alloc : List Nat} {ls : List Nat} {z : Nat}
    (hadm : admissible L0 ⟨F, alloc⟩ ls [z] = true) : ∀ t ∈ rows F R, Val.id z ∉ t := by
  intro t ht hz
  simp only [admissible, fresh, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_append, not_or] at hadm
  apply hadm.2.1.2
  refine List.mem_flatMap.2 ⟨.user R t, mem_rows.1 ht, ?_⟩
  simp only [Fact.idents, List.mem_cons, List.mem_filterMap]
  exact Or.inr ⟨.id z, hz, rfl⟩

/-- **`insert(k, d)` on a state with no row of key `k`**: returns `ok`, with the new
entity `z = zf(0, ())` (the allocator's choice) as its only output. -/
theorem invoke_ins (hK : TF R T oI oU oD F) (alloc : List Nat)
    (hnk : ¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R)
    (hadm : admissible L0 ⟨F, alloc⟩ (litsI oI [.str k, .int d] []) [zf (0, [])] = true) :
    invoke L0 ⟨F, alloc⟩ p oI [.str k, .int d] [] zf =
      .ok ⟨FpOf (codeIns R T) p [.str k, .int d] [] zf F, alloc ++ [zf (0, [])]⟩
        [(0, [], zf (0, []))] [[[.id (zf (0, []))]]] := by
  have hfr := fresh_not_row F hadm (R := R)
  have hR := rowsR_ins p k d zf F hK
  have hT := rowsT_ins p k d zf F hK
  have hd := heads_ins p k d zf F hK
  have h3 : Typ3 (rows (FpOf (codeIns R T) p [.str k, .int d] [] zf F) R) := by
    intro t ht
    rcases (hR t).1 ht with h | rfl
    · exact hK.typR t h
    · exact ⟨_, _, _, rfl⟩
  have h1 : Typ1 (rows (FpOf (codeIns R T) p [.str k, .int d] [] zf F) T) := by
    intro t ht; rw [(hT t).1 ht]; exact ⟨_, rfl⟩
  have hfn : Fn1s (rows (FpOf (codeIns R T) p [.str k, .int d] [] zf F) R) := by
    apply fn_of_typ h3
    intro i a b a' b' e1 e2
    rcases (hR _).1 e1 with e1 | e1 <;> rcases (hR _).1 e2 with e2 | e2
    · obtain ⟨x, y⟩ := hK.fn _ _ _ _ _ rfl rfl rfl rfl rfl e1 e2
      simp at x y; exact ⟨x, y⟩
    · simp only [List.cons.injEq, Val.id.injEq] at e2; exact absurd (by rw [e2.1]; simp) (hfr _ e1)
    · simp only [List.cons.injEq, Val.id.injEq] at e1; exact absurd (by rw [e1.1]; simp) (hfr _ e2)
    · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, Val.int.injEq] at e1 e2
      exact ⟨e1.2.1.trans e2.2.1.symm, e1.2.2.1.trans e2.2.2.1.symm⟩
  have hkey : Key2s (rows (FpOf (codeIns R T) p [.str k, .int d] [] zf F) R) := by
    apply key_of_typ h3
    intro i i' a b b' e1 e2
    rcases (hR _).1 e1 with e1 | e1 <;> rcases (hR _).1 e2 with e2 | e2
    · have := hK.key _ _ _ _ _ rfl rfl rfl rfl rfl e1 e2; simpa using this
    · simp only [List.cons.injEq, Val.str.injEq] at e2; rw [e2.2.1] at e1; exact absurd ⟨_, _, rfl, rfl, e1⟩ hnk
    · simp only [List.cons.injEq, Val.str.injEq] at e1; rw [e1.2.1] at e2; exact absurd ⟨_, _, rfl, rfl, e2⟩ hnk
    · simp only [List.cons.injEq, Val.id.injEq] at e1 e2; rw [e1.1, e2.1]
  have hnew : [Val.id (zf (0, [])), .str k, .int d] ∉ rows F R := fun h => hfr _ h (by simp)
  have htot : TotOK (rows (FpOf (codeIns R T) p [.str k, .int d] [] zf F) R)
      (rows (FpOf (codeIns R T) p [.str k, .int d] [] zf F) T) := by
    refine Or.inr ⟨_, (hT _).2 rfl, fun z' hz' => ?_, ?_⟩
    · have := (hT _).1 hz'; simp at this; exact this
    · rw [sumSet_add hnew hR]; rfl
  obtain ⟨hB, hV⟩ := vetoes_nil (p := p) (o := oI) hK hd h3 h1 hfn hkey htot
  have hff : firstFail L0 (codeIns R T).G (progS F (codeIns R T).Rd) (P0of p [.str k, .int d] []) = none := by
    have : eval (gDupF R) (progS F [R, T]) (P0of p [.str k, .int d] []) = true :=
      (eval_gDup_iff P0_args0).2 (by rw [progS_R]; exact hnk)
    simp [firstFail, codeIns, L0, this]
  have := invoke_eq_ok (σ := ⟨F, alloc⟩) (zf := zf) hK.opI rfl (tooBig_zero rfl F) rfl hff (by rw [zs_ins]; exact hadm)
    (HOf_nil2 hd hK.sI.1 hK.sI.2)
    (IOf_nil' fun f hf i hi => by
      rcases (mem_insIns p k d zf F).1 (dp_sub _ _ _ _ _ _ hf) with rfl | ⟨_, _, rfl⟩
      · right; rw [zs_ins]; simpa [Fact.vals, Val.ident?] using hi
      · simp [Fact.vals, Val.ident?] at hi)
    (by unfold BOf; exact hB) (by unfold VOf; exact hV)
  rw [this, zs_ins, outs_ins]
  simp [Zof, Tof_ins]

end Ins

/-! ## `code_update`, `code_delete` -/

section UD
variable {R T : Nat} (p : Nat) (x : Nat) (zf : Nat × List Val → Nat) (F : List FactL)

theorem mem_delRT {code : Code Formula Query} {args : List Val}
    (hDl : code.Dl = [(R, qRowOf R), (T, qTotAll T)]) (hW : code.W = [R, T]) (hRd : code.Rd = [R, T])
    (h0 : args.getD 0 .bot = .id x) {f : FactL} :
    f ∈ delOf code p args [] zf F ↔
      (∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ rows F R ∧ f = .user R [.id x, k, v]) ∨
      (∃ y, y.srt? = some .int ∧ [y] ∈ rows F T ∧ f = .user T [y]) := by
  unfold delOf
  rw [mem_deltaFacts, hDl, hW, hRd]
  have h0' : (P1of code p args [] zf F).args.getD 0 .bot = .id x := h0
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · obtain ⟨k, v, hk, hv, hm, rfl⟩ := (mem_qRowOf h0').1 hvs
      exact Or.inl ⟨k, v, hk, hv, by simpa [progS] using hm, rfl⟩
    · obtain ⟨y, hy, hm, rfl⟩ := mem_qTotAll.1 hvs
      exact Or.inr ⟨y, hy, by simpa [progS] using hm, rfl⟩
  · rintro (⟨k, v, hk, hv, hm, rfl⟩ | ⟨y, hy, hm, rfl⟩)
    · exact ⟨(R, qRowOf R), by simp, by simp, by simp, _,
        (mem_qRowOf h0').2 ⟨k, v, hk, hv, by simpa [progS] using hm, rfl⟩, rfl⟩
    · exact ⟨(T, qTotAll T), by simp, by simp, by simp, _,
        mem_qTotAll.2 ⟨y, hy, by simpa [progS] using hm, rfl⟩, rfl⟩

theorem mem_insUpd (d : Int) {f : FactL} : f ∈ insOf (codeUpd R T) p [.id x, .int d] [] zf F ↔
    (∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ rows F R ∧ f = .user R [.id x, k, .int d]) ∨
    (∃ z k v, k.srt? = some .str ∧ [.int z] ∈ rows F T ∧ [.id x, k, .int v] ∈ rows F R ∧
      f = .user T [.int (z - v + d)]) := by
  unfold insOf
  rw [mem_deltaFacts]
  have h0 : (P1of (codeUpd R T) p [.id x, .int d] [] zf F).args.getD 0 .bot = .id x := rfl
  have h1 : (P1of (codeUpd R T) p [.id x, .int d] [] zf F).args.getD 1 .bot = .int d := rfl
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codeUpd, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · obtain ⟨k, v, hk, hv, hm, rfl⟩ := (mem_qRowUpd h0 h1).1 hvs
      exact Or.inl ⟨k, v, hk, hv, by simpa [progS, codeUpd] using hm, rfl⟩
    · obtain ⟨z, k, v, hk, hz, hm, rfl⟩ := (mem_qTotUpd h0 h1).1 hvs
      exact Or.inr ⟨z, k, v, hk, by simpa [progS, codeUpd] using hz, by simpa [progS, codeUpd] using hm, rfl⟩
  · rintro (⟨k, v, hk, hv, hm, rfl⟩ | ⟨z, k, v, hk, hz, hm, rfl⟩)
    · have hm2 : [Val.id x, k, v] ∈ progS F (codeUpd R T).Rd (.pre R) := by
        rw [show (codeUpd R T).Rd = [R, T] from rfl, progS_R]; exact hm
      refine ⟨(R, qRowUpd R), by simp [codeUpd], by simp [codeUpd], by simp [codeUpd], [.id x, k, .int d], ?_, rfl⟩
      exact (mem_qRowUpd h0 h1).2 ⟨k, v, hk, hv, hm2, rfl⟩
    · have hz2 : [Val.int z] ∈ progS F (codeUpd R T).Rd (.pre T) := by rw [show (codeUpd R T).Rd = [R, T] from rfl, progS_T]; exact hz
      have hm2 : [Val.id x, k, .int v] ∈ progS F (codeUpd R T).Rd (.pre R) := by
        rw [show (codeUpd R T).Rd = [R, T] from rfl, progS_R]; exact hm
      refine ⟨(T, qTotUpd R T), by simp [codeUpd], by simp [codeUpd], by simp [codeUpd], [.int (z - v + d)], ?_, rfl⟩
      dsimp only
      rw [L0_evalQ]
      exact (mem_qTotUpd h0 h1).2 ⟨z, k, v, hk, hz2, hm2, rfl⟩

theorem mem_insDel {f : FactL} : f ∈ insOf (codeDel R T) p [.id x] [] zf F ↔
    ∃ z k v, k.srt? = some .str ∧ [.int z] ∈ rows F T ∧ [.id x, k, .int v] ∈ rows F R ∧
      f = .user T [.int (z - v)] := by
  unfold insOf
  rw [mem_deltaFacts]
  have h0 : (P1of (codeDel R T) p [.id x] [] zf F).args.getD 0 .bot = .id x := rfl
  constructor
  · rintro ⟨e, he, _, _, vs, hvs, rfl⟩
    simp only [codeDel, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    obtain ⟨z, k, v, hk, hz, hm, rfl⟩ := (mem_qTotDel h0).1 hvs
    exact ⟨z, k, v, hk, by simpa [progS, codeDel] using hz, by simpa [progS, codeDel] using hm, rfl⟩
  · rintro ⟨z, k, v, hk, hz, hm, rfl⟩
    exact ⟨(T, qTotDel R T), by simp [codeDel], by simp [codeDel], by simp [codeDel], _,
      (mem_qTotDel h0).2 ⟨z, k, v, hk, by simpa [progS, codeDel] using hz, by simpa [progS, codeDel] using hm, rfl⟩,
      rfl⟩

theorem mem_delUpd (d : Int) {f : FactL} : f ∈ delOf (codeUpd R T) p [.id x, .int d] [] zf F ↔
      (∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ rows F R ∧ f = .user R [.id x, k, v]) ∨
      (∃ y, y.srt? = some .int ∧ [y] ∈ rows F T ∧ f = .user T [y]) :=
  mem_delRT (code := codeUpd R T) (args := [.id x, .int d]) p x zf F rfl rfl rfl rfl
theorem mem_delDel {f : FactL} : f ∈ delOf (codeDel R T) p [.id x] [] zf F ↔
      (∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ rows F R ∧ f = .user R [.id x, k, v]) ∨
      (∃ y, y.srt? = some .int ∧ [y] ∈ rows F T ∧ f = .user T [y]) :=
  mem_delRT (code := codeDel R T) (args := [.id x]) p x zf F rfl rfl rfl rfl

variable {oI oU oD : Nat} {k0 : Str} {v0 : Int}

/-- With a present row `(x, k₀, v₀)`, the rows headed by `x` are exactly that row. -/
theorem head_x_iff (hK : TF R T oI oU oD F) (hp : [.id x, .str k0, .int v0] ∈ rows F R) {t : List Val}
    (ht : t ∈ rows F R) : t.head? = some (.id x) ↔ t = [.id x, .str k0, .int v0] := by
  obtain ⟨i, a, b, rfl⟩ := hK.typR t ht
  constructor
  · intro h
    simp only [List.head?_cons, Option.some.injEq, Val.id.injEq] at h; subst h
    obtain ⟨e1, e2⟩ := hK.fn _ _ _ _ _ rfl rfl rfl rfl rfl ht hp
    rw [e1, e2]
  · intro h; simp at h; rw [h.1]; rfl

theorem rowsR_x (hK : TF R T oI oU oD F) {t : List Val} (ht : t ∈ rows F R) :
    (∃ k v, k.srt? = some .str ∧ v.srt? = some .int ∧ [.id x, k, v] ∈ rows F R ∧ t = [.id x, k, v]) ↔
      t.head? = some (.id x) := by
  constructor
  · rintro ⟨k, v, _, _, _, rfl⟩; rfl
  · intro h
    obtain ⟨i, a, b, rfl⟩ := hK.typR t ht
    simp only [List.head?_cons, Option.some.injEq, Val.id.injEq] at h; subst h
    exact ⟨_, _, rfl, rfl, ht, rfl⟩

/-- `Total`'s value when `Row` is non-empty. -/
theorem tot_of_row (hK : TF R T oI oU oD F) (hp : [.id x, .str k0, .int v0] ∈ rows F R) :
    [Val.int (sumSet vOf (rows F R))] ∈ rows F T ∧
      ∀ z', [Val.int z'] ∈ rows F T → z' = sumSet vOf (rows F R) := by
  obtain ⟨z, hz, hu, rfl⟩ := tot_some hK.tot (List.ne_nil_of_mem hp)
  exact ⟨hz, hu⟩

theorem rowsR_upd (hK : TF R T oI oU oD F) (hp : [.id x, .str k0, .int v0] ∈ rows F R) (d : Int) (t : List Val) :
    t ∈ rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) R ↔
      (t ∈ rows F R ∧ t.head? ≠ some (.id x)) ∨ t = [.id x, .str k0, .int d] := by
  rw [rows_FpOf, mem_delUpd, mem_insUpd]
  have hRT := hK.RT
  constructor
  · rintro (⟨h, hn⟩ | ⟨k, v, _, _, hm, h⟩ | ⟨_, _, _, _, _, _, h⟩)
    · refine Or.inl ⟨h, fun hh => hn (Or.inl ?_)⟩
      obtain ⟨k, v, a, b, c, e⟩ := (rowsR_x x F hK h).2 hh
      exact ⟨k, v, a, b, c, by rw [e]⟩
    · simp only [Fact.user.injEq, true_and] at h; subst h
      have := (head_x_iff x F hK hp hm).1 rfl
      simp only [List.cons.injEq] at this
      right; rw [this.2.1]
    · simp at h; exact absurd h.1 hRT
  · rintro (⟨h, hn⟩ | rfl)
    · refine Or.inl ⟨h, ?_⟩
      rintro (⟨k, v, _, _, _, he⟩ | ⟨y, _, _, he⟩)
      · simp only [Fact.user.injEq, true_and] at he; subst he; exact hn rfl
      · simp at he; exact hRT he.1
    · exact Or.inr (Or.inl ⟨_, _, rfl, rfl, hp, rfl⟩)

theorem rowsT_upd (hK : TF R T oI oU oD F) (hp : [.id x, .str k0, .int v0] ∈ rows F R) (d : Int) (t : List Val) :
    t ∈ rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) T ↔
      t = [.int (sumSet vOf (rows F R) - v0 + d)] := by
  rw [rows_FpOf, mem_delUpd, mem_insUpd]
  have hRT := hK.RT
  obtain ⟨hz, hu⟩ := tot_of_row x F hK hp
  constructor
  · rintro (⟨h, hn⟩ | ⟨_, _, _, _, _, h⟩ | ⟨z, k, v, _, hz', hm, h⟩)
    · obtain ⟨z, rfl⟩ := hK.typT t h
      exact absurd (Or.inr ⟨_, rfl, h, rfl⟩) hn
    · simp at h; exact absurd h.1.symm hRT
    · simp only [Fact.user.injEq, true_and] at h; subst h
      rw [hu z hz']
      obtain ⟨_, e⟩ := hK.fn _ _ _ _ _ rfl (by obtain ⟨_, _, _, e⟩ := hK.typR _ hm; simp at e; rw [e.2.1]; rfl)
        rfl rfl rfl hm hp
      simp at e; rw [e]
  · rintro rfl
    exact Or.inr (Or.inr ⟨_, _, _, rfl, hz, hp, rfl⟩)

theorem rowsR_del (hK : TF R T oI oU oD F) (t : List Val) :
    t ∈ rows (FpOf (codeDel R T) p [.id x] [] zf F) R ↔ t ∈ rows F R ∧ t.head? ≠ some (.id x) := by
  rw [rows_FpOf, mem_delDel, mem_insDel]
  have hRT := hK.RT
  constructor
  · rintro (⟨h, hn⟩ | ⟨_, _, _, _, _, _, h⟩)
    · refine ⟨h, fun hh => hn (Or.inl ?_)⟩
      obtain ⟨k, v, a, b, c, e⟩ := (rowsR_x x F hK h).2 hh
      exact ⟨k, v, a, b, c, by rw [e]⟩
    · simp at h; exact absurd h.1 hRT
  · rintro ⟨h, hn⟩
    refine Or.inl ⟨h, ?_⟩
    rintro (⟨k, v, _, _, _, he⟩ | ⟨y, _, _, he⟩)
    · simp only [Fact.user.injEq, true_and] at he; subst he; exact hn rfl
    · simp at he; exact hRT he.1

theorem rowsT_del (hK : TF R T oI oU oD F) (hp : [.id x, .str k0, .int v0] ∈ rows F R) (t : List Val) :
    t ∈ rows (FpOf (codeDel R T) p [.id x] [] zf F) T ↔ t = [.int (sumSet vOf (rows F R) - v0)] := by
  rw [rows_FpOf, mem_delDel, mem_insDel]
  have hRT := hK.RT
  obtain ⟨hz, hu⟩ := tot_of_row x F hK hp
  constructor
  · rintro (⟨h, hn⟩ | ⟨z, k, v, _, hz', hm, h⟩)
    · obtain ⟨z, rfl⟩ := hK.typT t h
      exact absurd (Or.inr ⟨_, rfl, h, rfl⟩) hn
    · simp only [Fact.user.injEq, true_and] at h; subst h
      rw [hu z hz']
      obtain ⟨_, e⟩ := hK.fn _ _ _ _ _ rfl (by obtain ⟨_, _, _, e⟩ := hK.typR _ hm; simp at e; rw [e.2.1]; rfl)
        rfl rfl rfl hm hp
      simp at e; rw [e]
  · rintro rfl
    exact Or.inr ⟨_, _, _, rfl, hz, hp, rfl⟩

/-- `Σ val` without the row `(x, k₀, v₀)`. -/
theorem sum_minus (hK : TF R T oI oU oD F) (hp : [.id x, .str k0, .int v0] ∈ rows F R) {l : List (List Val)}
    (hl : ∀ t, t ∈ l ↔ t ∈ rows F R ∧ t.head? ≠ some (.id x)) :
    sumSet vOf (rows F R) = sumSet vOf l + v0 := by
  have := sumSet_remove (f := vOf) hp (l' := l) (fun t => by
    rw [hl]
    constructor
    · rintro ⟨h, hn⟩; exact ⟨h, fun e => hn (by rw [e]; rfl)⟩
    · rintro ⟨h, hn⟩; exact ⟨h, fun hh => hn ((head_x_iff x F hK hp h).1 hh)⟩)
  rw [this]; rfl

theorem liveRd_x (hp : [.id x, .str k0, .int v0] ∈ rows F R) (T : Nat) : x ∈ liveRd [R, T] F := by
  simp only [liveRd, List.mem_append, List.mem_flatMap, List.mem_filter]
  right
  exact ⟨.user R [.id x, .str k0, .int v0], ⟨mem_rows.1 hp, by simp [Fact.isUser, Fact.head]⟩,
    by simp [Fact.vals, Val.ident?]⟩

theorem gAbs_true (hp : [.id x, .str k0, .int v0] ∈ rows F R) {args : List Val} (h0 : args.getD 0 .bot = .id x) :
    eval (gAbsF R) (progS F [R, T]) (P0of p args []) = true :=
  (eval_gAbs_iff h0).2 ⟨_, _, rfl, rfl, by rw [progS_R]; exact hp⟩

theorem gAbs_false (hK : TF R T oI oU oD F) (hp : ¬ ∃ k v, [.id x, k, v] ∈ rows F R) {args : List Val}
    (h0 : args.getD 0 .bot = .id x) : eval (gAbsF R) (progS F [R, T]) (P0of p args []) = false := by
  cases e : eval (gAbsF R) (progS F [R, T]) (P0of p args [])
  · rfl
  · obtain ⟨k, v, _, _, hm⟩ := (eval_gAbs_iff h0).1 e
    rw [progS_R] at hm
    exact absurd ⟨k, v, hm⟩ hp

/-- **`update(x, d)` with a present row `(x, k₀, v₀)`.** -/
theorem invoke_upd (hK : TF R T oI oU oD F) (alloc : List Nat) (d : Int) (hx : x ∈ alloc)
    (hp : [.id x, .str k0, .int v0] ∈ rows F R) :
    invoke L0 ⟨F, alloc⟩ p oU [.id x, .int d] [] zf =
      .ok ⟨FpOf (codeUpd R T) p [.id x, .int d] [] zf F, alloc ++ []⟩ [] [] := by
  have hR := rowsR_upd p x zf F hK hp d
  have hT := rowsT_upd p x zf F hK hp d
  have hd : ∀ f ∈ dmOf (codeUpd R T) p [.id x, .int d] [] zf F ++ dpOf (codeUpd R T) p [.id x, .int d] [] zf F,
      f.head = R ∨ f.head = T :=
    heads_of (fun f hf => by
        rcases (mem_delUpd p x zf F d).1 hf with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl)
      (fun f hf => by
        rcases (mem_insUpd p x zf F d).1 hf with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl)
  have h3 : Typ3 (rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) R) := by
    intro t ht
    rcases (hR t).1 ht with ⟨h, _⟩ | rfl
    · exact hK.typR t h
    · exact ⟨_, _, _, rfl⟩
  have h1 : Typ1 (rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) T) := by
    intro t ht; rw [(hT t).1 ht]; exact ⟨_, rfl⟩
  have hfn : Fn1s (rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) R) := by
    apply fn_of_typ h3
    intro i a b a' b' e1 e2
    rcases (hR _).1 e1 with ⟨e1, n1⟩ | e1 <;> rcases (hR _).1 e2 with ⟨e2, n2⟩ | e2
    · obtain ⟨x1, y1⟩ := hK.fn _ _ _ _ _ rfl rfl rfl rfl rfl e1 e2
      simp at x1 y1; exact ⟨x1, y1⟩
    · simp only [List.cons.injEq, Val.id.injEq] at e2; rw [e2.1] at n1; exact absurd rfl n1
    · simp only [List.cons.injEq, Val.id.injEq] at e1; rw [e1.1] at n2; exact absurd rfl n2
    · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq, Val.int.injEq] at e1 e2
      exact ⟨e1.2.1.trans e2.2.1.symm, e1.2.2.1.trans e2.2.2.1.symm⟩
  have hkey : Key2s (rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) R) := by
    apply key_of_typ h3
    intro i i' a b b' e1 e2
    rcases (hR _).1 e1 with ⟨e1, n1⟩ | e1 <;> rcases (hR _).1 e2 with ⟨e2, n2⟩ | e2
    · have := hK.key _ _ _ _ _ rfl rfl rfl rfl rfl e1 e2; simpa using this
    · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq] at e2
      rw [e2.2.1] at e1
      have := hK.key _ _ _ _ _ rfl rfl rfl rfl rfl e1 hp
      simp at this; rw [this] at n1; exact absurd rfl n1
    · simp only [List.cons.injEq, Val.id.injEq, Val.str.injEq] at e1
      rw [e1.2.1] at e2
      have := hK.key _ _ _ _ _ rfl rfl rfl rfl rfl e2 hp
      simp at this; rw [this] at n2; exact absurd rfl n2
    · simp only [List.cons.injEq, Val.id.injEq] at e1 e2; rw [e1.1, e2.1]
  have htot : TotOK (rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) R)
      (rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) T) := by
    refine Or.inr ⟨_, (hT _).2 rfl, fun z' hz' => ?_, ?_⟩
    · have := (hT _).1 hz'; simp at this; exact this
    · rw [sum_minus x F hK hp (l := (rows F R).filter (fun t => decide (t.head? ≠ some (.id x))))
        (fun t => by simp [List.mem_filter])]
      have hnew : [Val.id x, .str k0, .int d] ∉ (rows F R).filter (fun t => decide (t.head? ≠ some (.id x))) := by
        simp
      rw [sumSet_add hnew (l' := rows (FpOf (codeUpd R T) p [.id x, .int d] [] zf F) R) (fun t => by
        rw [hR]; simp [List.mem_filter])]
      simp [vOf, Val.toInt]
  obtain ⟨hB, hV⟩ := vetoes_nil (p := p) (o := oU) hK hd h3 h1 hfn hkey htot
  have hff : firstFail L0 (codeUpd R T).G (progS F (codeUpd R T).Rd) (P0of p [.id x, .int d] []) = none := by
    have := gAbs_true p x F hp (T := T) (args := [.id x, .int d]) rfl
    simp [firstFail, codeUpd, L0, this]
  have hz : zsOf (codeUpd R T) p [.id x, .int d] [] zf F = [] := by simp [zsOf, Zof, Tof, mintReqs, codeUpd]
  have := invoke_eq_ok (σ := ⟨F, alloc⟩) (zf := zf) hK.opU rfl (tooBig_zero rfl F)
    (by simp [argIdents, Val.ident?, hx]) hff (by rw [hz]; rfl)
    (HOf_nil2 hd hK.sU.1 hK.sU.2)
    (IOf_nil' fun f hf i hi => by
      rcases (mem_insUpd p x zf F d).1 (dp_sub _ _ _ _ _ _ hf) with ⟨k, v, hk, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
      · obtain ⟨s, rfl⟩ := srt_str hk
        simp [Fact.vals, Val.ident?] at hi; rw [hi]
        left; exact liveRd_x x F hp T
      · simp [Fact.vals, Val.ident?] at hi)
    (by unfold BOf; exact hB) (by unfold VOf; exact hV)
  rw [this, hz]
  simp [Zof, Tof, mintReqs, codeUpd, outsOf]

/-- **`delete(x)` with a present row `(x, k₀, v₀)`.** -/
theorem invoke_del (hK : TF R T oI oU oD F) (alloc : List Nat) (hx : x ∈ alloc)
    (hp : [.id x, .str k0, .int v0] ∈ rows F R) :
    invoke L0 ⟨F, alloc⟩ p oD [.id x] [] zf =
      .ok ⟨FpOf (codeDel R T) p [.id x] [] zf F, alloc ++ []⟩ [] [] := by
  have hR := rowsR_del p x zf F hK
  have hT := rowsT_del p x zf F hK hp
  have hd : ∀ f ∈ dmOf (codeDel R T) p [.id x] [] zf F ++ dpOf (codeDel R T) p [.id x] [] zf F,
      f.head = R ∨ f.head = T :=
    heads_of (fun f hf => by
        rcases (mem_delDel p x zf F).1 hf with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl)
      (fun f hf => by
        obtain ⟨_, _, _, _, _, _, rfl⟩ := (mem_insDel p x zf F).1 hf
        exact Or.inr rfl)
  have h3 : Typ3 (rows (FpOf (codeDel R T) p [.id x] [] zf F) R) := fun t ht => hK.typR t ((hR t).1 ht).1
  have h1 : Typ1 (rows (FpOf (codeDel R T) p [.id x] [] zf F) T) := by
    intro t ht; rw [(hT t).1 ht]; exact ⟨_, rfl⟩
  have hfn : Fn1s (rows (FpOf (codeDel R T) p [.id x] [] zf F) R) :=
    fun r k v k' v' a b c d e h1 h2 => hK.fn r k v k' v' a b c d e ((hR _).1 h1).1 ((hR _).1 h2).1
  have hkey : Key2s (rows (FpOf (codeDel R T) p [.id x] [] zf F) R) :=
    fun r r' k v v' a b c d e h1 h2 => hK.key r r' k v v' a b c d e ((hR _).1 h1).1 ((hR _).1 h2).1
  have htot : TotOK (rows (FpOf (codeDel R T) p [.id x] [] zf F) R) (rows (FpOf (codeDel R T) p [.id x] [] zf F) T) := by
    refine Or.inr ⟨_, (hT _).2 rfl, fun z' hz' => ?_, ?_⟩
    · have := (hT _).1 hz'; simp at this; exact this
    · rw [sum_minus x F hK hp (l := rows (FpOf (codeDel R T) p [.id x] [] zf F) R) hR]
      simp
  obtain ⟨hB, hV⟩ := vetoes_nil (p := p) (o := oD) hK hd h3 h1 hfn hkey htot
  have hff : firstFail L0 (codeDel R T).G (progS F (codeDel R T).Rd) (P0of p [.id x] []) = none := by
    have := gAbs_true p x F hp (T := T) (args := [.id x]) rfl
    simp [firstFail, codeDel, L0, this]
  have hz : zsOf (codeDel R T) p [.id x] [] zf F = [] := by simp [zsOf, Zof, Tof, mintReqs, codeDel]
  have := invoke_eq_ok (σ := ⟨F, alloc⟩) (zf := zf) hK.opD rfl (tooBig_zero rfl F)
    (by simp [argIdents, Val.ident?, hx]) hff (by rw [hz]; rfl)
    (HOf_nil2 hd hK.sD.1 hK.sD.2)
    (IOf_nil' fun f hf i hi => by
      obtain ⟨_, _, _, _, _, _, rfl⟩ := (mem_insDel p x zf F).1 (dp_sub _ _ _ _ _ _ hf)
      simp [Fact.vals, Val.ident?] at hi)
    (by unfold BOf; exact hB) (by unfold VOf; exact hV)
  rw [this, hz]
  simp [Zof, Tof, mintReqs, codeDel, outsOf]

/-- `update` / `delete` on an absent entity fail with `absent`. -/
theorem invoke_upd_absent (hK : TF R T oI oU oD F) (alloc : List Nat) (d : Int) (hx : x ∈ alloc)
    (hp : ¬ ∃ k v, [.id x, k, v] ∈ rows F R) :
    invoke L0 ⟨F, alloc⟩ p oU [.id x, .int d] [] zf = .fail absentL := by
  apply invoke_eq_fail hK.opU rfl (tooBig_zero rfl F) (by simp [argIdents, Val.ident?, hx])
  have := gAbs_false p x F hK hp (T := T) (args := [.id x, .int d]) rfl
  simp [firstFail, codeUpd, L0, this]

theorem invoke_del_absent (hK : TF R T oI oU oD F) (alloc : List Nat) (hx : x ∈ alloc)
    (hp : ¬ ∃ k v, [.id x, k, v] ∈ rows F R) :
    invoke L0 ⟨F, alloc⟩ p oD [.id x] [] zf = .fail absentL := by
  apply invoke_eq_fail hK.opD rfl (tooBig_zero rfl F) (by simp [argIdents, Val.ident?, hx])
  have := gAbs_false p x F hK hp (T := T) (args := [.id x]) rfl
  simp [firstFail, codeDel, L0, this]

end UD

/-- `insert(k, d)` on a duplicate key fails with `dup`. -/
theorem invoke_ins_dup {R T oI oU oD : Nat} {F : List FactL} (hK : TF R T oI oU oD F) (alloc : List Nat)
    (p : Nat) (k : Str) (d : Int) (zf : Nat × List Val → Nat)
    (hdup : ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R) :
    invoke L0 ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .fail dupL := by
  apply invoke_eq_fail hK.opI rfl (tooBig_zero rfl F) (by simp [argIdents, Val.ident?])
  have : eval (gDupF R) (progS F [R, T]) (P0of p [.str k, .int d] []) = false := by
    cases e : eval (gDupF R) (progS F [R, T]) (P0of p [.str k, .int d] [])
    · rfl
    · exact absurd (by rw [progS_R]; exact hdup) ((eval_gDup_iff P0_args0).1 e)
  simp [firstFail, codeIns, L0, this]

/-- `insert(k, d)` with no duplicate: `ok` or (inadmissible choice) `inadmissible`. -/
theorem invoke_ins_any {R T oI oU oD : Nat} {F : List FactL} (hK : TF R T oI oU oD F) (alloc : List Nat)
    (p : Nat) (k : Str) (d : Int) (zf : Nat × List Val → Nat)
    (hnk : ¬ ∃ r v, r.srt? = some .ident ∧ v.srt? = some .int ∧ [r, .str k, v] ∈ rows F R) :
    (∃ σ' Z outs, invoke L0 ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .ok σ' Z outs) ∨
      invoke L0 ⟨F, alloc⟩ p oI [.str k, .int d] [] zf = .inadmissible := by
  cases hadm : admissible L0 ⟨F, alloc⟩ (litsI oI [.str k, .int d] []) [zf (0, [])]
  · right
    apply invoke_eq_inadm hK.opI rfl (tooBig_zero rfl F) (by simp [argIdents, Val.ident?])
    · have : eval (gDupF R) (progS F [R, T]) (P0of p [.str k, .int d] []) = true :=
        (eval_gDup_iff P0_args0).2 (by rw [progS_R]; exact hnk)
      simp [firstFail, codeIns, L0, this]
    · rw [zs_ins]; exact hadm
  · exact Or.inl ⟨_, _, _, invoke_ins p k d zf F hK alloc hnk hadm⟩

/-! ## Inversion: shapes of admitted invocations -/

theorem shape_of {code : Code Formula Query} {args : List Val} {w : List (Nat × List Val)}
    (hW : code.Wsig = []) (h : wellShaped code args w = true) : sortsMatch code.Asig args = true ∧ w = [] := by
  simp only [wellShaped, Bool.and_eq_true, List.all_eq_true, hW] at h
  refine ⟨h.1, ?_⟩
  cases w with
  | nil => rfl
  | cons e _ => have := h.2 e (by simp); simp at this

theorem args_si {args : List Val} (h : sortsMatch [.str, .int] args = true) : ∃ (k : Str) (d : Int), args = [.str k, .int d] := by
  match args, h with
  | [a, b], h =>
    simp [sortsMatch] at h
    obtain ⟨k, rfl⟩ := srt_str h.1
    obtain ⟨d, rfl⟩ := srt_int h.2
    exact ⟨k, d, rfl⟩
  | [], h => simp [sortsMatch] at h
  | [_], h => simp [sortsMatch] at h
  | _ :: _ :: _ :: _, h => simp [sortsMatch] at h

theorem args_ii {args : List Val} (h : sortsMatch [.ident, .int] args = true) : ∃ (x : Nat) (d : Int), args = [.id x, .int d] := by
  match args, h with
  | [a, b], h =>
    simp [sortsMatch] at h
    obtain ⟨x, rfl⟩ := srt_id h.1
    obtain ⟨d, rfl⟩ := srt_int h.2
    exact ⟨x, d, rfl⟩
  | [], h => simp [sortsMatch] at h
  | [_], h => simp [sortsMatch] at h
  | _ :: _ :: _ :: _, h => simp [sortsMatch] at h

theorem args_i {args : List Val} (h : sortsMatch [.ident] args = true) : ∃ x : Nat, args = [.id x] := by
  match args, h with
  | [a], h =>
    simp [sortsMatch] at h
    obtain ⟨x, rfl⟩ := srt_id h
    exact ⟨x, rfl⟩
  | [], h => simp [sortsMatch] at h
  | _ :: _ :: _, h => simp [sortsMatch] at h

end Quintessence.C44.Acc2
