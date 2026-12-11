import Quintessence.C44.Accommodation2.GREval

/-!
# `K_gr`: `invoke` of the four programs on every state satisfying `GF` (F-015)

Status: **Machine-checked**, symbolic (every state, principal, allocator choice).
`GF v e aV rV aE rE F`: the programs are installed and sealed, rows are typed,
every guard on `Vtx`/`Edge` is an own guard with constraint `C1` or `C2`, and both
constraints hold (`Fn1`, `EndsOK`). Under `GF`:

* `invoke_addV` / `invoke_addV_inadm`: `addVertex(l)` returns `ok` with the minted
  vertex `z = zf(0, [])` (post-state `F ∪ {Vtx(z, l)}`) iff the choice is admissible;
* `invoke_remV_present` / `_absent`, `invoke_addE_ok` / `_absent`,
  `invoke_remE_present` / `_absent`: the other programs, success or `fail("absent")`;
* row characterisations of the post-states (`rows_addV`, `rows_remV_v`, `rows_remV_e`,
  `rows_addE`, `rows_remE`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Quintessence.C44.AccGR

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C44.Acc2

structure GF (v e aV rV aE rE : Nat) (F : List FactL) : Prop where
  ve : v ≠ e
  opAV : findOp F aV = some (codeAddV v)
  opRV : findOp F rV = some (codeRemV v e)
  opAE : findOp F aE = some (codeAddE v e)
  opRE : findOp F rE = some (codeRemE e)
  sV1 : Fact.seal v aV ∈ F
  sV2 : Fact.seal v rV ∈ F
  sE1 : Fact.seal e rV ∈ F
  sE2 : Fact.seal e aE ∈ F
  sE3 : Fact.seal e rE ∈ F
  typV : ∀ t ∈ rows F v, ∃ i l, t = [Val.id i, Val.str l]
  typE : ∀ t ∈ rows F e, ∃ i l j, t = [Val.id i, Val.str l, Val.id j]
  guards : ∀ c q g κ, Fact.guard c q g κ ∈ F → (v ∈ scope L0 κ ∨ e ∈ scope L0 κ) →
    g = SELF ∧ (κ = c1F (.post v) ∨ κ = c2F (.post v) (.post e))
  fn : Fn1 (rows F v)
  ends : EndsOK (rows F v) (rows F e)

/-! ## Generic pieces -/

theorem live_of_row {F : List FactL} {h z : Nat} {vs : List Val} (hf : Fact.user h vs ∈ F) (hz : Val.id z ∈ vs) :
    z ∈ live L0 F :=
  mem_live.2 ⟨_, hf, by simp only [Fact.idents, List.mem_cons, List.mem_filterMap]; exact Or.inr ⟨_, hz, rfl⟩⟩

theorem shape_w {code : Code Formula Query} {args : List Val} {w : List (Nat × List Val)}
    (hW : code.Wsig = []) (h : wellShaped code args w = true) : sortsMatch code.Asig args = true ∧ w = [] := by
  simp only [wellShaped, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases w with
  | nil => rfl
  | cons e _ => have := h.2 e (by simp); simp [hW] at this

theorem sm1 {s : Srt} {args : List Val} (h : sortsMatch [s] args = true) : ∃ a, args = [a] ∧ a.srt? = some s := by
  match args, h with
  | [a], h => exact ⟨a, rfl, by simpa [sortsMatch] using h⟩
  | [], h => simp [sortsMatch] at h
  | _ :: _ :: _, h => simp [sortsMatch] at h

theorem sm3 {s1 s2 s3 : Srt} {args : List Val} (h : sortsMatch [s1, s2, s3] args = true) :
    ∃ a b c, args = [a, b, c] ∧ a.srt? = some s1 ∧ b.srt? = some s2 ∧ c.srt? = some s3 := by
  match args, h with
  | [a, b, c], h => simp [sortsMatch] at h; exact ⟨a, b, c, rfl, h.1, h.2.1, h.2.2⟩
  | [], h => simp [sortsMatch] at h
  | [_], h => simp [sortsMatch] at h
  | [_, _], h => simp [sortsMatch] at h
  | _ :: _ :: _ :: _ :: _, h => simp [sortsMatch] at h

theorem argIds_of_ok {σ σ' : St} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)} {outs : Outs} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h : invoke L0 σ p o args w zf = .ok σ' Z outs) :
    (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true := by
  rw [invoke_core code p o args w zf σ hop] at h
  unfold core9 at h
  by_cases hA : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true
  · exact hA
  · exfalso
    rw [Bool.not_eq_true] at hA
    rw [hA] at h
    simp only [Bool.not_false, ↓reduceIte] at h
    split at h
    · cases h
    · split at h <;> cases h

theorem gf_noveto {v e aV rV aE rE : Nat} {F F' dm dp : List FactL} {p o : Nat} (hK : GF v e aV rV aE rE F)
    (hd : ∀ f ∈ dm ++ dp, f.head = v ∨ f.head = e) (h1 : Fn1 (rows F' v)) (h2 : EndsOK (rows F' v) (rows F' e)) :
    vetoB L0 F F' dm dp p o = [] ∧ vetoV L0 F F' dm dp p o = [] := by
  have hsc : ∀ κ, touches (scope L0 κ) (dm ++ dp) = true → v ∈ scope L0 κ ∨ e ∈ scope L0 κ := by
    intro κ ht
    obtain ⟨f, hf, hs⟩ := touches_iff.1 ht
    rcases hd f hf with h | h <;> rw [h] at hs
    · exact Or.inl hs
    · exact Or.inr hs
  refine ⟨vetoB_nil' (fun c q g κ hm ht => (hK.guards c q g κ hm (hsc κ ht)).1),
    vetoV_nil' (fun c q g κ hm ht => ?_)⟩
  obtain ⟨hg, hκ⟩ := hK.guards c q g κ hm (hsc κ ht)
  refine ⟨hg, ?_⟩
  rcases hκ with rfl | rfl
  · exact eval_c1.2 h1
  · exact eval_c2.2 h2

theorem firstFail_one {G : Formula} {S : Struct} {P : Params} :
    firstFail L0 [(absentL, G)] S P = if eval G S P then none else some absentL := by
  simp only [firstFail, List.findSome?, L0]
  by_cases h : eval G S P = true <;> simp [h]

/-! ## `addVertex` -/

section AddV
variable {v e aV rV aE rE : Nat} {σ : St} (p : Nat) (l : Str) (zf : Nat × List Val → Nat)

theorem Tof_addV : Tof (codeAddV v) p [.str l] [] σ.F = [(0, [])] := by
  simp [Tof, mintReqs, codeAddV, List.zipIdx, evalQ_qNew (P := P0of p [.str l] []) (by rfl), dedup]

theorem Zof_addV : Zof (codeAddV v) p [.str l] [] zf σ.F = [(0, [], zf (0, []))] := by
  simp [Zof, Tof_addV p l]

theorem zsOf_addV : zsOf (codeAddV v) p [.str l] [] zf σ.F = [zf (0, [])] := by
  simp [zsOf, Zof_addV p l zf]

theorem insOf_addV : insOf (codeAddV v) p [.str l] [] zf σ.F = [.user v [.id (zf (0, [])), .str l]] := by
  have hq := evalQ_qInsV (S := progS σ.F [v]) (P := P1of (codeAddV v) p [.str l] [] zf σ.F) rfl (Zof_addV p l zf)
  show deltaFacts L0 (codeAddV v) [(v, qInsV)] (progS σ.F [v]) (P1of (codeAddV v) p [.str l] [] zf σ.F) = _
  simp [deltaFacts, L0, hq, show (codeAddV v).W = [v] from rfl, show (codeAddV v).Rd = [v] from rfl]

theorem delOf_addV : delOf (codeAddV v) p [.str l] [] zf σ.F = [] := by
  simp [delOf, deltaFacts, codeAddV]

theorem mem_addV {g : FactL} : g ∈ FpOf (codeAddV v) p [.str l] [] zf σ.F ↔
    g ∈ σ.F ∨ g = .user v [.id (zf (0, [])), .str l] := by
  unfold FpOf
  rw [delOf_addV, insOf_addV, mem_applyΔ]
  simp

theorem outsOf_addV : outsOf (codeAddV v) p [.str l] [] zf σ.F = [[[.id (zf (0, []))]]] := by
  have hq : ∀ S, evalQ qOutZ S (P1of (codeAddV v) p [.str l] [] zf σ.F) = [[.id (zf (0, []))]] :=
    fun S => evalQ_qOutZ rfl (Zof_addV p l zf)
  simp [outsOf, hq, show (codeAddV v).Out = [qOutZ] from rfl]

theorem rows_addV_v {t : List Val} : t ∈ rows (FpOf (codeAddV v) p [.str l] [] zf σ.F) v ↔
    t ∈ rows σ.F v ∨ t = [.id (zf (0, [])), .str l] := by
  rw [mem_rows, mem_addV, mem_rows]; simp

theorem rows_addV_e (hve : v ≠ e) {t : List Val} : t ∈ rows (FpOf (codeAddV v) p [.str l] [] zf σ.F) e ↔
    t ∈ rows σ.F e := by
  rw [mem_rows, mem_addV, mem_rows]; simp [Ne.symm hve]

theorem invoke_addV (hK : GF v e aV rV aE rE σ.F)
    (hadm : admissible L0 σ (litsI aV [.str l] []) [zf (0, [])] = true) :
    invoke L0 σ p aV [.str l] [] zf =
      .ok ⟨FpOf (codeAddV v) p [.str l] [] zf σ.F, σ.alloc ++ [zf (0, [])]⟩ [(0, [], zf (0, []))]
        [[[.id (zf (0, []))]]] := by
  have hzl : zf (0, []) ∉ live L0 σ.F := ((admissible_iff.1 hadm).2 _ (by simp)).2.1
  have hd : ∀ f ∈ dmOf (codeAddV v) p [.str l] [] zf σ.F ++ dpOf (codeAddV v) p [.str l] [] zf σ.F,
      f = .user v [.id (zf (0, [])), .str l] := by
    intro f hf
    rcases Acc.dmdp_sub _ _ _ _ _ _ hf with h | h
    · rw [delOf_addV] at h; cases h
    · rw [insOf_addV] at h; simpa using h
  have hnv := gf_noveto (p := p) (o := aV) hK (fun f hf => Or.inl (by rw [hd f hf]; rfl))
    (F' := FpOf (codeAddV v) p [.str l] [] zf σ.F) ?_ ?_
  · rw [invoke_eq_ok hK.opAV rfl (tooBig_zero rfl _) (by simp [argIdents, Val.ident?])
      (by simp [firstFail, codeAddV]) (by rw [zsOf_addV]; exact hadm)
      (Acc.HOf_nil _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simp [sealedBy, Fact.head, hK.sV1]))
      (IOf_nil' (fun f hf i hi => by
        rw [hd f (List.mem_append_right _ hf)] at hi
        simp [Fact.vals, Val.ident?] at hi
        exact Or.inr (by rw [zsOf_addV]; simp [hi])))
      hnv.1 hnv.2, zsOf_addV, Zof_addV, outsOf_addV]
  · intro a b b' ha hb hb' h1 h2
    rw [rows_addV_v] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hK.fn a b b' ha hb hb' h1 h2
    · simp at h2; obtain ⟨rfl, rfl⟩ := h2
      exact absurd (live_of_row (mem_rows.1 h1) (by simp)) hzl
    · simp at h1; obtain ⟨rfl, rfl⟩ := h1
      exact absurd (live_of_row (mem_rows.1 h2) (by simp)) hzl
    · simp at h1 h2; rw [h1.2, h2.2]
  · intro u l' w hu hl hw h
    rw [rows_addV_e p l zf hK.ve] at h
    obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := hK.ends u l' w hu hl hw h
    exact ⟨⟨a, ha, (rows_addV_v p l zf).2 (Or.inl h1)⟩, ⟨b, hb, (rows_addV_v p l zf).2 (Or.inl h2)⟩⟩

theorem invoke_addV_inadm (hK : GF v e aV rV aE rE σ.F)
    (hadm : admissible L0 σ (litsI aV [.str l] []) [zf (0, [])] = false) :
    invoke L0 σ p aV [.str l] [] zf = .inadmissible :=
  invoke_eq_inadm hK.opAV rfl (tooBig_zero rfl _) (by simp [argIdents, Val.ident?])
    (by simp [firstFail, codeAddV]) (by rw [zsOf_addV]; exact hadm)

end AddV

/-! ## `removeVertex` -/

section RemV
variable {v e aV rV aE rE : Nat} {σ : St} (p x : Nat) (zf : Nat × List Val → Nat)

theorem Tof_nil {code : Code Formula Query} (hN : code.N = []) {args : List Val} {F : List FactL} :
    Tof code p args [] F = [] := by
  simp [Tof, mintReqs, hN, dedup]

theorem zsOf_nil {code : Code Formula Query} (hN : code.N = []) {args : List Val} {F : List FactL} :
    zsOf code p args [] zf F = [] := by
  simp [zsOf, Zof, Tof_nil p hN]

theorem adm_nil {o : Nat} {args : List Val} : admissible L0 σ (litsI o args []) [] = true := by
  simp [admissible, fresh]

theorem gV_iff (hK : GF v e aV rV aE rE σ.F) {H : List Nat} (hv : v ∈ H) {args : List Val} {i x : Nat}
    (ha : args.getD i .bot = .id x) :
    eval (gV v i) (progS σ.F H) (P0of p args []) = true ↔ ∃ l, [Val.id x, l] ∈ rows σ.F v := by
  rw [eval_gV (by show (args.getD i .bot).isBot = false; rw [ha]; rfl)]
  simp only [P0of, ha, progS, hv, ↓reduceIte]
  constructor
  · rintro ⟨l, _, h⟩; exact ⟨l, h⟩
  · rintro ⟨l, h⟩
    obtain ⟨i, l', he⟩ := hK.typV _ h
    simp only [List.cons.injEq] at he
    obtain ⟨_, rfl, _⟩ := he
    exact ⟨_, rfl, h⟩

theorem insOf_remV : insOf (codeRemV v e) p [.id x] [] zf σ.F = [] := by
  simp [insOf, deltaFacts, codeRemV]

theorem P1of_args {code : Code Formula Query} {p : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {F : List FactL} : (P1of code p args w zf F).args = args := rfl

theorem mem_delOf_remV (hK : GF v e aV rV aE rE σ.F) {f : FactL} :
    f ∈ delOf (codeRemV v e) p [.id x] [] zf σ.F ↔
      (∃ t ∈ rows σ.F v, t[0]? = some (.id x) ∧ f = .user v t) ∨
      (∃ t ∈ rows σ.F e, (t[0]? = some (.id x) ∨ t[2]? = some (.id x)) ∧ f = .user e t) := by
  unfold delOf
  rw [mem_deltaFacts, show (codeRemV v e).Dl = [(v, qDelV v), (e, qDelEinc e)] from rfl,
    show (codeRemV v e).Rd = [v, e] from rfl, show (codeRemV v e).W = [v, e] from rfl]
  constructor
  · rintro ⟨ent, hent, _, _, vs, hvs, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hent
    rcases hent with rfl | rfl
    · obtain ⟨l, _, hm, rfl, _⟩ := mem_qDelV.1 hvs
      rw [P1of_args] at hm
      simp [progS] at hm
      exact Or.inl ⟨[.id x, l], hm, rfl, by rw [P1of_args]; rfl⟩
    · obtain ⟨u, l, w, _, _, _, hm, hor, rfl⟩ := mem_qDelEinc.1 hvs
      rw [P1of_args] at hor
      simp [progS] at hm
      simp at hor
      refine Or.inr ⟨[u, l, w], hm, ?_, rfl⟩
      rcases hor with rfl | rfl <;> simp
  · rintro (⟨t, ht, h0, rfl⟩ | ⟨t, ht, h0, rfl⟩)
    · obtain ⟨i, l, rfl⟩ := hK.typV t ht
      have hi : i = x := by simpa using h0
      subst hi
      have hq : [Val.id i, .str l] ∈ evalQ (qDelV v) (progS σ.F [v, e]) (P1of (codeRemV v e) p [.id i] [] zf σ.F) :=
        mem_qDelV.2 ⟨.str l, rfl, by rw [P1of_args]; simpa [progS] using ht, by rw [P1of_args]; rfl, rfl⟩
      exact ⟨(v, qDelV v), by simp, by simp, by simp, _, hq, rfl⟩
    · obtain ⟨i, l, j, rfl⟩ := hK.typE t ht
      have hq : [Val.id i, .str l, .id j] ∈ evalQ (qDelEinc e) (progS σ.F [v, e])
          (P1of (codeRemV v e) p [.id x] [] zf σ.F) :=
        mem_qDelEinc.2 ⟨.id i, .str l, .id j, rfl, rfl, rfl, by simpa [progS] using ht,
          by rw [P1of_args]; simpa using h0, rfl⟩
      exact ⟨(e, qDelEinc e), by simp, by simp, by simp, _, hq, rfl⟩

theorem mem_remV (hK : GF v e aV rV aE rE σ.F) {g : FactL} :
    g ∈ FpOf (codeRemV v e) p [.id x] [] zf σ.F ↔ g ∈ σ.F ∧ g ∉ delOf (codeRemV v e) p [.id x] [] zf σ.F := by
  unfold FpOf
  rw [insOf_remV, mem_applyΔ]
  simp

theorem rows_remV_v (hK : GF v e aV rV aE rE σ.F) {t : List Val} :
    t ∈ rows (FpOf (codeRemV v e) p [.id x] [] zf σ.F) v ↔ t ∈ rows σ.F v ∧ t[0]? ≠ some (.id x) := by
  rw [mem_rows, mem_remV p x zf hK, mem_delOf_remV p x zf hK, ← mem_rows]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h0 => h2 (Or.inl ⟨t, h1, h0, rfl⟩)⟩
  · rintro ⟨h1, h0⟩
    refine ⟨h1, ?_⟩
    rintro (⟨t', _, h0', he⟩ | ⟨t', _, _, he⟩)
    · simp only [Fact.user.injEq, true_and] at he; subst he; exact h0 h0'
    · simp only [Fact.user.injEq] at he; exact hK.ve he.1

theorem rows_remV_e (hK : GF v e aV rV aE rE σ.F) {t : List Val} :
    t ∈ rows (FpOf (codeRemV v e) p [.id x] [] zf σ.F) e ↔
      t ∈ rows σ.F e ∧ t[0]? ≠ some (.id x) ∧ t[2]? ≠ some (.id x) := by
  rw [mem_rows, mem_remV p x zf hK, mem_delOf_remV p x zf hK, ← mem_rows]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h0 => h2 (Or.inr ⟨t, h1, Or.inl h0, rfl⟩), fun h0 => h2 (Or.inr ⟨t, h1, Or.inr h0, rfl⟩)⟩
  · rintro ⟨h1, h0, h2⟩
    refine ⟨h1, ?_⟩
    rintro (⟨t', _, _, he⟩ | ⟨t', _, h0', he⟩)
    · simp only [Fact.user.injEq] at he; exact hK.ve he.1.symm
    · simp only [Fact.user.injEq, true_and] at he; subst he
      rcases h0' with h | h
      · exact h0 h
      · exact h2 h

theorem invoke_remV_present (hK : GF v e aV rV aE rE σ.F) (hp : ∃ l, [Val.id x, l] ∈ rows σ.F v)
    (hx : x ∈ σ.alloc) :
    invoke L0 σ p rV [.id x] [] zf =
      .ok ⟨FpOf (codeRemV v e) p [.id x] [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  have hd : ∀ f ∈ dmOf (codeRemV v e) p [.id x] [] zf σ.F ++ dpOf (codeRemV v e) p [.id x] [] zf σ.F,
      f ∈ delOf (codeRemV v e) p [.id x] [] zf σ.F := by
    intro f hf
    rcases Acc.dmdp_sub _ _ _ _ _ _ hf with h | h
    · exact h
    · rw [insOf_remV] at h; cases h
  have hhd : ∀ f ∈ dmOf (codeRemV v e) p [.id x] [] zf σ.F ++ dpOf (codeRemV v e) p [.id x] [] zf σ.F,
      f.head = v ∨ f.head = e := by
    intro f hf
    rcases (mem_delOf_remV p x zf hK).1 (hd f hf) with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnv := gf_noveto (p := p) (o := rV) hK hhd (F' := FpOf (codeRemV v e) p [.id x] [] zf σ.F) ?_ ?_
  · have hZ : Zof (codeRemV v e) p [.id x] [] zf σ.F = [] := by simp [Zof, Tof_nil p (code := codeRemV v e) rfl]
    rw [invoke_eq_ok hK.opRV rfl (tooBig_zero rfl _) (by simp [argIdents, Val.ident?, hx])
      (by show firstFail L0 [(absentL, gV v 0)] (progS σ.F [v, e]) (P0of p [.id x] []) = none
          rw [firstFail_one, if_pos ((gV_iff p hK (by simp) rfl).2 hp)])
      (by rw [zsOf_nil p zf (code := codeRemV v e) rfl]; exact adm_nil)
      (Acc.HOf_nil _ _ _ _ _ _ _ (fun f hf => by
        rcases hhd f hf with h | h <;> rw [h]
        · simp [sealedBy, Fact.head, hK.sV2]
        · simp [sealedBy, Fact.head, hK.sE1]))
      (IOf_nil' (fun f hf => by
        have := Acc.dp_sub _ _ _ _ _ _ hf; rw [insOf_remV] at this; cases this))
      hnv.1 hnv.2, zsOf_nil p zf (code := codeRemV v e) rfl, hZ]
    simp [outsOf, codeRemV]
  · intro a b b' ha hb hb' h1 h2
    exact hK.fn a b b' ha hb hb' ((rows_remV_v p x zf hK).1 h1).1 ((rows_remV_v p x zf hK).1 h2).1
  · intro u l w hu hl hw h
    obtain ⟨h, h0, h2⟩ := (rows_remV_e p x zf hK).1 h
    obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h3⟩⟩ := hK.ends u l w hu hl hw h
    exact ⟨⟨a, ha, (rows_remV_v p x zf hK).2 ⟨h1, by simpa using h0⟩⟩,
      ⟨b, hb, (rows_remV_v p x zf hK).2 ⟨h3, by simpa using h2⟩⟩⟩

theorem invoke_remV_absent (hK : GF v e aV rV aE rE σ.F) (hp : ¬ ∃ l, [Val.id x, l] ∈ rows σ.F v)
    (hx : x ∈ σ.alloc) : invoke L0 σ p rV [.id x] [] zf = .fail absentL :=
  invoke_eq_fail hK.opRV rfl (tooBig_zero rfl _) (by simp [argIdents, Val.ident?, hx])
    (by show firstFail L0 [(absentL, gV v 0)] (progS σ.F [v, e]) (P0of p [.id x] []) = some absentL
        rw [firstFail_one, if_neg (fun h => hp ((gV_iff p hK (by simp) rfl).1 h))])

end RemV

/-! ## `addEdge` -/

section AddE
variable {v e aV rV aE rE : Nat} {σ : St} (p a b : Nat) (l : Str) (zf : Nat × List Val → Nat)

theorem insOf_addE : insOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F = [.user e [.id a, .str l, .id b]] := by
  have hq := evalQ_qInsE (S := progS σ.F [v, e]) (P := P1of (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F)
    rfl rfl rfl rfl
  show deltaFacts L0 (codeAddE v e) [(e, qInsE)] (progS σ.F [v, e]) (P1of (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F) = _
  simp [deltaFacts, L0, hq, show (codeAddE v e).W = [e] from rfl, show (codeAddE v e).Rd = [v, e] from rfl]

theorem delOf_addE : delOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F = [] := by
  simp [delOf, deltaFacts, codeAddE]

theorem mem_addE {g : FactL} : g ∈ FpOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F ↔
    g ∈ σ.F ∨ g = .user e [.id a, .str l, .id b] := by
  unfold FpOf
  rw [delOf_addE, insOf_addE, mem_applyΔ]
  simp

theorem rows_addE_e {t : List Val} : t ∈ rows (FpOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F) e ↔
    t ∈ rows σ.F e ∨ t = [.id a, .str l, .id b] := by
  rw [mem_rows, mem_addE, mem_rows]; simp

theorem rows_addE_v (hve : v ≠ e) {t : List Val} :
    t ∈ rows (FpOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F) v ↔ t ∈ rows σ.F v := by
  rw [mem_rows, mem_addE, mem_rows]; simp [hve]

theorem gAddE_iff (hK : GF v e aV rV aE rE σ.F) :
    eval (.conj (gV v 0) (gV v 2)) (progS σ.F (codeAddE v e).Rd) (P0of p [.id a, .str l, .id b] []) = true ↔
      (∃ l, [Val.id a, l] ∈ rows σ.F v) ∧ (∃ l, [Val.id b, l] ∈ rows σ.F v) := by
  rw [eval_gAddE (by simp [P0of, Val.isBot]) (by simp [P0of, Val.isBot])]
  simp only [P0of, progS, codeAddE, List.mem_cons, true_or, ↓reduceIte, List.getD_cons_zero,
    List.getD_cons_succ]
  constructor
  · rintro ⟨⟨l1, _, h1⟩, ⟨l2, _, h2⟩⟩; exact ⟨⟨l1, h1⟩, ⟨l2, h2⟩⟩
  · rintro ⟨⟨l1, h1⟩, ⟨l2, h2⟩⟩
    obtain ⟨_, l1', he1⟩ := hK.typV _ h1
    obtain ⟨_, l2', he2⟩ := hK.typV _ h2
    simp only [List.cons.injEq] at he1 he2
    obtain ⟨_, rfl, _⟩ := he1
    obtain ⟨_, rfl, _⟩ := he2
    exact ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩

theorem invoke_addE_ok (hK : GF v e aV rV aE rE σ.F)
    (hp : (∃ l, [Val.id a, l] ∈ rows σ.F v) ∧ (∃ l, [Val.id b, l] ∈ rows σ.F v))
    (ha : a ∈ σ.alloc) (hb : b ∈ σ.alloc) :
    invoke L0 σ p aE [.id a, .str l, .id b] [] zf =
      .ok ⟨FpOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  have hd : ∀ f ∈ dmOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F ++
      dpOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F, f = .user e [.id a, .str l, .id b] := by
    intro f hf
    rcases Acc.dmdp_sub _ _ _ _ _ _ hf with h | h
    · rw [delOf_addE] at h; cases h
    · rw [insOf_addE] at h; simpa using h
  have hnv := gf_noveto (p := p) (o := aE) hK (fun f hf => Or.inr (by rw [hd f hf]; rfl))
    (F' := FpOf (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F) ?_ ?_
  · have hZ : Zof (codeAddE v e) p [.id a, .str l, .id b] [] zf σ.F = [] := by simp [Zof, Tof_nil p (code := codeAddE v e) rfl]
    rw [invoke_eq_ok hK.opAE rfl (tooBig_zero rfl _) (by simp [argIdents, Val.ident?, ha, hb])
      (by show firstFail L0 [(absentL, .conj (gV v 0) (gV v 2))] (progS σ.F (codeAddE v e).Rd) (P0of p [.id a, .str l, .id b] []) = none
          rw [firstFail_one, if_pos ((gAddE_iff p a b l hK).2 hp)])
      (by rw [zsOf_nil p zf (code := codeAddE v e) rfl]; exact adm_nil)
      (Acc.HOf_nil _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simp [sealedBy, Fact.head, hK.sE2]))
      (IOf_nil' (fun f hf i hi => by
        rw [hd f (List.mem_append_right _ hf)] at hi
        simp [Fact.vals, Val.ident?] at hi
        refine Or.inl (mem_liveRd.2 (Or.inr ?_))
        obtain ⟨⟨l1, h1⟩, ⟨l2, h2⟩⟩ := hp
        rcases hi with rfl | rfl
        · exact ⟨_, mem_rows.1 h1, rfl, by simp [codeAddE, Fact.head], by simp [Fact.vals, Val.ident?]⟩
        · exact ⟨_, mem_rows.1 h2, rfl, by simp [codeAddE, Fact.head], by simp [Fact.vals, Val.ident?]⟩))
      hnv.1 hnv.2, zsOf_nil p zf (code := codeAddE v e) rfl, hZ]
    simp [outsOf, codeAddE]
  · intro a' b' b'' ha' hb' hb'' h1 h2
    exact hK.fn a' b' b'' ha' hb' hb'' ((rows_addE_v p a b l zf hK.ve).1 h1) ((rows_addE_v p a b l zf hK.ve).1 h2)
  · intro u l' w hu hl hw h
    rcases (rows_addE_e p a b l zf).1 h with h | h
    · obtain ⟨⟨c, hc, h1⟩, ⟨d, hd', h3⟩⟩ := hK.ends u l' w hu hl hw h
      exact ⟨⟨c, hc, (rows_addE_v p a b l zf hK.ve).2 h1⟩, ⟨d, hd', (rows_addE_v p a b l zf hK.ve).2 h3⟩⟩
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨⟨l1, h1⟩, ⟨l2, h2⟩⟩ := hp
      obtain ⟨_, l1', he1⟩ := hK.typV _ h1
      obtain ⟨_, l2', he2⟩ := hK.typV _ h2
      simp only [List.cons.injEq] at he1 he2
      obtain ⟨_, rfl, _⟩ := he1
      obtain ⟨_, rfl, _⟩ := he2
      exact ⟨⟨_, rfl, (rows_addE_v p _ _ _ zf hK.ve).2 h1⟩, ⟨_, rfl, (rows_addE_v p _ _ _ zf hK.ve).2 h2⟩⟩

theorem invoke_addE_absent (hK : GF v e aV rV aE rE σ.F)
    (hp : ¬ ((∃ l, [Val.id a, l] ∈ rows σ.F v) ∧ (∃ l, [Val.id b, l] ∈ rows σ.F v)))
    (ha : a ∈ σ.alloc) (hb : b ∈ σ.alloc) :
    invoke L0 σ p aE [.id a, .str l, .id b] [] zf = .fail absentL :=
  invoke_eq_fail hK.opAE rfl (tooBig_zero rfl _) (by simp [argIdents, Val.ident?, ha, hb])
    (by show firstFail L0 [(absentL, .conj (gV v 0) (gV v 2))] (progS σ.F (codeAddE v e).Rd) (P0of p [.id a, .str l, .id b] []) = some absentL
        rw [firstFail_one, if_neg (fun h => hp ((gAddE_iff p a b l hK).1 h))])

end AddE

/-! ## `removeEdge` -/

section RemE
variable {v e aV rV aE rE : Nat} {σ : St} (p a b : Nat) (l : Str) (zf : Nat × List Val → Nat)

theorem insOf_remE : insOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F = [] := by
  simp [insOf, deltaFacts, codeRemE]

theorem mem_delOf_remE {f : FactL} : f ∈ delOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F ↔
    [Val.id a, .str l, .id b] ∈ rows σ.F e ∧ f = .user e [.id a, .str l, .id b] := by
  unfold delOf
  rw [mem_deltaFacts]
  simp only [codeRemE, List.mem_singleton]
  constructor
  · rintro ⟨_, rfl, _, _, vs, hvs, rfl⟩
    obtain ⟨rfl, hm⟩ := (mem_qDelE1 (e := e) (P := P1of (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F)
      rfl rfl rfl rfl).1 hvs
    exact ⟨by simpa [progS] using hm, rfl⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨_, rfl, by simp, by simp, _, (mem_qDelE1 rfl rfl rfl rfl).2 ⟨rfl, by simpa [progS] using hm⟩, rfl⟩

theorem rows_remE {t : List Val} : t ∈ rows (FpOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F) e ↔
    t ∈ rows σ.F e ∧ t ≠ [.id a, .str l, .id b] := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, insOf_remE, mem_delOf_remE, ← mem_rows]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · refine ⟨h1, fun he => h2 ⟨he ▸ h1, by rw [he]⟩⟩
    · cases h
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1, fun ⟨_, he⟩ => h2 (by simpa using he)⟩

theorem rows_remE_v (hve : v ≠ e) {t : List Val} :
    t ∈ rows (FpOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F) v ↔ t ∈ rows σ.F v := by
  unfold FpOf
  rw [mem_rows, mem_applyΔ, insOf_remE, mem_delOf_remE, ← mem_rows]
  simp [hve]

theorem gEdge_iff :
    eval (.rel (.pre e) [.arg 0, .arg 1, .arg 2]) (progS σ.F (codeRemE e).Rd) (P0of p [.id a, .str l, .id b] []) = true ↔
      [Val.id a, .str l, .id b] ∈ rows σ.F e := by
  rw [eval_gEdge (P := P0of p [.id a, .str l, .id b] []) rfl rfl rfl rfl]
  simp [progS, codeRemE]

theorem invoke_remE_present (hK : GF v e aV rV aE rE σ.F) (hp : [Val.id a, .str l, .id b] ∈ rows σ.F e)
    (ha : a ∈ σ.alloc) (hb : b ∈ σ.alloc) :
    invoke L0 σ p rE [.id a, .str l, .id b] [] zf =
      .ok ⟨FpOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F, σ.alloc ++ []⟩ [] [] := by
  have hd : ∀ f ∈ dmOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F ++
      dpOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F, f = .user e [.id a, .str l, .id b] := by
    intro f hf
    rcases Acc.dmdp_sub _ _ _ _ _ _ hf with h | h
    · exact ((mem_delOf_remE p a b l zf).1 h).2
    · rw [insOf_remE] at h; cases h
  have hnv := gf_noveto (p := p) (o := rE) hK (fun f hf => Or.inr (by rw [hd f hf]; rfl))
    (F' := FpOf (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F) ?_ ?_
  · have hZ : Zof (codeRemE e) p [.id a, .str l, .id b] [] zf σ.F = [] := by simp [Zof, Tof_nil p (code := codeRemE e) rfl]
    rw [invoke_eq_ok hK.opRE rfl (tooBig_zero rfl _) (by simp [argIdents, Val.ident?, ha, hb])
      (by show firstFail L0 [(absentL, .rel (.pre e) [.arg 0, .arg 1, .arg 2])] (progS σ.F (codeRemE e).Rd) (P0of p [.id a, .str l, .id b] []) = none
          rw [firstFail_one, if_pos ((gEdge_iff p a b l).2 hp)])
      (by rw [zsOf_nil p zf (code := codeRemE e) rfl]; exact adm_nil)
      (Acc.HOf_nil _ _ _ _ _ _ _ (fun f hf => by rw [hd f hf]; simp [sealedBy, Fact.head, hK.sE3]))
      (IOf_nil' (fun f hf => by
        have := Acc.dp_sub _ _ _ _ _ _ hf; rw [insOf_remE] at this; cases this))
      hnv.1 hnv.2, zsOf_nil p zf (code := codeRemE e) rfl, hZ]
    simp [outsOf, codeRemE]
  · intro a' b' b'' ha' hb' hb'' h1 h2
    exact hK.fn a' b' b'' ha' hb' hb'' ((rows_remE_v p a b l zf hK.ve).1 h1) ((rows_remE_v p a b l zf hK.ve).1 h2)
  · intro u l' w hu hl hw h
    obtain ⟨⟨c, hc, h1⟩, ⟨d, hd', h3⟩⟩ := hK.ends u l' w hu hl hw ((rows_remE p a b l zf).1 h).1
    exact ⟨⟨c, hc, (rows_remE_v p a b l zf hK.ve).2 h1⟩, ⟨d, hd', (rows_remE_v p a b l zf hK.ve).2 h3⟩⟩

theorem invoke_remE_absent (hK : GF v e aV rV aE rE σ.F) (hp : [Val.id a, .str l, .id b] ∉ rows σ.F e)
    (ha : a ∈ σ.alloc) (hb : b ∈ σ.alloc) :
    invoke L0 σ p rE [.id a, .str l, .id b] [] zf = .fail absentL :=
  invoke_eq_fail hK.opRE rfl (tooBig_zero rfl _) (by simp [argIdents, Val.ident?, ha, hb])
    (by show firstFail L0 [(absentL, .rel (.pre e) [.arg 0, .arg 1, .arg 2])] (progS σ.F (codeRemE e).Rd) (P0of p [.id a, .str l, .id b] []) = some absentL
        rw [firstFail_one, if_neg (fun h => hp ((gEdge_iff p a b l).1 h))])

end RemE

end Quintessence.C44.AccGR
