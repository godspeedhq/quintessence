import Quintessence.C43.Checks

/-!
# C-4.3 §4.1 core targets restated to match §4 exactly (part B rows)

Status: **Machine-checked.** New theorems for the part-B rows that read "no" or
"open" on Model-C4.2: B-T1a (`inv_meta`), B-T1b (`inv_type'`), B-T3-perm
(`perm_op`, `perm_grant_irrev`), B-T8b (`foreign_verdict_dependence_L0`), B-T8g
(`inv_gpg`, `exposure_bound`, and the counterexample
`exposure_every_invocation_false`), B-T14c (`fuel_exhaustion`, restated with
`F′` pinned to step 7's post-state, plus the non-vacuity instance
`fuel_exhaustion_instance`), B-T25 (`eval_total_illsorted`,
`atom_illsorted_false`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Quintessence.C43

section Generic
variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-! ## MC-T1(a): Inv-META as one conjunction (B-T1a) -/

/-- **MC-T1(a) (`inv_meta`).** For every reachable σ: no `REL` subject is a meta
head and every `REL` subject is in `Alloc`; no head of any code's `W ∪ Rd` is a
meta head; no head of any guard's scope is a meta head; no user fact has a meta
head. For every admitted meta-commit, `F|user` is unchanged. For every admitted
invocation, the non-user facts are unchanged. -/
theorem inv_meta {L : Logic Fm Qm} :
    (∀ σ : State Fm Qm, Reachable L σ →
      (∀ r q m s, Fact.rel r q m s ∈ σ.F → isMetaHead r = false ∧ r ∈ σ.alloc) ∧
      (∀ o q code, Fact.op o q code ∈ σ.F → ∀ x ∈ code.W ++ code.Rd, isMetaHead x = false) ∧
      (∀ c q g code, Fact.guard c q g code ∈ σ.F → ∀ x ∈ scope L code, isMetaHead x = false) ∧
      (∀ f ∈ σ.F, f.isUser = true → isMetaHead f.head = false)) ∧
    (∀ (σ σ' : State Fm Qm) (p : Nat) (ops : List (MetaOpP Fm Qm)) (M M' : List Nat),
      metaCommitP L σ p ops M = .ok σ' M' → ∀ f : Fact Fm Qm, f.isUser = true → (f ∈ σ'.F ↔ f ∈ σ.F)) ∧
    (∀ (σ σ' : State Fm Qm) (p o : Nat) (args : List Val) (w : List (Nat × List Val))
      (zf : Nat × List Val → Nat) (Z : List (Nat × List Val × Nat)) (outs : List (List (List Val))),
      invoke L σ p o args w zf = .ok σ' Z outs → ∀ g : Fact Fm Qm, g.isUser = false → (g ∈ σ'.F ↔ g ∈ σ.F)) :=
  ⟨fun _ h => MetaInv_reachable h,
   fun _ _ _ _ _ _ h f hf => by obtain ⟨_, _, h, _⟩ := metaCommitP_ok h; exact meta_user h f hf,
   fun _ _ _ _ _ _ _ _ _ h g hg => invoke_nonuser h hg⟩

/-! ## FS-3 / FS-6 permanence (B-T3-perm) -/

theorem op_perm_op {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ∀ o q c, Fact.op o q c ∈ ws.F → Fact.op o q c ∈ ws'.F := by
  intro o q c hr
  cases op <;> simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [addF] <;>
    (try split) <;> simp_all

theorem op_grant_irrev {L : Logic Fm Qm} {p : Nat} {ws ws' : WS Fm Qm} {op : MetaOp Fm Qm}
    (h : applyOp L p ws op = some ws') : ∀ g a b H k b0 b1,
      Fact.grant g a b H k b0 b1 false ∈ ws.F → Fact.grant g a b H k b0 b1 false ∈ ws'.F := by
  intro g a b H k b0 b1 hr
  cases op
  case revoke g' =>
    simp only [applyOp] at h
    cases he : grantOf ws.F g' with
    | none => simp [he] at h
    | some e =>
      simp only [he] at h
      by_cases hc : (decide (e.a = p) && e.rev) = true
      · rw [if_pos hc] at h; cases h
        simp only [List.mem_filter]
        refine ⟨hr, ?_⟩
        by_cases hg : g = g'
        · subst hg
          exfalso
          have hmem : (⟨a, b, H, k, b0, b1, false⟩ : GrantP) ∈ ws.F.filterMap (fun f => match f with
              | .grant g'' a b H kind b0 b1 rev => if g'' = g then some ⟨a, b, H, kind, b0, b1, rev⟩ else none
              | _ => none) := List.mem_filterMap.2 ⟨_, hr, by simp⟩
          have := uniq?_some_unique he _ hmem
          subst this
          simp at hc
        · simp [hg]
      · rw [if_neg hc] at h; cases h
  all_goals
    simp only [applyOp] at h <;>
    (try split at h) <;> (try split at h) <;> (try cases h) <;> simp_all [addF] <;>
    (try split) <;> simp_all

theorem meta_keeps {L : Logic Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) (Q : Fact Fm Qm → Prop)
    (hop : ∀ ws op ws', applyOp L p ws op = some ws' → ∀ f, Q f → f ∈ ws.F → f ∈ ws'.F) :
    ∀ f, Q f → f ∈ σ.F → f ∈ σ'.F := by
  obtain ⟨ws, hws, rfl, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => ∀ f, Q f → f ∈ a.F → f ∈ b.F)
    (fun _ _ _ h => h) (fun a b c hab hbc f hq h => hbc f hq (hab f hq h))
    (fun ws op ws' _ h1 => ⟨trivial, hop ws op ws' h1⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  exact this.2

/-- **FS-3 permanence: `OP` facts are never deleted** (every step, any state). -/
theorem perm_op {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : Step L σ σ') :
    ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F := by
  intro o q c hm
  cases hs with
  | inv p o' args w zf Z outs h => exact (invoke_nonuser h rfl).2 hm
  | mc p ops M h =>
    obtain ⟨_, _, h, _⟩ := metaCommitP_ok h
    exact meta_keeps h (fun f => ∃ o q c, f = .op o q c)
      (fun ws op ws' h1 f ⟨o, q, c, he⟩ hf => by subst he; exact op_perm_op h1 o q c hf) _ ⟨o, q, c, rfl⟩ hm

/-- **FS-3 permanence: an irrevocable `GRANT` is never deleted** (every step, any
state). -/
theorem perm_grant_irrev {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : Step L σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F := by
  intro g a b H k b0 b1 hm
  cases hs with
  | inv p o' args w zf Z outs h => exact (invoke_nonuser h rfl).2 hm
  | mc p ops M h =>
    obtain ⟨_, _, h, _⟩ := metaCommitP_ok h
    exact meta_keeps h (fun f => ∃ g a b H k b0 b1, f = .grant g a b H k b0 b1 false)
      (fun ws op ws' h1 f ⟨g, a, b, H, k, b0, b1, he⟩ hf => by
        subst he; exact op_grant_irrev h1 g a b H k b0 b1 hf) _ ⟨g, a, b, H, k, b0, b1, rfl⟩ hm

theorem steps_perm_op {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : Steps L σ σ') :
    ∀ o q c, Fact.op o q c ∈ σ.F → Fact.op o q c ∈ σ'.F := by
  induction hs with
  | refl => exact fun _ _ _ h => h
  | tail _ h2 ih => exact fun o q c h => perm_op h2 o q c (ih o q c h)

theorem steps_perm_grant_irrev {L : Logic Fm Qm} {σ σ' : State Fm Qm} (hs : Steps L σ σ') :
    ∀ g a b H k b0 b1, Fact.grant g a b H k b0 b1 false ∈ σ.F → Fact.grant g a b H k b0 b1 false ∈ σ'.F := by
  induction hs with
  | refl => exact fun _ _ _ _ _ _ _ h => h
  | tail _ h2 ih => exact fun g a b H k b0 b1 h => perm_grant_irrev h2 g a b H k b0 b1 (ih g a b H k b0 b1 h)

/-! ## MC-T8′(g): Inv-GPG -/

/-- **Inv-GPG (MC-T8′(g)).** In every reachable state, for every `g ≠ self`, at
most one fact `GUARD(·, ·, g, ·)`. -/
theorem inv_gpg {L : Logic Fm Qm} {σ : State Fm Qm} (h : Reachable L σ) :
    ∀ c q g κ c' q' κ', Fact.guard c q g κ ∈ σ.F → Fact.guard c' q' g κ' ∈ σ.F → g ≠ SELF →
      c = c' ∧ q = q' ∧ κ = κ' :=
  (good_reachable h).gpg

end Generic

/-! ## MC-T1(b): Inv-TYPE with `REL[h]` (B-T1b) -/

/-- **MC-T1(b) (`inv_type'`).** For every reachable σ and every user fact
`h(v̄) ∈ F`: `REL[h]` is defined, `relOf F h = some (q, m, s)`, and `v̄` matches `s`. -/
theorem inv_type' {σ : State Formula Query} (h : Reachable L0 σ) :
    ∀ hd vs, Fact.user hd vs ∈ σ.F → ∃ q m s, relOf σ.F hd = some (q, m, s) ∧ sortsMatch s vs = true := by
  intro hd vs hm
  obtain ⟨q, m, s, hr, hs⟩ := inv_type h hd vs hm
  exact ⟨q, m, s, (relOf_iff (inv_uniq h)).2 hr, hs⟩

/-! ## MC-T8′(b) on L₀ (B-T8b) -/

/-- **MC-T8′(b) for the core running L₀.** -/
theorem foreign_verdict_dependence_L0 {σ : State Formula Query} (hr : Reachable L0 σ) {c q g : Nat}
    {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF) {e : GrantP}
    (hgr : grantOf σ.F g = some e) {S S' : Struct} (P : Params)
    (hag : ∀ r : Ref, r.head ∈ e.H → SetEq (S r) (S' r)) :
    L0.eval κ S P = L0.eval κ S' P ∧ L0.cost κ S P = L0.cost κ S' P :=
  foreign_verdict_dependence L0_local hr hm hg hgr P hag

/-! ## MC-T14′(c), restated (B-T14c; §1.6 N2) -/

/-- **MC-T14′(c) (`fuel_exhaustion`).** For every state σ and every invocation
whose steps 1–8 pass (`OP[o]` defined with `code`, shape, size, allocation, step-5
guards, admissibility, sealing and liveness all pass), with
`F′ := FpOf code p args w zf σ.F` (step 7's post-state) and `Δ` computed from `F`
and `F′`: if a triggered granted guard `c` has `E₀^{64} > fuel_c`, the result is
`veto(B, V)` with `c ∈ B`. -/
theorem fuel_exhaustion {σ : StL} {p o : Nat} {args : List Val} {w : List (Nat × List Val)}
    {zf : Nat × List Val → Nat} {code : Code Formula Query}
    (hop : findOp σ.F o = some code) (h2 : wellShaped code args w = true)
    (h3 : tooBig code σ.F args w = false)
    (h4 : (argIdents args w).all (fun i => decide (i ∈ σ.alloc)) = true)
    (h5 : firstFail L0 code.G (progS σ.F code.Rd) (P0of p args w) = none)
    (h6 : admissible L0 σ (litsI o args w) (zsOf code p args w zf σ.F) = true)
    (h7 : HOf code p o args w zf σ.F = []) (h8 : IOf code p args w zf σ.F = [])
    {c q g : Nat} {κ : Formula} (hm : Fact.guard c q g κ ∈ σ.F) (hg : g ≠ SELF)
    (ht : touches (scope L0 κ) (dmOf code p args w zf σ.F ++ dpOf code p args w zf σ.F) = true)
    (hc : fuel σ.F g (deltaC (scope L0 κ) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F)) <
      L0.cost κ (conS σ.F (FpOf code p args w zf σ.F) (dmOf code p args w zf σ.F) (dpOf code p args w zf σ.F))
        (conParams p o)) :
    ∃ B V, invoke L0 σ p o args w zf = .veto B V ∧ c ∈ B := by
  have hB : c ∈ BOf code p o args w zf σ.F := by
    unfold BOf
    refine mem_vetoB.2 ⟨q, g, κ, hm, ht, ?_⟩
    simp only [budgetHit, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hg, hc⟩
  have hne : BOf code p o args w zf σ.F ≠ [] := fun h => by rw [h] at hB; cases hB
  refine ⟨BOf code p o args w zf σ.F, VOf code p o args w zf σ.F, ?_, hB⟩
  rw [invoke_core code p o args w zf σ hop]
  simp [core9, h2, h3, h4, h5, h6, h7, h8, hne]

/-! ## MC-T25 (B-T25) -/

/-- **MC-T25(a).** `eval` and `E₀^u` are total Lean functions on every formula,
ill-sorted ones included. (Non-vacuity note: the content is that `eval`/`costU`
are total definitions, checked by the kernel; the statement itself is trivial.) -/
theorem eval_total_illsorted (φ : Formula) (S : Struct) (P : Params) (u : Nat) :
    (∃ b, eval φ S P = b) ∧ (∃ n, costU u φ S P = n) := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **MC-T25(b).** On a typed structure (every tuple of `S(r)` matches the sorts
`ss` of `head r`), an atom whose argument values do not match `ss` is false. -/
theorem atom_illsorted_false {D : List Val} {N : Nat} {S : Struct} {P : Params} {r : Ref}
    {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)} {ss : List Srt}
    (hS : ∀ t ∈ S r, sortsMatch ss t = true) (hbad : sortsMatch ss (ts.map (evalT P env)) = false) :
    evalD D N S P (.rel r ts) env ρ = false := by
  simp only [evalD, atomIn, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (fun hm => by rw [hS _ hm] at hbad; cases hbad)

/-- MC-T25(b) on a reachable state: `S_c`/`idS` read `F|h`, whose tuples match
`sorts(h)` (Inv-TYPE). -/
theorem atom_illsorted_false_reachable {σ : State Formula Query} (hr : Reachable L0 σ) {D : List Val}
    {N : Nat} {P : Params} {r : Ref} {ts : List Term} {env : Nat → Val} {ρ : Nat → List (List Val)}
    {q : Nat} {m : Mode} {ss : List Srt} (hrel : relOf σ.F r.head = some (q, m, ss))
    (hbad : sortsMatch ss (ts.map (evalT P env)) = false) :
    evalD D N (stS σ.F) P (.rel r ts) env ρ = false := by
  apply atom_illsorted_false (ss := ss) _ hbad
  intro t ht
  have ht' : Fact.user r.head t ∈ σ.F := mem_rows.1 ht
  obtain ⟨q', m', s', hr', hs'⟩ := inv_type' hr _ _ ht'
  rw [hrel] at hr'; cases hr'; exact hs'

/-! ## MC-T8′(g) exposure bound -/

/-- FS-10.1 `G_K := {g : GRANT(g, p_K, ·, H, …) ∈ F, H ∩ V_K ≠ ∅}`. -/
def GK (F : List FactL) (pK : Nat) (VK : List Nat) : List Nat :=
  dedup (F.filterMap fun f => match f with
    | .grant g a _ H _ _ _ _ => if decide (a = pK) && H.any (fun h => decide (h ∈ VK)) then some g else none
    | _ => none)

theorem mem_GK {F : List FactL} {pK : Nat} {VK : List Nat} {g : Nat} :
    g ∈ GK F pK VK ↔ ∃ b H k b0 b1 rev, Fact.grant g pK b H k b0 b1 rev ∈ F ∧ ∃ h ∈ H, h ∈ VK := by
  unfold GK; rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, he⟩
    cases f with
    | grant g' a b H k b0 b1 rev =>
      simp only at he; split at he
      · rename_i hc; cases he
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
        obtain ⟨rfl, h, hh, hv⟩ := hc
        exact ⟨b, H, k, b0, b1, rev, hf, h, hh, hv⟩
      · cases he
    | _ => simp at he
  · rintro ⟨b, H, k, b0, b1, rev, hf, h, hh, hv⟩
    have hc : (decide (pK = pK) && H.any (fun h => decide (h ∈ VK))) = true := by
      simp only [decide_true, Bool.true_and, List.any_eq_true, decide_eq_true_eq]; exact ⟨h, hh, hv⟩
    exact ⟨_, hf, by dsimp only; rw [if_pos hc]⟩

/-- The members of `𝒢` (triggered guards) whose `g` is in `G`. -/
def memG (F dm dp : List FactL) (G : List Nat) : List (Nat × Nat × Formula) :=
  dedup ((trig L0 F dm dp).filter (fun e => decide (e.2.1 ∈ G)))

/-- `δ_g`: the `δ` of the (by Inv-GPG, unique) triggered guard under `g`. -/
def deltaG (F dm dp : List FactL) (g : Nat) : Nat :=
  match (trig L0 F dm dp).find? (fun e => decide (e.2.1 = g)) with
  | some e => deltaC (scope L0 e.2.2) dm dp
  | none => 0

theorem sumL_mono {α : Type} {F G : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, F a ≤ G a) → sumL l F ≤ sumL l G
  | [], _ => by simp [sumL]
  | a :: t, h => by
    rw [sumL_cons, sumL_cons]
    have := sumL_mono (l := t) (fun x hx => h x (by simp [hx]))
    have := h a (by simp)
    omega

theorem sumL_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∈ l2) → ∀ f : α → Nat, sumL l1 f ≤ sumL l2 f
  | [], _, _, _, _, f => by simp [sumL]
  | a :: t, l2, h1, h2, hs, f => by
    have ha : a ∈ l2 := hs a (by simp)
    rw [sumL_perm (List.perm_cons_erase ha) f, sumL_cons, sumL_cons]
    have ht := (List.nodup_cons.1 h1)
    have : sumL t f ≤ sumL (l2.erase a) f := sumL_le_of_subset ht.2 (h2.erase a) (fun x hx => by
      have hxa : x ≠ a := fun e => ht.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs x (by simp [hx]))) f
    omega

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hinj, h => by
    rw [List.map_cons, List.nodup_cons]
    have ht := List.nodup_cons.1 h
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])) ht.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    have := hinj b (by simp [hb]) a (by simp) he
    subst this; exact ht.1 hb

/-- **MC-T8′(g) exposure bound, admitted invocations.** For every reachable σ,
every admitted invocation `σ → σ′`, and every `K = (p_K, V_K)`: the sum of
`E₀^{64}` over the members of `𝒢` with `g ∈ G_K` is at most
`Σ_{g ∈ G_K} fuel_g(δ_g)`. (For vetoed invocations the statement is false:
`exposure_every_invocation_false`.) -/
theorem exposure_bound {σ σ' : StL} (hr : Reachable L0 σ) {p o : Nat} {args : List Val}
    {w : List (Nat × List Val)} {zf : Nat × List Val → Nat} {Z : List (Nat × List Val × Nat)}
    {outs : List (List (List Val))} (h : invoke L0 σ p o args w zf = .ok σ' Z outs)
    (pK : Nat) (VK : List Nat) :
    sumL (memG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F)))
        (GK σ.F pK VK))
      (fun e => L0.cost e.2.2 (conS σ.F σ'.F (σ.F.filter (fun f => decide (f ∉ σ'.F)))
        (σ'.F.filter (fun f => decide (f ∉ σ.F)))) (conParams p o)) ≤
    sumL (GK σ.F pK VK) (fun g => fuel σ.F g
      (deltaG σ.F (σ.F.filter (fun f => decide (f ∉ σ'.F))) (σ'.F.filter (fun f => decide (f ∉ σ.F))) g)) := by
  have hG := good_reachable hr
  generalize hdm : σ.F.filter (fun f => decide (f ∉ σ'.F)) = dm
  generalize hdp : σ'.F.filter (fun f => decide (f ∉ σ.F)) = dp
  -- members: triggered guards with g ∈ G_K, g ≠ self
  have memI : ∀ e ∈ memG σ.F dm dp (GK σ.F pK VK),
      (∃ q, Fact.guard e.1 q e.2.1 e.2.2 ∈ σ.F ∧ touches (scope L0 e.2.2) (dm ++ dp) = true) ∧
      e.2.1 ∈ GK σ.F pK VK ∧ e.2.1 ≠ SELF := by
    intro e he
    unfold memG at he
    rw [mem_dedup, List.mem_filter, decide_eq_true_eq] at he
    refine ⟨mem_trig.1 he.1, he.2, fun hs => ?_⟩
    obtain ⟨b, H, k, b0, b1, rev, hf, _⟩ := mem_GK.1 he.2
    have := (hG.subjA _ hf e.2.1 rfl).2
    rw [hs] at this; exact this (by simp [genesisIds, SELF])
  -- per-member bound
  have step1 : ∀ e ∈ memG σ.F dm dp (GK σ.F pK VK),
      L0.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o) ≤ fuel σ.F e.2.1 (deltaG σ.F dm dp e.2.1) := by
    intro e he
    obtain ⟨⟨q, hm, ht⟩, _, hs⟩ := memI e he
    have hfr := (fuel_respected h hm (by rw [hdm, hdp]; exact ht)).1 hs
    rw [hdm, hdp] at hfr
    have hd : deltaG σ.F dm dp e.2.1 = deltaC (scope L0 e.2.2) dm dp := by
      unfold deltaG
      cases hfd : (trig L0 σ.F dm dp).find? (fun x => decide (x.2.1 = e.2.1)) with
      | none =>
        exfalso
        exact List.find?_eq_none.1 hfd e (mem_trig.2 ⟨q, hm, ht⟩) (by simp)
      | some e' =>
        have h1 := List.find?_some hfd
        simp only [decide_eq_true_eq] at h1
        obtain ⟨q', hm', _⟩ := mem_trig.1 (List.mem_of_find?_eq_some hfd)
        rw [h1] at hm'
        have := (hG.gpg _ _ _ _ _ _ _ hm' hm hs).2.2
        simp only; rw [this]
    rw [hd]; exact hfr
  calc sumL (memG σ.F dm dp (GK σ.F pK VK)) (fun e => L0.cost e.2.2 (conS σ.F σ'.F dm dp) (conParams p o))
      ≤ sumL (memG σ.F dm dp (GK σ.F pK VK)) (fun e => fuel σ.F e.2.1 (deltaG σ.F dm dp e.2.1)) := by
        exact sumL_mono step1
    _ = sumL ((memG σ.F dm dp (GK σ.F pK VK)).map (fun e => e.2.1)) (fun g => fuel σ.F g (deltaG σ.F dm dp g)) := by
        rw [sumL_map]; rfl
    _ ≤ _ := by
        apply sumL_le_of_subset
        · apply nodup_map_on _ (nodup_dedup _)
          intro x hx y hy hxy
          obtain ⟨⟨q1, hm1, _⟩, _, hs1⟩ := memI x hx
          obtain ⟨⟨q2, hm2, _⟩, _, _⟩ := memI y hy
          rw [hxy] at hm1 hs1
          obtain ⟨e1, _, e3⟩ := hG.gpg _ _ _ _ _ _ _ hm1 hm2 hs1
          obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
          simp only at e1 e3 hxy; subst e1 e3 hxy; rfl
        · exact nodup_dedup _
        · intro g hg
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
          exact (memI e he).2.1

/-! ## Non-vacuity instance for MC-T14′(c), and the MC-T8′(g) counterexample -/

namespace Cex

/-- Commit B (principal 1): install the minting writer `code20` on head 7, seal
it, and grant principal 2 the head 7 with fuel `b₀ = b₁ = 0`. -/
def setupE : List MOpP :=
  [.installOp code20, .seal (.lit 7) (.ph 0 0), .grant 2 [.lit 7] .transition 0 0 true]
def ρE1 : St := ⟨ρN.F ++ [.op 8 1 code20, .seal 7 8, .grant 9 1 2 [7] .transition 0 0 true],
  ρN.alloc ++ [8, 9]⟩
def ρE2 : St := ⟨ρE1.F ++ [.guard 10 2 9 noPost7], ρE1.alloc ++ [10]⟩

theorem e_step0 : metaCommitP L0 (genesis : St) 1 [.register [[.ident]] .owner] [7] = .ok ρN [7] := rfl
theorem e_step1 : metaCommitP L0 ρN 1 setupE [8, 9] = .ok ρE1 [8, 9] := rfl
theorem e_step2 : metaCommitP L0 ρE1 2 [.installGuard noPost7 (.lit 9)] [10] = .ok ρE2 [10] := rfl

theorem ρE2_reachable : Reachable L0 ρE2 :=
  Steps.tail (Steps.tail (Steps.tail (Steps.refl _) (Step.mc 1 _ _ e_step0)) (Step.mc 1 _ _ e_step1))
    (Step.mc 2 _ _ e_step2)

/-- Principal 3 invokes the writer: guard 10 (under grant 9, fuel 0) is triggered
and its `E₀^{64}` exceeds the fuel, so the commit is vetoed. -/
theorem e_veto : invoke L0 ρE2 3 8 [] [] z11 = .veto [10] [] := rfl

/-- **Non-vacuity of MC-T14′(c).** Every hypothesis of `fuel_exhaustion` holds on
the reachable state `ρE2` (each by kernel evaluation), so the theorem applies;
its conclusion is not met trivially (the label is computed by `invoke`). -/
theorem fuel_exhaustion_instance :
    ∃ B V, invoke L0 ρE2 3 8 [] [] z11 = .veto B V ∧ 10 ∈ B :=
  fuel_exhaustion (code := code20) (q := 2) (g := 9) (κ := noPost7) rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide)

/-- **MC-T8′(g) read "for every invocation" is false.** On the reachable state
`ρE2`, with `K = (p_K = 1, V_K = {7})`, `G_K = {9}` and `fuel_9 = 0`, the vetoed
invocation's sum of `E₀^{64}` over the members of `𝒢` under `G_K` (computed from
step 7's `F′`, as step 9 does) is positive, so it exceeds `Σ_{g ∈ G_K} fuel_g(δ_g) = 0`.
`exposure_bound` proves the bound for **admitted** invocations. -/
theorem exposure_every_invocation_false :
    Reachable L0 ρE2 ∧ invoke L0 ρE2 3 8 [] [] z11 = .veto [10] [] ∧ GK ρE2.F 1 [7] = [9] ∧
    sumL (GK ρE2.F 1 [7]) (fun g => fuel ρE2.F g (deltaG ρE2.F (dmOf code20 3 [] [] z11 ρE2.F)
      (dpOf code20 3 [] [] z11 ρE2.F) g)) = 0 ∧
    0 < sumL (memG ρE2.F (dmOf code20 3 [] [] z11 ρE2.F) (dpOf code20 3 [] [] z11 ρE2.F) (GK ρE2.F 1 [7]))
      (fun e => L0.cost e.2.2 (conS ρE2.F (FpOf code20 3 [] [] z11 ρE2.F) (dmOf code20 3 [] [] z11 ρE2.F)
        (dpOf code20 3 [] [] z11 ρE2.F)) (conParams 3 8)) :=
  ⟨ρE2_reachable, rfl, rfl, by decide, by decide⟩

/-- A guard that always holds and whose scope is `{7}`. -/
def tautGuard : Formula := .disj somePost7 noPost7
def setupX : List MOpP :=
  [.installOp code20, .seal (.lit 7) (.ph 0 0), .grant 2 [.lit 7] .transition 1000 0 true]
def ρX1 : St := ⟨ρN.F ++ [.op 8 1 code20, .seal 7 8, .grant 9 1 2 [7] .transition 1000 0 true],
  ρN.alloc ++ [8, 9]⟩
def ρX2 : St := ⟨ρX1.F ++ [.guard 10 2 9 tautGuard], ρX1.alloc ++ [10]⟩
def ρX3 : St := ⟨ρX2.F ++ [.user 7 [.id 11]], ρX2.alloc ++ [11]⟩

theorem x_step1 : metaCommitP L0 ρN 1 setupX [8, 9] = .ok ρX1 [8, 9] := rfl
theorem x_step2 : metaCommitP L0 ρX1 2 [.installGuard tautGuard (.lit 9)] [10] = .ok ρX2 [10] := rfl
theorem x_invoke : invoke L0 ρX2 3 8 [] [] z11 = .ok ρX3 [(0, [], 11)] [] := rfl
theorem ρX2_reachable : Reachable L0 ρX2 :=
  Steps.tail (Steps.tail (Steps.tail (Steps.refl _) (Step.mc 1 _ _ e_step0)) (Step.mc 1 _ _ x_step1))
    (Step.mc 2 _ _ x_step2)

/-- **Non-vacuity of `exposure_bound`.** On a reachable state with a foreign guard
under a grant of `K = (1, {7})`, an admitted invocation triggers it: the left side
is positive (so `G_K` and the member set are non-empty), and the bound applies. -/
theorem exposure_bound_instance :
    0 < sumL (memG ρX2.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F))) (ρX3.F.filter (fun f => decide (f ∉ ρX2.F)))
        (GK ρX2.F 1 [7]))
      (fun e => L0.cost e.2.2 (conS ρX2.F ρX3.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F)))
        (ρX3.F.filter (fun f => decide (f ∉ ρX2.F)))) (conParams 3 8)) ∧
    sumL (memG ρX2.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F))) (ρX3.F.filter (fun f => decide (f ∉ ρX2.F)))
        (GK ρX2.F 1 [7]))
      (fun e => L0.cost e.2.2 (conS ρX2.F ρX3.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F)))
        (ρX3.F.filter (fun f => decide (f ∉ ρX2.F)))) (conParams 3 8)) ≤
    sumL (GK ρX2.F 1 [7]) (fun g => fuel ρX2.F g
      (deltaG ρX2.F (ρX2.F.filter (fun f => decide (f ∉ ρX3.F))) (ρX3.F.filter (fun f => decide (f ∉ ρX2.F))) g)) :=
  ⟨by decide, exposure_bound ρX2_reachable x_invoke 1 [7]⟩

end Cex

end Quintessence.C43
