import Quintessence.C5.Exposure
import Quintessence.C5.Fuel
import Quintessence.C43.L0

/-!
# RC-13 residue: Inv-TYPE for L₅ (unconditional), Inv-STATE, MC-T21(a), (c) (phase 7)

Status: **Machine-checked.** Spec: `foundations/candidates/C-5.4.md` FS-8 (Inv-TYPE, Inv-STATE,
unchanged from C-4.12), Δ9 (query let prefix, output sorts read let sorts), §3.1(h), §3.3 RC-13,
RC-27.

* **`QSound (L5 H c)`** (`qsound_L5`), every `H`, every cost: the static output sorts of a query
  (`Query.outSorts`, which reads the let prefix's sorts, Δ9) are the sorts of every answer tuple.
  New cases against C-4.12's `L0_qsound`: `·` (`Int`), `++`, `ser`, `H` (`Str`), `$i` read through
  `Asig` with `Rel` arguments (Δ4 step 2), and let-bound output variables (`letEnv_var`: LET-Σ is
  always an `Int`, LET-CAT a `Str` or `⊥`; `⊥` tuples are dropped). Hence **Inv-TYPE on L₅/E₅
  without hypothesis**: `typed_reachable_L5E` (closes spec issue 26).
* **Inv-STATE** (MC-T5(b)) for every logic that is local, whose state constraints read only `post`
  references and are blind to principal and `invoked` (`G.StateLogic`): `G.inv_state`; L₅/E₅
  instance `inv_state_L5E` (`stateLogic_L5E`, via `eval_prin5`: a formula without `principal`
  and `invoked` evaluates the same under any principal and `invoked`). C-4.12 `C413.inv_stateE`.
* `G.meta_new_guards`: a guard added by a meta-commit was installed by its principal and passed
  the installation check at the post-state (C41 `meta_new_guards` ported).
* **MC-T21(a)** `G.state_grant_requires_stateC` (MO5 under a `kind = state` grant admits only
  state constraints), **MC-T21(c)** `inv_state_L5E`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct SetEq domS tuples setE bindL noBot env0 ρ0 addV subV lenV
  Kind GrantP SELF Mode)

/-! ## Sort soundness of L₅ queries -/

section QS

variable (H : Str → Str)

theorem catAgg_srt {ps : List (Val × Val)} (h : (catAgg ps).isBot = false) :
    (catAgg ps).srt? = some .str := by
  simp only [catAgg] at h ⊢
  split <;> (try split) <;> simp_all [Val.isBot, Val.srt?]

/-- The value of an output variable under a let prefix: a let-bound variable has its let sort
(or is `⊥`); any other variable keeps the outer assignment. -/
theorem letEnv_var (D : List Val) (N : Nat) (S : Struct) (P : Params) (ρ : Nat → List (List Val))
    (x : Nat) : ∀ (φ : Formula) (env : Nat → Val),
      (φ.letSorts.reverse.find? (fun e => decide (e.1 = x)) = none →
        letEnv H D N S P φ env ρ x = env x) ∧
      (∀ e, φ.letSorts.reverse.find? (fun e => decide (e.1 = x)) = some e →
        (letEnv H D N S P φ env ρ x).isBot = false → (letEnv H D N S P φ env ρ x).srt? = some e.2) := by
  intro φ
  induction φ
  case letSum y xs u φ ψ _ ih =>
    intro env
    have key := ih (setE env y (sumOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
    simp only [Formula.letSorts, List.reverse_cons, List.find?_append, letEnv]
    cases hf : ψ.letSorts.reverse.find? (fun e => decide (e.1 = x)) with
    | some e =>
      have h1 : ∀ o : Option (Nat × Srt), (some e).or o = some e := fun _ => rfl
      rw [h1]
      constructor
      · intro h; cases h
      · intro e' he hb; cases he; exact key.2 e hf hb
    | none =>
      have h1 : ∀ o : Option (Nat × Srt), (none : Option (Nat × Srt)).or o = o := fun _ => rfl
      rw [h1, key.1 hf]
      by_cases hyx : y = x
      · subst hyx
        have hfind : [(y, Srt.int)].find? (fun e => decide (e.1 = y)) = some (y, .int) := by simp
        rw [hfind]
        constructor
        · intro h; cases h
        · intro e he hb; cases he
          simp only [setE, sumOf, ite_true]; rfl
      · have : x ≠ y := fun h => hyx h.symm
        simp [setE, hyx, this]
  case letCat y xs k u φ ψ _ ih =>
    intro env
    have key := ih (setE env y (catOf H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalD H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
    simp only [Formula.letSorts, List.reverse_cons, List.find?_append, letEnv]
    cases hf : ψ.letSorts.reverse.find? (fun e => decide (e.1 = x)) with
    | some e =>
      have h1 : ∀ o : Option (Nat × Srt), (some e).or o = some e := fun _ => rfl
      rw [h1]
      constructor
      · intro h; cases h
      · intro e' he hb; cases he; exact key.2 e hf hb
    | none =>
      have h1 : ∀ o : Option (Nat × Srt), (none : Option (Nat × Srt)).or o = o := fun _ => rfl
      rw [h1, key.1 hf]
      by_cases hyx : y = x
      · subst hyx
        have hfind : [(y, Srt.str)].find? (fun e => decide (e.1 = y)) = some (y, .str) := by simp
        rw [hfind]
        constructor
        · intro h; cases h
        · intro e he hb; cases he
          simp only [setE, catOf, ite_true] at hb ⊢
          exact catAgg_srt hb
      · have : x ≠ y := fun h => hyx h.symm
        simp [setE, hyx, this]
  all_goals (intro env; simp [Formula.letSorts, letEnv])

theorem zip_all_get {f : ASrt × AVal → Bool} : ∀ (as : List ASrt) (bs : List AVal) (i : Nat)
    (a : ASrt) (b : AVal), (as.zip bs).all f = true → as[i]? = some a → bs[i]? = some b → f (a, b) = true
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | a :: as, b :: bs, 0, _, _, hz, h1, h2 => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2; exact hz.1
  | a :: as, b :: bs, i + 1, a', b', hz, h1, h2 => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz
    exact zip_all_get as bs i a' b' hz.2 (by simpa using h1) (by simpa using h2)

/-- A term with a static sort, evaluated to a non-`⊥` value, has that sort (L₅'s terms). -/
theorem term_sound5 {XS : List (Nat × Srt)} {asig : List ASrt} {P : Params} {env : Nat → Val}
    (hA : (decide (P.args.length = asig.length) &&
      (asig.zip P.args).all (fun e => e.2.matches e.1)) = true)
    (hp : ∃ p, P.principal = .prin p)
    (hv : ∀ x s, (Term.var x).sortOf XS asig = some s → (env x).isBot = false → (env x).srt? = some s) :
    ∀ (u : Term) (s : Srt), u.sortOf XS asig = some s → (evalT H P env u).isBot = false →
      (evalT H P env u).srt? = some s := by
  intro u s hs hb
  cases u with
  | var x => exact hv x s hs hb
  | const v => simpa [Term.sortOf, evalT] using hs
  | arg i =>
    simp only [Term.sortOf] at hs
    simp only [evalT, argAtom] at hb ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
    cases ha : asig[i]? with
    | none => rw [ha] at hs; cases hs
    | some a =>
      rw [ha] at hs
      cases a with
      | rel _ => cases hs
      | atom s' =>
        simp only [Option.some.injEq] at hs; subst hs
        cases hb' : P.args[i]? with
        | none => rw [hb'] at hb; simp [Val.isBot] at hb
        | some b =>
          have := zip_all_get asig P.args i _ _ hA.2 ha hb'
          cases b with
          | atom v => simpa [AVal.matches] using this
          | rel R => simp [AVal.matches] at this
  | mint j ys =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    unfold mintLookup at hb ⊢
    split <;> simp_all [Val.isBot, Val.srt?]
  | principal =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    obtain ⟨p, hp⟩ := hp
    simp [evalT, hp, Val.srt?]
  | add t1 t2 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT H P env t1 <;> cases evalT H P env t2 <;> simp [addV, Val.isBot, Val.srt?]
  | sub t1 t2 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT H P env t1 <;> cases evalT H P env t2 <;> simp [subV, Val.isBot, Val.srt?]
  | len t1 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT H P env t1 <;> simp [lenV, Val.isBot, Val.srt?]
  | mul t1 t2 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT H P env t1 <;> cases evalT H P env t2 <;> simp [mulV, Val.isBot, Val.srt?]
  | cat t1 t2 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT H P env t1 <;> cases evalT H P env t2 <;> simp [catV, Val.isBot, Val.srt?]
  | ser t1 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT H P env t1 <;> simp [serV, Val.isBot, Val.srt?]
  | hash t1 =>
    simp only [Term.sortOf, Option.some.injEq] at hs; subst hs
    simp only [evalT] at hb ⊢
    revert hb; cases evalT H P env t1 <;> simp [hashV, Val.isBot, Val.srt?]

theorem mapM_sound5 {f : Term → Option Srt} {g : Term → Val}
    (hfg : ∀ u s, f u = some s → (g u).isBot = false → (g u).srt? = some s) :
    ∀ (out : List Term) (ss : List Srt), out.mapM f = some ss → noBot (out.map g) = true →
      sortsMatch ss (out.map g) = true := by
  intro out
  induction out with
  | nil => intro ss h _; simp at h; subst h; rfl
  | cons u us ih =>
    intro ss h hn
    simp only [List.mapM_cons] at h
    cases hu : f u with
    | none => simp [hu] at h
    | some s =>
      cases hus : us.mapM f with
      | none => simp [hu, hus] at h
      | some ss' =>
        simp only [hu, hus, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        simp only [noBot, List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hn
        have h2 := ih ss' hus (by simpa [noBot] using hn.2)
        simp only [sortsMatch, decide_eq_true_eq, List.map_cons, List.cons.injEq] at h2 ⊢
        exact ⟨hfg u s hu hn.1, h2⟩

/-- The variable case: output variables and let-prefix variables have their static sorts. -/
theorem var_sound5 {D : List Val} {N : Nat} {S : Struct} {P : Params} {q : Query} {asig : List ASrt}
    (hnd : (q.xs.map Prod.fst).Nodup) {a : List Val} (ha : a ∈ tuples D N (q.xs.map Prod.snd)) :
    ∀ x s, (Term.var x).sortOf (q.xs ++ q.φ.letSorts) asig = some s →
      (letEnv H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0 x).isBot = false →
      (letEnv H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0 x).srt? = some s := by
  intro x s hs hb
  have K := letEnv_var H D N S P ρ0 x q.φ (bindL env0 (q.xs.map Prod.fst) a)
  simp only [Term.sortOf, List.reverse_append, List.find?_append, Option.map_eq_some_iff] at hs
  obtain ⟨e, he, rfl⟩ := hs
  cases hf : q.φ.letSorts.reverse.find? (fun e => decide (e.1 = x)) with
  | some e' =>
    rw [hf, Option.some_or] at he; cases he
    exact K.2 e hf hb
  | none =>
    rw [hf, Option.none_or] at he
    rw [K.1 hf]
    have hm := List.mem_of_find?_eq_some he
    have hx := List.find?_some he
    simp only [decide_eq_true_eq] at hx
    rw [List.mem_reverse] at hm
    obtain ⟨y, t⟩ := e
    simp only at hx; subst hx
    exact Quintessence.C43.bindL_srt q.xs env0 a hnd ha y t hm

/-- **Sort soundness of L₅ queries** (Inv-TYPE's premise), every `H`, every cost. -/
theorem qsound_L5 (c : Formula → Struct → Params → Nat) : G.QSound (L5 H c) := by
  intro asig q ss S P hO hA hp t ht
  simp only [L5, Query.outSorts] at hO
  split at hO
  · rename_i hnd
    simp only [L5, evalQ, List.mem_filter, List.mem_map] at ht
    obtain ⟨⟨a, ⟨ha, _⟩, rfl⟩, hnb⟩ := ht
    exact mapM_sound5 (fun u s hs hb => term_sound5 H hA hp (var_sound5 H hnd ha) u s hs hb) q.out ss hO hnb
  · cases hO

/-- **MC-T1, Inv-TYPE on L₅/E₅, unconditional** (closes spec issue 26). -/
theorem typed_reachable_L5E {σ : State Formula Query} (h : Reachable (L5 H (cost5 H)) σ) :
    G.Typed σ.F :=
  G.typed_reachable (qsound_L5 H (cost5 H)) h

/-- Inv-TYPE for L₅ with any cost. -/
theorem typed_reachable_L5 (c : Formula → Struct → Params → Nat) {σ : State Formula Query}
    (h : Reachable (L5 H c) σ) : G.Typed σ.F :=
  G.typed_reachable (qsound_L5 H c) h

end QS

/-! ## Evaluation is blind to principal and `invoked` when the formula does not use them -/

section Prin

variable (H : Str → Str) (P : Params) (pv : Val) (iv : Option Nat)

theorem evalT_prin5 (env : Nat → Val) : ∀ t : Term, t.usesPrin = false →
    evalT H { P with principal := pv, invoked := iv } env t = evalT H P env t := by
  intro t; induction t <;> intro h <;> simp_all [evalT, Term.usesPrin, argAtom, mintLookup]

theorem evalTs_prin5 (env : Nat → Val) (ts : List Term) (h : Terms.usesPrin ts = false) :
    ts.map (evalT H { P with principal := pv, invoked := iv } env) = ts.map (evalT H P env) := by
  refine List.map_congr_left fun t ht => evalT_prin5 H P pv iv env t ?_
  simp only [Terms.usesPrin, List.any_eq_false] at h
  simpa using h t ht

theorem evalD_prin5 (D : List Val) (N : Nat) (S : Struct) : ∀ (φ : Formula) (env : Nat → Val)
    (ρ : Nat → List (List Val)), φ.usesPrin = false → φ.usesInvk = false →
    evalD H D N S { P with principal := pv, invoked := iv } φ env ρ = evalD H D N S P φ env ρ := by
  intro φ
  induction φ <;> intro env ρ h1 h2 <;>
    simp_all [evalD, Formula.usesPrin, Formula.usesInvk, evalTs_prin5, evalT_prin5, witRel, argRel,
      sumOf, catOf]

/-- **A formula without `principal` and `invoked` evaluates the same under every principal and
`invoked`** (C-4.12 `evalC_params`, L₅). -/
theorem eval_prin5 (φ : Formula) (S : Struct) (h1 : φ.usesPrin = false) (h2 : φ.usesInvk = false) :
    eval H φ S { P with principal := pv, invoked := iv } = eval H φ S P := by
  have ha : argAtom { P with principal := pv, invoked := iv } = argAtom P := rfl
  have hr : argRel { P with principal := pv, invoked := iv } = argRel P := rfl
  have hd : dom φ [] S { P with principal := pv, invoked := iv } = dom φ [] S P := by
    simp only [dom, mvals, h1, h2, Terms.usesPrin, ha, hr, List.any_nil, Bool.or_false]
    rfl
  simp only [eval, hd]
  exact evalD_prin5 H P pv iv _ _ S φ env0 ρ0 h1 h2

end Prin

namespace G

variable {Fm Qm : Type} [DecidableEq Fm] [DecidableEq Qm]

/-- A guard added by a meta-commit was installed by the committing principal and passed the
installation check (FS-6 MO5's "holds at the post-state") (C41 `meta_new_guards`). -/
theorem meta_new_guards {L : Logic5 Fm Qm} {σ σ' : State Fm Qm} {p : Nat} {ops : List (MetaOp Fm Qm)}
    {M : List Nat} (h : metaCommit L σ p ops = .ok σ' M) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F → Fact.guard c q g κ ∉ σ.F →
      q = p ∧ L.eval κ (idS σ'.F) (metaParams p) = true := by
  obtain ⟨ws, hws, rfl, _, hchk, _⟩ := metaCommit_ok h
  have := applyOps_induct (L := L) (p := p) (P := fun _ => True)
    (R := fun a b => (∀ e ∈ a.newGuards, e ∈ b.newGuards) ∧
      ∀ c q g κ, Fact.guard c q g κ ∈ b.F → Fact.guard c q g κ ∉ a.F →
        q = p ∧ (c, g, κ) ∈ b.newGuards)
    (fun _ => ⟨fun _ h => h, fun _ _ _ _ h1 h2 => absurd h1 h2⟩)
    (fun a b c hab hbc => ⟨fun x hx => hbc.1 x (hab.1 x hx), fun c' q g κ h1 h2 => by
      by_cases hb : Fact.guard c' q g κ ∈ b.F
      · obtain ⟨hq, hc⟩ := hab.2 c' q g κ hb h2; exact ⟨hq, hbc.1 _ hc⟩
      · exact hbc.2 c' q g κ h1 hb⟩)
    (fun ws op ws' _ hop => ⟨trivial, by
      cases op <;> simp only [applyOp] at hop <;>
        (try split at hop) <;> (try split at hop) <;> (try cases hop) <;>
        refine ⟨fun _ h => by simp_all, fun c q g κ h1 h2 => ?_⟩ <;>
        simp_all [addF] <;> (try split at h1) <;> simp_all⟩)
    ops ⟨σ.F, σ.alloc, [], []⟩ 0 ws trivial hws
  intro c q g κ h1 h2
  obtain ⟨hq, hc⟩ := this.2.2 c q g κ h1 h2
  subst hq
  exact ⟨rfl, hchk _ hc h1⟩

/-- The hypotheses Inv-STATE reads: locality, state constraints read only `post` references, and
their verdict does not depend on the principal or on `invoked`. -/
structure StateLogic (L : Logic5 Fm Qm) : Prop where
  loc : Local L
  post : ∀ κ, L.stateC κ = true → ∀ r ∈ L.refs κ, isPost r = true
  prin : ∀ κ S q p o, L.stateC κ = true → L.eval κ S (conParams p o) = L.eval κ S (metaParams q)

theorem rows_iff_seteq {F F' : List (Fact Fm Qm)} {x : Nat}
    (hu : ∀ vs, Fact.user x vs ∈ F ↔ Fact.user x vs ∈ F') : SetEq (rows F x) (rows F' x) :=
  rows_seteq5 (fun vs => (hu vs).symm)

/-- **Inv-STATE (FS-8, MC-T5(b))** on every reachable state of every `StateLogic`: every installed
state constraint holds at the current state (read as the installing principal). C-4.12
`C413.inv_stateEG`. -/
theorem inv_state {L : Logic5 Fm Qm} (hL : StateLogic L) {σ : State Fm Qm} (hr : Reachable L σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → L.stateC κ = true →
      L.eval κ (idS σ.F) (metaParams q) = true := by
  suffices ∀ σ', Steps L genesis σ' → ∀ c q g κ, Fact.guard c q g κ ∈ σ'.F →
      L.stateC κ = true → L.eval κ (idS σ'.F) (metaParams q) = true from this σ hr
  intro σ' hs
  induction hs with
  | refl => intro c q g κ hm; simp [genesis] at hm
  | @tail σ1 σ2 _ st ih =>
    intro c q g κ hm hst
    cases st with
    | mc p ops M h =>
      obtain ⟨ops', _, h, _, _⟩ := metaCommitP_ok h
      by_cases hold : Fact.guard c q g κ ∈ σ1.F
      · rw [← ih c q g κ hold hst]
        refine (hL.loc κ _ _ _ fun r hr => ?_).1
        have hp := hL.post κ hst r hr
        cases r with
        | post x =>
          exact rows_iff_seteq fun vs => (meta_user h (.user x vs) rfl)
        | _ => simp [isPost] at hp
      · obtain ⟨rfl, hev⟩ := meta_new_guards h c q g κ hm hold
        exact hev
    | inv p o args w zf Z outs h =>
      have hold : Fact.guard c q g κ ∈ σ1.F := (invoke_nonuser h rfl).1 hm
      by_cases ht : touches (scope L κ) (σ1.F.filter (fun f => decide (f ∉ σ2.F)) ++
          σ2.F.filter (fun f => decide (f ∉ σ1.F))) = true
      · have hev := (fuel_respected5 h hold ht).2
        rw [hL.prin κ _ q p o hst] at hev
        rw [← hev]
        refine (hL.loc κ _ _ _ fun r hr => ?_).1
        have hp := hL.post κ hst r hr
        cases r with
        | post x => exact SetEq.refl _
        | _ => simp [isPost] at hp
      · rw [← ih c q g κ hold hst]
        refine (hL.loc κ _ _ _ fun r hr => ?_).1
        have hp := hL.post κ hst r hr
        cases r with
        | post x =>
          have hx : x ∈ scope L κ := List.mem_map.2 ⟨_, hr, rfl⟩
          refine rows_iff_seteq fun vs => ⟨fun h1 => ?_, fun h1 => ?_⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_right _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
          · refine Classical.byContradiction fun h2 => ht ?_
            simp only [touches, List.any_eq_true, decide_eq_true_eq]
            exact ⟨_, List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩), hx⟩
        | _ => simp [isPost] at hp

end G

/-! ## L₅/E₅ instances -/

theorem stateLogic_L5 (H : Str → Str) (c : Formula → Struct → Params → Nat) (hc : G.Local (L5 H c)) :
    G.StateLogic (L5 H c) where
  loc := hc
  post := fun κ h r hr => by
    simp only [L5, Formula.stateC, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    exact h.1.1 r hr
  prin := fun κ S q p o h => by
    simp only [L5, Formula.stateC, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact eval_prin5 H (metaParams q) (.prin p) (some o) κ S h.1.2 h.2

theorem stateLogic_L5E (H : Str → Str) : G.StateLogic (L5 H (cost5 H)) :=
  stateLogic_L5 H _ (local_L5E H)

/-- **Inv-STATE (MC-T5(b)) and MC-T21(c) on L₅/E₅**, every `H`, every state constraint (lets
and Β₅ operations included), every reachable state. -/
theorem inv_state_L5E (H : Str → Str) {σ : State Formula Query} (hr : Reachable (L5 H (cost5 H)) σ) :
    ∀ c q g κ, Fact.guard c q g κ ∈ σ.F → κ.stateC = true →
      eval H κ (idS σ.F) (metaParams q) = true :=
  G.inv_state (stateLogic_L5E H) hr

end Quintessence.C5
