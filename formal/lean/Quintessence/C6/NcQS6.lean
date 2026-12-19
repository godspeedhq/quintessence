import Quintessence.C6.NcRun6

/-!
# C6-K3 (positive half), piece 1a: Inv-TYPE on Core6 (`QSound (L6 H c)`)

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.3.md` (draft 3) Δ-A1 (FS-4.2 terms
`div`, `mod`, both `Int`), FS-8 Inv-TYPE (C-5.6, unchanged). C-5 original: `C5/InvType.lean`
(`qsound_L5`), whose proof is ported clause by clause; the new cases are `div` and `mod`
(`divV`, `modV` are `Int` or `⊥`).

* `qsound_L6` — `G.QSound (L6 H c)` for every `H` and every cost: the static output sorts of an L₆
  query (`Query6.outSorts6`) are the sorts of every answer tuple.
* `typed_reachable_L6` — Inv-TYPE on every reachable state of Core6 (and of `L6 H c` for every
  cost), without hypothesis.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6

open Quintessence.C43 (Val Srt Str Ref Struct domS tuples setE bindL noBot env0 ρ0 addV subV lenV)
open Quintessence.C5 (Params AVal ASrt argAtom mintLookup mulV catV serV hashV catAgg catAgg_srt
  zip_all_get State Reachable sortsMatch)

section QS6
variable (H : Str → Str)

theorem letEnv6_var (D : List Val) (N : Nat) (S : Struct) (P : Params) (ρ : Nat → List (List Val))
    (x : Nat) : ∀ (φ : Formula6) (env : Nat → Val),
      (φ.letSorts6.reverse.find? (fun e => decide (e.1 = x)) = none →
        letEnv6 H D N S P φ env ρ x = env x) ∧
      (∀ e, φ.letSorts6.reverse.find? (fun e => decide (e.1 = x)) = some e →
        (letEnv6 H D N S P φ env ρ x).isBot = false → (letEnv6 H D N S P φ env ρ x).srt? = some e.2) := by
  intro φ
  induction φ
  case letSum y xs u φ ψ _ ih =>
    intro env
    have key := ih (setE env y (sumOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
    simp only [Formula6.letSorts6, List.reverse_cons, List.find?_append, letEnv6]
    cases hf : ψ.letSorts6.reverse.find? (fun e => decide (e.1 = x)) with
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
          simp only [setE, sumOf6, ite_true]; rfl
      · have : x ≠ y := fun h => hyx h.symm
        simp [setE, hyx, this]
  case letCat y xs k u φ ψ _ ih =>
    intro env
    have key := ih (setE env y (catOf6 H P (tuples D N (xs.map Prod.snd)) (xs.map Prod.fst) env k u
      (fun a => evalD6 H D N S P φ (bindL env (xs.map Prod.fst) a) ρ)))
    simp only [Formula6.letSorts6, List.reverse_cons, List.find?_append, letEnv6]
    cases hf : ψ.letSorts6.reverse.find? (fun e => decide (e.1 = x)) with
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
          simp only [setE, catOf6, ite_true] at hb ⊢
          exact catAgg_srt hb
      · have : x ≠ y := fun h => hyx h.symm
        simp [setE, hyx, this]
  all_goals (intro env; simp [Formula6.letSorts6, letEnv6])

theorem divV_srt {a b : Val} (h : (divV a b).isBot = false) : (divV a b).srt? = some .int := by
  unfold divV at h ⊢
  split
  · split
    · simp_all [Val.isBot]
    · rfl
  · simp_all [Val.isBot]

theorem modV_srt {a b : Val} (h : (modV a b).isBot = false) : (modV a b).srt? = some .int := by
  unfold modV at h ⊢
  split
  · split
    · simp_all [Val.isBot]
    · rfl
  · simp_all [Val.isBot]

/-- A term with a static sort, evaluated to a non-`⊥` value, has that sort (L₆'s terms). -/
theorem term_sound6 {XS : List (Nat × Srt)} {asig : List ASrt} {P : Params} {env : Nat → Val}
    (hA : (decide (P.args.length = asig.length) &&
      (asig.zip P.args).all (fun e => e.2.matches e.1)) = true)
    (hp : ∃ p, P.principal = .prin p)
    (hv : ∀ x s, (Term6.var x).sortOf6 XS asig = some s → (env x).isBot = false → (env x).srt? = some s) :
    ∀ (u : Term6) (s : Srt), u.sortOf6 XS asig = some s → (evalT6 H P env u).isBot = false →
      (evalT6 H P env u).srt? = some s := by
  intro u s hs hb
  cases u with
  | var x => exact hv x s hs hb
  | const v => simpa [Term6.sortOf6, evalT6] using hs
  | arg i =>
    simp only [Term6.sortOf6] at hs
    simp only [evalT6, argAtom] at hb ⊢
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
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    unfold mintLookup at hb ⊢
    split <;> simp_all [Val.isBot, Val.srt?]
  | principal =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    obtain ⟨p, hp⟩ := hp
    simp [evalT6, hp, Val.srt?]
  | add t1 t2 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    revert hb; cases evalT6 H P env t1 <;> cases evalT6 H P env t2 <;> simp [addV, Val.isBot, Val.srt?]
  | sub t1 t2 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    revert hb; cases evalT6 H P env t1 <;> cases evalT6 H P env t2 <;> simp [subV, Val.isBot, Val.srt?]
  | len t1 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    revert hb; cases evalT6 H P env t1 <;> simp [lenV, Val.isBot, Val.srt?]
  | mul t1 t2 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    revert hb; cases evalT6 H P env t1 <;> cases evalT6 H P env t2 <;> simp [mulV, Val.isBot, Val.srt?]
  | cat t1 t2 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    revert hb; cases evalT6 H P env t1 <;> cases evalT6 H P env t2 <;> simp [catV, Val.isBot, Val.srt?]
  | ser t1 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    revert hb; cases evalT6 H P env t1 <;> simp [serV, Val.isBot, Val.srt?]
  | hash t1 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    revert hb; cases evalT6 H P env t1 <;> simp [hashV, Val.isBot, Val.srt?]
  | div t1 t2 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    exact divV_srt hb
  | mod t1 t2 =>
    simp only [Term6.sortOf6, Option.some.injEq] at hs; subst hs
    simp only [evalT6] at hb ⊢
    exact modV_srt hb

theorem mapM_sound6 {f : Term6 → Option Srt} {g : Term6 → Val}
    (hfg : ∀ u s, f u = some s → (g u).isBot = false → (g u).srt? = some s) :
    ∀ (out : List Term6) (ss : List Srt), out.mapM f = some ss → noBot (out.map g) = true →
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

theorem var_sound6 {D : List Val} {N : Nat} {S : Struct} {P : Params} {q : Query6} {asig : List ASrt}
    (hnd : (q.xs.map Prod.fst).Nodup) {a : List Val} (ha : a ∈ tuples D N (q.xs.map Prod.snd)) :
    ∀ x s, (Term6.var x).sortOf6 (q.xs ++ q.φ.letSorts6) asig = some s →
      (letEnv6 H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0 x).isBot = false →
      (letEnv6 H D N S P q.φ (bindL env0 (q.xs.map Prod.fst) a) ρ0 x).srt? = some s := by
  intro x s hs hb
  have K := letEnv6_var H D N S P ρ0 x q.φ (bindL env0 (q.xs.map Prod.fst) a)
  simp only [Term6.sortOf6, List.reverse_append, List.find?_append, Option.map_eq_some_iff] at hs
  obtain ⟨e, he, rfl⟩ := hs
  cases hf : q.φ.letSorts6.reverse.find? (fun e => decide (e.1 = x)) with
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

/-- **Sort soundness of L₆ queries** (Inv-TYPE's premise), every `H`, every cost. -/
theorem qsound_L6 (c : Formula6 → Struct → Params → Nat) : C5.G.QSound (L6 H c) := by
  intro asig q ss S P hO hA hp t ht
  simp only [L6, Query6.outSorts6] at hO
  split at hO
  · rename_i hnd
    simp only [L6, evalQ6, List.mem_filter, List.mem_map] at ht
    obtain ⟨⟨a, ⟨ha, _⟩, rfl⟩, hnb⟩ := ht
    exact mapM_sound6 (fun u s hs hb => term_sound6 H hA hp (var_sound6 H hnd ha) u s hs hb) q.out ss hO hnb
  · cases hO

/-- **Inv-TYPE on Core6, unconditional.** -/
theorem typed_reachable_L6 (c : Formula6 → Struct → Params → Nat) {σ : State Formula6 Query6}
    (h : Reachable (L6 H c) σ) : C5.G.Typed σ.F :=
  C5.G.typed_reachable (qsound_L6 H c) h

end QS6

end Quintessence.C6
