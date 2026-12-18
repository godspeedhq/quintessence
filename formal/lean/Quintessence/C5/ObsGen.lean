import Quintessence.C5.GenericSet
import Quintessence.C5.Core

/-!
# Th-G, observer half (G1b), at the observer level of the C-5 machine (RC-20, partial)

Status: **Machine-checked** for what is stated; **the reachability half is open** (see below).
Spec: C-5.4 Δ5 (M-obs: `π̄ := (in(arg), ∅, ∅, p₀, ⊥)`), Δ6 (argument domains), Δ13 (G1b over
domains), §3.5 NO-1, NO-2; RECHECK RC-20.

FS-15 G1b says: on a reachable state σ, for a renaming π fixing `Γ`'s Idents, the observer
answers on `π·σ` and `π·arg` are π applied to the answers on `σ` and `arg`, for every `arg` in
the observer's domain. Its C-4.12 proof (`C413.ThGE.thG_obsE`) has three parts:

1. **observer equivariance** on a pair of states related by π (this file, `observe_generic`);
2. **argument equivariance**: `in(π·arg) = π·in(arg)` (NO-1, `MIn.inArgs_ren`) and domain
   closure (NO-2, `MIn.d1_equivariant`) — combined here in `g1b_observer`;
3. **reachability under renaming** (`π·σ` reachable when σ is; RC-11's `reachable_renE`) and
   the accommodation bookkeeping (`AccKE`, `KFix`, …) — **not ported**: it needs the
   invocation-level equivariance of the C-5 machine (RC-11, open).

So `g1b_observer` is G1b's observer half **for any pair of states whose user rows are related
by π as sets** (`RowsRel`), with no hypothesis on how the states were reached.

* `RowsRel π F F'` — for every head `h`, `F′|π(h)` is set-equal to π·`F|h`;
* `progS_rel` — FS-7 step 5's structure `S_pre` over `Rd` is related accordingly;
* `observe_generic` — the observer answer is equivariant, `Rel` arguments read as sets;
* `observe_generic_in` — the same with M-in arguments, `in(π·arg)`;
* `g1b_observer` — for a D1 domain sentence `δ`: `arg ∈ Dom ⇒ π·arg ∈ Dom`, and the answer on
  `(σ′, π·arg)` is set-equal to π·(answer on `(σ, arg)`). Every `H`, every cost parameter.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.C5

open Quintessence.C43 (Val Srt Str Ref Struct renLL SetEq)

variable {Fm Qm : Type}

/-- The user rows of `F′` are those of `F` renamed by π, as sets. -/
def RowsRel (π : Nat → Nat) (F : List (Fact Fm Qm)) (F' : List (Fact Fm Qm)) : Prop :=
  ∀ h, SetEq (rows F' (π h)) (renLL π (rows F h))

/-- Observer parameters (Δ5). -/
def obsParams (args : List AVal) : Params := ⟨args, [], [], .prin 0, none⟩

theorem obsParams_ren (π : Nat → Nat) (args : List AVal) :
    (obsParams args).ren π = obsParams (args.map (AVal.ren π)) := rfl

theorem progS_rel {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {F F' : List (Fact Fm Qm)}
    (hF : RowsRel π F F') (Rd : List Nat) :
    ∀ r, SetEq (progS F' (Rd.map π) (r.ren π)) (renLL π (progS F Rd r)) := by
  intro r
  cases r with
  | pre h =>
    have hm : π h ∈ Rd.map π ↔ h ∈ Rd := C43.mem_map_inj hπ
    simp only [Ref.ren, progS]
    by_cases hh : h ∈ Rd
    · simp only [hm.2 hh, hh, if_true]; exact hF h
    · have : π h ∉ Rd.map π := fun h' => hh (hm.1 h')
      simp only [this, hh, if_false]; exact SetEq.refl _
  | post h => exact SetEq.refl _
  | ins h => exact SetEq.refl _
  | del h => exact SetEq.refl _

/-- **Observer equivariance** (G1b's core, C-5 machine): for every injective π, every `H` and
every cost parameter, on states whose rows are related by π, with argument tuples related by
π (`Rel` arguments as sets), the observer's answer on `(σ′, π·Rd, π·q, args′)` is set-equal to
π·(answer on `(σ, Rd, q, args)`). -/
theorem observe_generic (H : Str → Str) (cost : Formula → Struct → Params → Nat)
    {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {σ σ' : State Formula Query}
    (hF : RowsRel π σ.F σ'.F) (Rd : List Nat) (q : Query) {args args' : List AVal}
    (hA : PRelS π (obsParams args) (obsParams args')) :
    SetEq (observe (L5 H cost) σ' (Rd.map π) (Query.ren π q) args')
      (renLL π (observe (L5 H cost) σ Rd q args)) := by
  unfold observe
  exact evalQ_generic_set hπ hA H q (fun r _ => progS_rel hπ hF Rd r)

/-- The same, with collection arguments passed through M-in (`in(π·arg) = π·in(arg)`, NO-1). -/
theorem observe_generic_in (H : Str → Str) (cost : Formula → Struct → Params → Nat)
    {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {σ σ' : State Formula Query}
    (hF : RowsRel π σ.F σ'.F) (Rd : List Nat) (q : Query) (as : List CVal) :
    SetEq (observe (L5 H cost) σ' (Rd.map π) (Query.ren π q) (inArgs (as.map (CVal.ren π))))
      (renLL π (observe (L5 H cost) σ Rd q (inArgs as))) := by
  apply observe_generic H cost hπ hF Rd q
  rw [inArgs_ren, ← obsParams_ren]
  exact PRelS.ofRen hπ _

/-- **G1b, observer half, at the observer level** (RC-20 partial): for a D1 domain sentence
`δ` (no head reference, no `invoked`, no Ident constant), an argument in the domain is mapped
into the domain, and the observer's answer is equivariant. -/
theorem g1b_observer (H : Str → Str) (cost : Formula → Struct → Params → Nat)
    {π : Nat → Nat} (hπ : ∀ a b, π a = π b → a = b) {σ σ' : State Formula Query}
    (hF : RowsRel π σ.F σ'.F) (Rd : List Nat) (q : Query) (δ : Formula) (hδ : isD1 δ = true)
    (as : List CVal) (hin : inDom H δ as = true) :
    inDom H δ (as.map (CVal.ren π)) = true ∧
      SetEq (observe (L5 H cost) σ' (Rd.map π) (Query.ren π q) (inArgs (as.map (CVal.ren π))))
        (renLL π (observe (L5 H cost) σ Rd q (inArgs as))) :=
  ⟨by rw [d1_equivariant H hπ δ hδ]; exact hin, observe_generic_in H cost hπ hF Rd q as⟩

/-- Set-extensionality of observers (π the identity): the answer depends only on the user
rows as sets and on each `Rel` argument as a set. -/
theorem observe_setext (H : Str → Str) (cost : Formula → Struct → Params → Nat)
    {σ σ' : State Formula Query} (hF : ∀ h, SetEq (rows σ'.F h) (rows σ.F h)) (Rd : List Nat)
    (q : Query) {args args' : List AVal} (hA : PRelS (@_root_.id Nat) (obsParams args) (obsParams args')) :
    SetEq (observe (L5 H cost) σ' Rd q args') (observe (L5 H cost) σ Rd q args) := by
  have h := observe_generic H cost (π := @_root_.id Nat) (fun a b e => e) (σ := σ) (σ' := σ')
    (fun h => by rw [C43.renLL_id]; exact hF h) Rd q hA
  rwa [List.map_id, Query.ren_id5, C43.renLL_id] at h

end Quintessence.C5
