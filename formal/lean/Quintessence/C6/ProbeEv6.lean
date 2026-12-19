import Quintessence.C6.Probe6
import Quintessence.C6.Coop6

/-!
# F-74 (Fix 108, "Per event"): `probe_𝔅(t)` at honest events on Core6

Status: **Definitions + machine-checked basic facts.** Spec: C-6.7 Δ-K8, "Per event" and
"Quantification".

* `PItem`: a formula or query that `work_H` charges, with the structure and parameters it is charged
  at. `chargedItems6` lists them **in `workH6`'s order and under its control flow** (steps 5, 6, 7,
  9, 10; the guards that run, the program queries, the used-entry queries, the triggered
  constraints, the output queries). The non-formula charges of `workH6` (`‖args‖`, `|Z|`, cells of
  `Δ`, index updates, `|Rd|`) are dropped, as Fix 108 says.
* **`probeH6 B … = Σ_{items} probe_𝔅(item)`**: the per-event sum is explicit, so a clause that adds
  members (for example grant members under ν = up-to-veto, which FS-12.6 step 9 excludes from
  `work_H` and reports separately) is a change to the item list only. The parameter `grantAll`
  does exactly that for step 9: `false` is Fix 108 as written (the same members as `work_H`); `true`
  also counts the members under grants (the clause the C6-G1′ validator suggests, Note 1).
* `probeObs6`: an honest observer evaluation of `Q_q[θ]` is `probe_𝔅(Q_q[θ])`.
* `probeH6_nil`, `probeObs6_nil` (`𝔅 = ∅` gives 0); `probeH6_mono`, `probeObs6_mono` (monotone in
  `𝔅`); `probeH6_grantAll_mono` (counting grant members never lowers the count).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Quintessence.C6.Coop

open Quintessence.C43 (Val Srt Str Ref Struct dedup SELF sumL)
open Quintessence.C5
open Quintessence.C5.Coop
open Quintessence.C45Cost (SStep)

/-- A formula or query that `work_H` charges, with its structure and parameters. -/
inductive PItem where
  | f (φ : Formula6) (S : Struct) (P : Params)
  | q (q : Query6) (S : Struct) (P : Params)

/-- `probe_𝔅` of one item. -/
def PItem.probe (B : List Nat) (u : Nat) (H : Str → Str) : PItem → Nat
  | .f φ S P => probeU6 B u H φ S P
  | .q qq S P => probeQU6 B u H qq S P

/-- The per-event sum over an item list. -/
def probeItems6 (B : List Nat) (u : Nat) (H : Str → Str) (l : List PItem) : Nat := sumL l (PItem.probe B u H)

section Items
variable (u : Nat) (H : Str → Str) (utv grantAll : Bool) (σ : State Formula6 Query6) (p o : Nat)
  (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat)

/-- **The formulas and queries `workH6` charges**, in its order and under its control flow. With
`grantAll = true`, step 9 also lists the members under grants when ν = up-to-veto. -/
def chargedItems6 : List PItem :=
  match findOp σ.F o with
  | none => []
  | some code =>
  if !wellShaped code args w || tooBig code σ.F args w ||
      !(argIdents args w).all (fun i => decide (i ∈ σ.alloc)) then [] else
  let S := progS σ.F code.Rd
  let P0 := P0of p args w
  let s5 := (guardsRun6 (L6K H) code.G S P0).map (fun g => PItem.f g S P0)
  match firstFail (L6K H) code.G S P0 with
  | some _ => s5
  | none =>
  let s6 := code.N.map (fun q => PItem.q q S P0)
  if !admissible (L6K H) σ (litsI o args w) (zsOf (L6K H) code p args w zf σ.F) then s5 ++ s6 else
  let P1 := P1of (L6K H) code p args w zf σ.F
  let s7 := (usedE6 code code.Dl ++ usedE6 code code.In).map (fun e => PItem.q e.2 S P1)
  if HOf (L6K H) code p o args w zf σ.F ≠ [] then s5 ++ s6 ++ s7 else
  if IOf (L6K H) code p args w zf σ.F ≠ [] then s5 ++ s6 ++ s7 else
  let F' := FpOf (L6K H) code p args w zf σ.F
  let dm := dmOf (L6K H) code p args w zf σ.F
  let dp := dpOf (L6K H) code p args w zf σ.F
  let s9 := ((trig (L6K H) σ.F dm dp).filter (fun e => !utv || grantAll || decide (e.2.1 = SELF))).map
    (fun e => PItem.f e.2.2 (conS σ.F F' dm dp) (conParams p o))
  if BOf (L6K H) code p o args w zf σ.F ≠ [] ∨ VOf (L6K H) code p o args w zf σ.F ≠ [] then
    s5 ++ s6 ++ s7 ++ s9 else
  let s10 := code.Out.map (fun q => PItem.q q (progS F' code.Rd) P1)
  s5 ++ s6 ++ s7 ++ s9 ++ s10

/-- **`probe_𝔅(t)` at an honest invocation** (Fix 108, "Per event"). -/
def probeH6 (B : List Nat) : Nat :=
  probeItems6 B u H (chargedItems6 H utv grantAll σ p o args w zf)

end Items

/-- **`probe_𝔅(t)` at an honest observer evaluation of `Q_q[θ]`** (parameters as `obsH6`). -/
def probeObs6 (B : List Nat) (u : Nat) (H : Str → Str) (q : Query6) (S : Struct) (args : List AVal) : Nat :=
  probeQU6 B u H q S ⟨args, [], [], .prin 0, none⟩

theorem PItem.probe_nil (u : Nat) (H : Str → Str) (it : PItem) : it.probe [] u H = 0 := by
  cases it with
  | f φ S P => exact probeU6_nil u H φ S P
  | q qq S P => exact probeQU6_nil u H qq S P

theorem PItem.probe_mono {B B' : List Nat} (hB : ∀ h ∈ B, h ∈ B') (u : Nat) (H : Str → Str) (it : PItem) :
    it.probe B u H ≤ it.probe B' u H := by
  cases it with
  | f φ S P => exact probeU6_mono hB u H φ S P
  | q qq S P => exact probeQU6_mono hB u H qq S P

theorem probeH6_nil (u : Nat) (H : Str → Str) (utv grantAll : Bool) (σ : State Formula6 Query6) (p o : Nat)
    (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    probeH6 u H utv grantAll σ p o args w zf [] = 0 :=
  sumL_zero6 (fun it _ => it.probe_nil u H)

theorem probeH6_mono {B B' : List Nat} (hB : ∀ h ∈ B, h ∈ B') (u : Nat) (H : Str → Str) (utv grantAll : Bool)
    (σ : State Formula6 Query6) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    probeH6 u H utv grantAll σ p o args w zf B ≤ probeH6 u H utv grantAll σ p o args w zf B' :=
  sumL_mono6 (fun it _ => it.probe_mono hB u H)

theorem probeObs6_nil (u : Nat) (H : Str → Str) (q : Query6) (S : Struct) (args : List AVal) :
    probeObs6 [] u H q S args = 0 := probeQU6_nil u H q S _

theorem probeObs6_mono {B B' : List Nat} (hB : ∀ h ∈ B, h ∈ B') (u : Nat) (H : Str → Str) (q : Query6)
    (S : Struct) (args : List AVal) : probeObs6 B u H q S args ≤ probeObs6 B' u H q S args :=
  probeQU6_mono hB u H q S _

theorem probeItems6_append (B : List Nat) (u : Nat) (H : Str → Str) (l1 l2 : List PItem) :
    probeItems6 B u H (l1 ++ l2) = probeItems6 B u H l1 + probeItems6 B u H l2 :=
  C43.sumL_append l1 l2 _

theorem probeItems6_filter_le (B : List Nat) (u : Nat) (H : Str → Str) {α : Type} (l : List α)
    (f : α → PItem) {p q : α → Bool} (hpq : ∀ a, p a = true → q a = true) :
    probeItems6 B u H ((l.filter p).map f) ≤ probeItems6 B u H ((l.filter q).map f) := by
  unfold probeItems6
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · have hq := hpq a hp
      simp only [hp, hq, if_true, List.map_cons, C43.sumL_cons]; omega
    · have hp' : p a = false := by simpa using hp
      cases hq : q a
      · simp [hp', hq]; exact ih
      · simp [hp', hq, C43.sumL_cons]; omega

/-- **Counting the members under grants never lowers `probe_𝔅(t)`.** -/
theorem probeH6_grantAll_mono (B : List Nat) (u : Nat) (H : Str → Str) (utv : Bool) (σ : State Formula6 Query6)
    (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    probeH6 u H utv false σ p o args w zf B ≤ probeH6 u H utv true σ p o args w zf B := by
  unfold probeH6 chargedItems6
  dsimp only
  repeat' split
  all_goals first
    | exact Nat.le_refl _
    | (simp only [probeItems6_append]
       first
        | (repeat' apply Nat.add_le_add_left
           exact probeItems6_filter_le _ _ _ _ _ (fun a _ => by simp))
        | (apply Nat.add_le_add_right
           repeat' apply Nat.add_le_add_left
           exact probeItems6_filter_le _ _ _ _ _ (fun a _ => by simp)))


/-! ## Fix 109 (C-6.8): the per-event sum with the grant members -/

/-- **`probe_𝔅(t)` at an honest invocation, C-6.8 Fix 109**: the formulas and queries `work_H(t)`
charges, **plus** the members of `𝒢` that FS-12.6 step 9 excludes under ν = up-to-veto. This is
`probeH6` with `grantAll = true`. -/
def probeH6F109 (u : Nat) (H : Str → Str) (utv : Bool) (σ : State Formula6 Query6) (p o : Nat)
    (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) (B : List Nat) : Nat :=
  probeH6 u H utv true σ p o args w zf B

/-- With `grantAll = true` step 9's filter keeps **every** triggered member: the members `work_H`
charges (`!utv || e.2.1 = SELF`) and the ones it excludes under ν = up-to-veto. -/
theorem grantAll_filter_all {α : Type} (utv : Bool) (sel : α → Bool) (l : List α) :
    l.filter (fun e => !utv || true || sel e) = l := by
  simp

/-- With `grantAll = false` step 9's filter is `work_H`'s own (Fix 108's per-event sum). -/
theorem grantFalse_filter {α : Type} (utv : Bool) (sel : α → Bool) (l : List α) :
    l.filter (fun e => !utv || false || sel e) = l.filter (fun e => !utv || sel e) := by
  simp

theorem probeH6F109_nil (u : Nat) (H : Str → Str) (utv : Bool) (σ : State Formula6 Query6) (p o : Nat)
    (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    probeH6F109 u H utv σ p o args w zf [] = 0 :=
  probeH6_nil u H utv true σ p o args w zf

theorem probeH6F109_mono {B B' : List Nat} (hB : ∀ h ∈ B, h ∈ B') (u : Nat) (H : Str → Str) (utv : Bool)
    (σ : State Formula6 Query6) (p o : Nat) (args : List AVal) (w : List (Nat × List Val))
    (zf : Nat × List Val → Nat) :
    probeH6F109 u H utv σ p o args w zf B ≤ probeH6F109 u H utv σ p o args w zf B' :=
  probeH6_mono hB u H utv true σ p o args w zf

/-- Fix 109's count is at least Fix 108's. -/
theorem probeH6_le_F109 (B : List Nat) (u : Nat) (H : Str → Str) (utv : Bool) (σ : State Formula6 Query6)
    (p o : Nat) (args : List AVal) (w : List (Nat × List Val)) (zf : Nat × List Val → Nat) :
    probeH6 u H utv false σ p o args w zf B ≤ probeH6F109 u H utv σ p o args w zf B :=
  probeH6_grantAll_mono B u H utv σ p o args w zf

end Quintessence.C6.Coop
