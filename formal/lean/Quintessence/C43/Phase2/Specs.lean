import Quintessence.C43.Phase2.Framework

/-!
# Phase 2 (F-011): the §3.1 subject `S_KV`

Status: **Definition** (Part A row S-KV) plus its FS-13 obligations `SKV_total`,
`SKV_detFail`. `Map` is relation index `0`; failure label `absent` is `0`.
Outcome relations are stated by membership, so they are `SEq`-invariant.
-/

set_option linter.unusedVariables false

namespace Quintessence.C43.P2

open Quintessence.C43

inductive KVOp where
  | put | remove
  deriving DecidableEq

inductive KVOb where
  | get | keys
  deriving DecidableEq

/-- `Map` (relation index of τ_KV). -/
def MAPR : Nat := 0

/-- `Inv_KV = [∀k ∀v ∀v′. (Map(k, v) ∧ Map(k, v′)) → v = v′]` (`→` as `¬ ∨`). -/
def invKV : Formula :=
  .all 0 .str (.all 1 .str (.all 2 .str
    (.disj (.neg (.conj (.rel (.pre MAPR) [.var 0, .var 1]) (.rel (.pre MAPR) [.var 0, .var 2])))
      (.eq (.var 1) (.var 2)))))

/-- §3.1 outcome relation. `put(k, v)`: `s′ = (s \ {Map(k, ·)}) ∪ {Map(k, v)}`;
`remove(k)`: `absent` iff no `Map(k, ·)`, else `s′ = s \ {Map(k, ·)}`. -/
def kvOps : KVOp → SSt → List Val → Outcome → Prop
  | .put, s, arg, out => ∃ k v, arg = [k, v] ∧ ∃ s', out = .ok s' .unit ∧
      (∀ t, t ∈ s' MAPR ↔ (t ∈ s MAPR ∧ t.head? ≠ some k) ∨ t = [k, v]) ∧
      ∀ r, r ≠ MAPR → SetEq (s' r) (s r)
  | .remove, s, arg, out => ∃ k, arg = [k] ∧
      ((¬ ∃ v, [k, v] ∈ s MAPR) ∧ out = .fail 0 ∨
       (∃ v, [k, v] ∈ s MAPR) ∧ ∃ s', out = .ok s' .unit ∧
         (∀ t, t ∈ s' MAPR ↔ t ∈ s MAPR ∧ t.head? ≠ some k) ∧ ∀ r, r ≠ MAPR → SetEq (s' r) (s r))

def kvGet (k : Val) (R : List (List Val)) : List (List Val) :=
  dedup (R.filterMap (fun t => match t with
    | [k', v] => if k' = k then some [v] else none
    | _ => none))

def kvKeys (R : List (List Val)) : List (List Val) :=
  dedup (R.filterMap (fun t => match t with
    | [k', _] => some [k']
    | _ => none))

def kvObs : KVOb → SSt → List Val → SOut
  | .get, s, arg => .set (kvGet (arg.getD 0 .bot) (s MAPR))
  | .keys, s, _ => .set (kvKeys (s MAPR))

/-- **§3.1 `S_KV`**. -/
def SKV : Spec where
  Op := KVOp
  Ob := KVOb
  rels := [MAPR]
  sorts := fun r => if r = MAPR then [.str, .str] else []
  ents := fun _ => []
  inv := [invKV]
  init := fun _ => []
  argS := fun o => match o with | .put => [.str, .str] | .remove => [.str]
  argQ := fun q => match q with | .get => [.str] | .keys => []
  prin := fun _ => none
  ops := kvOps
  obs := kvObs

/-- The updated state of `put`, as a function. -/
def kvPut (s : SSt) (k v : Val) : SSt := fun r =>
  if r = MAPR then (s MAPR).filter (fun t => decide (t.head? ≠ some k)) ++ [[k, v]] else s r

def kvDel (s : SSt) (k : Val) : SSt := fun r =>
  if r = MAPR then (s MAPR).filter (fun t => decide (t.head? ≠ some k)) else s r

theorem kvPut_spec (s : SSt) (k v : Val) : SKV.ops .put s [k, v] (.ok (kvPut s k v) .unit) := by
  refine ⟨k, v, rfl, _, rfl, fun t => ?_, fun r hr => ?_⟩
  · simp [kvPut, List.mem_filter]
  · simp [kvPut, hr]; exact SetEq.refl _

theorem kvArgs1 {arg : List Val} (h : sortsMatch [.str] arg = true) : ∃ k, arg = [k] := by
  match arg, h with
  | [k], _ => exact ⟨k, rfl⟩
  | [], h => simp [sortsMatch] at h
  | _ :: _ :: _, h => simp [sortsMatch] at h

theorem kvArgs2 {arg : List Val} (h : sortsMatch [.str, .str] arg = true) : ∃ k v, arg = [k, v] := by
  match arg, h with
  | [k, v], _ => exact ⟨k, v, rfl⟩
  | [], h => simp [sortsMatch] at h
  | [_], h => simp [sortsMatch] at h
  | _ :: _ :: _ :: _, h => simp [sortsMatch] at h

/-- FS-13 Totality for `S_KV`. -/
theorem SKV_total : SKV.total := by
  intro s _ o arg hs
  cases o with
  | put =>
    obtain ⟨k, v, rfl⟩ := kvArgs2 hs
    exact ⟨_, kvPut_spec s k v⟩
  | remove =>
    obtain ⟨k, rfl⟩ := kvArgs1 hs
    by_cases hk : ∃ v, [k, v] ∈ s MAPR
    · refine ⟨.ok (kvDel s k) .unit, k, rfl, Or.inr ⟨hk, _, rfl, fun t => ?_, fun r hr => ?_⟩⟩
      · simp [kvDel, List.mem_filter]
      · simp [kvDel, hr]; exact SetEq.refl _
    · exact ⟨.fail 0, k, rfl, Or.inl ⟨hk, rfl⟩⟩

/-- FS-13 Deterministic failure for `S_KV`. -/
theorem SKV_detFail : SKV.detFail := by
  intro s o arg ℓ out h1 h2
  cases o with
  | put => obtain ⟨_, _, _, _, h, _⟩ := h1; cases h
  | remove =>
    obtain ⟨k, rfl, h1⟩ := h1
    obtain ⟨k', hk, h2⟩ := h2
    cases hk
    rcases h1 with ⟨hn, h1⟩ | ⟨_, _, h1, _⟩
    · cases h1
      rcases h2 with ⟨_, h2⟩ | ⟨hy, _⟩
      · exact h2
      · exact absurd hy hn
    · cases h1

end Quintessence.C43.P2
