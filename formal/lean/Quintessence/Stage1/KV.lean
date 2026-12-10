import Quintessence.Stage1.Context

/-!
# Stage 1: a finite key-value map is accommodated; R1-X7 instance

Status: **Machine-checked theorems.**

* Foundation `KVHost K V`: state `K → Option V`; primitives `write k v` and
  `erase k` (both always succeed); primitive observation `read k`.
* Structure `KVMap K V`: `put k v` (always succeeds), `delete k` (**fails if
  `k` is absent**, so the translation must test before erasing), observation
  `get k`.
* `kv_acc`: `KVMap` is accommodated by `KVHost` under `Mech.bounded 2` in the
  empty context.
* `kv_x7_guard_breaks`: the *same* translation, with **any** representation
  relation, is not a simulation once a bridge guard protecting one key
  (`protectKey k0`: "once present, `k0` is never erased") is installed.
  This is R1-X7: accommodation was true and becomes false although nothing in
  the extension changed.

Honesty note: `KVHost`'s state type equals `KVMap`'s; the example shows the
definition is satisfiable by an honest structure, not that the foundation is
interesting. The non-trivial content is that `delete`'s failure behaviour is
realised by a core-executed test, within an explicit cost bound.
-/

namespace Quintessence
namespace Stage1

open Prog

variable (K V : Type) [DecidableEq K]

/-- Pointwise update. -/
def upd {K V : Type} [DecidableEq K] (m : K → Option V) (k : K) (x : Option V) :
    K → Option V :=
  fun k' => if k' = k then x else m k'

inductive KVPrim (K V : Type) where
  | write : K → V → KVPrim K V
  | erase : K → KVPrim K V

/-- The foundation. -/
def KVHost : Spec where
  State := K → Option V
  Op := KVPrim K V
  Obs := K
  Out := Option V
  init := fun _ => none
  step t
    | .write k v => some (upd t k (some v))
    | .erase k => some (upd t k none)
  observe t k := t k
  inv _ := True

inductive KVOp (K V : Type) where
  | put : K → V → KVOp K V
  | delete : K → KVOp K V

/-- The structure. -/
def KVMap : Spec where
  State := K → Option V
  Op := KVOp K V
  Obs := K
  Out := Option V
  init := fun _ => none
  step s
    | .put k v => some (upd s k (some v))
    | .delete k =>
      match s k with
      | none => none
      | some _ => some (upd s k none)
  observe s k := s k
  inv _ := True

/-- `true` iff the single observed value is present. -/
def presentTest {V : Type} : List (Option V) → Bool
  | [some _] => true
  | _ => false

def kvDec {V : Type} : List (Option V) → Option V
  | [x] => x
  | _ => none

/-- The translation. -/
def kvTr : Translation (KVHost K V) (KVMap K V) where
  opMap
    | .put k v => .act (KVPrim.write k v) .skip
    | .delete k => .test [k] presentTest (.act (KVPrim.erase k) .skip) .abort
  obsMap k := [k]
  dec _ := kvDec

/-- The translated programs compute exactly the structure's step. -/
theorem kv_exec (o : KVOp K V) (t : K → Option V) :
    ((kvTr K V).opMap o).exec t = (KVMap K V).step t o := by
  cases o with
  | put k v => rfl
  | delete k =>
    cases hk : t k with
    | none =>
      simp [kvTr, Prog.exec, obsAll, KVHost, KVMap, hk, presentTest]
    | some v =>
      simp [kvTr, Prog.exec, obsAll, KVHost, KVMap, hk, presentTest]

theorem kv_execIn (o : (KVMap K V).Op) (t : (KVHost K V).State) :
    execIn [] ((kvTr K V).opMap o) t = (KVMap K V).step t o := by
  have h1 := execIn_nil ((kvTr K V).opMap o) t
  have h2 := kv_exec K V o t
  exact h1.trans h2

theorem kv_sim : Simulates (KVHost K V) [] (KVMap K V) (kvTr K V) Eq := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro s t o h
    have he := kv_execIn K V o t
    have : (KVMap K V).step s o = (KVMap K V).step t o := by rw [h]
    rw [this, he]
    exact Iff.rfl
  · intro s t o s' t' h hs ht
    have he := kv_execIn K V o t
    rw [he] at ht
    have : (KVMap K V).step s o = (KVMap K V).step t o := by rw [h]
    rw [this, ht] at hs
    exact (Option.some.inj hs).symm
  · intro s t q h
    show kvDec [t q] = s q
    rw [h]; rfl

/-- **Theorem (non-triviality, positive).** The key-value map is accommodated
by the key-value host with read-free programs of depth ≤ 2, observation width
≤ 2, in the empty context. -/
def kv_acc : Acc (KVHost K V) (Mech.bounded (KVHost K V) 2) [] (KVMap K V) where
  tr := kvTr K V
  R := Eq
  admits := by
    refine ⟨?_, ?_, ?_⟩
    · intro o
      cases o with
      | put k v => exact ⟨trivial, (by decide : 1 ≤ 2), trivial⟩
      | delete k =>
        exact ⟨⟨trivial, trivial⟩, (by decide : 2 ≤ 2),
          (by decide : 1 ≤ 2), trivial, trivial⟩
    · intro q; exact (by decide : 1 ≤ 2)
    · intro _; trivial
  sim := kv_sim K V

/-- A bridge guard installed by another extension: once key `k0` is present,
no commit may erase it (R1-X7's "referenced node may not be deleted"). -/
def protectKey {K V : Type} [DecidableEq K] (k0 : K) : Guard (KVHost K V) :=
  fun t t' =>
    match (t : K → Option V) k0, (t' : K → Option V) k0 with
    | some _, none => false
    | _, _ => true

/-- **Theorem (R1-X7, context destroys accommodation).** The translation that
accommodates `KVMap` in the empty context is not a simulation, for *any*
representation relation, once `protectKey k0` is installed. -/
theorem kv_x7_guard_breaks (k0 : K) (v0 : V) :
    ∀ R, ¬ Simulates (KVHost K V) [protectKey k0] (KVMap K V) (kvTr K V) R := by
  intro R h
  let s1 : K → Option V := upd (fun _ => none) k0 (some v0)
  have hs1 : (KVMap K V).step (KVMap K V).init (.put k0 v0) = some s1 := rfl
  have he1 : execIn [protectKey k0] ((kvTr K V).opMap (.put k0 v0)) (KVHost K V).init
      = some s1 :=
    execIn_eq_some.mpr ⟨rfl, rfl⟩
  have r1 := h.step_rel _ _ _ _ _ h.init_rel hs1 he1
  have hf := h.step_fail s1 s1 (.delete k0) r1
  have hstep : (KVMap K V).step s1 (.delete k0) = some (upd s1 k0 none) := by
    simp [KVMap, s1, upd]
  have hx : ((kvTr K V).opMap (.delete k0)).exec s1 = some (upd s1 k0 none) :=
    (kv_exec K V (.delete k0) s1).trans hstep
  have hH : execIn [protectKey k0] ((kvTr K V).opMap (.delete k0)) s1 = none := by
    cases he : execIn [protectKey k0] ((kvTr K V).opMap (.delete k0)) s1 with
    | none => rfl
    | some t' =>
      have ⟨h1, h2⟩ := execIn_eq_some.mp he
      rw [hx] at h1
      cases h1
      simp [protectKey, s1, upd] at h2
  rw [hstep, hH] at hf
  exact Bool.false_ne_true (hf.mpr rfl)

/-- **Corollary.** Hence `kv_acc`'s translation does not yield an `Acc` in the
context `[protectKey k0]` (whatever `R`). -/
theorem kv_x7_no_acc_same_translation (k0 : K) (v0 : V)
    (A : Acc (KVHost K V) (Mech.bounded (KVHost K V) 2) [protectKey k0] (KVMap K V)) :
    A.tr ≠ kvTr K V := by
  intro htr
  have := A.sim
  rw [htr] at this
  exact kv_x7_guard_breaks K V k0 v0 A.R this

end Stage1
end Quintessence
