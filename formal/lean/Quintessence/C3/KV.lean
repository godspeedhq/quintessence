import Quintessence.C3.Sealing
import Quintessence.Stage1.KV

/-!
# The key-value map accommodated by C-3 (Stage-1 `Acc`), sealed and FD-checked

Status: **Machine-checked theorem** (`kv_c3_acc`) plus an R1-X7 contrast.

C-3 §10.1 (quoted): "**Vocabulary.** `kv(m, k, v)` … **Constraints.** FD
`(m, k) → v`. … **Programs.** `put(m, k, v)`: `del {kv(m, k, x) | kv(m, k, x)}`,
`ins {kv(m, k, v)}`. This is **blind** … `remove(m, k)`: guard `∃x. kv(m, k, x)`,
label `absent`." §6 item 4: "a seal `seal(V_K, P_K)` (required for
accommodation, §8)".

Model: a single map (the `m` column is dropped; recorded), head `5`, facts
`kv(k, v) = user 5 [atom k, atom v]`, programs `put` and `rem`, constraints
`seal(5, [put, rem])` and the FD on `5`, all installed by owner `1` in one meta
commit from genesis (`σ0_reachable`). Observations: one L-query per `get k`.

Results:
* `kv_c3_acc`: `Stage1.Acc (C3Host …) (C3Mech … [put, rem]) [] (KVMap Nat Nat)`.
  Each source operation is **one** core-executed invocation; `delete`'s failure
  on an absent key is the program guard `absent` (not a client test); every
  commit is checked by the seal and the FD (§4 step 5). The representation is
  history-dependent (fact order), i.e. α is many-to-one (C-3 A1).
* `kv_foreign_veto_unauthorized`: the R1-X7 bridge guard (`protectKey`, which
  broke the Stage-1 KV accommodation in F-002 `kv_x7_guard_breaks`) cannot be
  installed on head 5 by a principal without a veto grant (Π0, §2.3 (i)).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C3

open Quintessence.Stage1

variable {P G : Type} [DecidableEq P] [DecidableEq G]

/-! ## Generic: sufficient conditions for an invocation outcome -/

theorem firstViolation_none_of {L : Lang P G} {F : List (Fact P G)} {ctx Δ}
    (h : ∀ c q, Fact.guard c q ∈ F → touches L c Δ = true → L.holds c ctx = true) :
    firstViolation L F ctx Δ = none := by
  unfold firstViolation
  rw [List.findSome?_eq_none_iff]
  intro f hf
  cases f with
  | guard c q =>
    simp only
    cases ht : touches L c Δ
    · simp
    · simp [h c q hf ht]
  | _ => rfl

theorem invoke_eq_ok {C : Core P G} {σ : State P G} {p o args w zs del ins}
    (hi : installedOp σ.F o = true) (hb : args.length + w.length ≤ C.progs.bound o)
    (hf : freshB σ.alloc zs (C.progs.nmint o σ.F args w) = true)
    (hr : C.progs.run o σ.F args w zs = .ok del ins)
    (hw : ∀ f ∈ del ++ ins, f.head ∈ C.progs.writes o ∧ isMeta f.head = false)
    (hn : C.noForge = false)
    (hv : ∀ c q, Fact.guard c q ∈ σ.F → touches C.L c (del ++ ins) = true →
      C.L.holds c ⟨σ.F, applyΔ σ.F del ins, del, ins, p, some o⟩ = true) :
    invoke C σ p o args w zs = .ok ⟨applyΔ σ.F del ins, σ.alloc ++ zs⟩ := by
  have hall : ((del ++ ins).all fun f => decide (f.head ∈ C.progs.writes o) && !isMeta f.head)
      = true := by
    rw [List.all_eq_true]; intro f hf
    have := hw f hf; simp [this.1, this.2]
  unfold invoke
  simp only [hi, hf, hr, hall, hn, Bool.not_true, Bool.false_eq_true, ite_false,
    Bool.false_and, Nat.not_lt.mpr hb, firstViolation_none_of hv]

theorem invoke_eq_fail {C : Core P G} {σ : State P G} {p o args w zs l}
    (hi : installedOp σ.F o = true) (hb : args.length + w.length ≤ C.progs.bound o)
    (hf : freshB σ.alloc zs (C.progs.nmint o σ.F args w) = true)
    (hr : C.progs.run o σ.F args w zs = .fail l) :
    invoke C σ p o args w zs = .fail l := by
  unfold invoke
  simp only [hi, hf, hr, Bool.not_true, Bool.false_eq_true, ite_false, Nat.not_lt.mpr hb]

namespace KVInst

inductive KP where
  | put
  | rem
  deriving DecidableEq, Repr

inductive KG where
  | seal
  | fd
  | protect (k : Nat)
  deriving DecidableEq, Repr

abbrev Fct := Fact KP KG

def kv (k v : Nat) : Fct := .user 5 [.atom k, .atom v]

def isKV (k : Nat) : Fct → Bool
  | .user 5 (.atom k' :: _) => decide (k' = k)
  | _ => false

def kvPair : Fct → Option (Nat × Nat)
  | .user 5 [.atom a, .atom b] => some (a, b)
  | _ => none

def holds : KG → Ctx KP KG → Bool
  | .seal, x => (x.del ++ x.ins).all (fun f => decide (f.head ≠ 5)) ||
      decide (x.invoked = some .put) || decide (x.invoked = some .rem)
  | .fd, x => x.post.all fun f => x.post.all fun g =>
      match kvPair f, kvPair g with
      | some (a, b), some (a', b') => !(decide (a = a')) || decide (b = b')
      | _, _ => true
  | .protect k, x => !(x.pre.any (isKV k)) || x.post.any (isKV k)

def progs : Progs KP KG where
  writes _ := [5]
  bound _ := 4
  nmint _ _ _ _ := 0
  run
    | .put, F, [.atom k, .atom v], _, _ => .ok (F.filter (isKV k)) [kv k v]
    | .rem, F, [.atom k], _, _ =>
        if F.any (isKV k) then .ok (F.filter (isKV k)) [] else .fail 1
    | _, _, _, _, _ => .fail 2

def C : Core KP KG := ⟨⟨holds, fun _ => [5]⟩, progs, false⟩

def M0 : List Fct := [.rel 5 1, .op .put 1, .op .rem 1, .guard .seal 1, .guard .fd 1]
def A0 : List Nat := [0, 1, 2, 3, 4, 5]
def σ0 : State KP KG := ⟨M0, A0⟩

theorem σ0_reachable : Reachable C σ0 := by
  have s : metaCommit C genesis 1 [] M0 [5] = .ok σ0 := by decide
  exact .tail (.refl _) (.mc _ _ _ _ s)

/-- The query `get k`. -/
def lookup (k : Nat) (F : List Fct) : Option Nat :=
  F.findSome? fun f => match kvPair f with
    | some (a, b) => if a = k then some b else none
    | none => none

/-- Representation relation: the meta part `M0` is present, every other fact is
an entry of `s`, and every entry of `s` is present. -/
def Rep (s : Nat → Option Nat) (σ : State KP KG) : Prop :=
  (∀ f ∈ σ.F, f ∈ M0 ∨ ∃ k v, f = kv k v ∧ s k = some v) ∧
  (∀ f ∈ M0, f ∈ σ.F) ∧ (∀ k v, s k = some v → kv k v ∈ σ.F) ∧ σ.alloc = A0

theorem M0_isKV (k : Nat) : ∀ f ∈ M0, isKV k f = false := by
  intro f hf; simp [M0] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem M0_kvPair : ∀ f ∈ M0, kvPair f = none := by
  intro f hf; simp [M0] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem isKV_kv (k a b : Nat) : isKV k (kv a b) = decide (a = k) := rfl
theorem kvPair_kv (a b : Nat) : kvPair (kv a b) = some (a, b) := rfl

theorem isKV_head {k : Nat} {f : Fct} (h : isKV k f = true) : f.head = 5 := by
  unfold isKV at h
  split at h
  · rfl
  · cases h

theorem fd_of {x : Ctx KP KG} {s' : Nat → Option Nat}
    (h : ∀ f ∈ x.post, ∀ a b, kvPair f = some (a, b) → s' a = some b) :
    holds .fd x = true := by
  simp only [holds, List.all_eq_true]
  intro f hf g hg
  cases hfp : kvPair f with
  | none => simp
  | some ab =>
    cases hgp : kvPair g with
    | none => simp
    | some ab' =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨a', b'⟩ := ab'
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      by_cases e : a = a'
      · subst e
        right
        have h1 := h f hf a b hfp
        have h2 := h g hg a b' hgp
        rw [h1] at h2; exact Option.some.inj h2
      · exact Or.inl e

/-- Facts of a represented state carry the right entries. -/
theorem rep_entry {s : Nat → Option Nat} {σ : State KP KG} (hR : Rep s σ) {f : Fct}
    (hf : f ∈ σ.F) {a b : Nat} (hp : kvPair f = some (a, b)) : s a = some b := by
  rcases hR.1 f hf with hm | ⟨k, v, rfl, hs⟩
  · rw [M0_kvPair f hm] at hp; cases hp
  · rw [kvPair_kv] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp; exact hs

theorem installed_put {s} {σ : State KP KG} (hR : Rep s σ) : installedOp σ.F .put = true := by
  simp only [installedOp, List.any_eq_true]
  exact ⟨.op .put 1, hR.2.1 _ (by simp [M0]), by simp⟩

theorem installed_rem {s} {σ : State KP KG} (hR : Rep s σ) : installedOp σ.F .rem = true := by
  simp only [installedOp, List.any_eq_true]
  exact ⟨.op .rem 1, hR.2.1 _ (by simp [M0]), by simp⟩

theorem guards_of {s} {σ : State KP KG} (hR : Rep s σ) {c : KG} {q : Nat}
    (h : Fact.guard c q ∈ σ.F) : (c = .seal ∨ c = .fd) := by
  rcases hR.1 _ h with hm | ⟨k, v, he, _⟩
  · simp [M0] at hm; rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · cases he

/-- `upd` agrees with `Stage1.upd`. -/
abbrev upd := @Stage1.upd Nat Nat _

theorem step_put (s : Nat → Option Nat) (σ : State KP KG) (hR : Rep s σ) (k v : Nat) :
    ∃ σ', invoke C σ 1 .put [.atom k, .atom v] [] [] = .ok σ' ∧ Rep (upd s k (some v)) σ' := by
  -- the post-state's entries are those of `upd s k (some v)`
  have hent : ∀ f ∈ applyΔ σ.F (σ.F.filter (isKV k)) [kv k v], ∀ a b,
      kvPair f = some (a, b) → upd s k (some v) a = some b := by
    intro f hf a b hp
    rcases mem_applyΔ.mp hf with ⟨hf, hnd⟩ | hf
    · have hs := rep_entry hR hf hp
      have hk : isKV k f = false := by
        cases h : isKV k f
        · rfl
        · exact absurd (List.mem_filter.mpr ⟨hf, h⟩) hnd
      rcases hR.1 f hf with hm | ⟨k', v', rfl, _⟩
      · rw [M0_kvPair f hm] at hp; cases hp
      · rw [kvPair_kv] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        rw [isKV_kv] at hk
        simp only [decide_eq_false_iff_not] at hk
        simp [Stage1.upd, hk, hs]
    · simp only [List.mem_singleton] at hf
      subst hf
      rw [kvPair_kv] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp [Stage1.upd]
  refine ⟨_, invoke_eq_ok (installed_put hR) (by simp [C, progs]) (by simp [C, progs, freshB]) rfl ?_ rfl ?_, ?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · have := isKV_head (List.mem_filter.mp hf).2
      simp [C, progs, this, isMeta]
    · simp only [List.mem_singleton] at hf; subst hf; simp [C, progs, kv, Fact.head, isMeta]
  · intro c q hc _
    rcases guards_of hR hc with rfl | rfl
    · simp [C, holds]
    · exact fd_of hent
  · refine ⟨?_, ?_, ?_, by simp [hR.2.2.2]⟩
    · intro f hf
      rcases mem_applyΔ.mp hf with ⟨hf', hnd⟩ | hf'
      · rcases hR.1 f hf' with hm | ⟨k', v', rfl, hs⟩
        · exact Or.inl hm
        · refine Or.inr ⟨k', v', rfl, ?_⟩
          exact hent _ hf k' v' (kvPair_kv k' v')
      · simp only [List.mem_singleton] at hf'; subst hf'
        exact Or.inr ⟨k, v, rfl, by simp [Stage1.upd]⟩
    · intro f hf
      exact mem_applyΔ.mpr (Or.inl ⟨hR.2.1 f hf, fun hd =>
        by have := (List.mem_filter.mp hd).2; rw [M0_isKV k f hf] at this; cases this⟩)
    · intro a b hab
      by_cases e : a = k
      · subst e
        simp [Stage1.upd] at hab; subst hab
        exact mem_applyΔ.mpr (Or.inr (by simp))
      · have hs : s a = some b := by simpa [Stage1.upd, e] using hab
        exact mem_applyΔ.mpr (Or.inl ⟨hR.2.2.1 a b hs, fun hd => by
          have := (List.mem_filter.mp hd).2; rw [isKV_kv] at this; simp [e] at this⟩)

theorem any_isKV_iff {s} {σ : State KP KG} (hR : Rep s σ) (k : Nat) :
    σ.F.any (isKV k) = true ↔ ∃ v, s k = some v := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, hk⟩
    rcases hR.1 f hf with hm | ⟨k', v', rfl, hs⟩
    · rw [M0_isKV k f hm] at hk; cases hk
    · rw [isKV_kv] at hk; simp at hk; subst hk; exact ⟨v', hs⟩
  · rintro ⟨v, hv⟩
    exact ⟨kv k v, hR.2.2.1 k v hv, by simp [isKV_kv]⟩

theorem step_rem_absent (s : Nat → Option Nat) (σ : State KP KG) (hR : Rep s σ) (k : Nat)
    (hk : s k = none) : invoke C σ 1 .rem [.atom k] [] [] = .fail 1 := by
  have : σ.F.any (isKV k) = false := by
    cases h : σ.F.any (isKV k)
    · rfl
    · obtain ⟨v, hv⟩ := (any_isKV_iff hR k).mp h; rw [hk] at hv; cases hv
  exact invoke_eq_fail (installed_rem hR) (by simp [C, progs]) (by simp [C, progs, freshB])
    (by simp only [C, progs]; rw [this]; rfl)

theorem step_rem (s : Nat → Option Nat) (σ : State KP KG) (hR : Rep s σ) (k v : Nat)
    (hk : s k = some v) :
    ∃ σ', invoke C σ 1 .rem [.atom k] [] [] = .ok σ' ∧ Rep (upd s k none) σ' := by
  have hany : σ.F.any (isKV k) = true := (any_isKV_iff hR k).mpr ⟨v, hk⟩
  have hent : ∀ f ∈ applyΔ σ.F (σ.F.filter (isKV k)) [], ∀ a b,
      kvPair f = some (a, b) → upd s k none a = some b := by
    intro f hf a b hp
    rcases mem_applyΔ.mp hf with ⟨hf, hnd⟩ | hf
    · have hs := rep_entry hR hf hp
      have hk' : isKV k f = false := by
        cases h : isKV k f
        · rfl
        · exact absurd (List.mem_filter.mpr ⟨hf, h⟩) hnd
      rcases hR.1 f hf with hm | ⟨k', v', rfl, _⟩
      · rw [M0_kvPair f hm] at hp; cases hp
      · rw [kvPair_kv] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        rw [isKV_kv] at hk'
        simp only [decide_eq_false_iff_not] at hk'
        simp [Stage1.upd, hk', hs]
    · simp at hf
  refine ⟨_, invoke_eq_ok (installed_rem hR) (by simp [C, progs]) (by simp [C, progs, freshB])
    (by simp only [C, progs]; rw [hany]; rfl) ?_ rfl ?_, ?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · have := isKV_head (List.mem_filter.mp hf).2
      simp [C, progs, this, isMeta]
    · simp at hf
  · intro c q hc _
    rcases guards_of hR hc with rfl | rfl
    · simp [C, holds]
    · exact fd_of hent
  · refine ⟨?_, ?_, ?_, by simp [hR.2.2.2]⟩
    · intro f hf
      rcases mem_applyΔ.mp hf with ⟨hf', _⟩ | hf'
      · rcases hR.1 f hf' with hm | ⟨k', v', rfl, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨k', v', rfl, hent _ hf k' v' (kvPair_kv k' v')⟩
      · simp at hf'
    · intro f hf
      exact mem_applyΔ.mpr (Or.inl ⟨hR.2.1 f hf, fun hd =>
        by have := (List.mem_filter.mp hd).2; rw [M0_isKV k f hf] at this; cases this⟩)
    · intro a b hab
      by_cases e : a = k
      · subst e; simp [Stage1.upd] at hab
      · have hs : s a = some b := by simpa [Stage1.upd, e] using hab
        exact mem_applyΔ.mpr (Or.inl ⟨hR.2.2.1 a b hs, fun hd => by
          have := (List.mem_filter.mp hd).2; rw [isKV_kv] at this; simp [e] at this⟩)

theorem lookup_rep {s} {σ : State KP KG} (hR : Rep s σ) (k : Nat) : lookup k σ.F = s k := by
  cases hs : s k with
  | some v =>
    unfold lookup
    cases hl : σ.F.findSome? (fun f => match kvPair f with
        | some (a, b) => if a = k then some b else none
        | none => none) with
    | none =>
      rw [List.findSome?_eq_none_iff] at hl
      have := hl (kv k v) (hR.2.2.1 k v hs)
      simp [kvPair_kv] at this
    | some b =>
      obtain ⟨f, hf, hfb⟩ := List.exists_of_findSome?_eq_some hl
      cases hp : kvPair f with
      | none => rw [hp] at hfb; cases hfb
      | some ab =>
        obtain ⟨a, b'⟩ := ab
        rw [hp] at hfb
        simp only at hfb
        split at hfb
        · rename_i e; subst e
          cases hfb
          have := rep_entry hR hf hp
          rw [hs] at this; exact this.symm
        · cases hfb
  | none =>
    unfold lookup
    rw [List.findSome?_eq_none_iff.mpr]
    intro f hf
    cases hp : kvPair f with
    | none => rfl
    | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only
      split
      · rename_i e; subst e
        have := rep_entry hR hf hp
        rw [hs] at this; cases this
      · rfl

def ev : Nat → List Fct → Option Nat := lookup

abbrev H := C3Host C σ0 Nat (Option Nat) ev

def cPut (k v : Nat) : H.Op := (⟨1, .put, [.atom k, .atom v], [], []⟩ : Call KP)
def cRem (k : Nat) : H.Op := (⟨1, .rem, [.atom k], [], []⟩ : Call KP)

def tr : Translation H (KVMap Nat Nat) where
  opMap
    | .put k v => .act (cPut k v) .skip
    | .delete k => .act (cRem k) .skip
  obsMap k := [k]
  dec _ outs := List.headD (α := Option Nat) outs none

theorem exec_put_ok {σ σ' : State KP KG} {k v : Nat}
    (h : invoke C σ 1 .put [.atom k, .atom v] [] [] = .ok σ') :
    execIn (F := H) [] (tr.opMap (.put k v)) σ = some σ' := by
  simp only [tr, execIn, Prog.exec, H, C3Host, cPut, h, List.all_nil, ite_true]

theorem exec_rem_ok {σ σ' : State KP KG} {k : Nat}
    (h : invoke C σ 1 .rem [.atom k] [] [] = .ok σ') :
    execIn (F := H) [] (tr.opMap (.delete k)) σ = some σ' := by
  simp only [tr, execIn, Prog.exec, H, C3Host, cRem, h, List.all_nil, ite_true]

theorem exec_rem_fail {σ : State KP KG} {k : Nat}
    (h : invoke C σ 1 .rem [.atom k] [] [] = .fail 1) :
    execIn (F := H) [] (tr.opMap (.delete k)) σ = none := by
  simp only [tr, execIn, Prog.exec, H, C3Host, cRem, h]

/-- **Theorem (the KV map is accommodated by C-3).** -/
def kv_c3_acc : Acc H (C3Mech C σ0 Nat (Option Nat) ev [.put, .rem]) [] (KVMap Nat Nat) where
  tr := tr
  R := Rep
  admits := by
    refine ⟨?_, fun _ => rfl, fun _ => trivial⟩
    intro o
    cases o with
    | put k v => exact ⟨_, rfl, by simp [cPut]⟩
    | delete k => exact ⟨_, rfl, by simp [cRem]⟩
  sim := by
    refine ⟨⟨fun f hf => Or.inl hf, fun f hf => hf, fun k v h => by simp [KVMap] at h, rfl⟩,
      ?_, ?_, ?_⟩
    · intro s σ o hR
      cases o with
      | put k v =>
        obtain ⟨σ', h, _⟩ := step_put s σ hR k v
        rw [exec_put_ok h]
        exact ⟨fun h => by simp [KVMap] at h, fun h => by cases h⟩
      | delete k =>
        cases hk : s k with
        | none =>
          rw [exec_rem_fail (step_rem_absent s σ hR k hk)]
          simp [KVMap, hk]
        | some v =>
          obtain ⟨σ', h, _⟩ := step_rem s σ hR k v hk
          rw [exec_rem_ok h]
          exact ⟨fun h => by simp [KVMap, hk] at h, fun h => by cases h⟩
    · intro s σ o s' σ' hR hs he
      cases o with
      | put k v =>
        obtain ⟨σ'', h, hR'⟩ := step_put s σ hR k v
        rw [exec_put_ok h] at he
        cases he
        simp only [KVMap] at hs
        have := Option.some.inj hs; subst this; exact hR'
      | delete k =>
        cases hk : s k with
        | none => simp [KVMap, hk] at hs
        | some v =>
          obtain ⟨σ'', h, hR'⟩ := step_rem s σ hR k v hk
          rw [exec_rem_ok h] at he
          cases he
          simp only [KVMap, hk] at hs
          have := Option.some.inj hs; subst this; exact hR'
    · intro s σ k hR
      show List.headD [lookup k σ.F] none = s k
      simp [lookup_rep hR k]

/-- **R1-X7 contrast.** The bridge guard "once present, key 0 is never erased"
cannot be installed on the owner's head by principal 2, who holds no veto
grant: Π0 rejects it (`unauthorized`). (In F-002, `kv_x7_guard_breaks` showed
the same guard destroys the Stage-1 KV accommodation once installed.) -/
theorem kv_foreign_veto_unauthorized :
    metaCommit C σ0 2 [] [.guard (.protect 0) 2] [] = .unauthorized := by decide

end KVInst

end Quintessence.C3
