import Quintessence.C3.Host
import Quintessence.Stage1.NonVacuity

/-!
# C-3 sealing and core execution vs. R1-T3 (operation vacuity)

Status: **Machine-checked theorems** (generic LT3-5) and **machine-checked
instances**.

Clauses (quoted from C-3):
* §5: "**Sealing.** `seal(V, P)` is the authority constraint
  `(∃ head ∈ V touched) → ∃o ∈ P. invoked(o)`, installed by `owner(V)`."
* §8.3 A2: "For every admitted commit `σ → σ'`, by *any* principal running *any*
  program, with σ reachable, either `α(σ') = α(σ)` (a stutter step), or there
  are `o, arg, ret` with `(α(σ'), ret) ∈ o(α(σ), arg)`".
* §8.3 A7: "`seal(V_K, P_K) ∈ C_K`. This is what makes A2 achievable against
  non-cooperating principals."
* §2.1: "A C-D2-style *ground delta* is the degenerate case where the witness is
  the delta and `ins/del` copy it. Such a program is legitimate in the core.
  **It cannot serve an accommodation unless its guard pins the witness to the
  specified operation**."
* §7: "Forbidden: Client values reaching the state unchecked".
* LT3-5: "If `seal(V, P)` is installed and every `o ∈ P` is *sound* …, then every
  admitted commit by any principal projects through α to an S-transition or a
  stutter."

Results:
* `sealed_step`, `LT3_5` (generic in `L`, programs, principals): **Confirmed**.
* R1-T3 in C-3 (`Ground` instance): the R1-T3 construction is C-3's
  ground-write program `setW` (the client's `f(v)` is its witness).
  - `ground_write_rogue`: if `setW ∈ P_K`, then for **every** `f` some principal's
    admitted `setW` commit is neither an `S_f` step nor a stutter: **A2 fails**.
  - `seal_blocks_ground_write`: if `setW ∉ P_K`, the seal rejects it
    (`violation seal`): `setW` cannot realise `apply` at all (A3 fails).
  - `nonowner_cannot_install`: a principal without ownership or a write grant
    cannot even install a program writing `V_K` (Π0 rule 2).
  So the construction is not an accommodation; the blocking rules are **A2**
  (made achievable by **A7/seal**, evaluated at §4 step 5) and, at the
  mechanism level, **M-op** (one core-executed invocation; no `read`).
* `core_exec_accommodates_every_f`: **but** a *core-executed* program computing
  `f` is admitted for **every** `f : ℕ → ℕ` (computable or not) when the program
  semantics are unrestricted: `Stage1.Acc (C3Host …) (C3Mech …) [] (RegF f)`.
  C-3's exclusion of arbitrary `f` therefore rests **entirely** on the logic
  being in 𝓛 (𝓛1 genericity, 𝓛2 PTIME), which this model (like C-3's own
  argument) leaves as a hypothesis. The vacuity is relocated, not removed —
  exactly as F-002 found for `Acc` (`blob_admitted`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C3

open Quintessence.Stage1

variable {P G : Type} [DecidableEq P] [DecidableEq G]

/-! ## Generic: sealing gives A2 (LT3-5) -/

/-- The semantics of `seal(V, Ps)` in the logic. -/
def SealSem (L : Lang P G) (c : G) (V : List Nat) (Ps : List P) : Prop :=
  L.scope c = V ∧ ∀ ctx : Ctx P G, L.holds c ctx = true ↔
    ((∀ f ∈ ctx.del ++ ctx.ins, f.head ∉ V) ∨ ∃ o ∈ Ps, ctx.invoked = some o)

/-- The facts with heads in `V` are the same. -/
def VFrame (V : List Nat) (F F' : List (Fact P G)) : Prop :=
  ∀ f, f.head ∈ V → (f ∈ F ↔ f ∈ F')

/-- **Theorem (sealing).** If `seal(V, Ps)` is installed in a state satisfying
`MetaInv`, every admitted commit — by any principal, running any program, or a
meta commit — either leaves every fact with head in `V` unchanged, or is an
invocation of a program in `Ps`. -/
theorem sealed_step {C : Core P G} {σ σ' : State P G} (hM : MetaInv C σ)
    {c : G} {V : List Nat} {Ps : List P} (hs : SealSem C.L c V Ps) {q : Nat}
    (hc : Fact.guard c q ∈ σ.F) (h : Step C σ σ') :
    VFrame V σ.F σ'.F ∨
      ∃ p o args w zs, o ∈ Ps ∧ invoke C σ p o args w zs = .ok σ' := by
  cases h with
  | inv p o args w zs h =>
    by_cases ho : o ∈ Ps
    · exact Or.inr ⟨p, o, args, w, zs, ho, h⟩
    · left
      obtain ⟨_, _, del, ins, _, _, _, hcon, hσ'⟩ := invoke_ok h
      subst hσ'
      cases ht : touches C.L c (del ++ ins)
      · intro f hf
        rw [← hs.1] at hf
        exact (untouched_agree ht f hf).symm
      · have hh := (hs.2 _).mp (hcon c q hc ht)
        rcases hh with hh | ⟨o', ho', he⟩
        · exfalso
          unfold touches at ht
          obtain ⟨f, hf, hfs⟩ := List.any_eq_true.mp ht
          rw [hs.1] at hfs
          exact hh f hf (by simpa using hfs)
        · simp only [Option.some.injEq] at he
          subst he; exact absurd ho' ho
  | mc p del ins zs h =>
    left
    obtain ⟨hmeta, _, _, _, _, _, _, hσ'⟩ := metaCommit_ok h
    subst hσ'
    intro f hf
    rw [← hs.1] at hf
    exact (untouched_agree (meta_untouched hM _ hmeta c q hc) f hf).symm

/-- **Theorem LT3-5 (sealing gives A2).** Let `α` read only facts with heads in
`V` (C-3 A1: "α depends only on the facts with heads in `V_K`"), let
`seal(V, Ps)` be installed, and let every program of `Ps` be sound from σ
(each admitted run is an S-transition `Sound (α σ) (α σ')`). Then every
admitted commit from σ, by any principal, is a stutter or sound. -/
theorem LT3_5 {C : Core P G} {σ σ' : State P G} (hM : MetaInv C σ)
    {c : G} {V : List Nat} {Ps : List P} (hs : SealSem C.L c V Ps) {q : Nat}
    (hc : Fact.guard c q ∈ σ.F) {A : Type} (α : List (Fact P G) → A)
    (hα : ∀ F F', VFrame V F F' → α F = α F')
    (Sound : A → A → Prop)
    (hsound : ∀ p o args w zs τ, o ∈ Ps → invoke C σ p o args w zs = .ok τ →
      Sound (α σ.F) (α τ.F))
    (h : Step C σ σ') : α σ'.F = α σ.F ∨ Sound (α σ.F) (α σ'.F) := by
  rcases sealed_step hM hs hc h with hf | ⟨p, o, args, w, zs, ho, hi⟩
  · exact Or.inl (hα _ _ hf).symm
  · exact Or.inr (hsound p o args w zs σ' ho hi)

/-! ## R1-T3 in C-3: the ground-write program -/

namespace Ground

/-- `setW` is the R1-T3 construction: arguments `[k]`, witness `[w]` (the
client-computed `f(v)`); it deletes `kv(k, ·)` and inserts `kv(k, w)` with no
guard pinning `w`. `applyStub` stands for any other program of the owner. -/
inductive MP where
  | setW
  | applyStub
  deriving DecidableEq, Repr

inductive MG where
  | seal (V : List Nat) (Ps : List MP)
  | fd (r : Nat)
  deriving DecidableEq, Repr

def isKV (k : Nat) : Fact MP MG → Bool
  | .user 5 (.atom k' :: _) => decide (k' = k)
  | _ => false

def holds : MG → Ctx MP MG → Bool
  | .seal V Ps, x => (x.del ++ x.ins).all (fun f => decide (f.head ∉ V)) ||
      Ps.any (fun o => decide (x.invoked = some o))
  | .fd r, x => x.post.all fun f => x.post.all fun g =>
      match f, g with
      | .user r1 [.atom a, .atom b], .user r2 [.atom a', .atom b'] =>
          !(decide (r1 = r ∧ r2 = r ∧ a = a')) || decide (b = b')
      | _, _ => true

def scope : MG → List Nat
  | .seal V _ => V
  | .fd r => [r]

def progs : Progs MP MG where
  writes _ := [5]
  bound _ := 4
  nmint _ _ _ _ := 0
  run
    | .setW, F, [.atom k], [.atom w], _ => .ok (F.filter (isKV k)) [.user 5 [.atom k, .atom w]]
    | _, _, _, _, _ => .fail 1

/-- The literal C-3 §4 core. -/
def C : Core MP MG := ⟨⟨holds, scope⟩, progs, false⟩

theorem sealSem (V : List Nat) (Ps : List MP) : SealSem C.L (.seal V Ps) V Ps := by
  refine ⟨rfl, fun x => ?_⟩
  simp only [C, holds, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true]

/-- Owner 1's installation: head 5, program `setW`, `seal(5, [setW])`, the FD. -/
def σI : State MP MG :=
  ⟨[.rel 5 1, .op .setW 1, .guard (.seal [5] [.setW]) 1, .guard (.fd 5) 1], [0, 1, 2, 3, 4, 5]⟩

/-- The R1-T3 construction's state with `kv(0, 0)`. -/
def σW : State MP MG := ⟨σI.F ++ [.user 5 [.atom 0, .atom 0]], σI.alloc⟩

theorem σW_reachable : Reachable C σW := by
  have s1 : metaCommit C genesis 1 []
      [.rel 5 1, .op .setW 1, .guard (.seal [5] [.setW]) 1, .guard (.fd 5) 1] [5] = .ok σI := by
    decide
  have s2 : invoke C σI 1 .setW [.atom 0] [.atom 0] [] = .ok σW := by decide
  exact .tail (.tail (.refl _) (.mc _ _ _ _ s1)) (.inv _ _ _ _ _ s2)

/-- **Theorem (R1-T3's construction fails A2 in C-3).** For every `f : ℕ → ℕ`
there is a value `w`, different from both `0` (no stutter) and `f 0` (not the
`S_f` step), such that a non-owner's (principal 2) invocation of the sealed program
`setW` from the reachable state `σW` (abstract map `{0 ↦ 0}`) is admitted and
yields the abstract map `{0 ↦ w}`. -/
theorem ground_write_rogue (f : Nat → Nat) :
    ∃ w, w ≠ 0 ∧ w ≠ f 0 ∧
      invoke C σW 2 .setW [.atom 0] [.atom w] [] =
        .ok ⟨σI.F ++ [.user 5 [.atom 0, .atom w]], σI.alloc ++ []⟩ := by
  by_cases h : f 0 = 1
  · refine ⟨2, by decide, by omega, ?_⟩
    decide
  · refine ⟨1, by decide, fun e => h e.symm, ?_⟩
    decide

/-- The owner seals `5` to a different program set (`setW` installed but not in
`P_K`). -/
def σS : State MP MG :=
  ⟨[.rel 5 1, .op .setW 1, .op .applyStub 1, .guard (.seal [5] [.applyStub]) 1,
    .user 5 [.atom 0, .atom 0]], [0, 1, 2, 3, 4, 5]⟩

/-- **Theorem (the seal blocks the ground write).** With `setW ∉ P_K`, every
principal's `setW` invocation that would change `V_K` is rejected by the seal
(§4 step 5). -/
theorem seal_blocks_ground_write (w : Nat) :
    ∀ p, invoke C σS p .setW [.atom 0] [.atom w] [] = .violation (.seal [5] [.applyStub]) := by
  intro p
  unfold invoke
  simp [σS, C, progs, installedOp, freshB, isKV, firstViolation, touches, scope, holds,
    Fact.head, isMeta, applyΔ]

/-- **Theorem (Π0 rule 2).** A principal that neither owns head 5 nor holds a write
grant on it cannot install a program writing 5. -/
theorem nonowner_cannot_install :
    metaCommit C σW 2 [] [.op .setW 2] [] = .unauthorized := by decide

end Ground

/-! ## Core execution: unrestricted program semantics accommodate every `f` -/

namespace Exec

inductive RP where
  | applyF
  | initR
  deriving DecidableEq, Repr

inductive RG where
  | seal
  deriving DecidableEq, Repr

def regVal : Fact RP RG → Option Nat
  | .user 5 [.atom v] => some v
  | _ => none

def holds : RG → Ctx RP RG → Bool
  | .seal, x => (x.del ++ x.ins).all (fun f => decide (f.head ≠ 5)) ||
      decide (x.invoked = some .applyF) || decide (x.invoked = some .initR)

/-- The program `applyF` is **core-executed**: it reads `reg(v)` and writes
`reg(f v)`; no client value reaches the state. `f` is an arbitrary Lean function
(S2: program semantics unrestricted). -/
def progs (f : Nat → Nat) : Progs RP RG where
  writes _ := [5]
  bound _ := 0
  nmint _ _ _ _ := 0
  run
    | .applyF, F, _, _, _ =>
      match F.findSome? regVal with
      | some v => .ok [.user 5 [.atom v]] [.user 5 [.atom (f v)]]
      | none => .fail 1
    | .initR, F, _, _, _ =>
      match F.findSome? regVal with
      | some _ => .fail 2
      | none => .ok [] [.user 5 [.atom 0]]

def C (f : Nat → Nat) : Core RP RG := ⟨⟨holds, fun _ => [5]⟩, progs f, false⟩

def M0 : List (Fact RP RG) := [.rel 5 1, .op .applyF 1, .op .initR 1, .guard .seal 1]
def A0 : List Nat := [0, 1, 2, 3, 4, 5]
def reg (v : Nat) : Fact RP RG := .user 5 [.atom v]
def σ0 : State RP RG := ⟨M0 ++ [reg 0], A0⟩

/-- σ0 is reached from genesis by the owner's installation and `initR`. -/
theorem σ0_reachable (f : Nat → Nat) : Reachable (C f) σ0 := by
  have s1 : metaCommit (C f) genesis 1 [] M0 [5] = .ok ⟨M0, A0⟩ := by
    simp [metaCommit, M0, A0, C, genesis, freshB, insOK, delOK, owns, granted, isMeta,
      Fact.head, REL, OP, GUARD, GRANT, NAME, firstViolation, firstInstallFail, holds,
      applyΔ, progs, noForgeOK]
  have s2 : invoke (C f) ⟨M0, A0⟩ 1 .initR [] [] [] = .ok σ0 := by
    rfl
  exact .tail (.tail (.refl _) (.mc _ _ _ _ s1)) (.inv _ _ _ _ _ s2)

theorem step_apply (f : Nat → Nat) (s : Nat) :
    invoke (C f) ⟨M0 ++ [reg s], A0⟩ 1 .applyF [] [] [] = .ok ⟨M0 ++ [reg (f s)], A0⟩ := by
  simp [invoke, M0, A0, C, installedOp, freshB, progs, regVal, firstViolation, touches,
    holds, applyΔ, Fact.head, isMeta, reg, List.findSome?_cons, REL, OP, GUARD]

def ev : Unit → List (Fact RP RG) → Nat := fun _ F => (F.findSome? regVal).getD 0

abbrev H (f : Nat → Nat) := C3Host (C f) σ0 Unit Nat ev

def call : Call RP := ⟨1, .applyF, [], [], []⟩

/-- **Theorem (vacuity relocated to 𝓛).** For **every** `f : ℕ → ℕ` (no property
of `f` is used), the C-3 core whose program semantics may compute `f`
accommodates `RegF f` (`v := f v`) under C-3's mechanism class (one
core-executed invocation of one sealed program per operation; no `read`; no
witness), in the empty Stage-1 context. Compare F-003 `R1_T3` (client-computed
deltas) and F-002 `client_read_accommodates` (`read`): here the vacuity enters
through the *program semantics*, i.e. through the logic `L`. -/
def core_exec_accommodates_every_f (f : Nat → Nat) :
    Acc (H f) (C3Mech (C f) σ0 Unit Nat ev [.applyF, .initR]) [] (RegF f) where
  tr :=
    { opMap := fun _ => .act call .skip
      obsMap := fun _ => [()]
      dec := fun _ outs => List.headD (α := Nat) outs 0 }
  R s σ := σ = ⟨M0 ++ [reg s], A0⟩
  admits := ⟨fun _ => ⟨call, rfl, by simp [call]⟩, fun _ => rfl, fun _ => trivial⟩
  sim := by
    have hstep : ∀ s, (H f).step ⟨M0 ++ [reg s], A0⟩ call = some ⟨M0 ++ [reg (f s)], A0⟩ :=
      fun s => C3Host_step_ok (step_apply f s)
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro s t o hR
      subst hR
      show ((RegF f).step s o).isNone ↔
        (execIn (F := H f) [] (.act (call : (H f).Op) .skip) ⟨M0 ++ [reg s], A0⟩).isNone
      rw [exec_call, hstep]
      simp [RegF]
    · intro s t o s' t' hR hs he
      subst hR
      have he' : (H f).step ⟨M0 ++ [reg s], A0⟩ call = some t' := by
        rw [← exec_call]; exact he
      rw [hstep] at he'
      simp only [RegF, Option.some.injEq] at hs
      subst hs
      exact (Option.some.inj he').symm
    · intro s t q hR
      subst hR
      show (List.headD [ev () (M0 ++ [reg s])] 0) = s
      simp [ev, M0, reg, regVal, List.findSome?_cons]

end Exec

end Quintessence.C3
