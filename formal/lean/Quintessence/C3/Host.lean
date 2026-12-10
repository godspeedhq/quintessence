import Quintessence.C3.Composition
import Quintessence.Stage1.Accommodation

/-!
# C-3 as a Stage-1 foundation `F`, with C-3's mechanism class `M`

Status: **Definition**.

* `C3Host C σ0 Q Out ev` presents a C-3 core as a `Spec` (the foundation `F` of
  `Stage1.Acc F M Γ S`): its primitive operations are invocations
  `invoke(p, o, args, w)` (with the core's minting choice `zs` fixed by the
  translation), its primitive observations are queries `ev q` over the fact
  set (C-3 M-obs: "Each S-observer maps to one L-query"; the query language is
  a parameter, like `L`). Its initial state `σ0` is the state after the
  extension's installation commits (C-3 A0: "K's installation commits are
  admitted from `Ctx`, leaving the host in state σ₀").
* `C3Mech Ps` is C-3 §7's M-op: "Each S-operation `o_S` maps to **one**
  invocation of **one** program `τ(o_S) ∈ P_K`. There is no client-side
  multi-step logic". Programs are `act call skip` with `call.o ∈ Ps`; no
  `read` (so "Client values reaching the state unchecked" is impossible at the
  Stage-1 level). Observations: exactly one primitive query. Decoders: any
  (C-3's M-out "fixed structural library" is **not** modelled; recorded).
* The Stage-1 context `Γ` is unused (`[]`): C-3's constraints live *inside*
  the host state and are checked by `invoke` itself.
-/

namespace Quintessence.C3

open Quintessence.Stage1

/-- A primitive invocation. -/
structure Call (P : Type) where
  p : Nat
  o : P
  args : List Val
  w : List Val
  zs : List Nat

variable {P G : Type} [DecidableEq P] [DecidableEq G]

/-- The C-3 core as a `Spec`. -/
def C3Host (C : Core P G) (σ0 : State P G) (Q Out : Type)
    (ev : Q → List (Fact P G) → Out) : Spec where
  State := State P G
  Op := Call P
  Obs := Q
  Out := Out
  init := σ0
  step σ c :=
    match invoke C σ c.p c.o c.args c.w c.zs with
    | .ok σ' => some σ'
    | _ => none
  observe σ q := ev q σ.F
  inv σ := Steps C σ0 σ

/-- C-3 §7 M-op / M-obs. -/
def C3Mech (C : Core P G) (σ0 : State P G) (Q Out : Type)
    (ev : Q → List (Fact P G) → Out) (Ps : List P) : Mech (C3Host C σ0 Q Out ev) where
  progOK prog := ∃ c : Call P, prog = .act c .skip ∧ c.o ∈ Ps
  obsOK qs := qs.length = 1
  decOK _ _ := True

theorem C3Host_step_ok {C : Core P G} {σ0 : State P G} {Q Out : Type}
    {ev : Q → List (Fact P G) → Out} {σ σ' : State P G} {c : Call P}
    (h : invoke C σ c.p c.o c.args c.w c.zs = .ok σ') :
    (C3Host C σ0 Q Out ev).step σ c = some σ' := by
  simp only [C3Host, h]

theorem C3Host_step_none {C : Core P G} {σ0 : State P G} {Q Out : Type}
    {ev : Q → List (Fact P G) → Out} {σ : State P G} {c : Call P}
    (h : ∀ σ', invoke C σ c.p c.o c.args c.w c.zs ≠ .ok σ') :
    (C3Host C σ0 Q Out ev).step σ c = none := by
  unfold C3Host
  dsimp only
  cases hi : invoke C σ c.p c.o c.args c.w c.zs with
  | ok σ' => exact absurd hi (h σ')
  | _ => rfl

/-- A single-invocation program executes as one C-3 commit. -/
theorem exec_call {C : Core P G} {σ0 : State P G} {Q Out : Type}
    {ev : Q → List (Fact P G) → Out} (c : Call P) (σ : State P G) :
    execIn (F := C3Host C σ0 Q Out ev) [] (.act (c : (C3Host C σ0 Q Out ev).Op) .skip) σ =
      (C3Host C σ0 Q Out ev).step σ c := by
  simp only [execIn, Prog.exec]
  cases (C3Host C σ0 Q Out ev).step σ c <;> rfl

end Quintessence.C3
