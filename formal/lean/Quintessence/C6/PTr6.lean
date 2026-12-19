import Quintessence.C6.PSC1m6
import Quintessence.Persistence.Abstract

/-!
# M6-6 (C6-P(ii), (iv)), piece 5: `TraceC6`, the epoch/index trace model, D1 and MC-T26(a)

Status: **Machine-checked.** Spec: `foundations/candidates/C-6.5.md` (D8′, maintenance Fix 102),
C-6.4 Δ-P3 (SC-10 Fix 100, D8′, SC-1m logical image, mixed sequences Fix 93, maintenance files),
C-6.3 Δ-P3 (classes and class order Fix 88; epochs, lineage, liveness, κ-durability, grace,
binding, floor Fix 80; D1–D4′; SC-1m; `TraceC6`), C-6.2 Δ-P1 (crash kinds, recovery kind, SC-2p),
and C-6.3/C-6.4 Δ-P1 (SC-9).

**The model.** The serial implementation runs over a backend `M : DMech S V` (a C-4.12 `Mechanism`
over indexed states, plus a delayed program) and a class map `cls`. Its configuration holds the
states of the current lineage (`hist`), the epoch that produced each of them (`born`), their
classes (`cl`), the current epoch, the clock, the durable image (clean, recovering the state at
index `base`), and the delayed commits above `base`. These are **issued** (`iss`, writes pending in
the OS) or **buffered** in process memory (`buf`). Pending writes are recomputed from the
**logical image** (`segW`, Fix 90). The logical image is also what every program and observer reads
(SC-RM). Events (`TStep`), one per clock tick:

* `commitP`: a `(durable, durable)` commit, which includes every meta-commit (Fix 72), through
  `M.prog`. It runs only with nothing pending (Fix 93).
* `commitD`: a commit with a delayed component, through `progD`. If `c^proc = durable` its writes
  are issued at once (SC-2p), and otherwise they are buffered.
* `issue`: the buffered writes are issued (SC-10, κ = proc).
* `sync`: a store-wide flush that completes with `ok` (SC-10, κ = power). Maintenance flushes of
  files disjoint from the commits' files (Fix 102) do not touch this image and are not modelled
  here (see `PD8_6.lean`).
* `release k ok`: a response revealing state `k`. It is released only if every state up to `k` of
  class `durable` for κ is at most `dIdx κ`, the index up to which states are κ-durable by
  construction (synced for power, issued for proc).
* `recover κ …`: a failure event of kind κ followed by SC-9 and any number of interrupted
  recoveries. For κ = proc, every issued write lands (FA-1′(b), as reduced by
  `procSync_reduces6`). For κ = power, the image is a crash-model outcome over the issued writes
  (`errFault_reduces6`). The issued writes may end in the middle of a commit. The implementation
  resumes at the index recovery returns, and a new epoch begins.
* `crashP κ …`: the same, during a durable commit's `M.prog`.

**Names and lineage.** A state is named `(e, i)`, where `e` is the epoch that produced it. Names of
the form `(e, i)` with `i ≤ j` that C-6.3 identifies with the parent's are represented by the
parent's name, so each ≡-class has one canonical name. The ancestors of the head `h(R)` are then
`(born[i], i)` for `i ≤ top`, and a recovery records that list (`Ent.rcv … lin j`). Liveness of
`(e, i)` at `R` is `lin[i] = e`.

* **`trace_inv6`** (**D1**): along every run from a clean start, the durable image is clean and
  recovers exactly `(base, σ_base)`, the logical image recovers `(top, σ_top)`, and every state of
  the lineage is committed from genesis (`T.Committed`).
* **`trace_reachable6`** (**MC-T26(a)** on `TraceC6`): every state the implementation resumes at
  is committed, so for Core6 (`tsys5 (L6K H)`) it is reachable.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

open Quintessence.Persistence

/-! ## Classes, kinds, log entries -/

/-- A class component (C-6.2 Δ-P3(i); order: `durable < delayed(δ) < delayed(δ′) < delayed(∞)`). -/
inductive Cls where
  | dur
  | del (δ : Nat)
  | inf
  deriving DecidableEq

/-- A class pair `(c^proc, c^power)`. -/
structure CP where
  pr : Cls
  pw : Cls
  deriving DecidableEq

/-- Failure and recovery kinds, `proc < power`. -/
inductive Kind where
  | proc
  | power
  deriving DecidableEq

/-- The kind order. -/
def Kind.le : Kind → Kind → Prop
  | .proc, _ => True
  | .power, .power => True
  | .power, .proc => False

/-- The class component for a kind. -/
def CP.get (c : CP) : Kind → Cls
  | .proc => c.pr
  | .power => c.pw

/-- `(durable, durable)`. -/
def durCP : CP := ⟨.dur, .dur⟩

/-- Log entries. Every entry carries the time of the event that wrote it. -/
inductive Ent where
  /-- state `(e, i)` was produced by a commit of class `c` -/
  | com (t e i : Nat) (c : CP)
  /-- a response revealing the state at the end of lineage `lin` (its ancestors' epochs) -/
  | rel (t : Nat) (lin : List Nat) (isOk : Bool)
  /-- a recovery of kind `κ` with failure time `t`, head lineage `lin`, resuming at index `j` -/
  | rcv (t : Nat) (κ : Kind) (lin : List Nat) (j : Nat)
  /-- a store-wide `sync` that completed with `ok` -/
  | sync (t : Nat)
  /-- buffered writes issued -/
  | issue (t : Nat)

/-- The time of an entry. -/
def Ent.time : Ent → Nat
  | .com t .. => t
  | .rel t .. => t
  | .rcv t .. => t
  | .sync t => t
  | .issue t => t

/-! ## Configurations -/

/-- A configuration of the serial implementation. -/
structure Cfg (S V : Type) where
  hist : List S
  cur : S
  born : List Nat
  cl : List CP
  ep : Nat
  now : Nat
  dur : Img V
  base : Nat
  iss : List S
  buf : List S
  log : List Ent

section Trace

variable {T : TSys} {V : Type} (fm : FailureModel V) (M : DMech T.State V) (cls : T.Tx → CP)

/-- The index of the head of the current lineage. -/
def top (c : Cfg T.State V) : Nat := c.base + c.iss.length + c.buf.length

/-- The index up to which states are κ-durable by construction: synced (power), issued (proc). -/
def dIdx (c : Cfg T.State V) : Kind → Nat
  | .power => c.base
  | .proc => c.base + c.iss.length

/-- An admissible step of a delayed-class commit. -/
def DelOk (s s' : T.State) : Prop := ∃ t, T.Admissible t s ∧ T.apply t s = s' ∧ cls t ≠ durCP

/-- The per-commit writes of the delayed commits above `base`, on the logical image. -/
def segOf (c : Cfg T.State V) : List (List (Nat × V)) := segW M c.dur c.base (c.iss ++ c.buf)

/-- **The logical image** (SC-RM): the durable image updated by every write since the last `sync`.
Programs and observers compute on it. -/
def logical (c : Cfg T.State V) : Img V := applyW c.dur (segOf M c).flatten

/-- **`TraceC6` steps.** -/
inductive TStep : Cfg T.State V → Cfg T.State V → Prop
  | commitP {c : Cfg T.State V} {t : T.Tx} {dev : Dev V} :
      c.iss = [] → c.buf = [] → T.Admissible t c.cur → cls t = durCP →
      Exec fm ⟨c.dur, []⟩ (M.prog c.dur (top c + 1, T.apply t c.cur)) dev →
      TStep c { c with
        hist := c.hist ++ [T.apply t c.cur], cur := T.apply t c.cur, born := c.born ++ [c.ep],
        cl := c.cl ++ [cls t], now := c.now + 1, dur := dev.dur, base := top c + 1,
        log := c.log ++ [.com c.now c.ep (top c + 1) (cls t)] }
  | commitD {c : Cfg T.State V} {t : T.Tx} :
      T.Admissible t c.cur → cls t ≠ durCP → ((cls t).pr = .dur → c.buf = []) →
      TStep c { c with
        hist := c.hist ++ [T.apply t c.cur], cur := T.apply t c.cur, born := c.born ++ [c.ep],
        cl := c.cl ++ [cls t], now := c.now + 1,
        iss := if (cls t).pr = .dur then c.iss ++ [T.apply t c.cur] else c.iss,
        buf := if (cls t).pr = .dur then c.buf else c.buf ++ [T.apply t c.cur],
        log := c.log ++ [.com c.now c.ep (top c + 1) (cls t)] }
  | issue {c : Cfg T.State V} :
      TStep c { c with
        iss := c.iss ++ c.buf, buf := [], now := c.now + 1, log := c.log ++ [.issue c.now] }
  | sync {c : Cfg T.State V} :
      TStep c { c with
        dur := logical M c, base := top c, iss := [], buf := [], now := c.now + 1,
        log := c.log ++ [.sync c.now] }
  | release {c : Cfg T.State V} {k : Nat} {ok : Bool} :
      k ≤ top c → (∀ κ i, 1 ≤ i → i ≤ k → (c.cl.getD i durCP).get κ = .dur → i ≤ dIdx c κ) →
      TStep c { c with
        now := c.now + 1, log := c.log ++ [.rel c.now (c.born.take (k + 1)) ok] }
  | recover {c : Cfg T.State V} {κ : Kind} {ip : List T.State} {m : Nat} {q : List (Nat × V)}
      {img e : Img V} {dev : Dev V} {j : Nat} {s : T.State} :
      (ip = [] ∨ ∃ s', ip = [s'] ∧ c.buf = [] ∧ DelOk cls c.cur s') →
      Issued (segW M c.dur c.base (c.iss ++ c.buf ++ ip)) m q → c.iss.length ≤ m →
      m ≤ c.iss.length + c.buf.length →
      (κ = .proc → img = applyW c.dur (pre (segW M c.dur c.base (c.iss ++ c.buf ++ ip)) m q)) →
      (κ = .power → fm.crashes c.dur (pre (segW M c.dur c.base (c.iss ++ c.buf ++ ip)) m q) img) →
      Interrupted fm M.toMechanism img e → Exec fm ⟨e, []⟩ (M.repair e) dev → M.recover dev.dur = some (j, s) →
      TStep c {
        hist := c.hist.take (j + 1), cur := s, born := c.born.take (j + 1), cl := c.cl.take (j + 1),
        ep := c.ep + 1, now := c.now + 1, dur := dev.dur, base := j, iss := [], buf := [],
        log := c.log ++ [.rcv c.now κ c.born j] }
  | crashP {c : Cfg T.State V} {κ : Kind} {t : T.Tx} {k : Nat} {img e : Img V} {dev : Dev V} {j : Nat}
      {s : T.State} :
      c.iss = [] → c.buf = [] → T.Admissible t c.cur → cls t = durCP →
      (κ = .power → CrashAfter fm c.dur (M.prog c.dur (top c + 1, T.apply t c.cur)) k img) →
      (κ = .proc → ∃ dv : Dev V, Exec fm ⟨c.dur, []⟩ ((M.prog c.dur (top c + 1, T.apply t c.cur)).take k) dv ∧
        img = applyW dv.dur dv.pend) →
      Interrupted fm M.toMechanism img e → Exec fm ⟨e, []⟩ (M.repair e) dev → M.recover dev.dur = some (j, s) →
      TStep c {
        hist := (c.hist ++ [T.apply t c.cur]).take (j + 1), cur := s,
        born := (c.born ++ [c.ep]).take (j + 1), cl := (c.cl ++ [cls t]).take (j + 1),
        ep := c.ep + 1, now := c.now + 1, dur := dev.dur, base := j, iss := [], buf := [],
        log := c.log ++ [.com c.now c.ep (top c + 1) (cls t), .rcv c.now κ (c.born ++ [c.ep]) j] }

/-- Runs. -/
inductive Exe : Cfg T.State V → Cfg T.State V → Prop
  | refl (c : Cfg T.State V) : Exe c c
  | step {c c1 c2 : Cfg T.State V} : TStep fm M cls c c1 → Exe c1 c2 → Exe c c2

/-- The initial configuration over a clean image `d₀` recovering `(0, s₀)`. -/
def cfg0 (d₀ : Img V) (s₀ : T.State) : Cfg T.State V :=
  ⟨[s₀], s₀, [0], [durCP], 0, 0, d₀, 0, [], [], []⟩

end Trace

/-! ## List lemmas -/

theorem getD_app_of_len {α : Type} (l r : List α) (b j : Nat) (d : α) (hl : l.length = b + 1) :
    (l ++ r).getD (b + j) d = (l.getD b d :: r).getD j d := by
  cases j with
  | zero => simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : b < l.length)]
  | succ j =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega)]
    congr 2; omega

end Quintessence.C6.P
