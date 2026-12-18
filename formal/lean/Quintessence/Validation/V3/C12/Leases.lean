/-!
# V3-C12: split-brain under leases — pauses, bounded clock drift and fencing tokens (S level)

Challenge-specific; does **not** import the C-5 machine. No `sorry`, no `native_decide`.

Time is data: real time and local clocks are natural numbers (one unit = 10 ms in the example).
The drift rate is `ρ = p/q`, with `p < q`, so `ρ < 1`. `Drift q p C` is the challenge's bound for
clock `C : real ↦ local`: a real duration `Δ` measures `Δ'` with `(q−p)Δ ≤ qΔ' ≤ (q+p)Δ`.

Machine-checked:
* **Invariant 3 / obligation 1** from the drift bound: `valid_ends` (validity measured from the
  request's **send** time ends before send + TTL); `regrant_after` (a re-grant happens no earlier
  than grant + TTL); `non_overlap` (no instant at which the old holder is valid and a later
  holder has its grant). **Counterexample** to measuring from **receipt**: `cex_receipt`.
* **Obligation 2** (leases alone are insufficient): `ex_step6_no_fencing` (a pause between
  `valid()` and the write; the write is accepted, B's update is lost, and the accepted tokens
  are not ordered).
* **Obligation 3** (fencing safety without timing): `fencing_safe` and `fencing_safe_run`. For
  **every** sequence of write attempts (any pauses, delays, drift violations or partitions: the
  storage sees only tokens), the accepted writes have non-decreasing tokens.
* **Obligation 4** (token monotonicity across failover): `tokens_increase` (every sequence of
  service events without a counter reset issues strictly increasing tokens); with a reset,
  `ex_step8_reset` (token 1 is issued after 34; storage rejects it, or, if storage was reset too,
  accepts it and breaks the ordering).
* **Obligation 5** (liveness bound): `grantable_by`.
* **Obligation 6** (per-key or no check): `cex_per_key`, `ex_step6_no_fencing`.
* **Example run** (steps 1–8): `ex_step1` … `ex_step8_reset`.

Not machine-checked: that every run of the full system (clients, network, service) maintains the
hypotheses of `non_overlap` (request sent before it is served; a grant's receipt after the grant;
the service's grant time for the current epoch is no earlier than its holder's lease start).
This is argued in `validation/results/round3/V3-C12.md`.
-/

set_option linter.deprecated false

namespace Quintessence.Validation.V3.C12

/-! ## 1. Drift, validity and re-grant -/

/-- Clock `C` (real time ↦ local time) is monotone and drifts at rate at most `ρ = p/q`. -/
def Drift (q p : Nat) (C : Nat → Nat) : Prop :=
  ∀ t₁ t₂, t₁ ≤ t₂ → C t₁ ≤ C t₂ ∧
    (q - p) * (t₂ - t₁) ≤ q * (C t₂ - C t₁) ∧ q * (C t₂ - C t₁) ≤ (q + p) * (t₂ - t₁)

/-- `valid_c()` at real time `t`: local elapsed time since `lease_start` (local time at real `s`)
is `< TTL·(1−ρ)`, scaled by `q`. -/
def Valid (q p TTL : Nat) (C : Nat → Nat) (s t : Nat) : Prop := q * (C t - C s) < TTL * (q - p)

instance (q p TTL : Nat) (C : Nat → Nat) (s t : Nat) : Decidable (Valid q p TTL C s t) :=
  inferInstanceAs (Decidable (_ < _))

/-- The service may grant again at real `t` after the grant (or renewal) at real `g`: its local
elapsed time is `≥ TTL·(1+ρ)`, scaled by `q`. -/
def Grantable (q p TTL : Nat) (Cs : Nat → Nat) (g t : Nat) : Prop :=
  TTL * (q + p) ≤ q * (Cs t - Cs g)

instance (q p TTL : Nat) (C : Nat → Nat) (g t : Nat) : Decidable (Grantable q p TTL C g t) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Validity measured from the **send** time ends no later than send + TTL (real time). -/
theorem valid_ends {q p TTL : Nat} {C : Nat → Nat} {s t : Nat} (_hq : p < q) (hC : Drift q p C)
    (hst : s ≤ t) (hv : Valid q p TTL C s t) : t < s + TTL := by
  have h1 := (hC s t hst).2.1
  have h2 : (q - p) * (t - s) < (q - p) * TTL := by
    have := Nat.lt_of_le_of_lt h1 hv
    rwa [Nat.mul_comm TTL] at this
  have h3 := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- A re-grant happens no earlier than (grant time + TTL). -/
theorem regrant_after {q p TTL : Nat} {Cs : Nat → Nat} {g t : Nat} (hq : p < q)
    (hC : Drift q p Cs) (hg : g ≤ t) (hgr : Grantable q p TTL Cs g t) : g + TTL ≤ t := by
  have h1 := (hC g t hg).2.2
  have h2 : (q + p) * TTL ≤ (q + p) * (t - g) := by
    rw [Nat.mul_comm (q + p) TTL]; exact Nat.le_trans hgr h1
  have h3 := Nat.le_of_mul_le_mul_left h2 (by omega : 0 < q + p)
  omega

/-- **Lease non-overlap (invariant 3).** A's current lease was requested at real `sA`; the
service last granted or renewed A's epoch at real `gA ≥ sA`; it granted B's epoch at real
`gB ≥ gA` because `Grantable` held. B received the grant at `rB ≥ gB`, and is a holder at `t ≥ rB`.
Then A is not valid at `t`. -/
theorem non_overlap {q p TTL : Nat} {CA Cs : Nat → Nat} {sA gA gB rB t : Nat} (hq : p < q)
    (hA : Drift q p CA) (hS : Drift q p Cs) (h1 : sA ≤ gA) (h2 : gA ≤ gB)
    (hgr : Grantable q p TTL Cs gA gB) (h3 : gB ≤ rB) (h4 : rB ≤ t) :
    ¬ Valid q p TTL CA sA t := by
  intro hv
  have := valid_ends hq hA (by omega) hv
  have := regrant_after hq hS h2 hgr
  omega

/-- **Liveness bound (obligation 5).** If `(1−ρ)(t − g) ≥ TTL(1+ρ)`, i.e. `t − g ≥
TTL·(1+ρ)/(1−ρ)`, the lease is grantable again at real `t` (plus message delay, not modelled). -/
theorem grantable_by {q p TTL : Nat} {Cs : Nat → Nat} {g t : Nat} (hC : Drift q p Cs)
    (hg : g ≤ t) (h : TTL * (q + p) ≤ (q - p) * (t - g)) : Grantable q p TTL Cs g t :=
  Nat.le_trans h (hC g t hg).2.1

/-- A perfect clock satisfies every drift bound. -/
theorem drift_id (q p : Nat) : Drift q p id := by
  intro t₁ t₂ h
  exact ⟨h, Nat.mul_le_mul_right _ (Nat.sub_le q p), Nat.mul_le_mul_right _ (Nat.le_add_right q p)⟩

/-! Example parameters: TTL = 10 s = 1000 units, ρ = 0.01 = 1/100. -/
def q : Nat := 100
def p : Nat := 1
def TTL : Nat := 1000

/-- **Obligation 1, counterexample: measuring from receipt.** A sends at 0, the service grants at
0, and the grant reaches A at 500 (network delay). Measured from receipt, A is valid at 1100.
The service may re-grant at 1010; B gets the grant at 1010 and is valid at 1100. Two holders.
Measured from send, A is not valid at 1100. -/
theorem cex_receipt :
    Valid q p TTL id 500 1100 ∧ Grantable q p TTL id 0 1010 ∧ Valid q p TTL id 1010 1100 ∧
    ¬ Valid q p TTL id 0 1100 := by decide

/-! ## 2. Storage with fencing (obligations 3 and 6) -/

structure Store where
  data : Nat
  maxTok : Nat
  /-- the accepted writes `(token, effect)`, in acceptance order (the abstract denotation) -/
  log : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- `storage.write(token, x)`: `StaleToken` (returned `false`, no change) iff `token < max_token`. -/
def swrite (st : Store) (tok x : Nat) : Store × Bool :=
  if tok < st.maxTok then (st, false)
  else (⟨x, max st.maxTok tok, st.log ++ [(tok, x)]⟩, true)

/-- Storage that performs no token check. -/
def swriteNo (st : Store) (tok x : Nat) : Store × Bool := (⟨x, max st.maxTok tok, st.log ++ [(tok, x)]⟩, true)

def runW (st : Store) : List (Nat × Nat) → Store
  | [] => st
  | (t, x) :: ws => runW (swrite st t x).1 ws

/-- The effect-ordering property: accepted tokens are non-decreasing. -/
abbrev Ordered (l : List (Nat × Nat)) : Prop := l.Pairwise (fun a b => a.1 ≤ b.1)

def SInv (st : Store) : Prop := (∀ e ∈ st.log, e.1 ≤ st.maxTok) ∧ Ordered st.log

theorem swrite_inv (st : Store) (t x : Nat) (h : SInv st) : SInv (swrite st t x).1 := by
  unfold swrite
  split
  · exact h
  · rename_i hlt
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact Nat.le_trans (h.1 e he) (Nat.le_max_left _ _)
      · simp at he; subst he; exact Nat.le_max_right _ _
    · unfold Ordered
      rw [List.pairwise_append]
      refine ⟨h.2, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp at hb; subst hb
      have := h.1 a ha; simp; omega

/-- `max_token` is monotone (invariant 2). -/
theorem swrite_mono (st : Store) (t x : Nat) : st.maxTok ≤ (swrite st t x).1.maxTok := by
  unfold swrite; split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

theorem fencing_safe : ∀ (st : Store) (ws : List (Nat × Nat)), SInv st → SInv (runW st ws)
  | _, [], h => h
  | st, (t, x) :: ws, h => fencing_safe _ ws (swrite_inv st t x h)

def st0 : Store := ⟨0, 0, []⟩

/-- **Fencing safety without timing assumptions (obligation 3).** From the initial storage, for
every sequence of write attempts in any order, the accepted writes form contiguous epochs of
non-decreasing token: no write with token `t` is accepted after one with `t' > t`. -/
theorem fencing_safe_run (ws : List (Nat × Nat)) : Ordered (runW st0 ws).log :=
  (fencing_safe st0 ws ⟨fun _ h => by simp [st0] at h, List.Pairwise.nil⟩).2

/-- Per-key checking: `max_token` per key. Keys 1, 2. -/
structure KStore where
  maxTok : Nat → Nat
  log : List (Nat × Nat × Nat)   -- (key, token, effect)

def kwrite (st : KStore) (k tok x : Nat) : KStore × Bool :=
  if tok < st.maxTok k then (st, false)
  else (⟨fun j => if j = k then max (st.maxTok k) tok else st.maxTok j, st.log ++ [(k, tok, x)]⟩, true)

def ks0 : KStore := ⟨fun _ => 0, []⟩

/-- **Obligation 6, per-key check.** B (token 34) writes key 1; then the paused A (token 33)
writes key 2, and the write is accepted. Per key the order holds, but the global effect sequence
`[(34, ·), (33, ·)]` is not epoch-ordered: mutual exclusion **across keys** (and every multi-key
invariant) is lost. -/
theorem cex_per_key :
    let s1 := kwrite ks0 1 34 2
    let s2 := kwrite s1.1 2 33 1
    s1.2 = true ∧ s2.2 = true ∧
    decide (Ordered (s2.1.log.map (fun e => (e.2.1, e.2.2)))) = false := by decide

/-! ## 3. The lock service and fencing tokens (invariant 1, obligation 4) -/

inductive SErr where
  | busy
  | unavailable
  | leaseLost
  deriving DecidableEq, Repr

inductive Res (α : Type) where
  | ok (a : α)
  | err (e : SErr)
  deriving DecidableEq, Repr

/-- Service state: the holder **epoch** `(client, token)`, `granted_at` (service-local), the next
token, and whether a quorum is reachable. -/
structure Svc where
  holder : Option (Nat × Nat)
  gAt : Nat
  next : Nat
  up : Bool
  deriving DecidableEq, Repr

/-- `acquire(c)` processed at service-local time `now`. -/
def acquire (s : Svc) (c now : Nat) : Res (Svc × Nat) :=
  if !s.up then .err .unavailable
  else if s.holder.isNone || decide (TTL * (q + p) ≤ q * (now - s.gAt)) then
    .ok (⟨some (c, s.next), now, s.next + 1, s.up⟩, s.next)
  else .err .busy

/-- `renew(c, token)`: Ok iff `(c, token)` is still the holder epoch. -/
def renew (s : Svc) (c tok now : Nat) : Res Svc :=
  if !s.up then .err .unavailable
  else if s.holder = some (c, tok) then .ok { s with gAt := now } else .err .leaseLost

/-- `release(c, token)`. -/
def release (s : Svc) (c tok : Nat) : Res Svc :=
  if !s.up then .err .unavailable
  else if s.holder = some (c, tok) then .ok { s with holder := none } else .err .leaseLost

/-- Failover to a new leader at its local time `now`. The holder is kept, and the new leader
waits a full `TTL(1+ρ)` from `now`. `reset = true` models a counter that did **not** survive
(not consensus-backed or not durably persisted). -/
def failover (s : Svc) (reset : Bool) (now : Nat) : Svc :=
  ⟨s.holder, now, if reset then 1 else s.next, true⟩

inductive SEv where
  | acq (c now : Nat)
  | ren (c tok now : Nat)
  | rel (c tok : Nat)
  | fail (now : Nat)
  | down
  deriving DecidableEq, Repr

/-- One service event (failover never resets here); returns the token issued, if any. -/
def stepS (s : Svc) : SEv → Svc × List Nat
  | .acq c now => match acquire s c now with
    | .ok (s', t) => (s', [t])
    | .err _ => (s, [])
  | .ren c tok now => match renew s c tok now with
    | .ok s' => (s', [])
    | .err _ => (s, [])
  | .rel c tok => match release s c tok with
    | .ok s' => (s', [])
    | .err _ => (s, [])
  | .fail now => (failover s false now, [])
  | .down => ({ s with up := false }, [])

def runS (s : Svc) : List SEv → Svc × List Nat
  | [] => (s, [])
  | e :: es => let r := stepS s e; let r' := runS r.1 es; (r'.1, r.2 ++ r'.2)

theorem stepS_spec (s : Svc) (e : SEv) :
    s.next ≤ (stepS s e).1.next ∧ ∀ t ∈ (stepS s e).2, s.next ≤ t ∧ t < (stepS s e).1.next := by
  cases e with
  | acq c now =>
    simp only [stepS, acquire]
    split
    · rename_i h
      split at h
      · simp at h
      · split at h
        · simp at h; obtain ⟨rfl, rfl⟩ := h; simp
        · simp at h
    · simp
  | ren c tok now =>
    simp only [stepS, renew]
    split
    · rename_i h; split at h
      · simp at h
      · split at h
        · simp at h; subst h; simp
        · simp at h
    · simp
  | rel c tok =>
    simp only [stepS, release]
    split
    · rename_i h; split at h
      · simp at h
      · split at h
        · simp at h; subst h; simp
        · simp at h
    · simp
  | fail now => simp [stepS, failover]
  | down => simp [stepS]

theorem runS_mono : ∀ (s : Svc) (es : List SEv), s.next ≤ (runS s es).1.next
  | _, [] => Nat.le_refl _
  | s, e :: es => Nat.le_trans (stepS_spec s e).1 (runS_mono _ es)

/-- **Invariant 1 / obligation 4.** With a counter that survives failover, every sequence of
service events (grants, renewals, releases, failovers, outages) issues strictly increasing
tokens, all below the current `next_token`. -/
theorem tokens_increase : ∀ (s : Svc) (es : List SEv),
    (runS s es).2.Pairwise (· < ·) ∧ ∀ t ∈ (runS s es).2, s.next ≤ t ∧ t < (runS s es).1.next
  | s, [] => by simp [runS]
  | s, e :: es => by
    obtain ⟨ih1, ih2⟩ := tokens_increase (stepS s e).1 es
    obtain ⟨h1, h2⟩ := stepS_spec s e
    simp only [runS]
    refine ⟨List.pairwise_append.2 ⟨?_, ih1, fun a ha b hb => ?_⟩, fun t ht => ?_⟩
    · -- a single step issues at most one token
      cases e <;> simp only [stepS] <;> first | (split <;> simp) | simp
    · exact Nat.lt_of_lt_of_le (h2 a ha).2 (ih2 b hb).1
    · rcases List.mem_append.1 ht with ht | ht
      · exact ⟨(h2 t ht).1, Nat.lt_of_lt_of_le (h2 t ht).2 (runS_mono _ _)⟩
      · exact ⟨Nat.le_trans h1 (ih2 t ht).1, (ih2 t ht).2⟩

/-! ## 4. Example run (TTL = 10 s = 1000 units, ρ = 0.01; A = 1, B = 2, C = 3;
"A1" = 1, "B1" = 2, "C1" = 3; perfect clocks, which satisfy the drift bound, `drift_id`) -/

def svc0 : Svc := ⟨none, 0, 33, true⟩

def r1 := acquire svc0 1 0
def svc1 : Svc := match r1 with | .ok (s, _) => s | .err _ => svc0

/-- Step 1: at t = 0, A sends acquire and receives token 33; `lease_start_A = 0` (send time). -/
theorem ex_step1 : r1 = .ok (⟨some (1, 33), 0, 34, true⟩, 33) := by decide

/-- Step 2: at t = 1 s, `valid_A()` is true. A then pauses from 1 s to 15 s. -/
theorem ex_step2 : Valid q p TTL id 0 100 := by decide

/-- Step 3: B's acquire is `Busy` until the service's elapsed time reaches TTL·(1+ρ) = 10.1 s;
at 10.1 s it is granted token 34. -/
theorem ex_step3 : acquire svc1 2 1009 = .err .busy ∧
    acquire svc1 2 1010 = .ok (⟨some (2, 34), 1010, 35, true⟩, 34) := by decide

def w4 := swrite st0 34 2
/-- Step 4: at t = 11 s, B writes "B1" with 34: Ok; max_token = 34. -/
theorem ex_step4 : w4.2 = true ∧ w4.1.maxTok = 34 := by decide

def w5 := swrite w4.1 33 1
/-- Step 5: at t = 15 s, A resumes and writes "A1" with 33 without re-checking: `StaleToken`;
data = "B1". -/
theorem ex_step5 : w5.2 = false ∧ w5.1.data = 2 ∧ w5.1 = w4.1 := by decide

/-- Step 6 (obligation 2): **without fencing** the write succeeds, data = "A1", B's update is
silently lost, and two holders have acted: the accepted sequence is not epoch-ordered. -/
theorem ex_step6_no_fencing :
    (swriteNo (swriteNo st0 34 2).1 33 1).1.data = 1 ∧
    decide (Ordered (swriteNo (swriteNo st0 34 2).1 33 1).1.log) = false := by decide

/-- Step 7: at t = 15 s, re-checking `valid_A()` gives false. The check-then-act window remains
(step 2 was a true check followed by a pause). -/
theorem ex_step7 : ¬ Valid q p TTL id 0 1500 := by decide

/-- Step 8 (obligation 4): a failover at t = 20 s that **resets** `next_token` to 1 lets C
acquire token 1 (after the new leader's wait). Storage that kept its state rejects C's write
(`StaleToken`): safety is kept, but C is locked out. Storage that was **also reset** accepts it,
and the accepted history (34, then 1) violates the effect ordering. -/
theorem ex_step8_reset :
    let s8 := failover (match acquire svc1 2 1010 with | .ok (s, _) => s | .err _ => svc1) true 2000
    acquire s8 3 3009 = .err .busy ∧
    acquire s8 3 3010 = .ok (⟨some (3, 1), 3010, 2, true⟩, 1) ∧
    (swrite w5.1 1 3).2 = false ∧
    (swrite ⟨w5.1.data, 0, w5.1.log⟩ 1 3).2 = true ∧
    decide (Ordered (swrite ⟨w5.1.data, 0, w5.1.log⟩ 1 3).1.log) = false := by decide

/-- With a counter that survives the same failover (consensus-backed), C gets token 35. -/
theorem ex_step8_kept :
    let s8 := failover (match acquire svc1 2 1010 with | .ok (s, _) => s | .err _ => svc1) false 2000
    acquire s8 3 3010 = .ok (⟨some (3, 35), 3010, 36, true⟩, 35) ∧ (swrite w5.1 35 3).2 = true := by
  decide

#print axioms non_overlap
#print axioms fencing_safe_run
#print axioms tokens_increase
#print axioms cex_receipt
#print axioms ex_step8_reset

end Quintessence.Validation.V3.C12
