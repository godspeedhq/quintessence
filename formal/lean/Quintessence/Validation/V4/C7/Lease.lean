/-!
# V4-C7: look-aside cache with lease tokens over an independently owned store (S level)

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

One key `k`. The store's value identity is its version (`v_i` is the value written at version
`i`), so the store is just its current version `sv`. Time is data (`now` is an argument).

The product state carries the challenge's ghost state (`ver_read` inside entries) and three
more ghost fields used only in proofs:
* `iss τ` : the store version when token `τ` was issued;
* `rd τ`  : the version that the client holding `τ` read from the store (protocol step 2);
* `dm`    : the store version at the last **completed** `C.delete`.

Machine-checked:
* `g1_inv_step` / `g1_run`: an inductive invariant, for **every** event sequence of the
  product (protocol-compliant clients, arbitrary interleaving, evictions, restarts, lost
  deletes, arbitrary `now`); `g1_entry` is guarantee G1 read off it.
* `cex_g2`: guarantee **G2 is false** for the protocol as the challenge defines it: a read at
  `t = 63 > ack(w) + T = 62` returns version 1 < w = 2 from an entry installed at `t = 4` with
  `ver_read = 1`. No slow client is needed.
* `cex_reset`: obligation 4's counterexample (tokens restarting from 1 break G1).
* `example_run`: the challenge's example run, steps 1-11.
-/

namespace Quintessence.Validation.V4.C7

/-- Lease interval and TTL of the example. -/
def L : Nat := 10
def T : Nat := 60

structure St where
  sv    : Nat                      -- store version of k (value identity)
  ent   : Option (Nat × Nat)       -- cache entry: (ver_read [ghost], expires)
  lease : Option (Nat × Nat)       -- (token, issuedAt)
  next  : Nat                      -- next token to issue
  iss   : Nat → Nat                -- ghost
  rd    : Nat → Option Nat         -- ghost
  dm    : Nat                      -- ghost

inductive Res where
  | hit (verRead : Nat) | miss (tok : Nat) | wait
  deriving DecidableEq, Repr

/-- Events of the product: cache, store, and protocol-compliant client steps. -/
inductive Ev where
  | get (now : Nat)                 -- C.get(k, now)
  | sread (tok : Nat)               -- S.read by the client that holds `tok`
  | swrite                          -- S.write(k, v_{sv+1})
  | cdel                            -- C.delete(k) completes (a lost delete is simply absent)
  | cset (tok : Nat) (now : Nat)    -- C.set(k, v_read, tok, now) with the value that client read
  | restart                         -- C.restart(): entries and leases dropped, counter kept
  | restartReset                    -- the broken variant: counter reset to 1 (obligation 4)
  | evict                           -- arbitrary eviction

def init : St := ⟨1, none, none, 1, fun _ => 0, fun _ => none, 0⟩

/-- `C.get`: Hit if an unexpired entry exists; otherwise issue a token if no lease is active or
the active lease is at least `L` old; otherwise Wait. -/
def get (s : St) (now : Nat) : Res × St :=
  match s.ent with
  | some (r, e) =>
    if now < e then (.hit r, s) else getMiss { s with ent := none } now
  | none => getMiss s now
where
  getMiss (s : St) (now : Nat) : Res × St :=
    match s.lease with
    | some (_, t) =>
      if t + L ≤ now then issue s now else (.wait, s)
    | none => issue s now
  issue (s : St) (now : Nat) : Res × St :=
    (.miss s.next,
     { s with lease := some (s.next, now), next := s.next + 1,
              iss := fun τ => if τ = s.next then s.sv else s.iss τ })

/-- `C.set` is Accepted iff `lease[k].token = τ`. The client sets the value it read. -/
def set (s : St) (tok now : Nat) : Bool × St :=
  match s.lease, s.rd tok with
  | some (τ, _), some r =>
    if τ = tok then (true, { s with ent := some (r, now + T), lease := none }) else (false, s)
  | _, _ => (false, s)

def step (s : St) : Ev → St
  | .get now => (get s now).2
  | .sread tok => if tok < s.next then { s with rd := fun τ => if τ = tok then some s.sv else s.rd τ } else s
  | .swrite => { s with sv := s.sv + 1 }
  | .cdel => { s with ent := none, lease := none, dm := s.sv }
  | .cset tok now => (set s tok now).2
  | .restart => { s with ent := none, lease := none }
  | .restartReset => { s with ent := none, lease := none, next := 1 }
  | .evict => { s with ent := none }

def run (s : St) : List Ev → St
  | [] => s
  | e :: es => run (step s e) es

/-! ## G1: the invariant, for every event sequence without a counter reset -/

def Inv (s : St) : Prop :=
  (∀ r e, s.ent = some (r, e) → s.dm ≤ r) ∧
  (∀ τ t, s.lease = some (τ, t) → s.dm ≤ s.iss τ ∧ τ < s.next) ∧
  (∀ τ r, s.rd τ = some r → s.iss τ ≤ r ∧ τ < s.next) ∧
  (∀ τ, τ < s.next → s.iss τ ≤ s.sv) ∧
  (∀ τ, s.next ≤ τ → s.rd τ = none) ∧
  s.dm ≤ s.sv

theorem inv_init : Inv init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [init]

theorem inv_issue (s : St) (now : Nat) (h : Inv s) : Inv (get.issue s now).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r e he; exact h1 r e he
  · intro τ t hl
    simp [get.issue] at hl
    obtain ⟨rfl, -⟩ := hl
    simp [get.issue]; exact h6
  · intro τ r hr
    simp only [get.issue] at hr ⊢
    have hτ : τ < s.next := (h3 τ r hr).2
    have hne : τ ≠ s.next := Nat.ne_of_lt hτ
    simp [hne]; exact ⟨(h3 τ r hr).1, Nat.lt_succ_of_lt hτ⟩
  · intro τ hτ
    simp only [get.issue] at hτ ⊢
    by_cases he : τ = s.next
    · simp [he]
    · simp [he]; exact h4 τ (by omega)
  · intro τ hτ; simp only [get.issue] at hτ ⊢; exact h5 τ (by omega)
  · exact h6

theorem inv_getMiss (s : St) (now : Nat) (h : Inv s) : Inv (get.getMiss s now).2 := by
  unfold get.getMiss
  split
  · split
    · exact inv_issue s now h
    · exact h
  · exact inv_issue s now h

theorem inv_get (s : St) (now : Nat) (h : Inv s) : Inv (get s now).2 := by
  unfold get
  split
  · split
    · exact h
    · apply inv_getMiss
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨by intro r e he; simp at he, h2, h3, h4, h5, h6⟩
  · exact inv_getMiss s now h

theorem inv_set (s : St) (tok now : Nat) (h : Inv s) : Inv (set s tok now).2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold set
  split
  · rename_i τ t r hl hr
    split
    · rename_i heq
      subst heq
      refine ⟨?_, ?_, h3, h4, h5, h6⟩
      · intro r' e he
        simp at he
        obtain ⟨rfl, -⟩ := he
        exact Nat.le_trans (h2 τ t hl).1 (h3 τ r hr).1
      · intro τ' t' hl'; simp at hl'
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
  · exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The invariant is preserved by every event except the broken counter reset. -/
theorem g1_inv_step (s : St) (e : Ev) (hne : e ≠ .restartReset) (h : Inv s) : Inv (step s e) := by
  cases e with
  | get now => exact inv_get s now h
  | sread tok =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [step]
    split
    · rename_i htok
      refine ⟨h1, h2, ?_, h4, ?_, h6⟩
      · intro τ r hr
        by_cases he : τ = tok
        · subst he; simp at hr; subst hr; exact ⟨h4 τ htok, htok⟩
        · simp [he] at hr; exact h3 τ r hr
      · intro τ hτ
        have hτ' : s.next ≤ τ := hτ
        have : τ ≠ tok := by omega
        simp [this]; exact h5 τ hτ'
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
  | swrite =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨h1, h2, h3, ?_, h5, ?_⟩
    · intro τ hτ; have := h4 τ hτ; simp [step]; omega
    · simp [step]; omega
  | cdel =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨?_, ?_, h3, h4, h5, ?_⟩
    · intro r e he; simp [step] at he
    · intro τ t hl; simp [step] at hl
    · simp [step]
  | cset tok now => exact inv_set s tok now h
  | restart =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨?_, ?_, h3, h4, h5, h6⟩
    · intro r e he; simp [step] at he
    · intro τ t hl; simp [step] at hl
  | restartReset => exact absurd rfl hne
  | evict =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨?_, h2, h3, h4, h5, h6⟩
    intro r e he; simp [step] at he

theorem g1_run (s : St) (es : List Ev) (hs : Inv s) (hne : ∀ e ∈ es, e ≠ .restartReset) :
    Inv (run s es) := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih =>
    simp only [run]
    apply ih
    · exact g1_inv_step s e (hne e (by simp)) hs
    · intro e' he'; exact hne e' (by simp [he'])

/-- `dm` never decreases (so a delete that completed after version `w` keeps `dm ≥ w`). -/
theorem dm_mono (s : St) (e : Ev) (hne : e ≠ .restartReset) (h : Inv s) : s.dm ≤ (step s e).dm := by
  cases e with
  | get now =>
    simp only [step, get]
    split
    · split
      · exact Nat.le_refl _
      · simp only [get.getMiss]; split
        · split
          · simp [get.issue]
          · exact Nat.le_refl _
        · simp [get.issue]
    · simp only [get.getMiss]; split
      · split
        · simp [get.issue]
        · exact Nat.le_refl _
      · simp [get.issue]
  | sread tok => simp only [step]; split <;> exact Nat.le_refl _
  | swrite => simp [step]
  | cdel => simp [step]; exact h.2.2.2.2.2
  | cset tok now =>
    simp only [step, set]
    split
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _
  | restart => simp [step]
  | restartReset => exact absurd rfl hne
  | evict => simp [step]

theorem dm_run (s : St) (es : List Ev) (hs : Inv s) (hne : ∀ e ∈ es, e ≠ .restartReset) :
    s.dm ≤ (run s es).dm := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [run]
    have h1 := dm_mono s e (hne e (by simp)) hs
    have h2 := ih (step s e) (g1_inv_step s e (hne e (by simp)) hs)
      (by intro e' he'; exact hne e' (by simp [he']))
    exact Nat.le_trans h1 h2

/-- **G1.** If, in any run from `init`, a `C.delete` completes after the store reached
version `w`, then every entry present at any later point has `ver_read ≥ w`. -/
theorem g1_entry (pre post : List Ev) (w : Nat)
    (hpre : ∀ e ∈ pre, e ≠ .restartReset) (hpost : ∀ e ∈ post, e ≠ .restartReset)
    (hw : w ≤ (run init pre).sv) (r x : Nat)
    (hent : (run (step (run init pre) .cdel) post).ent = some (r, x)) : w ≤ r := by
  have hI0 := g1_run init pre inv_init hpre
  have hI1 := g1_inv_step _ .cdel (by intro h; cases h) hI0
  have hdm : (step (run init pre) .cdel).dm = (run init pre).sv := rfl
  have hI2 := g1_run _ post hI1 hpost
  have hmono := dm_run _ post hI1 hpost
  have := hI2.1 r x hent
  omega

/-! ## G2 is false: a concrete counterexample -/

/-- Result of `get` after a trace. -/
def getAfter (es : List Ev) (now : Nat) : Res := (get (run init es) now).1

/-- t=0 get → Miss 1; t=1 S.read → version 1; t=2 S.write → version 2 (ack 2), its delete is
**lost**; t=4 set(k, v1, 1) → Accepted (the lease is still token 1), expires 64. -/
def g2trace : List Ev := [.get 0, .sread 1, .swrite, .cset 1 4]

theorem cex_g2 :
    (run init g2trace).sv = 2 ∧          -- write w = 2 acknowledged at t = 2
    (set (run init [.get 0, .sread 1, .swrite]) 1 4).1 = true ∧   -- the stale set is Accepted
    getAfter g2trace 63 = .hit 1 ∧        -- read at 63 > 2 + 60 returns version 1 < 2
    63 > 2 + T := by decide

/-! ## Obligation 4: tokens restarting from 1 break G1 -/

/-- Example steps 1-3 and 7 with a counter reset: A's stale token 1 becomes valid again. -/
def resetTrace : List Ev :=
  [.get 0, .sread 1, .swrite, .cdel, .restartReset, .get 10, .cset 1 11]

theorem cex_reset :
    (run init [.get 0, .sread 1, .swrite, .cdel]).dm = 2 ∧   -- delete completed after w = 2
    (run init resetTrace).ent = some (1, 71) := by decide     -- ver_read 1 < 2 installed

theorem reset_violates_inv : ¬ Inv (run init resetTrace) := by
  intro h
  have := h.1 1 71 (by decide)
  have h2 : (run init resetTrace).dm = 2 := by decide
  omega

/-! ## The example run (L = 10, T = 60; S initially k = v1 @ ver 1) -/

/-- Steps 1-11, recorded as (output of the step, state after). -/
theorem example_run :
    -- 1. t=0 A get → Miss(1); t=1 A S.read → ver 1
    (get init 0).1 = .miss 1 ∧
    -- 3. t=4 A set(k, v1, 1) → Rejected (after write at 2, delete at 3)
    (set (run init [.get 0, .sread 1, .swrite, .cdel]) 1 4).1 = false ∧
    -- 4. t=5 B get → Miss(2); t=6 D get → Wait
    getAfter [.get 0, .sread 1, .swrite, .cdel] 5 = .miss 2 ∧
    getAfter [.get 0, .sread 1, .swrite, .cdel, .get 5] 6 = .wait ∧
    -- 5. t=7 B S.read → ver 2; set(k, v2, 2) → Accepted, expires 67
    (set (run init [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2]) 2 7).1 = true ∧
    (run init [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2, .cset 2 7]).ent = some (2, 67) ∧
    -- 6. t=8 D get → Hit(v2)
    getAfter [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2, .cset 2 7] 8 = .hit 2 ∧
    -- 7. t=9 restart; t=10 get → Miss(3)
    getAfter [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2, .cset 2 7, .restart] 10 = .miss 3 ∧
    -- 8. t=10.5 S.read → ver 2; t=11 set(k, v2, 3) → Accepted, expires 71
    (run init [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2, .cset 2 7, .restart,
      .get 10, .sread 3, .cset 3 11]).ent = some (2, 71) ∧
    -- 9-10. t=20 S.write → ver 3, delete lost; t=21 get → Hit(v2) (stale, permitted)
    getAfter [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2, .cset 2 7, .restart,
      .get 10, .sread 3, .cset 3 11, .swrite] 21 = .hit 2 ∧
    -- 11. t=72 get → expired → Miss(4); S.read → ver 3; set accepted
    getAfter [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2, .cset 2 7, .restart,
      .get 10, .sread 3, .cset 3 11, .swrite] 72 = .miss 4 ∧
    (set (run init [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2, .cset 2 7, .restart,
      .get 10, .sread 3, .cset 3 11, .swrite, .get 72, .sread 4]) 4 72).1 = true ∧
    (run init [.get 0, .sread 1, .swrite, .cdel, .get 5, .sread 2, .cset 2 7, .restart,
      .get 10, .sread 3, .cset 3 11, .swrite, .get 72, .sread 4, .cset 4 72]).ent = some (3, 132) := by
  decide

#print axioms g1_entry
#print axioms g1_run
#print axioms cex_g2
#print axioms cex_reset
#print axioms example_run

end Quintessence.Validation.V4.C7
