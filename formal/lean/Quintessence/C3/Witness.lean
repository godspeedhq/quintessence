/-!
# C-3 §8.5: the trace-witness attack and the witness bound A6-w (LT3-7)

Status: **Machine-checked theorems about the logical structure** of the
attack. No complexity theory is formalised (no Turing machines, no PTIME); the
"checkable transcript" is an abstract predicate, exactly as LT3-7 proposes
("Stated relative to an abstract 'checkable transcript' predicate").

Clauses (quoted from C-3):
* §8.5: "Take `S_f`: a register over ℕ with the operation `apply`: `v := f(v)`
  … Let program `τ(apply)` take a witness `w` = a full transcript of a fixed
  Turing machine computing f(v). The guard checks the transcript … The program
  writes `v' = output(w)`. A2 holds, because only correct transcripts are
  accepted. … So without A6-w, `A^poly(S_f)` holds for every computable f …
  With A6-w, `|w| ≤ c·(log v + log n)` and the transcript does not fit once
  `T_f` is super-logarithmic."
* A6-w: "`|w| ≤ c·(|arg| + wbits_R + log n + 1)`".

Register-level reading of the clauses (simplification, recorded): a program is
`run : ℕ → W → Option ℕ` (pre-value, witness ↦ post-value or guard failure);
A2 = every admitted run is `f v` or a stutter; A3 = from every `v` some
*admissible* witness reaches `f v`; admissibility is the A6-w bound
`size w ≤ B v` for a bound `B` supplied by the clause.

Results:
* `trace_attack`: without a witness bound, the transcript program satisfies A2
  and A3 for **every** `f` that has a transcript system. **Confirmed.**
* `trace_blocked`: with the bound, if at some `v` every valid transcript is
  longer than `B v`, A3 fails. **Confirmed** (the logical form of §8.5).
* `padding_escape`: if the bound grows with the size of an argument or of the
  output (`|arg|`, `wbits_R`), a specification that carries a padding argument
  as long as the transcript (or whose output is that long) passes A2, A3 and
  A6-w with `c = 1`, for every `f` with a transcript system. So A6-w blocks the
  attack only *relative to* `|arg| + wbits_R`; this is consistent with Th-S
  (s1), but §8.5's sentence "the transcript does not fit once `T_f` is
  super-logarithmic" holds only when `|arg| + wbits_R = O(log v)`.
  **Under-specified as stated** (F-004).
-/

namespace Quintessence.C3.Witness

/-- An abstract transcript system for `f`: a Boolean checker `valid v t` (the
guard), the output read off a transcript, soundness and completeness. -/
structure Transcripts (f : Nat → Nat) where
  valid : Nat → List Nat → Bool
  out : List Nat → Nat
  sound : ∀ v t, valid v t = true → out t = f v
  complete : ∀ v, ∃ t, valid v t = true

/-- The program of §8.5: guard = transcript check, delta = write `output(w)`. -/
def traceProg {f : Nat → Nat} (T : Transcripts f) (v : Nat) (t : List Nat) : Option Nat :=
  if T.valid v t then some (T.out t) else none

/-- A2 at register level (non-cooperative soundness: every admitted run). -/
def A2 (f : Nat → Nat) (run : Nat → List Nat → Option Nat) : Prop :=
  ∀ v t v', run v t = some v' → v' = f v ∨ v' = v

/-- A3 at register level, with an admissibility predicate on witnesses. -/
def A3 (f : Nat → Nat) (run : Nat → List Nat → Option Nat)
    (adm : Nat → List Nat → Prop) : Prop :=
  ∀ v, ∃ t, adm v t ∧ run v t = some (f v)

/-- **LT3-7(a): the trace-witness attack.** Without a witness bound, A2 and A3
hold for every `f` with a transcript system. -/
theorem trace_attack {f : Nat → Nat} (T : Transcripts f) :
    A2 f (traceProg T) ∧ A3 f (traceProg T) (fun _ _ => True) := by
  refine ⟨?_, ?_⟩
  · intro v t v' h
    unfold traceProg at h
    split at h
    · rename_i hv
      exact Or.inl ((Option.some.inj h).symm.trans (T.sound v t hv))
    · cases h
  · intro v
    obtain ⟨t, ht⟩ := T.complete v
    exact ⟨t, trivial, by simp [traceProg, ht, T.sound v t ht]⟩

/-- **LT3-7(b): A6-w blocks it when transcripts are long.** If at some `v` every
valid transcript is longer than the admissible size `B v`, then A3 fails. -/
theorem trace_blocked {f : Nat → Nat} (T : Transcripts f) (B : Nat → Nat)
    (hlong : ∃ v, ∀ t, T.valid v t = true → B v < t.length) :
    ¬ A3 f (traceProg T) (fun v t => t.length ≤ B v) := by
  intro h
  obtain ⟨v, hv⟩ := hlong
  obtain ⟨t, hb, hr⟩ := h v
  unfold traceProg at hr
  split at hr
  · rename_i hval; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hv t hval) hb)
  · cases hr

/-- A transcript system is *length-bounded* by `L` when each `v` has a valid
transcript of length at most `L v`. Every transcript system is length-bounded by
the length of a chosen transcript. -/
def LengthBounded {f : Nat → Nat} (T : Transcripts f) (L : Nat → Nat) : Prop :=
  ∀ v, ∃ t, T.valid v t = true ∧ t.length ≤ L v

/-- **LT3-7(c): padding escapes A6-w.** Let the admissible size be
`c·(|arg| + wbits + 1)` as in A6-w. If the specification supplies, at each `v`,
an argument (or an output) at least as long as some valid transcript, the
transcript program passes A2 and A3 **with the bound**, with `c = 1`. -/
theorem padding_escape {f : Nat → Nat} (T : Transcripts f) (L : Nat → Nat)
    (hL : LengthBounded T L) (argLen wbits : Nat → Nat)
    (hpad : ∀ v, L v ≤ argLen v + wbits v) :
    A2 f (traceProg T) ∧
    A3 f (traceProg T) (fun v t => t.length ≤ 1 * (argLen v + wbits v + 1)) := by
  refine ⟨(trace_attack T).1, ?_⟩
  intro v
  obtain ⟨t, ht, hlen⟩ := hL v
  refine ⟨t, ?_, by simp [traceProg, ht, T.sound v t ht]⟩
  have := hpad v
  omega

end Quintessence.C3.Witness
