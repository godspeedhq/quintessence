import Quintessence.Accommodation

/-!
# Vacuity of baseline accommodation under an unrestricted host

Status: **Machine-checked theorem (negative result about a definition).**

The research directive warns against claiming universality by introducing an
unrestricted interpreter or opaque encoding. This file makes that warning
precise. `Blob σ ρ i` is a "foundation" whose state is an opaque value and whose
*operations are arbitrary functions* on that value. We prove that it
`Accommodation₀`-accommodates **every** structure whose state and output types
match — without exploiting any shared structure at all.

Consequence (informal argument, recorded in research/findings): a universality
claim is only meaningful relative to a *restricted* class of permitted host
operations, decoders and observation translations. Accommodation must be
parameterised by those permitted mechanisms. Behavioural preservation alone
cannot distinguish a genuine foundation from "store a blob and run the program".
-/

namespace Quintessence

/-- The unrestricted host: opaque state, operations are arbitrary partial
functions, observations are arbitrary functions. -/
def Blob (σ ρ : Type) (i : σ) : Spec where
  State := σ
  Op := σ → Option σ
  Obs := σ → ρ
  Out := ρ
  init := i
  step s f := f s
  observe s q := q s
  inv _ := True

/-- **Theorem (vacuity).** The unrestricted host accommodates every structure. -/
def blob_accommodates (S : Spec) : Accommodation₀ S (Blob S.State S.Out S.init) where
  opMap o := fun s => S.step s o
  obsMap q := fun s => S.observe s q
  dec := id
  R := Eq
  init_rel := rfl
  step_fail := by intro s t o h; subst h; exact Iff.rfl
  step_rel := by
    intro s t o s' t' h hs ht
    subst h
    have : S.step s o = some t' := ht
    rw [hs] at this
    exact Option.some.inj this
  obs_rel := by intro s t q h; subst h; rfl

end Quintessence
