import Quintessence.C42.Dependence

/-!
# Ident renamings of core objects (for MC-T2c and MC-T2b(a))

Status: **definitions only.** The statements `CoreEquivariant` (MC-T2c) and
`ChoiceIndependent` (MC-T2b(a)) are recorded as `Prop`s; they are **not** proved
in this phase (see F-008). `Checks.lean` evaluates them on the F-007 tie state
and gives a Lean counterexample to MC-T2b(a) read "for every state".
-/

namespace Quintessence.C42

def Code.ren (π : Nat → Nat) (c : Code Formula Query) : Code Formula Query :=
  { Asig := c.Asig, W := c.W.map π, Rd := c.Rd.map π, Wsig := c.Wsig, β := c.β,
    G := c.G.map (fun e => (e.1, Formula.ren π e.2)), N := c.N.map (Query.ren π),
    Dl := c.Dl.map (fun e => (π e.1, Query.ren π e.2)), In := c.In.map (fun e => (π e.1, Query.ren π e.2)),
    Out := c.Out.map (Query.ren π) }

def Fact.ren (π : Nat → Nat) : Fact Formula Query → Fact Formula Query
  | .user h vs => .user (π h) (vs.map (Val.ren π))
  | .rel r p m s => .rel (π r) (π p) m s
  | .op o p c => .op (π o) (π p) (Code.ren π c)
  | .seal r o => .seal (π r) (π o)
  | .guard c p g κ => .guard (π c) (π p) (π g) (Formula.ren π κ)
  | .grant g a b H k b0 b1 rev => .grant (π g) (π a) (π b) (H.map π) k b0 b1 rev
  | .name p s r => .name (π p) s (π r)

def State.ren (π : Nat → Nat) (σ : State Formula Query) : State Formula Query :=
  ⟨σ.F.map (Fact.ren π), σ.alloc.map π⟩

def Res.ren (π : Nat → Nat) : Res Formula Query → Res Formula Query
  | .ok σ Z outs => .ok (State.ren π σ) (Z.map (fun e => (e.1, e.2.1.map (Val.ren π), π e.2.2)))
      (outs.map (renLL π))
  | .sealed H => .sealed (H.map π)
  | .dead I => .dead (I.map π)
  | .veto B V => .veto (B.map π) (V.map π)
  | r => r

/-- A permutation of Ident fixing `Gen`. -/
def PermFixGen (π : Nat → Nat) : Prop :=
  (∀ a b, π a = π b → a = b) ∧ (∀ b, ∃ a, π a = b) ∧ ∀ i ∈ genesisIds, π i = i

/-- **MC-T2c statement (invocations), not proved here.** -/
def CoreEquivariant : Prop :=
  ∀ (π : Nat → Nat), PermFixGen π → ∀ (σ : State Formula Query) p o args w zf
    (zf' : Nat × List Val → Nat), (∀ e, zf' (e.1, e.2.map (Val.ren π)) = π (zf e)) →
    ResEquiv (invoke L0 (State.ren π σ) (π p) (π o) (args.map (Val.ren π))
        (w.map (fun e => (e.1, e.2.map (Val.ren π)))) zf')
      (Res.ren π (invoke L0 σ p o args w zf))

end Quintessence.C42
