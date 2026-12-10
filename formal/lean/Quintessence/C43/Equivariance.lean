import Quintessence.C43.Dependence

/-!
# Ident renamings of core objects (for MC-T2c, MC-T2b(a), MC-T14′(d))

Status: **definitions and statements only (open).** `CoreEquivariant` (MC-T2c,
invocations), `CoreEquivariantMeta` (MC-T2c, meta-commits as written) and
`MintRenaming` / `MintRenamingMeta` (MC-T2b(a)) are recorded as `Prop`s; they are
**not proved** in this phase (F-009 §3). Concrete checks: `Cex.tie_equivariant`,
`Cex.mint_renaming_check`, `Cex.n1_meta_literal`.

C-4.3 change: principals are a separate sort (FS-1.1), so `Fact.ren` renames
Idents only; the principal fields of `REL`, `OP`, `GUARD`, `GRANT` and `NAME`
are unchanged (as `Val.ren` leaves `.prin` unchanged).
-/

namespace Quintessence.C43

def Code.ren (π : Nat → Nat) (c : Code Formula Query) : Code Formula Query :=
  { Asig := c.Asig, W := c.W.map π, Rd := c.Rd.map π, Wsig := c.Wsig, β := c.β,
    G := c.G.map (fun e => (e.1, Formula.ren π e.2)), N := c.N.map (Query.ren π),
    Dl := c.Dl.map (fun e => (π e.1, Query.ren π e.2)), In := c.In.map (fun e => (π e.1, Query.ren π e.2)),
    Out := c.Out.map (Query.ren π) }

def Fact.ren (π : Nat → Nat) : Fact Formula Query → Fact Formula Query
  | .user h vs => .user (π h) (vs.map (Val.ren π))
  | .rel r p m s => .rel (π r) p m s
  | .op o p c => .op (π o) p (Code.ren π c)
  | .seal r o => .seal (π r) (π o)
  | .guard c p g κ => .guard (π c) p (π g) (Formula.ren π κ)
  | .grant g a b H k b0 b1 rev => .grant (π g) a b (H.map π) k b0 b1 rev
  | .name p s r => .name p s (π r)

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

/-- **MC-T2c statement (invocations), open.** The principal `p` is not an Ident
and is not renamed. -/
def CoreEquivariant : Prop :=
  ∀ (π : Nat → Nat), PermFixGen π → ∀ (σ : State Formula Query) p o args w zf
    (zf' : Nat × List Val → Nat), (∀ e, zf' (e.1, e.2.map (Val.ren π)) = π (zf e)) →
    ResEquiv (invoke L0 (State.ren π σ) p (π o) (args.map (Val.ren π))
        (w.map (fun e => (e.1, e.2.map (Val.ren π)))) zf')
      (Res.ren π (invoke L0 σ p o args w zf))

def PH.ren (π : Nat → Nat) : PH → PH
  | .lit x => .lit (π x)
  | .ph i j => .ph i j

def MetaOpP.ren (π : Nat → Nat) : MetaOpP Formula Query → MetaOpP Formula Query
  | .register sorts mode => .register sorts mode
  | .installOp code => .installOp (Code.ren π code)
  | .seal r o => .seal (r.ren π) (o.ren π)
  | .unseal r o => .unseal (r.ren π) (o.ren π)
  | .installGuard code g => .installGuard (Formula.ren π code) (g.ren π)
  | .removeGuard c => .removeGuard (c.ren π)
  | .grant b H kind b0 b1 rev => .grant b (H.map (PH.ren π)) kind b0 b1 rev
  | .revoke g => .revoke (g.ren π)
  | .name s r => .name s (r.ren π)
  | .unname s => .unname s

def MRes.ren (π : Nat → Nat) : MRes Formula Query → MRes Formula Query
  | .ok σ M => .ok (State.ren π σ) (M.map π)
  | .install C => .install (C.map π)
  | r => r

/-- **MC-T2c statement (meta-commits as written), open.** -/
def CoreEquivariantMeta : Prop :=
  ∀ (π : Nat → Nat), PermFixGen π → ∀ (σ : State Formula Query) (p : Nat)
    (ops : List (MetaOpP Formula Query)) (M : List Nat),
    MResEquiv (metaCommitP L0 (State.ren π σ) p (ops.map (MetaOpP.ren π)) (M.map π))
      (MRes.ren π (metaCommitP L0 σ p ops M))

/-- **MC-T2b(a) statement (invocations), open.** ζ fixes `Gen ∪ Alloc ∪ live(F) ∪
lits(κ)` pointwise and maps the choice `Z` to `Z′`. -/
def MintRenaming : Prop :=
  ∀ (ζ : Nat → Nat), PermFixGen ζ → ∀ (σ : State Formula Query) p o args w
    (zf zf' : Nat × List Val → Nat),
    (∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsI o args w, ζ i = i) →
    (∀ e, zf' e = ζ (zf e)) →
    ResEquiv (invoke L0 σ p o args w zf') (Res.ren ζ (invoke L0 σ p o args w zf))

/-- **MC-T2b(a) statement (meta-commits), open.** -/
def MintRenamingMeta : Prop :=
  ∀ (ζ : Nat → Nat), PermFixGen ζ → ∀ (σ : State Formula Query) (p : Nat)
    (ops : List (MetaOpP Formula Query)) (M : List Nat),
    (∀ i ∈ σ.alloc ++ live L0 σ.F ++ litsP L0 ops, ζ i = i) →
    MResEquiv (metaCommitP L0 σ p ops (M.map ζ)) (MRes.ren ζ (metaCommitP L0 σ p ops M))

end Quintessence.C43
