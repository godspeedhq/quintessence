import Quintessence.C43.Phase2.Repair

/-!
# Phase 2 (F-011): FS-11 templates and decoders, FS-13 specifications, FS-14 accommodation

Status: **Definition.** Part A rows C-11.*, C-13-*, C-14-* (and S-CONV). Each
definition quotes the clause it encodes. The relation is parameterised by the
meta-commit semantics `mr` (Model-C4.3: `mrunL`; Model-C4.3′, the FS-6 repair:
`mrunR`; see `Repair.lean`).

## Encoding choices (accepted encodings; recorded in F-011)

* **E-SSt.** A τ_S-structure is `SSt := Nat → List (List Val)`: relation index ↦
  finite set of tuples (a list read as a set). Specification-level equality is
  `SEq` (pointwise `SetEq`). Outcome relations are stated by membership, so they are
  `SEq`-invariant.
* **E-Out.** Observer outputs and operation returns are `SOut`; sets compare by
  `SetEq` (`OutEq`). A 1-tuple and its value are identified (FS-11.2): a set of
  values is a set of 1-tuples.
* **E-Lab.** `λ_o(ℓ)` and `Λ_w` are predicates on core results (sets of core
  labels, FS-14). Failure labels of `S` are naturals.
* **E-Slot.** Template objects (`V_K`, `τ`, `Q_q`, the script) carry *slot names*;
  `Tmpl.inst θ` maps slot `x ↦ θ[k][j]` for `(x, k, j) ∈ slots` and is the identity
  elsewhere (FS-11.1: "Ident constants drawn from `Alloc(Γ)` and the script
  placeholders, … instantiated by θ"). `α`, `rz` and `W_K` are functions of `θ`
  (they are constrained by A1–A5, not by syntax).
* **E-Alloc.** `Runs_τ(σ₀, A)` uses the allocator's choices (`runC`).
* **E-Own.** FS-14's owner-mode exclusions are checked on the written operations
  against the pre-state (a guard installed and removed inside one batch is not
  excluded). No theorem of F-011 uses owner mode.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Quintessence.C43.P2

open Quintessence.C43

/-! ## FS-13 specifications -/

/-- A finite τ_S-structure: relation index ↦ set of tuples. -/
abbrev SSt := Nat → List (List Val)

def SEq (s t : SSt) : Prop := ∀ r, SetEq (s r) (t r)

theorem SEq.refl (s : SSt) : SEq s s := fun _ => SetEq.refl _
theorem SEq.symm {s t : SSt} (h : SEq s t) : SEq t s := fun r => (h r).symm
theorem SEq.trans {s t u : SSt} (h1 : SEq s t) (h2 : SEq t u) : SEq s u := fun r => (h1 r).trans (h2 r)

/-- `π·s` renames every Ident occurrence. -/
def SSt.ren (π : Nat → Nat) (s : SSt) : SSt := fun r => renLL π (s r)

/-- FS-13 `Out` (and `Ret_o`): entities, values, `()`, tuples, finite sets,
sequences, finite maps; `bot` is `⊥_dec` ("equals no S-output"). -/
inductive SOut where
  | unit
  | val (v : Val)
  | tup (vs : List Val)
  | set (ts : List (List Val))
  | seq (ts : List (List Val))
  | map (kv : List (List Val × List (List Val)))
  | bot

/-- Output equality: sets compare as sets; `⊥_dec` equals nothing. -/
def OutEq : SOut → SOut → Prop
  | .set a, .set b => SetEq a b
  | .bot, _ => False
  | _, .bot => False
  | a, b => a = b

def SOut.ren (π : Nat → Nat) : SOut → SOut
  | .unit => .unit
  | .val v => .val (v.ren π)
  | .tup vs => .tup (vs.map (Val.ren π))
  | .set ts => .set (renLL π ts)
  | .seq ts => .seq (renLL π ts)
  | .map kv => .map (kv.map (fun e => (e.1.map (Val.ren π), renLL π e.2)))
  | .bot => .bot

inductive Outcome where
  | ok (s : SSt) (ret : SOut)
  | fail (l : Nat)

/-- **FS-13** `S = (τ_S, Σ_S, init, Ops, Obs, Inv_S)`. Entity positions of
arguments are `Val.id i` for any Ident `i` ("range over **all of Ident**"). -/
structure Spec where
  Op : Type
  Ob : Type
  /-- the relation symbols of τ_S -/
  rels : List Nat
  /-- column sorts of each relation (`ident` = entity column) -/
  sorts : Nat → List Srt
  ents : SSt → List Nat
  inv : List Formula
  init : SSt
  argS : Op → List Srt
  argQ : Ob → List Srt
  /-- FS-13 "Principals": the index of the explicit `Prin` argument, if any -/
  prin : Op → Option Nat
  /-- outcome relation `o ⊆ Σ_S × Arg_o × ((Σ_S × Ret_o) ⊎ Fail_o)` -/
  ops : Op → SSt → List Val → Outcome → Prop
  /-- total observers `Σ_S × Arg_q → Out` -/
  obs : Ob → SSt → List Val → SOut

/-- τ_S-relations read as plain heads (FS-13 "`Inv_S` … read with plain heads as
`τ_S`'s relations"). -/
def sStruct (s : SSt) : Struct
  | .pre r => s r
  | _ => []

/-- `π̄_∅` (FS-4.5): the principal is arbitrary (R-DOM). -/
def p0 : Params := ⟨[], [], [], .prin 0, none⟩

def holdsS (φ : Formula) (s : SSt) : Bool := eval φ (sStruct s) p0

namespace Spec
variable (S : Spec)

/-- **§3 conventions**: "`Σ_S` is the class of finite `τ_S`-structures that satisfy
every sentence of `Inv_S`" (typed tuples over `rels` only). -/
def Sigma (s : SSt) : Prop :=
  (∀ r, r ∉ S.rels → s r = []) ∧ (∀ r ∈ S.rels, ∀ t ∈ s r, sortsMatch (S.sorts r) t = true) ∧
  ∀ I ∈ S.inv, holdsS I s = true

/-- FS-13: "Every Ident occurring in an entity-sorted column of `s` is in
`ents(s)`" (proof obligation `Spec.entsOK`). -/
def entsOK : Prop :=
  ∀ s, S.Sigma s → ∀ r ∈ S.rels, ∀ t ∈ s r, ∀ i, Val.id i ∈ t → i ∈ S.ents s

/-- FS-13 "Totality". -/
def total : Prop :=
  ∀ s, S.Sigma s → ∀ o arg, sortsMatch (S.argS o) arg = true → ∃ out, S.ops o s arg out

/-- FS-13 "Closure". -/
def closed : Prop :=
  ∀ s, S.Sigma s → ∀ o arg s' ret, S.ops o s arg (.ok s' ret) → S.Sigma s'

/-- FS-13 "Deterministic failure: if some outcome is `fail ℓ`, it is the only
outcome." (Failure leaves the state unchanged by the form of `Outcome`.) -/
def detFail : Prop :=
  ∀ s o arg ℓ out, S.ops o s arg (.fail ℓ) → S.ops o s arg out → out = .fail ℓ

/-- FS-13: "Σ_S is closed under permutations of Ident". -/
def permClosed : Prop :=
  ∀ π : Nat → Nat, (∀ a b, π a = π b → a = b) → ∀ s, S.Sigma s → S.Sigma (s.ren π)

end Spec

/-! ## FS-11.2 decoders -/

/-- **M-out** decoder library (FS-11.2), closed under composition. -/
inductive Dec where
  | unit
  | out (k : Nat)
  | set
  | proj (i : Nat)
  | single
  | bool
  | seq (pos : Nat)
  | sort (col : Nat)
  | nestMap (ks : List Nat)
  | nestSet (ks : List Nat)
  | comp (d2 d1 : Dec)

/-- Decoder values: an `outs` list, one relation, or a decoded output. -/
inductive DV where
  | rels (Rs : List (List (List Val)))
  | rel (R : List (List Val))
  | out (o : SOut)

def intKey (pos : Nat) (t : List Val) : Int := (t.getD pos .bot).toInt

def dropCol (pos : Nat) (t : List Val) : List Val := t.eraseIdx pos

/-- Key order for `sort(col)`: `Int` numerically, `Str` bytewise (FS-1.3 `<`). -/
def keyLe (col : Nat) (a b : List Val) : Bool :=
  !ltV (b.getD col .bot) (a.getD col .bot)

def colDistinct (col : Nat) (R : List (List Val)) : Bool :=
  decide ((R.map (fun t => t.getD col .bot)).Nodup)

def groupBy (ks : List Nat) (R : List (List Val)) : List (List Val × List (List Val)) :=
  (dedup (R.map (fun t => ks.map (fun k => t.getD k .bot)))).map (fun key =>
    (key, R.filter (fun t => decide (ks.map (fun k => t.getD k .bot) = key)) |>.map
      (fun t => ((List.range t.length).filter (fun i => !decide (i ∈ ks))).map (fun i => t.getD i .bot))))

/-- FS-11.2 decoder semantics ("Output" column). -/
def Dec.run : Dec → DV → DV
  | .unit, _ => .out .unit
  | .out k, .rels Rs => .rel (Rs.getD k [])
  | .out _, _ => .out .bot
  | .set, .rel R => .out (.set (dedup R))
  | .proj i, .rel R => .out (.set (dedup (R.map (fun t => [t.getD i .bot]))))
  | .single, .rel R => match dedup R with
    | [[v]] => .out (.val v)
    | [t] => .out (.tup t)
    | _ => .out .bot
  | .bool, .rel R => .out (.val (.bool (!R.isEmpty)))
  | .seq pos, .rel R =>
    if colDistinct pos (dedup R) then
      .out (.seq (((dedup R).mergeSort (fun a b => decide (intKey pos a ≤ intKey pos b))).map (dropCol pos)))
    else .out .bot
  | .sort col, .rel R =>
    if colDistinct col (dedup R) then .out (.seq ((dedup R).mergeSort (keyLe col))) else .out .bot
  | .nestMap ks, .rel R => .out (.map (groupBy ks (dedup R)))
  | .nestSet ks, .rel R => .out (.set ((groupBy ks (dedup R)).map (fun e => e.2.flatten)))
  | .comp d2 d1, x => d2.run (d1.run x)
  | _, _ => .out .bot

def DV.toOut : DV → SOut
  | .out o => o
  | _ => .bot

/-- `dec_o(outs)` for an operation return. -/
def Dec.runO (d : Dec) (outs : Outs) : SOut := (d.run (.rels outs)).toOut
/-- `dec_q(R)` for an observer answer. -/
def Dec.runQ (d : Dec) (R : List (List Val)) : SOut := (d.run (.rel R)).toOut

/-- `‖R‖_u := cells_u(R)` (a set: sum over its members). -/
def cellsR (u : Nat) (R : List (List Val)) : Nat := ((dedup R).map (cellsT u)).sum

def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- FS-11.2 decoder charges (in `u`-cells), row by row. -/
def Dec.charge (u : Nat) : Dec → DV → Nat
  | .unit, _ => 1
  | .out _, _ => 1
  | .set, .rel R => cellsR u R + 1
  | .proj _, .rel R => cellsR u R + 1
  | .single, .rel R => cellsR u R + 1
  | .bool, _ => 1
  | .seq _, .rel R => cellsR u R + (dedup R).length * clog2 ((dedup R).length + 1) + 1
  | .sort _, .rel R => cellsR u R + (dedup R).length * clog2 ((dedup R).length + 1) + 1
  | .nestMap _, .rel R => cellsR u R + (dedup R).length * clog2 ((dedup R).length + 1) + 1
  | .nestSet _, .rel R => cellsR u R + (dedup R).length * clog2 ((dedup R).length + 1) + 1
  | .comp d2 d1, x => d1.charge u x + d2.charge u (d1.run x)
  | _, _ => 1

/-! ## FS-11.1 templates and installation scripts -/

/-- Per script commit: a meta-commit's mint list, or an invocation's per-clause
Ident (`none` if that clause did not mint exactly one). -/
abbrev Theta := List (List (Option Nat))

def thetaGet (θ : Theta) (k j : Nat) : Option Nat := (θ[k]?).bind (fun l => (l[j]?).bind id)

/-- An installation-script commit by `p_K`, written with slot names. -/
inductive SCommit where
  | mc (p : Nat) (ops : List MetaOpR)
  | inv (p o : Nat) (args : List Val) (w : List (Nat × List Val))

def MetaOpR.ren (π : Nat → Nat) : MetaOpR → MetaOpR
  | .base op => .base (MetaOpP.ren π op)
  | .installOpS code sub => .installOpS (Code.ren π code) (sub.map (fun e => (π e.1, e.2.ren π)))
  | .installGuardS code sub g => .installGuardS (Formula.ren π code) (sub.map (fun e => (π e.1, e.2.ren π))) (g.ren π)

def SCommit.ren (π : Nat → Nat) : SCommit → SCommit
  | .mc p ops => .mc p (ops.map (MetaOpR.ren π))
  | .inv p o args w => .inv p (π o) (args.map (Val.ren π)) (w.map (fun e => (e.1, e.2.map (Val.ren π))))

def SCommit.idents : SCommit → List Nat
  | .mc _ ops => litsR ops
  | .inv _ o args w => o :: argIdents args w

def SCommit.toCommit : SCommit → Commit
  | .mc p ops => .mc p ops
  | .inv p o args w => .inv p o args w

/-- Slot instantiation: "a script placeholder `⟨k′, j⟩` … denotes the j-th Ident of
its mint list" (meta) / "the unique Ident minted by invention clause `j`" (inv). -/
def instS (slots : List (Nat × Nat × Nat)) (θ : Theta) : Nat → Nat := fun x =>
  match slots.lookup x with
  | some (k, j) => (thetaGet θ k j).getD x
  | none => x

/-- Every slot the commit mentions resolves (FS-11.1: `k′ < k`, and the clause
minted exactly one Ident). -/
def slotsOK (slots : List (Nat × Nat × Nat)) (θ : Theta) (ids : List Nat) : Bool :=
  ids.all (fun x => match slots.lookup x with
    | some (k, j) => (thetaGet θ k j).isSome
    | none => true)

/-- Per-clause minted Idents of an invocation (`n` clauses). -/
def clauseIds (Z : List (Nat × List Val × Nat)) (n : Nat) : List (Option Nat) :=
  (List.range n).map (fun j => match Z.filter (fun e => decide (e.1 = j)) with
    | [e] => some e.2.2
    | _ => none)

/-- **FS-11.1 instantiation.** "running the script from Γ yields a placeholder
assignment `θ_A` and a state `σ₀(A)`. An ill-defined placeholder, or a failed
commit, is a failure of the script." -/
def runScript (mr : MRun) (A : Allocator) (slots : List (Nat × Nat × Nat)) :
    St → Theta → List SCommit → Option (Theta × St)
  | σ, θ, [] => some (θ, σ)
  | σ, θ, c :: cs =>
    if !slotsOK slots θ c.idents then none else
    match SCommit.ren (instS slots θ) c with
    | .mc p ops => match mr σ p ops (A.mc σ p ops) with
      | .ok σ' M => runScript mr A slots σ' (θ ++ [M.map some]) cs
      | _ => none
    | .inv p o args w => match invoke L0 σ p o args w (A.inv σ p o args w) with
      | .ok σ' Z _ =>
        runScript mr A slots σ' (θ ++ [clauseIds Z (((findOp σ.F o).map (fun c => c.N.length)).getD 0)]) cs
      | _ => none

/-- **FS-14 template K** (eleven components, plus T1's head map). -/
structure Tmpl (S : Spec) where
  pK : Nat
  script : List SCommit
  slots : List (Nat × Nat × Nat)
  VK : List Nat
  tau : S.Op → Nat
  inp : S.Op → List Val → List Val
  inpQ : S.Ob → List Val → List Val
  rz : Theta → St → Commit → Option (S.Op × List Val)
  WK : Theta → St → S.Op → List Val → List (Nat × List Val)
  Q : S.Ob → Query
  decQ : S.Ob → Dec
  decO : S.Op → Dec
  alpha : Theta → St → SSt
  lam : S.Op → Nat → Res Formula Query → Prop
  LamW : Res Formula Query → Prop
  /-- T1 head map η (slot of the head encoding relation `r`) -/
  eta : Nat → Nat
  /-- T1 designated entity head `E` (a relation index) and column `j_E` -/
  entCol : Option (Nat × Nat)

def instantiate {S : Spec} (mr : MRun) (Γ : St) (K : Tmpl S) (A : Allocator) : Option (Theta × St) :=
  runScript mr A K.slots Γ [] K.script

namespace Tmpl
variable {S : Spec} (K : Tmpl S)

def inst (θ : Theta) : Nat → Nat := instS K.slots θ

def VKθ (θ : Theta) : List Nat := K.VK.map (K.inst θ)

/-- `V_S := η(τ_S)`. -/
def VS (θ : Theta) : List Nat := S.rels.map (fun r => K.inst θ (K.eta r))

/-- FS-14: "`λ_o : Fail_o → 𝒫(CoreLabels)`, pairwise disjoint for distinct labels
of one `o`; a set `Λ_w` … disjoint from every `λ_o(ℓ)`" (C-14-TMPL `lamDisjoint`). -/
def lamDisjoint : Prop :=
  (∀ o ℓ ℓ' r, ℓ ≠ ℓ' → K.lam o ℓ r → ¬ K.lam o ℓ' r) ∧ (∀ o ℓ r, K.LamW r → ¬ K.lam o ℓ r)

end Tmpl

/-! ## FS-14 run classes -/

/-- FS-14 `Runs_owner`: "`p_K` performs none of the following: an MO3 or MO4 with
`r ∈ V_K`; an MO5 whose new guard has `scope ∩ V_K ≠ ∅`; an MO6 of a guard with
`scope ∩ V_K ≠ ∅`; an MO7 with `H ∩ V_K ≠ ∅`; an MO8 of a grant with
`H ∩ V_K ≠ ∅`" (encoding E-Own). -/
def opExcluded (VK : List Nat) (σ : St) : MetaOpR → Prop
  | .base (.seal (.lit r) _) => r ∈ VK
  | .base (.unseal (.lit r) _) => r ∈ VK
  | .base (.installGuard code _) => ∃ h ∈ scope L0 code, h ∈ VK
  | .installGuardS code sub _ => ∃ h ∈ scope L0 code, h ∈ VK ∧ h ∉ subKeys sub
  | .base (.removeGuard (.lit c)) => ∃ q g κ, guardOf σ.F c = some (q, g, κ) ∧ ∃ h ∈ scope L0 κ, h ∈ VK
  | .base (.grant _ H _ _ _ _) => ∃ h ∈ H, ∃ x, h = .lit x ∧ x ∈ VK
  | .base (.revoke (.lit g)) => ∃ e, grantOf σ.F g = some e ∧ ∃ h ∈ e.H, h ∈ VK
  | _ => False

def allowedC (τ : Mode) (pK : Nat) (VK : List Nat) (σ : St) : Commit → Prop
  | .mc p ops => τ = .frozen ∨ p ≠ pK ∨ ∀ op ∈ ops, ¬ opExcluded VK σ op
  | .inv .. => True

/-- **K-reachable** (FS-14): reached from `σ₀` by a run in `Runs_τ(σ₀(A), A)`. -/
inductive KReach (mr : MRun) (A : Allocator) (τ : Mode) (pK : Nat) (VK : List Nat) (σ₀ : St) : St → Prop
  | refl : KReach mr A τ pK VK σ₀ σ₀
  | step {σ σ' : St} {κ : Commit} {outs : Outs} : KReach mr A τ pK VK σ₀ σ →
      allowedC τ pK VK σ κ → runC mr A σ κ = some (σ', outs) → KReach mr A τ pK VK σ₀ σ'

/-! ## FS-14 accommodation conditions -/

inductive Kap where
  | opaque | transparent | strict
  deriving DecidableEq

inductive Nu where
  | strict | upToVeto
  deriving DecidableEq

def Perm (π : Nat → Nat) : Prop := (∀ a b, π a = π b → a = b) ∧ ∀ b, ∃ a, π a = b

def argIds (arg : List Val) : List Nat := arg.filterMap Val.ident?

section Conds
variable {S : Spec} (K : Tmpl S)

/-- **A0 Installation** (ii)–(v); (i) is `instantiate … = some _`. -/
structure A0 (θ : Theta) (Γ σ₀ : St) (τ : Mode) (ν : Nu) : Prop where
  /-- (ii) "`α(θ, σ₀) = π₀·init` for some permutation `π₀`" -/
  init : ∃ π, Perm π ∧ SEq (K.alpha θ σ₀) (S.init.ren π)
  /-- (iii) "`V_K[θ]` was minted by the script, with mode τ, owned by `p_K`" -/
  vk : ∀ h ∈ K.VKθ θ, (∃ s, Fact.rel h K.pK τ s ∈ σ₀.F) ∧ h ∈ σ₀.alloc ∧ h ∉ Γ.alloc
  /-- (iv) "every `SEAL(h, o)` with `h ∈ V_K` names a program installed by the script" -/
  seals : ∀ h ∈ K.VKθ θ, ∀ o, Fact.seal h o ∈ σ₀.F → o ∉ Γ.alloc ∧ ∃ q c, Fact.op o q c ∈ σ₀.F
  /-- (v) "If `ν = strict`, no `GRANT` with `H ∩ V_K ≠ ∅` exists at `σ₀`" -/
  strictG : ν = .strict → ∀ g a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ₀.F →
    ∀ h ∈ H, h ∉ K.VKθ θ

/-- **A1 Abstraction.** -/
structure A1 (θ : Theta) (Γ : St) (reach : St → Prop) : Prop where
  /-- (i) "`α(θ, σ)` depends only on `F|V_K[θ]`" -/
  local_ : ∀ σ σ' : St, (∀ h ∈ K.VKθ θ, SetEq (rows σ.F h) (rows σ'.F h)) →
    SEq (K.alpha θ σ) (K.alpha θ σ')
  /-- (ii) "defined on every K-reachable state" (as a member of `Σ_S`) -/
  defined : ∀ σ, reach σ → S.Sigma (K.alpha θ σ)
  /-- (iii) "**Equivariance:** `α(π∘θ, π·σ) = π·α(θ, σ)` for every permutation π
  fixing `Alloc(Γ) ∪ Gen` pointwise" -/
  equiv : ∀ π, Perm π → (∀ i ∈ Γ.alloc ++ genesisIds, π i = i) → ∀ σ : St,
    SEq (K.alpha (θ.map (List.map (Option.map π))) (State.ren π σ)) ((K.alpha θ σ).ren π)
  /-- (iv) "`ents(α(θ, σ)) ⊆` the Idents at value positions of `F|V_K` that are not
  registered heads" -/
  ents : ∀ σ, reach σ → ∀ e ∈ S.ents (K.alpha θ σ),
    (∃ h ∈ K.VKθ θ, ∃ vs ∈ rows σ.F h, Val.id e ∈ vs) ∧ relOf σ.F e = none

/-- "κ is an invocation of `τ(o)[θ]` on `in(arg)`". -/
def Tmpl.IsTau (θ : Theta) (κ : Commit) (o : S.Op) (arg : List Val) : Prop :=
  ∃ p w, κ = .inv p (K.inst θ (K.tau o)) (K.inp o arg) w

/-- **A2 Soundness against non-cooperation.** -/
def A2 (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, allowedC τ K.pK (K.VKθ θ) σ κ → runC mr A σ κ = some (σ', outs) →
    (K.rz θ σ κ = none → SEq (K.alpha θ σ') (K.alpha θ σ)) ∧
    (∀ o arg, K.rz θ σ κ = some (o, arg) → (∀ i ∈ argIds arg, i ∈ σ.alloc) ∧
      ∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧ SEq s' (K.alpha θ σ') ∧
        (K.IsTau θ κ o arg → OutEq ((K.decO o).runO outs) ret)) ∧
    (∀ o arg, K.IsTau θ κ o arg → K.rz θ σ κ = some (o, arg))

/-- FS-13 "Principals": `p` is the principal in `arg` if S has one, otherwise any. -/
def prinOK (S : Spec) (o : S.Op) (arg : List Val) (p : Nat) : Prop :=
  match S.prin o with
  | some i => arg[i]? = some (.prin p)
  | none => True

/-- A3(c): every member of `B ∪ V` is a guard under a grant whose `H` meets `V_K`. -/
def Tmpl.vetoByGrant (θ : Theta) (σ : St) (r : Res Formula Query) : Prop :=
  ∃ B V, r = .veto B V ∧ ∀ c ∈ B ++ V, ∃ q g κ, Fact.guard c q g κ ∈ σ.F ∧ g ≠ SELF ∧
    ∃ a b H k b0 b1 rev, Fact.grant g a b H k b0 b1 rev ∈ σ.F ∧ ∃ h ∈ H, h ∈ K.VKθ θ

/-- **A3 Completeness** (a)–(c). "returns `ok`" is read for every allocator choice:
the result is `ok` unless the choice is inadmissible (`Res.inadmissible`, not a core
label). -/
def A3 (θ : Theta) (ν : Nu) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ o arg, sortsMatch (S.argS o) arg = true → (∀ i ∈ argIds arg, i ∈ σ.alloc) →
    ((∃ s' ret, S.ops o (K.alpha θ σ) arg (.ok s' ret)) → ∀ p, prinOK S o arg p → ∀ zf,
      (∃ σ' Z outs, invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .ok σ' Z outs) ∨
      invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
      (ν = .upToVeto ∧
        K.vetoByGrant θ σ (invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf))) ∧
    (∀ ℓ, S.ops o (K.alpha θ σ) arg (.fail ℓ) →
      (∀ p w zf, invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf = .inadmissible ∨
        K.lam o ℓ (invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf) ∨
        K.LamW (invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) w zf)) ∧
      (∀ p zf, invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf = .inadmissible ∨
        K.lam o ℓ (invoke L0 σ p (K.inst θ (K.tau o)) (K.inp o arg) (K.WK θ σ o arg) zf)))

/-- Observer-context parameters: `$i` only. -/
def obsParams (args : List Val) : Params := ⟨args, [], [], .prin 0, none⟩

/-- **A4 Observations**: "`dec_q(evalQ(Q_q[θ], F|V_K, in(arg))) = q(α(θ, σ), arg)`". -/
def A4 (θ : Theta) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ q arg, sortsMatch (S.argQ q) arg = true → (∀ i ∈ argIds arg, i ∈ σ.alloc) →
    OutEq ((K.decQ q).runQ (evalQ (Query.ren (K.inst θ) (K.Q q)) (progS σ.F (K.VKθ θ))
      (obsParams (K.inpQ q arg)))) (S.obs q (K.alpha θ σ) arg)

/-- **A5 Identity**: "Every Ident in `ents(α(θ, σ′)) \ ents(α(θ, σ))` must be allowed
by the realised outcome." -/
def A5 (θ : Theta) (mr : MRun) (A : Allocator) (τ : Mode) (reach : St → Prop) : Prop :=
  ∀ σ, reach σ → ∀ κ σ' outs, allowedC τ K.pK (K.VKθ θ) σ κ → runC mr A σ κ = some (σ', outs) →
    ∀ e ∈ S.ents (K.alpha θ σ'), e ∉ S.ents (K.alpha θ σ) →
      ∃ o arg s' ret, K.rz θ σ κ = some (o, arg) ∧ S.ops o (K.alpha θ σ) arg (.ok s' ret) ∧
        SEq s' (K.alpha θ σ') ∧ e ∈ S.ents s'

/-- **T1** (transparent). -/
structure T1 (θ : Theta) (reach : St → Prop) : Prop where
  inj : (K.VS θ).Nodup
  sub : ∀ h ∈ K.VS θ, h ∈ K.VKθ θ
  rel : ∀ σ, reach σ → ∀ r ∈ S.rels, SetEq (K.alpha θ σ r) (rows σ.F (K.inst θ (K.eta r)))
  ent : ∀ E j, K.entCol = some (E, j) → E ∈ S.rels ∧ ∀ σ, reach σ → ∀ x,
    x ∈ S.ents (K.alpha θ σ) ↔ ∃ vs ∈ rows σ.F (K.inst θ (K.eta E)), vs[j]? = some (.id x)
  entNeeded : (∃ r ∈ S.rels, Srt.ident ∈ S.sorts r) → K.entCol.isSome = true

/-- η on heads (relation indices outside τ_S are unchanged). -/
def Tmpl.etaF (θ : Theta) : Nat → Nat := fun r => if r ∈ S.rels then K.inst θ (K.eta r) else r

def plainS (F : List FactL) : Struct
  | .pre h => rows F h
  | _ => []

/-- FS-4.5 `S_F`: `h^post ↦ F|h`, every other reference reads `∅`. -/
def postS (F : List FactL) : Struct
  | .post h => rows F h
  | _ => []

def holdsPlain (φ : Formula) (F : List FactL) : Bool := eval φ (plainS F) p0

/-- **T2**: each `I ∈ Inv_S`, translated along η, "is enforced by a constraint
`c ∈ C_K` with `heads(η(I)) ⊆ scope(c)`, which is either a **state constraint** with
… `c ⇒ η(I)^post` … or a **transition constraint** with … `η(I)(pre) ∧ c(pre,
post) ⇒ η(I)(post)`, valid over all pairs of finite fact sets". -/
def T2 (θ : Theta) (σ₀ : St) : Prop :=
  ∀ I ∈ S.inv, ∃ c κ, Fact.guard c K.pK SELF κ ∈ σ₀.F ∧ (∀ h ∈ scope L0 κ, h ∈ K.VKθ θ) ∧
    (∀ h ∈ scope L0 (Formula.ren (K.etaF θ) I), h ∈ scope L0 κ) ∧
    ((Formula.stateC κ = true ∧ ∀ F, eval κ (postS F) p0 = true →
        holdsPlain (Formula.ren (K.etaF θ) I) F = true) ∨
     (∀ F F' p o, holdsPlain (Formula.ren (K.etaF θ) I) F = true →
        eval κ (conS F F' (F.filter (fun f => decide (f ∉ F'))) (F'.filter (fun f => decide (f ∉ F))))
          (conParams p o) = true →
        holdsPlain (Formula.ren (K.etaF θ) I) F' = true))

end Conds

/-- **FS-14 correctness relation** `A^{τ,κ,ν}(F₄.₃, M, Γ, S)`: "**∃K ∀A**: the
script runs from Γ without failure, giving `θ = θ_A` and `σ₀ = σ₀(A)`, and A0–A5
hold (and T1 and T2 if κ is transparent; also `V_K = V_S` if κ is strictly
transparent)." -/
def Acc (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : Spec) : Prop :=
  ∃ K : Tmpl S, ∀ A : Allocator, AdmAlloc A →
    ∃ θ σ₀, instantiate mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3 K θ ν (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4 K θ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A5 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint

/-- C-14-ACC `acc_def` (by `rfl`). -/
theorem acc_def (mr : MRun) (τ : Mode) (κ : Kap) (ν : Nu) (Γ : St) (S : Spec) :
    Acc mr τ κ ν Γ S ↔ ∃ K : Tmpl S, ∀ A : Allocator, AdmAlloc A →
    ∃ θ σ₀, instantiate mr Γ K A = some (θ, σ₀) ∧
      A0 K θ Γ σ₀ τ ν ∧
      A1 K θ Γ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A2 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A3 K θ ν (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A4 K θ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      A5 K θ mr A τ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧
      (κ ≠ .opaque → T1 K θ (KReach mr A τ K.pK (K.VKθ θ) σ₀) ∧ T2 K θ σ₀) ∧
      (κ = .strict → SetEq (K.VKθ θ) (K.VS θ)) ∧
      K.lamDisjoint := Iff.rfl

/-! ## General facts about runs -/
/-- Reflexive-transitive closure. -/
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star R a a
  | tail {a b c : α} : Star R a b → R b c → Star R a c

theorem Star.head {α : Type} {R : α → α → Prop} {a b c : α} (h1 : R a b) (h2 : Star R b c) : Star R a c := by
  induction h2 with
  | refl => exact .tail (.refl _) h1
  | tail _ h ih => exact .tail ih h

theorem Star.trans {α : Type} {R : α → α → Prop} {a b c : α} (h1 : Star R a b) (h2 : Star R b c) : Star R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact .tail ih h


theorem runScript_stepX {mr : MRun} (hmr : mr = mrunR ∨ mr = mrunL) {A : Allocator}
    {slots : List (Nat × Nat × Nat)} : ∀ (cs : List SCommit) (σ : St) (θ θ' : Theta) (σ' : St),
    runScript mr A slots σ θ cs = some (θ', σ') → Star StepX σ σ' := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θ' σ' h
    simp only [runScript, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact .refl _
  | cons c cs ih =>
    intro σ θ θ' σ' h
    simp only [runScript] at h
    split at h
    · cases h
    split at h
    · rename_i p ops _
      split at h
      · rename_i σ1 M1 hM
        obtain ⟨ops', h1, _⟩ := mrun_ok hmr hM
        exact .head (Or.inr ⟨p, ops', M1, h1⟩) (ih _ _ _ _ h)
      · cases h
    · rename_i p o args w _
      split at h
      · rename_i σ1 Z outs hI
        exact .head (Or.inl ⟨p, o, args, w, _, Z, outs, hI⟩) (ih _ _ _ _ h)
      · cases h

theorem runScript_steps {A : Allocator} {slots : List (Nat × Nat × Nat)} :
    ∀ (cs : List SCommit) (σ : St) (θ θ' : Theta) (σ' : St),
    runScript mrunL A slots σ θ cs = some (θ', σ') → Star (Step L0) σ σ' := by
  intro cs
  induction cs with
  | nil =>
    intro σ θ θ' σ' h
    simp only [runScript, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact .refl _
  | cons c cs ih =>
    intro σ θ θ' σ' h
    simp only [runScript] at h
    split at h
    · cases h
    split at h
    · rename_i p ops _
      split at h
      · rename_i σ1 M1 hM
        obtain ⟨ops', rfl, h1⟩ := mrunL_ok hM
        obtain ⟨_, _, _, hM', _⟩ := metaCommitP_ok h1
        subst hM'
        exact .head (.mc p ops' _ h1) (ih _ _ _ _ h)
      · cases h
    · rename_i p o args w _
      split at h
      · rename_i σ1 Z outs hI
        exact .head (.inv p o args w _ Z outs hI) (ih _ _ _ _ h)
      · cases h

theorem steps_of_rtg {σ σ' : St} (h : Star (Step L0) σ σ') : Steps L0 σ σ' := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih hs

theorem kreach_stepX {mr : MRun} (hmr : mr = mrunR ∨ mr = mrunL) {A : Allocator} {τ : Mode} {pK : Nat}
    {VK : List Nat} {σ₀ σ : St} (h : KReach mr A τ pK VK σ₀ σ) : Star StepX σ₀ σ := by
  induction h with
  | refl => exact .refl _
  | step _ _ hr ih => exact .tail ih (runC_stepX hmr hr)

theorem kreach_steps {A : Allocator} {τ : Mode} {pK : Nat} {VK : List Nat} {σ₀ σ : St}
    (h : KReach mrunL A τ pK VK σ₀ σ) : Steps L0 σ₀ σ := by
  induction h with
  | refl => exact .refl _
  | step _ _ hr ih => exact .tail ih (runC_step hr)

end Quintessence.C43.P2
