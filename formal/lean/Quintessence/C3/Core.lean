/-!
# C-3 core: state, minting, programs, scoped constraints, Π0, commits

Status: **Definition** (a model of the fixed part of
`foundations/candidates/C-3.md`: P1–P7, §4 invocation, §2.3 Π0, §5).

Every definition quotes the clause it models. Simplifications are listed here
and repeated in `research/findings/F-004-c3-formalisation.md`.

## Simplifications (recorded)

* S1. **The logic `L` is a parameter** (`Lang`): a type `G` of constraint codes
  with an arbitrary Boolean semantics `holds` over the C-3 check context
  (`pre, post, del, ins, principal, invoked`) and a syntactic `scope`. Nothing
  about FPC, genericity (𝓛1) or PTIME (𝓛2) is assumed. Theorems that need a
  property of `L` (locality, §`Composition`) take it as an explicit hypothesis.
* S2. **Programs are a parameter** (`Progs`): a type `P` of program codes with an
  arbitrary semantics `run` (guards + delta queries, abstracted together), a
  witness/argument size bound, a minting count, and a write set. Guard order
  and labels are abstracted into `run` returning `fail λ`.
* S3. **Facts.** User facts are `user r args` with `args : List Val`, where
  `Val` is an `Ident` (`.id`) or a value (`.atom n`). Meta facts are typed:
  `REL`, `OP`, `GUARD`, `GRANT`; `NAME` and grant budgets (§2.3 (iii)) are not
  modelled. Principals are `Nat` values (sort `Prin`).
* S4. **Who writes meta facts.** C-3 says every write is a program invocation
  (P5), but Π0 rule 2 requires an `OP`'s installer to own its write set, and
  meta heads are owned by `⊥`, who never grants: so *no installable program can
  write a meta head*. C-3 does not name the built-in commits that insert or
  delete `REL/OP/GUARD/GRANT` facts. We model them as a second commit kind,
  `metaCommit` (a ground delta of meta facts, checked by Π0, then by step 5 and
  the installation check of step 6). **This is an under-specification of C-3**
  (F-004 §U1).
* S5. **Π0 default for facts no rule mentions.** Rules 1–4 do not say who may
  *delete* a `REL` fact. We take default-deny (F-004 §U2).
* S6. The program write-set check, which C-3 performs syntactically at
  installation (§4 step 4), is performed at run time here; a program that
  passes the syntactic check always passes the run-time one.
* S7. `F` is a `List` (finite; duplicates are harmless: only membership is
  used). `Alloc` is a `List Nat`. The core's choice of fresh identities is an
  **input** `zs` to the commit, admitted iff it is duplicate-free and disjoint
  from `Alloc`; every theorem quantifies over all such choices, i.e. over every
  admissible allocator.
* S8. Linearizability, concurrency, cost (C_Δ, A6) and returned outputs are
  not modelled; all results are about serial executions.
* S9. The forgery check (`noForge`, see `Identity.lean`) is a *switch*: C-3 §4
  as written does not contain it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C3

/-- P1 values: a generic identity, or a datum of a valued sort. -/
inductive Val where
  | id (i : Nat)
  | atom (n : Nat)
  deriving DecidableEq, Repr

def Val.ident? : Val → Option Nat
  | .id i => some i
  | .atom _ => none

/-- §2.3 Π0: "The heads `REL`, `OP`, `GUARD`, `GRANT`, `NAME` are owned by a
genesis principal `⊥` that never acts and never grants." Meta heads are the
identities `0..4`, allocated at genesis. -/
def REL : Nat := 0
def OP : Nat := 1
def GUARD : Nat := 2
def GRANT : Nat := 3
def NAME : Nat := 4

def isMeta (h : Nat) : Bool := decide (h < 5)

inductive Right where
  | write
  | veto
  deriving DecidableEq, Repr

/-- Facts (P2: "`F` is a finite set of facts whose heads are `Ident`s").
* `rel r p` is `REL(r, p)`;
* `op o p` is `OP(o, V, prog, p)` (write set `V` read from the code `o`);
* `guard c p` is `GUARD(c, scope, φ, p, …)` (scope read from the code `c`);
* `grant o g r k rev` is `GRANT(owner, grantee, V, right, revocable?, budget)`
  for a single head `V = {r}`, budget omitted. -/
inductive Fact (P G : Type) where
  | user (r : Nat) (args : List Val)
  | rel (r owner : Nat)
  | op (o : P) (owner : Nat)
  | guard (c : G) (owner : Nat)
  | grant (owner grantee r : Nat) (right : Right) (revocable : Bool)
  deriving DecidableEq, Repr

variable {P G : Type}

def Fact.head : Fact P G → Nat
  | .user r _ => r
  | .rel _ _ => REL
  | .op _ _ => OP
  | .guard _ _ => GUARD
  | .grant _ _ _ _ _ => GRANT

/-- Identities mentioned by a fact (`idents(F)` of P2). -/
def Fact.idents : Fact P G → List Nat
  | .user r args => r :: args.filterMap Val.ident?
  | .rel r _ => [r]
  | _ => []

/-- P2: "`σ = (F, Alloc)`. … `Alloc` … monotone, private." -/
structure State (P G : Type) where
  F : List (Fact P G)
  alloc : List Nat
  deriving DecidableEq, Repr

/-- P6: constraints are "L-formulas over `pre, post, del, ins, principal,
invoked`". -/
structure Ctx (P G : Type) where
  pre : List (Fact P G)
  post : List (Fact P G)
  del : List (Fact P G)
  ins : List (Fact P G)
  principal : Nat
  invoked : Option P

/-- The logic `L` (parameter, S1). §2.3: "`scope(c)` is the set of relation heads
named syntactically in `c`." -/
structure Lang (P G : Type) where
  holds : G → Ctx P G → Bool
  scope : G → List Nat

/-- Result of running a program's guards and delta queries on the pre-state. -/
inductive PRes (P G : Type) where
  | fail (label : Nat)
  | ok (del ins : List (Fact P G))

/-- §4 "A program is `o = (V_o, W_o, G_o, N_o, D_o, I_o)`" (S2). `run o F args w zs`
evaluates the guards (first false one: `fail λ`), then the delta queries, with
the minted identities `zs`. `nmint` is the number of tuples produced by the
invention clauses on the pre-state. `bound` is §4 step 1's declared size bound. -/
structure Progs (P G : Type) where
  writes : P → List Nat
  bound : P → Nat
  nmint : P → List (Fact P G) → List Val → List Val → Nat
  run : P → List (Fact P G) → List Val → List Val → List Nat → PRes P G

/-- A C-3 core instance: logic, program semantics, and the (non-C-3) forgery
switch (S9). -/
structure Core (P G : Type) where
  L : Lang P G
  progs : Progs P G
  noForge : Bool

/-- Commit outcomes (§4 "Error taxonomy": `fail(λ)`, `violation(c)`,
`too-large`, `unauthorized`; plus model-level outcomes). `veto(c)` is reported
as `violation c`. -/
inductive Res (P G : Type) where
  | ok (σ' : State P G)
  | notInstalled
  | tooLarge
  | badMint
  | progError
  | forged
  | unauthorized
  | fail (label : Nat)
  | violation (c : G)
  deriving DecidableEq, Repr

section Defs
variable [DecidableEq P] [DecidableEq G]

/-- §4 step 4: "`F' = (F \ del) ∪ ins`". -/
def applyΔ (F del ins : List (Fact P G)) : List (Fact P G) :=
  F.filter (fun f => decide (f ∉ del)) ++ ins

theorem mem_applyΔ {F del ins : List (Fact P G)} {f : Fact P G} :
    f ∈ applyΔ F del ins ↔ (f ∈ F ∧ f ∉ del) ∨ f ∈ ins := by
  simp [applyΔ, List.mem_filter]

/-- §4 step 3: "pick a distinct `z_j(t) ∉ Alloc`". -/
def freshB (alloc zs : List Nat) (n : Nat) : Bool :=
  decide (zs.length = n) && decide zs.Nodup && zs.all (fun z => decide (z ∉ alloc))

/-- "A constraint is evaluated on a commit iff the commit's delta touches
`scope(c)`" (§2.3); §4 step 5: "`scope(c) ∩ heads(del ∪ ins) ≠ ∅`". -/
def touches (L : Lang P G) (c : G) (Δ : List (Fact P G)) : Bool :=
  Δ.any (fun f => decide (f.head ∈ L.scope c))

/-- §4 step 5: "for each `GUARD c` in **σ** (the pre-state) with
`scope(c) ∩ heads(del ∪ ins) ≠ ∅`, in installation order, evaluate `c(…)`.
The first false one returns `violation(c)`." -/
def firstViolation (L : Lang P G) (F : List (Fact P G)) (ctx : Ctx P G)
    (Δ : List (Fact P G)) : Option G :=
  F.findSome? fun f =>
    match f with
    | .guard c _ => if touches L c Δ && !(L.holds c ctx) then some c else none
    | _ => none

/-- The program `o` is installed (an `OP` fact is present). -/
def installedOp (F : List (Fact P G)) (o : P) : Bool :=
  F.any fun f => match f with
    | .op o' _ => decide (o' = o)
    | _ => false

/-- The forgery check (S9; not in C-3 §4): every identity in an inserted fact
is allocated after the commit. -/
def noForgeOK (alloc : List Nat) (ins : List (Fact P G)) : Bool :=
  ins.all fun f => f.idents.all fun i => decide (i ∈ alloc)

/-- **§4 Invocation.** `invoke(p, o, args, w)` at linearization point σ, with the
core's choice `zs` of fresh identities:
1. "If `|args| + |w|` exceeds the program's declared size bound, return `too-large`."
2. "Evaluate the guards in order. The first false `γ_i` returns `fail(λ_i)`."
3. "Mint … `Alloc' = Alloc ∪ minted`."
4. "`F' = (F \ del) ∪ ins`. Heads outside `V_o` … are a program error."
5. "Constraints: for each `GUARD c` in σ … The first false one returns
   `violation(c)` and leaves σ unchanged."
7. "Otherwise commit `σ' = (F', Alloc')`." -/
def invoke (C : Core P G) (σ : State P G) (p : Nat) (o : P) (args w : List Val)
    (zs : List Nat) : Res P G :=
  if !installedOp σ.F o then .notInstalled
  else if C.progs.bound o < args.length + w.length then .tooLarge
  else if !freshB σ.alloc zs (C.progs.nmint o σ.F args w) then .badMint
  else match C.progs.run o σ.F args w zs with
    | .fail l => .fail l
    | .ok del ins =>
      if !((del ++ ins).all fun f => decide (f.head ∈ C.progs.writes o) && !isMeta f.head)
      then .progError
      else if C.noForge && !noForgeOK (σ.alloc ++ zs) ins then .forged
      else
        match firstViolation C.L σ.F
            ⟨σ.F, applyΔ σ.F del ins, del, ins, p, some o⟩ (del ++ ins) with
        | some c => .violation c
        | none => .ok ⟨applyΔ σ.F del ins, σ.alloc ++ zs⟩

/-! ### Π0 -/

/-- `p` owns head `r`: `REL(r, p)` is present. -/
def owns (F : List (Fact P G)) (p r : Nat) : Bool := decide (Fact.rel r p ∈ F)

/-- Some owner of `r` granted `p` the right `k` on `r`. -/
def granted (F : List (Fact P G)) (k : Right) (p r : Nat) : Bool :=
  F.any fun f => match f with
    | .grant o g r' k' _ => decide (k' = k ∧ g = p ∧ r' = r) && owns F o r
    | _ => false

/-- Π0 rules for an **inserted** fact (`F'` is the post-state, so a head minted
in the same commit is owned for the remaining facts of that commit):
1. "`REL(r, p)` may be inserted only in the commit that mints `r`, with `p` as
   the committing principal."
2. "`OP(o, V, prog, p)` and `GUARD(c, scope, φ, p, …)` may be inserted only with
   `p` as the committing principal. `OP` additionally needs ownership of, or a
   write grant for, every head in `prog`'s write set"; §2.3 (i): "the installer
   owns, or holds a veto grant for, every head in `scope(c)`"; Π0: no user may
   name a meta head (`⊥` never grants).
4. "`GRANT(owner, …)` may be inserted … only by `owner(V)`." -/
def insOK (C : Core P G) (F' : List (Fact P G)) (zs : List Nat) (p : Nat) :
    Fact P G → Bool
  | .user _ _ => false
  | .rel r q => decide (q = p) && decide (r ∈ zs)
  | .op o q => decide (q = p) && (C.progs.writes o).all fun h =>
      !isMeta h && (owns F' p h || granted F' .write p h)
  | .guard c q => decide (q = p) && (C.L.scope c).all fun h =>
      !isMeta h && (owns F' p h || granted F' .veto p h)
  | .grant o _ r _ _ => decide (o = p) && owns F' p r

/-- Π0 rules for a **deleted** fact (checked against the pre-state):
3. "`OP` and `GUARD` facts … may be deleted only: by their installer `p`, or,
   for `GUARD`, by the owner of a head in its scope whose veto grant to `p` is
   marked *revocable*."
4. "`GRANT` … may be … deleted only by `owner(V)`. An irrevocable grant cannot
   be deleted."
`REL` and user facts: no rule permits deletion (S5, default-deny). -/
def delOK (C : Core P G) (F : List (Fact P G)) (p : Nat) : Fact P G → Bool
  | .user _ _ => false
  | .rel _ _ => false
  | .op _ q => decide (q = p)
  | .guard c q => decide (q = p) || (C.L.scope c).any fun h =>
      owns F p h && decide (Fact.grant p q h .veto true ∈ F)
  | .grant o _ r _ rev => decide (o = p) && owns F p r && rev

/-- §4 step 6: "Installation of a new `GUARD c′` additionally evaluates `c′` on
`(F', ∅, F')`" — §2.3 (ii): "`c` holds on the post-state of the installing
commit. For a transition constraint, it must hold on the identity transition
at that post-state". -/
def firstInstallFail (C : Core P G) (F' : List (Fact P G)) (p : Nat)
    (ins : List (Fact P G)) : Option G :=
  ins.findSome? fun f =>
    match f with
    | .guard c _ => if !(C.L.holds c ⟨F', F', [], [], p, none⟩) then some c else none
    | _ => none

/-- A meta commit (S4): a ground delta of meta facts by principal `p`, minting
`zs` (for fresh heads). Checked by Π0 ("Rules 1–4 are checked per fact"), then
§4 step 5 (constraints in scope, read from the pre-state), then step 6. -/
def metaCommit (C : Core P G) (σ : State P G) (p : Nat) (del ins : List (Fact P G))
    (zs : List Nat) : Res P G :=
  if !((del ++ ins).all fun f => isMeta f.head) then .progError
  else if !freshB σ.alloc zs zs.length then .badMint
  else if !(ins.all (insOK C (applyΔ σ.F del ins) zs p) && del.all (delOK C σ.F p))
  then .unauthorized
  else if C.noForge && !noForgeOK (σ.alloc ++ zs) ins then .forged
  else
    match firstViolation C.L σ.F ⟨σ.F, applyΔ σ.F del ins, del, ins, p, none⟩ (del ++ ins) with
    | some c => .violation c
    | none =>
      match firstInstallFail C (applyΔ σ.F del ins) p ins with
      | some c => .violation c
      | none => .ok ⟨applyΔ σ.F del ins, σ.alloc ++ zs⟩

/-- One admitted commit by **any** principal (non-cooperative). -/
inductive Step (C : Core P G) : State P G → State P G → Prop where
  | inv {σ σ'} (p : Nat) (o : P) (args w : List Val) (zs : List Nat) :
      invoke C σ p o args w zs = .ok σ' → Step C σ σ'
  | mc {σ σ'} (p : Nat) (del ins : List (Fact P G)) (zs : List Nat) :
      metaCommit C σ p del ins zs = .ok σ' → Step C σ σ'

inductive Steps (C : Core P G) : State P G → State P G → Prop where
  | refl (σ) : Steps C σ σ
  | tail {σ σ' σ''} : Steps C σ σ' → Step C σ' σ'' → Steps C σ σ''

/-- Genesis: no facts; the meta heads are allocated. -/
def genesis : State P G := ⟨[], [REL, OP, GUARD, GRANT, NAME]⟩

def Reachable (C : Core P G) (σ : State P G) : Prop := Steps C genesis σ

end Defs

/-! ## Basic lemmas: shape of admitted commits -/

section Lemmas
variable [DecidableEq P] [DecidableEq G]

theorem freshB_spec {alloc zs : List Nat} {n : Nat} (h : freshB alloc zs n = true) :
    zs.length = n ∧ zs.Nodup ∧ ∀ z ∈ zs, z ∉ alloc := by
  simp only [freshB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem firstViolation_none {L : Lang P G} {F : List (Fact P G)} {ctx Δ}
    (h : firstViolation L F ctx Δ = none) :
    ∀ c q, Fact.guard c q ∈ F → touches L c Δ = true → L.holds c ctx = true := by
  intro c q hm ht
  unfold firstViolation at h
  rw [List.findSome?_eq_none_iff] at h
  have := h _ hm
  simp only at this
  cases hh : L.holds c ctx
  · simp [ht, hh] at this
  · rfl

/-- **Shape of an admitted invocation.** -/
theorem invoke_ok {C : Core P G} {σ σ' : State P G} {p o args w zs}
    (h : invoke C σ p o args w zs = .ok σ') :
    installedOp σ.F o = true ∧
    (zs.length = C.progs.nmint o σ.F args w ∧ zs.Nodup ∧ ∀ z ∈ zs, z ∉ σ.alloc) ∧
    ∃ del ins, C.progs.run o σ.F args w zs = .ok del ins ∧
      (∀ f ∈ del ++ ins, f.head ∈ C.progs.writes o ∧ isMeta f.head = false) ∧
      (C.noForge = true → noForgeOK (σ.alloc ++ zs) ins = true) ∧
      (∀ c q, Fact.guard c q ∈ σ.F → touches C.L c (del ++ ins) = true →
        C.L.holds c ⟨σ.F, applyΔ σ.F del ins, del, ins, p, some o⟩ = true) ∧
      σ' = ⟨applyΔ σ.F del ins, σ.alloc ++ zs⟩ := by
  unfold invoke at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2 h3
  refine ⟨by simpa using h1, freshB_spec (by simpa using h3), ?_⟩
  split at h
  · cases h
  rename_i del ins hrun
  split at h
  · cases h
  rename_i h4
  split at h
  · cases h
  rename_i h5
  split at h
  · cases h
  rename_i hv
  cases h
  refine ⟨del, ins, hrun, ?_, ?_, firstViolation_none hv, rfl⟩
  · intro f hf
    have h4' : ((del ++ ins).all fun f => decide (f.head ∈ C.progs.writes o) && !isMeta f.head)
        = true := by simpa using h4
    rw [List.all_eq_true] at h4'
    have := h4' f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact this
  · intro hn
    simp only [hn, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at h5
    cases hh : noForgeOK (σ.alloc ++ zs) ins
    · simp [hh] at h5
    · rfl

/-- **Shape of an admitted meta commit.** -/
theorem metaCommit_ok {C : Core P G} {σ σ' : State P G} {p del ins zs}
    (h : metaCommit C σ p del ins zs = .ok σ') :
    (∀ f ∈ del ++ ins, isMeta f.head = true) ∧
    (zs.Nodup ∧ ∀ z ∈ zs, z ∉ σ.alloc) ∧
    (∀ f ∈ ins, insOK C (applyΔ σ.F del ins) zs p f = true) ∧
    (∀ f ∈ del, delOK C σ.F p f = true) ∧
    (C.noForge = true → noForgeOK (σ.alloc ++ zs) ins = true) ∧
    (∀ c q, Fact.guard c q ∈ σ.F → touches C.L c (del ++ ins) = true →
      C.L.holds c ⟨σ.F, applyΔ σ.F del ins, del, ins, p, none⟩ = true) ∧
    (∀ c q, Fact.guard c q ∈ ins →
      C.L.holds c ⟨applyΔ σ.F del ins, applyΔ σ.F del ins, [], [], p, none⟩ = true) ∧
    σ' = ⟨applyΔ σ.F del ins, σ.alloc ++ zs⟩ := by
  unfold metaCommit at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i h4
  split at h
  · cases h
  rename_i hv
  split at h
  · cases h
  rename_i hi
  cases h
  have h1' : ((del ++ ins).all fun f => isMeta f.head) = true := by simpa using h1
  have h3' : (ins.all (insOK C (applyΔ σ.F del ins) zs p) && del.all (delOK C σ.F p)) = true := by
    simpa using h3
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h3'
  rw [List.all_eq_true] at h1'
  have hf := freshB_spec (by simpa using h2)
  refine ⟨h1', hf.2, h3'.1, h3'.2, ?_, firstViolation_none hv, ?_, rfl⟩
  · intro hn
    simp only [hn, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at h4
    cases hh : noForgeOK (σ.alloc ++ zs) ins
    · simp [hh] at h4
    · rfl
  · intro c q hm
    unfold firstInstallFail at hi
    rw [List.findSome?_eq_none_iff] at hi
    have := hi _ hm
    simp only at this
    cases hh : C.L.holds c ⟨applyΔ σ.F del ins, applyΔ σ.F del ins, [], [], p, none⟩
    · simp [hh] at this
    · rfl

/-- Every admitted commit has the form `F' = (F \ del) ∪ ins`,
`Alloc' = Alloc ∪ zs` with `zs` fresh. -/
theorem Step.shape {C : Core P G} {σ σ' : State P G} (h : Step C σ σ') :
    ∃ del ins zs, zs.Nodup ∧ (∀ z ∈ zs, z ∉ σ.alloc) ∧
      σ' = ⟨applyΔ σ.F del ins, σ.alloc ++ zs⟩ := by
  cases h with
  | inv p o args w zs h =>
    obtain ⟨_, ⟨_, hn, hz⟩, del, ins, _, _, _, _, rfl⟩ := invoke_ok h
    exact ⟨del, ins, zs, hn, hz, rfl⟩
  | mc p del ins zs h =>
    obtain ⟨_, ⟨hn, hz⟩, _, _, _, _, _, rfl⟩ := metaCommit_ok h
    exact ⟨del, ins, zs, hn, hz, rfl⟩

end Lemmas

end Quintessence.C3
