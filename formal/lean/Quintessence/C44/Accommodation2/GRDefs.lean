import Quintessence.C44.Accommodation2.Common

/-!
# `K_gr` for `S_GR` (C-4.5 §3.3) on Model-C4.4: definitions and installation (F-015)

Status: **Definition + machine-checked lemmas.**

## The template `K_gr` (§3.6 style; `τ = frozen`; strictly transparent; strict)

* **Script:** `κ₁ :=` the meta-commit
  `[register([[Ident, Str], [Ident, Str, Ident]], frozen), installOp(code_addV),
    installOp(code_remV), installOp(code_addE), installOp(code_remE),
    seal(#(0,0), #(1,0)), seal(#(0,0), #(2,0)), seal(#(0,1), #(2,0)),
    seal(#(0,1), #(3,0)), seal(#(0,1), #(4,0)), installGuard(C1, self), installGuard(C2, self)]`.
  Inside `κ₁`, `Vtx = #(0,0)` (slot `1000`) and `Edge = #(0,1)` (slot `1001`) occur
  inside the codes and constraints (FS-6 placeholders inside codes).
  **Mint list** `[Vtx, Edge, addV, remV, addE, remE, c₁, c₂]`.
* `V_K = V_S = {Vtx, Edge}`, `η(Vtx) = Vtx`, `η(Edge) = Edge`, `j_E = (Vtx, 0)`.
* `code_addV`: `Asig = [Str]`, `W = Rd = {Vtx}`, `β = 0`, `G = []`,
  `N = [{() : $1 = $1}]`, `Dl = []`, `In = [(Vtx, {(z₁(), $1) : $1 = $1})]`,
  `Out = [{z₁() : $1 = $1}]` (one invention clause; the minted Ident is the vertex).
* `code_remV`: `Asig = [Ident]`, `W = Rd = {Vtx, Edge}`, `G = [("absent", ∃l. Vtx($1, l))]`,
  `Dl = [(Vtx, {($1, l) : Vtx($1, l)}), (Edge, {(u, l, w) : Edge(u, l, w) ∧ (u = $1 ∨ w = $1)})]`,
  `In = []`, `Out = []` (FS-5.2(5): one `Dl` entry per head, so both incidences are one query).
* `code_addE`: `Asig = [Ident, Str, Ident]`, `W = {Edge}`, `Rd = {Vtx, Edge}`,
  `G = [("absent", (∃l. Vtx($1, l)) ∧ (∃l. Vtx($3, l)))]`, `In = [(Edge, {($1, $2, $3) : $1 = $1})]`.
* `code_remE`: `Asig = [Ident, Str, Ident]`, `W = Rd = {Edge}`, `G = [("absent", Edge($1, $2, $3))]`,
  `Dl = [(Edge, {($1, $2, $3) : Edge($1, $2, $3)})]`.
* **Own state constraints** (`T2`, both `η(I)^post`):
  `C1 := ∀v l l′. ¬(Vtx^post(v, l) ∧ Vtx^post(v, l′)) ∨ l = l′`;
  `C2 := ∀u l w. ¬Edge^post(u, l, w) ∨ ((∃a. Vtx^post(u, a)) ∧ (∃a. Vtx^post(w, a)))`.
* `in` and `W_K ≡ ∅` as for `K_map`; `rz(σ, κ) := (o, args)` for an invocation of `τ(o)`, else stutter.
* `Q_vertices := {v : ∃l. Vtx(v, l)}`, `Q_label := {l : Vtx($1, l)}`,
  `Q_outEdges := {(l, w) : Edge($1, l, w)}` (all `dec := set`; defined in `GREval.lean`).
* `dec_addVertex := comp(single, out 0)`; the others `unit`.
* `λ_o(absent) := {fail("absent")}` (o ≠ addVertex); `Λ_w := {malformed}`.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.AccGR

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc (pK)
open Quintessence.C44.Acc2

/-! ## Formulas and queries -/

/-- `∀v l l′. ¬(V(v, l) ∧ V(v, l′)) ∨ l = l′` at reference `r`. -/
def c1F (r : Ref) : Formula :=
  .all 0 .ident (.all 1 .str (.all 2 .str
    (.disj (.neg (.conj (.rel r [.var 0, .var 1]) (.rel r [.var 0, .var 2]))) (.eq (.var 1) (.var 2)))))

/-- `∀u l w. ¬E(u, l, w) ∨ ((∃a. V(u, a)) ∧ (∃a. V(w, a)))`. -/
def c2F (rv re : Ref) : Formula :=
  .all 0 .ident (.all 1 .str (.all 2 .ident
    (.disj (.neg (.rel re [.var 0, .var 1, .var 2]))
      (.conj (.ex 3 .str (.rel rv [.var 0, .var 3])) (.ex 3 .str (.rel rv [.var 2, .var 3]))))))

def qNew : Query := ⟨[], [], .eq (.arg 0) (.arg 0)⟩
def qInsV : Query := ⟨[], [.mint 0 [], .arg 0], .eq (.arg 0) (.arg 0)⟩
def qOutZ : Query := ⟨[], [.mint 0 []], .eq (.arg 0) (.arg 0)⟩
def qDelV (v : Nat) : Query := ⟨[(1, .str)], [.arg 0, .var 1], .rel (.pre v) [.arg 0, .var 1]⟩
def qDelEinc (e : Nat) : Query :=
  ⟨[(0, .ident), (1, .str), (2, .ident)], [.var 0, .var 1, .var 2],
    .conj (.rel (.pre e) [.var 0, .var 1, .var 2]) (.disj (.eq (.var 0) (.arg 0)) (.eq (.var 2) (.arg 0)))⟩
def qInsE : Query := ⟨[], [.arg 0, .arg 1, .arg 2], .eq (.arg 0) (.arg 0)⟩
def qDelE1 (e : Nat) : Query := ⟨[], [.arg 0, .arg 1, .arg 2], .rel (.pre e) [.arg 0, .arg 1, .arg 2]⟩

/-- `∃l. V($i, l)` -/
def gV (v i : Nat) : Formula := .ex 1 .str (.rel (.pre v) [.arg i, .var 1])

def absentL : Str := KMapRun.absentL

def codeAddV (v : Nat) : Code Formula Query :=
  { Asig := [.str], W := [v], Rd := [v], Wsig := [], β := (0, 0, 0), G := [], N := [qNew],
    Dl := [], In := [(v, qInsV)], Out := [qOutZ] }

def codeRemV (v e : Nat) : Code Formula Query :=
  { Asig := [.ident], W := [v, e], Rd := [v, e], Wsig := [], β := (0, 0, 0), G := [(absentL, gV v 0)], N := [],
    Dl := [(v, qDelV v), (e, qDelEinc e)], In := [], Out := [] }

def codeAddE (v e : Nat) : Code Formula Query :=
  { Asig := [.ident, .str, .ident], W := [e], Rd := [v, e], Wsig := [], β := (0, 0, 0),
    G := [(absentL, .conj (gV v 0) (gV v 2))], N := [], Dl := [], In := [(e, qInsE)], Out := [] }

def codeRemE (e : Nat) : Code Formula Query :=
  { Asig := [.ident, .str, .ident], W := [e], Rd := [e], Wsig := [], β := (0, 0, 0),
    G := [(absentL, .rel (.pre e) [.arg 0, .arg 1, .arg 2])], N := [], Dl := [(e, qDelE1 e)], In := [], Out := [] }

/-! ## Script -/

def VS0 : Nat := 1000
def ES0 : Nat := 1001

def scriptG : List MetaOpR :=
  [.base (.register [[.ident, .str], [.ident, .str, .ident]] .frozen),
   .installOpS (codeAddV VS0) [(VS0, .ph 0 0)],
   .installOpS (codeRemV VS0 ES0) [(VS0, .ph 0 0), (ES0, .ph 0 1)],
   .installOpS (codeAddE VS0 ES0) [(VS0, .ph 0 0), (ES0, .ph 0 1)],
   .installOpS (codeRemE ES0) [(ES0, .ph 0 1)],
   .base (.seal (.ph 0 0) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)),
   .base (.seal (.ph 0 1) (.ph 2 0)),
   .base (.seal (.ph 0 1) (.ph 3 0)),
   .base (.seal (.ph 0 1) (.ph 4 0)),
   .installGuardS (c1F (.post VS0)) [(VS0, .ph 0 0)] (.lit SELF),
   .installGuardS (c2F (.post VS0) (.post ES0)) [(VS0, .ph 0 0), (ES0, .ph 0 1)] (.lit SELF)]

def opsG (v e aV rV aE rE c1 c2 : Nat) : List (MetaOp Formula Query) :=
  [.register [v, e] [[.ident, .str], [.ident, .str, .ident]] .frozen,
   .installOp aV (codeAddV v), .installOp rV (codeRemV v e), .installOp aE (codeAddE v e),
   .installOp rE (codeRemE e),
   .seal v aV, .seal v rV, .seal e rV, .seal e aE, .seal e rE,
   .installGuard c1 (c1F (.post v)) SELF, .installGuard c2 (c2F (.post v) (.post e)) SELF]

def FG (v e aV rV aE rE c1 c2 : Nat) : List FactL :=
  [.rel v pK .frozen [.ident, .str], .rel e pK .frozen [.ident, .str, .ident],
   .op aV pK (codeAddV v), .op rV pK (codeRemV v e), .op aE pK (codeAddE v e), .op rE pK (codeRemE e),
   .seal v aV, .seal v rV, .seal e rV, .seal e aE, .seal e rE,
   .guard c1 pK SELF (c1F (.post v)), .guard c2 pK SELF (c2F (.post v) (.post e))]

def σG (v e aV rV aE rE c1 c2 : Nat) : St :=
  ⟨FG v e aV rV aE rE c1 c2, genesisIds ++ [v, e, aV, rV, aE, rE, c1, c2]⟩

theorem resolve_scriptG (v e aV rV aE rE c1 c2 : Nat) :
    resolveR scriptG [v, e, aV, rV, aE, rE, c1, c2] = .ok (opsG v e aV rV aE rE c1 c2) := rfl

theorem run7 : metaCommit L0 genesis pK (opsG 7 8 9 10 11 12 13 14) =
    .ok (σG 7 8 9 10 11 12 13 14) [7, 8, 9, 10, 11, 12, 13, 14] := by
  have h1 : KMapRun.isOk (metaCommit L0 genesis pK (opsG 7 8 9 10 11 12 13 14)) = true := by decide
  have h2 : KMapRun.stOf (metaCommit L0 genesis pK (opsG 7 8 9 10 11 12 13 14)) = σG 7 8 9 10 11 12 13 14 := by
    decide
  generalize hr : metaCommit L0 genesis pK (opsG 7 8 9 10 11 12 13 14) = r at h1 h2
  cases r with
  | ok σ M =>
    obtain ⟨_, _, _, hM, _⟩ := metaCommit_ok hr
    simp only [KMapRun.stOf] at h2
    subst h2; rw [hM]; rfl
  | _ => cases h1

/-- Side conditions on the allocator's choice. -/
def GdG (v e aV rV aE rE c1 c2 : Nat) : Prop :=
  [v, e, aV, rV, aE, rE, c1, c2].Nodup ∧ ∀ m ∈ [v, e, aV, rV, aE, rE, c1, c2], 7 ≤ m

/-- **The installation batch commits for every admissible choice.** -/
theorem scriptG_run {M : List Nat} (hadm : admissibleMR genesis scriptG M = true) :
    ∃ v e aV rV aE rE c1 c2, M = [v, e, aV, rV, aE, rE, c1, c2] ∧ GdG v e aV rV aE rE c1 c2 ∧
      metaCommitR genesis pK scriptG M = .ok (σG v e aV rV aE rE c1 c2) M := by
  obtain ⟨hnd, h7, hlen⟩ := adm_genesis hadm
  have hl : M.length = 8 := hlen
  match M, hl, hnd, h7 with
  | [v, e, aV, rV, aE, rE, c1, c2], _, hnd, h7 =>
    refine ⟨v, e, aV, rV, aE, rE, c1, c2, rfl, ⟨hnd, h7⟩, ?_⟩
    unfold metaCommitR
    rw [hadm, resolve_scriptG]
    exact script_transport hnd h7 run7 rfl rfl

end Quintessence.C44.AccGR
