import Quintessence.C44.Accommodation2.Common

/-!
# `S_TB` (C-4.5 §3.2) and its template `K_tb` on Model-C4.4: definitions and script (F-015)

Status: **Definition + machine-checked script lemmas.**

## The subject `S_TB` (`STB`)

`τ_TB = {Row(r: entity, key: Str, val: Int)}` (relation index `ROW = 0`),
`ents(s) = {r : ∃k v. Row(r, k, v)}`, `Inv_TB = [(1) row functional, (2) key unique]`,
`init = ∅`. Operations `insert(key, val) → entity` (fail `dup` = 0), `update(r, val)`
and `delete(r)` (fail `absent` = 1); observers `lookup(key)` and `total()`.

## The template `K_tb` (§3.6 style; κ = transparent, τ = frozen, ν = strict)

* **Script:** `κ₁ :=` the meta-commit (placeholders inside codes, FS-6)
  `[register([[Ident, Str, Int], [Int]], frozen), installOp(code_insert),
    installOp(code_update), installOp(code_delete),
    seal(#(0,0), #(1,0)), seal(#(0,1), #(1,0)), seal(#(0,0), #(2,0)), seal(#(0,1), #(2,0)),
    seal(#(0,0), #(3,0)), seal(#(0,1), #(3,0)),
    installGuard(C1, self), installGuard(C2, self), installGuard(C_tot, self)]`.
  Mint list `[Row, Total, insert, update, delete, c₁, c₂, c_tot]`. Inside `κ₁`,
  `Row = #(0,0)` (batch slot `RS = 1000`), `Total = #(0,1)` (`TS = 1001`).
* `V_K = {Row, Total}`, `V_S = {Row}`, `η(Row) = Row`, entity column `(Row, 0)`.
* `code_insert`: `Asig = [Str, Int]`, `W = Rd = {Row, Total}`, `G = [("dup", ¬∃r v. Row(r, $1, v))]`,
  `N = [{() : $1 = $1}]` (one invention), `Dl = [(Total, {t : Total(t)})]`,
  `In = [(Row, {(z₀(), $1, $2) : $1 = $1}), (Total, {t + $2 : Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))})]`,
  `Out = [{z₀() : $1 = $1}]`.
* `code_update`: `Asig = [Ident, Int]`, `G = [("absent", ∃k v. Row($1, k, v))]`, `N = []`,
  `Dl = [(Row, {($1, k, v) : Row($1, k, v)}), (Total, {t : Total(t)})]`,
  `In = [(Row, {($1, k, $2) : Row($1, k, v)}), (Total, {t − v + $2 : Total(t) ∧ Row($1, k, v)})]`.
* `code_delete`: `Asig = [Ident]`, the same guard and `Dl`, `In = [(Total, {t − v : Total(t) ∧ Row($1, k, v)})]`.
* Own state constraints: `C1 := Inv_TB(1)^post`, `C2 := Inv_TB(2)^post` (key uniqueness,
  MC-T23), and the §3.2 note's `C_tot` (maintained `Total`).
* `α(θ, σ) := F|Row`; `rz`: an admitted invocation of `insert`/`update`/`delete` is that
  operation on its `args`, everything else stutters; `W_K ≡ ∅`; `in` = identity.
* `Q_lookup := {(r, v) : Row(r, $1, v)}` (`dec = set`);
  `Q_total := {t : Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))}` (`dec = single`) (§3.2 note).
* `dec_insert := single ∘ out(0)`, `dec_update = dec_delete := unit`;
  `λ_insert(dup) = {fail("dup")}`, `λ_update(absent) = λ_delete(absent) = {fail("absent")}`,
  `Λ_w = {malformed}`.
-/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Quintessence.C44.Acc2

open Quintessence.C43 hiding Step Steps Reachable inv_meta inv_type' inv_typedFact inv_type inv_id inv_ent
  inv_uniq defined_of_present inv_fresh_meta never_reminted minted_once_meta no_resurrection inv_seal
  inv_frozen frozen_steps frozen_writer_set_fixed frozen_noninterference perm_op perm_grant_irrev
  steps_perm_op steps_perm_grant_irrev inv_state inv_state_holds sovereignty inv_consent no_orphaned_veto
  foreign_verdict_dependence_L0 inv_gpg exposure_bound removal_admitted removal_by_grantor
  no_store_wide_brick atom_illsorted_false_reachable same_state_same_result same_state_same_result_meta
open Quintessence.C43.P2
open Quintessence.C44.Acc

/-! ## Formulas, with the heads as parameters -/

/-- `h(a, b, c)` for a reference constructor (`pre` in programs, `post` in constraints). -/
def at3 (mk : Nat → Ref) (h : Nat) (a b c : Term) : Formula := .rel (mk h) [a, b, c]
def at1 (mk : Nat → Ref) (h : Nat) (a : Term) : Formula := .rel (mk h) [a]

/-- `Inv_TB(1)`: `∀r k v k′ v′. ¬(Row(r,k,v) ∧ Row(r,k′,v′)) ∨ (k = k′ ∧ v = v′)`. -/
def inv1F (mk : Nat → Ref) (h : Nat) : Formula :=
  .all 0 .ident (.all 1 .str (.all 2 .int (.all 5 .str (.all 6 .int
    (.disj (.neg (.conj (at3 mk h (.var 0) (.var 1) (.var 2)) (at3 mk h (.var 0) (.var 5) (.var 6))))
      (.conj (.eq (.var 1) (.var 5)) (.eq (.var 2) (.var 6))))))))

/-- `Inv_TB(2)`: `∀r r′ k v v′. ¬(Row(r,k,v) ∧ Row(r′,k,v′)) ∨ r = r′`. -/
def inv2F (mk : Nat → Ref) (h : Nat) : Formula :=
  .all 0 .ident (.all 7 .ident (.all 1 .str (.all 2 .int (.all 6 .int
    (.disj (.neg (.conj (at3 mk h (.var 0) (.var 1) (.var 2)) (at3 mk h (.var 7) (.var 1) (.var 6))))
      (.eq (.var 0) (.var 7)))))))

/-- The §3.2 note's `Total` constraint:
`(¬∃r k v. Row^post(r,k,v) ∧ ¬∃t. Total^post(t)) ∨
 ∃t. (Total^post(t) ∧ ∀t′. (¬Total^post(t′) ∨ t′ = t) ∧ t = Σ_{r,k,v}[v : Row^post(r,k,v)])`. -/
def cTotF (R T : Nat) : Formula :=
  .disj (.conj (.neg (.ex 0 .ident (.ex 1 .str (.ex 2 .int (at3 .post R (.var 0) (.var 1) (.var 2))))))
          (.neg (.ex 3 .int (at1 .post T (.var 3)))))
    (.ex 3 .int (.conj (at1 .post T (.var 3))
      (.conj (.all 4 .int (.disj (.neg (at1 .post T (.var 4))) (.eq (.var 4) (.var 3))))
        (.sum (.var 3) [(0, .ident), (1, .str), (2, .int)] (.var 2) (at3 .post R (.var 0) (.var 1) (.var 2))))))

/-- `insert`'s guard `¬∃r v. Row(r, $1, v)`. -/
def gDupF (R : Nat) : Formula := .neg (.ex 0 .ident (.ex 2 .int (at3 .pre R (.var 0) (.arg 0) (.var 2))))
/-- `update`/`delete`'s guard `∃k v. Row($1, k, v)`. -/
def gAbsF (R : Nat) : Formula := .ex 1 .str (.ex 2 .int (at3 .pre R (.arg 0) (.var 1) (.var 2)))

def trueA : Formula := .eq (.arg 0) (.arg 0)

/-- `{() : $1 = $1}` (one invention). -/
def qNew : Query := ⟨[], [], trueA⟩
/-- `{(z₀(), $1, $2) : $1 = $1}`. -/
def qInsR : Query := ⟨[], [.mint 0 [], .arg 0, .arg 1], trueA⟩
/-- `{z₀() : $1 = $1}`. -/
def qOutZ : Query := ⟨[], [.mint 0 []], trueA⟩
/-- `{t : Total(t)}`. -/
def qTotAll (T : Nat) : Query := ⟨[(3, .int)], [.var 3], at1 .pre T (.var 3)⟩
/-- `Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))`. -/
def totOr0 (T : Nat) : Formula :=
  .disj (at1 .pre T (.var 3)) (.conj (.eq (.var 3) (.const (.int 0))) (.neg (.ex 4 .int (at1 .pre T (.var 4)))))
/-- `{t + $2 : Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))}`. -/
def qTotIns (T : Nat) : Query := ⟨[(3, .int)], [.add (.var 3) (.arg 1)], totOr0 T⟩
/-- `{($1, k, v) : Row($1, k, v)}`. -/
def qRowOf (R : Nat) : Query := ⟨[(1, .str), (2, .int)], [.arg 0, .var 1, .var 2], at3 .pre R (.arg 0) (.var 1) (.var 2)⟩
/-- `{($1, k, $2) : Row($1, k, v)}`. -/
def qRowUpd (R : Nat) : Query := ⟨[(1, .str), (2, .int)], [.arg 0, .var 1, .arg 1], at3 .pre R (.arg 0) (.var 1) (.var 2)⟩
/-- `{t − v + $2 : Total(t) ∧ Row($1, k, v)}`. -/
def qTotUpd (R T : Nat) : Query :=
  ⟨[(3, .int), (1, .str), (2, .int)], [.add (.sub (.var 3) (.var 2)) (.arg 1)],
    .conj (at1 .pre T (.var 3)) (at3 .pre R (.arg 0) (.var 1) (.var 2))⟩
/-- `{t − v : Total(t) ∧ Row($1, k, v)}`. -/
def qTotDel (R T : Nat) : Query :=
  ⟨[(3, .int), (1, .str), (2, .int)], [.sub (.var 3) (.var 2)],
    .conj (at1 .pre T (.var 3)) (at3 .pre R (.arg 0) (.var 1) (.var 2))⟩

/-- `Q_lookup := {(r, v) : Row(r, $1, v)}`. -/
def qLookup (R : Nat) : Query := ⟨[(0, .ident), (2, .int)], [.var 0, .var 2], at3 .pre R (.var 0) (.arg 0) (.var 2)⟩
/-- `Q_total := {t : Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))}`. -/
def qTotal (T : Nat) : Query := ⟨[(3, .int)], [.var 3], totOr0 T⟩

def dupL : Str := [100, 117, 112]
def absentL : Str := KMapRun.absentL

def codeIns (R T : Nat) : Code Formula Query :=
  { Asig := [.str, .int], W := [R, T], Rd := [R, T], Wsig := [], β := (0, 0, 0), G := [(dupL, gDupF R)],
    N := [qNew], Dl := [(T, qTotAll T)], In := [(R, qInsR), (T, qTotIns T)], Out := [qOutZ] }

def codeUpd (R T : Nat) : Code Formula Query :=
  { Asig := [.ident, .int], W := [R, T], Rd := [R, T], Wsig := [], β := (0, 0, 0), G := [(absentL, gAbsF R)],
    N := [], Dl := [(R, qRowOf R), (T, qTotAll T)], In := [(R, qRowUpd R), (T, qTotUpd R T)], Out := [] }

def codeDel (R T : Nat) : Code Formula Query :=
  { Asig := [.ident], W := [R, T], Rd := [R, T], Wsig := [], β := (0, 0, 0), G := [(absentL, gAbsF R)],
    N := [], Dl := [(R, qRowOf R), (T, qTotAll T)], In := [(T, qTotDel R T)], Out := [] }

def C1 (R : Nat) : Formula := inv1F .post R
def C2 (R : Nat) : Formula := inv2F .post R

/-! ## The installation script -/

def RS : Nat := 1000
def TS : Nat := 1001

def subRT : List (Nat × PH) := [(RS, .ph 0 0), (TS, .ph 0 1)]

/-- `κ₁` (placeholders inside the codes and constraints). -/
def scriptTB : List MetaOpR :=
  [.base (.register [[.ident, .str, .int], [.int]] .frozen),
   .installOpS (codeIns RS TS) subRT,
   .installOpS (codeUpd RS TS) subRT,
   .installOpS (codeDel RS TS) subRT,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)), .base (.seal (.ph 0 1) (.ph 2 0)),
   .base (.seal (.ph 0 0) (.ph 3 0)), .base (.seal (.ph 0 1) (.ph 3 0)),
   .installGuardS (C1 RS) [(RS, .ph 0 0)] (.lit SELF),
   .installGuardS (C2 RS) [(RS, .ph 0 0)] (.lit SELF),
   .installGuardS (cTotF RS TS) subRT (.lit SELF)]

/-- The resolved batch for the choice `[R, T, oI, oU, oD, g1, g2, g3]`. -/
def opsTB (R T oI oU oD g1 g2 g3 : Nat) : List (MetaOp Formula Query) :=
  [.register [R, T] [[.ident, .str, .int], [.int]] .frozen,
   .installOp oI (codeIns R T), .installOp oU (codeUpd R T), .installOp oD (codeDel R T),
   .seal R oI, .seal T oI, .seal R oU, .seal T oU, .seal R oD, .seal T oD,
   .installGuard g1 (C1 R) SELF, .installGuard g2 (C2 R) SELF, .installGuard g3 (cTotF R T) SELF]

theorem resolve_scriptTB (R T oI oU oD g1 g2 g3 : Nat) :
    resolveR scriptTB [R, T, oI, oU, oD, g1, g2, g3] = .ok (opsTB R T oI oU oD g1 g2 g3) := rfl

/-- The facts written by the batch. -/
def FTB (R T oI oU oD g1 g2 g3 : Nat) : List FactL :=
  [.rel R pK .frozen [.ident, .str, .int], .rel T pK .frozen [.int],
   .op oI pK (codeIns R T), .op oU pK (codeUpd R T), .op oD pK (codeDel R T),
   .seal R oI, .seal T oI, .seal R oU, .seal T oU, .seal R oD, .seal T oD,
   .guard g1 pK SELF (C1 R), .guard g2 pK SELF (C2 R), .guard g3 pK SELF (cTotF R T)]

/-- `σ₀(A)` for the allocator choice `[R, T, oI, oU, oD, g1, g2, g3]`. -/
def σTB (R T oI oU oD g1 g2 g3 : Nat) : St :=
  ⟨FTB R T oI oU oD g1 g2 g3, genesisIds ++ [R, T, oI, oU, oD, g1, g2, g3]⟩

/-- **Concrete installation** at `M = [7, …, 14]` (closed term). -/
theorem metaCommit_TB7 :
    metaCommit L0 genesis pK (opsTB 7 8 9 10 11 12 13 14) = .ok (σTB 7 8 9 10 11 12 13 14) (List.range' 7 8) := by
  rfl

/-- Side conditions on the allocator's choice (from FS-0 admissibility at genesis). -/
def GdTB (M : List Nat) : Prop := M.Nodup ∧ ∀ m ∈ M, 7 ≤ m

/-- **The installation batch commits for every admissible choice** (transport of
`metaCommit_TB7` along `zetaL M`; no `resolveR_slot_alpha` needed). -/
theorem script_runTB {M : List Nat} (hadm : admissibleMR genesis scriptTB M = true) :
    ∃ R T oI oU oD g1 g2 g3, M = [R, T, oI, oU, oD, g1, g2, g3] ∧ GdTB M ∧
      metaCommitR genesis pK scriptTB M = .ok (σTB R T oI oU oD g1 g2 g3) M := by
  obtain ⟨hnd, h7, hlen⟩ := adm_genesis hadm
  have hl : M.length = 8 := hlen
  match M, hl, hnd, h7 with
  | [R, T, oI, oU, oD, g1, g2, g3], _, hnd, h7 =>
    refine ⟨R, T, oI, oU, oD, g1, g2, g3, rfl, ⟨hnd, h7⟩, ?_⟩
    have hops : (opsTB 7 8 9 10 11 12 13 14).map (MetaOp.ren (zetaL [R, T, oI, oU, oD, g1, g2, g3])) =
        opsTB R T oI oU oD g1 g2 g3 := rfl
    have hσ : State.ren (zetaL [R, T, oI, oU, oD, g1, g2, g3]) (σTB 7 8 9 10 11 12 13 14) =
        σTB R T oI oU oD g1 g2 g3 := rfl
    have hm := script_transport (M := [R, T, oI, oU, oD, g1, g2, g3]) hnd h7 metaCommit_TB7 hops hσ
    unfold metaCommitR
    rw [hadm, resolve_scriptTB]
    simpa using hm

/-! ## The subject `S_TB` (§3.2) -/

inductive TBOp where
  | insert | update | delete
  deriving DecidableEq

inductive TBOb where
  | lookup | total
  deriving DecidableEq

def ROW : Nat := 0
def DUP : Nat := 0
def ABSENT : Nat := 1

/-- `ents(s) = {r : ∃k v. Row(r, k, v) ∈ s}` (the Ident at column 0). -/
def tbEnts (s : SSt) : List Nat :=
  (s ROW).filterMap (fun t => match t with
    | .id r :: _ => some r
    | _ => none)

/-- `val` of a row (`⊥`, hence `0`, on ill-formed tuples). -/
def vOf (t : List Val) : Int := (t.getD 2 .bot).toInt

/-- §3.2 outcome relation (failure priority: a single label per operation). -/
def tbOps : TBOp → SSt → List Val → Outcome → Prop
  | .insert, s, arg, out => ∃ k v, arg = [k, v] ∧
      ((∃ r v', [r, k, v'] ∈ s ROW) ∧ out = .fail DUP ∨
       (¬ ∃ r v', [r, k, v'] ∈ s ROW) ∧ ∃ r s', r ∉ tbEnts s ∧ out = .ok s' (.val (.id r)) ∧
         (∀ t, t ∈ s' ROW ↔ t ∈ s ROW ∨ t = [.id r, k, v]) ∧ ∀ q, q ≠ ROW → SetEq (s' q) (s q))
  | .update, s, arg, out => ∃ x v, arg = [x, v] ∧
      ((¬ ∃ k v0, [x, k, v0] ∈ s ROW) ∧ out = .fail ABSENT ∨
       (∃ k v0, [x, k, v0] ∈ s ROW) ∧ ∃ s', out = .ok s' .unit ∧
         (∀ t, t ∈ s' ROW ↔ (t ∈ s ROW ∧ t.head? ≠ some x) ∨ ∃ k v0, [x, k, v0] ∈ s ROW ∧ t = [x, k, v]) ∧
         ∀ q, q ≠ ROW → SetEq (s' q) (s q))
  | .delete, s, arg, out => ∃ x, arg = [x] ∧
      ((¬ ∃ k v0, [x, k, v0] ∈ s ROW) ∧ out = .fail ABSENT ∨
       (∃ k v0, [x, k, v0] ∈ s ROW) ∧ ∃ s', out = .ok s' .unit ∧
         (∀ t, t ∈ s' ROW ↔ t ∈ s ROW ∧ t.head? ≠ some x) ∧ ∀ q, q ≠ ROW → SetEq (s' q) (s q))

def tbLookup (k : Val) (R : List (List Val)) : List (List Val) :=
  dedup (R.filterMap (fun t => match t with
    | [r, k', v] => if k' = k then some [r, v] else none
    | _ => none))

def tbObs : TBOb → SSt → List Val → SOut
  | .lookup, s, arg => .set (tbLookup (arg.getD 0 .bot) (s ROW))
  | .total, s, _ => .val (.int (sumSet vOf (s ROW)))

/-- **§3.2 `S_TB`.** -/
def STB : Spec where
  Op := TBOp
  Ob := TBOb
  rels := [ROW]
  sorts := fun r => if r = ROW then [.ident, .str, .int] else []
  ents := tbEnts
  inv := [inv1F .pre ROW, inv2F .pre ROW]
  init := fun _ => []
  argS := fun o => match o with | .insert => [.str, .int] | .update => [.ident, .int] | .delete => [.ident]
  argQ := fun q => match q with | .lookup => [.str] | .total => []
  prin := fun _ => none
  ops := tbOps
  obs := tbObs

end Quintessence.C44.Acc2
