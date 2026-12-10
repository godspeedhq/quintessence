import Quintessence.C43.Phase2.FrozenLit

/-!
# Phase 2 (F-011): §3.6 `K_map` on concrete runs, both models

Status: **Check** (closed terms, `rfl`). Non-vacuity of the FS-6 repair and of K1:

* `kmap_lit_rejected`: §3.6's script batch (codes naming `Map = #(0,0)`) is not a
  Model-C4.3 commit (`mrunL` = `unauthorized 0`), and its nearest literal form —
  codes naming the Ident the batch would mint — is `inadmissible` (FS-0: mints avoid
  `lits(κ)`).
* `kmap_repaired_runs`: in Model-C4.3′ (`mrunR`) the same batch, with the allocator
  `Alloc0`, installs `Map` frozen, `put`, `remove` sealed on it, and `T_KV`; then
  `put`, overwrite, `get`, `keys` and `remove` (present and absent) behave as §3.1
  says, including a value longer than every constant of K.

Slot name `MAPS = 1000` stands for `Map` inside codes (substituted by `#(0,0)`).
Placeholders are 0-based (`#(i′, j)` = j-th mint of operation i′).
-/

namespace Quintessence.C43.P2.KMapRun

open Quintessence.C43 Quintessence.C43.P2

def MAPS : Nat := 1000

def sv (b : UInt8) : Val := .str [b]
/-- a 100-byte string: longer than every constant of the template -/
def longV : Val := .str (List.replicate 100 97)

/-- `{($1, v) : Map($1, v)}` (point delete query, §3.6 / E-P3). -/
def qDl : Query := ⟨[(0, .str)], [.arg 0, .var 0], .rel (.pre MAPS) [.arg 0, .var 0]⟩
/-- `{($1, $2) : $1 = $1}` -/
def qIn : Query := ⟨[], [.arg 0, .arg 1], .eq (.arg 0) (.arg 0)⟩

def codePut : Code Formula Query :=
  { Asig := [.str, .str], W := [MAPS], Rd := [MAPS], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(MAPS, qDl)], In := [(MAPS, qIn)], Out := [] }

def absentL : Str := [97, 98, 115, 101, 110, 116]

def codeRemove : Code Formula Query :=
  { Asig := [.str], W := [MAPS], Rd := [MAPS], Wsig := [], β := (0, 0, 0),
    G := [(absentL, .ex 0 .str (.rel (.pre MAPS) [.arg 0, .var 0]))], N := [],
    Dl := [(MAPS, qDl)], In := [], Out := [] }

/-- `T_KV := ¬∃k ∃v ∃v′. (Map^ins(k, v) ∧ Map^post(k, v′) ∧ ¬(v = v′))`. -/
def TKV : Formula :=
  .neg (.ex 0 .str (.ex 1 .str (.ex 2 .str
    (.conj (.rel (.ins MAPS) [.var 0, .var 1])
      (.conj (.rel (.post MAPS) [.var 0, .var 2]) (.neg (.eq (.var 1) (.var 2))))))))

/-- §3.6 κ₁, in the repaired form. -/
def script : List MetaOpR :=
  [.base (.register [[.str, .str]] .frozen),
   .installOpS codePut [(MAPS, .ph 0 0)],
   .installOpS codeRemove [(MAPS, .ph 0 0)],
   .base (.seal (.ph 0 0) (.ph 1 0)),
   .base (.seal (.ph 0 0) (.ph 2 0)),
   .installGuardS TKV [(MAPS, .ph 0 0)] (.lit SELF)]

def pK : Nat := 1
def g0 : St := genesis
def M0 : List Nat := Alloc0.mc g0 pK script

def isOk : MRes Formula Query → Bool
  | .ok _ _ => true
  | _ => false

def stOf : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis

def σK : St := stOf (mrunR g0 pK script M0)

/-- The same batch with the codes written literally (naming the Ident `7` that the
batch mints for `Map`). -/
def literalScript : List (MetaOpP Formula Query) :=
  [.register [[.str, .str]] .frozen,
   .installOp (Code.ren (substF [(MAPS, 7)]) codePut),
   .installOp (Code.ren (substF [(MAPS, 7)]) codeRemove),
   .seal (.ph 0 0) (.ph 1 0), .seal (.ph 0 0) (.ph 2 0),
   .installGuard (Formula.ren (substF [(MAPS, 7)]) TKV) (.lit SELF)]

/-- **K1, concretely.** -/
theorem kmap_lit_rejected :
    mrunL g0 pK script M0 = .unauthorized 0 ∧
    metaCommitP L0 g0 pK literalScript [7, 8, 9, 10] = .inadmissible := ⟨rfl, rfl⟩

def zf0 : Nat × List Val → Nat := fun _ => 0

def invSt (σ : St) (o : Nat) (args : List Val) : Option St :=
  match invoke L0 σ 2 o args [] (Alloc0.inv σ 2 o args []) with
  | .ok σ' _ _ => some σ'
  | _ => none

def invRes (σ : St) (o : Nat) (args : List Val) : Res Formula Query :=
  invoke L0 σ 2 o args [] (Alloc0.inv σ 2 o args [])

def σ1 : St := (invSt σK 8 [sv 107, sv 118]).getD genesis
def σ2 : St := (invSt σ1 8 [sv 107, longV]).getD genesis
def σ3 : St := (invSt σ2 8 [sv 106, sv 119]).getD genesis
def σ4 : St := (invSt σ3 9 [sv 107]).getD genesis

def qGet : Query := ⟨[(0, .str)], [.var 0], .rel (.pre 7) [.arg 0, .var 0]⟩
def qKeys : Query := ⟨[(0, .str), (1, .str)], [.var 0], .rel (.pre 7) [.var 0, .var 1]⟩

def getK (σ : St) (k : Val) : List (List Val) := evalQ qGet (progS σ.F [7]) (obsParams [k])

def isFail : Res Formula Query → Bool
  | .fail _ => true
  | _ => false

set_option maxRecDepth 100000 in
/-- **The repaired script installs `K_map` and the template behaves as §3.1.** -/
theorem kmap_repaired_runs :
    M0 = [7, 8, 9, 10] ∧
    isOk (mrunR g0 pK script M0) = true ∧
    Fact.rel 7 pK .frozen [.str, .str] ∈ σK.F ∧
    Fact.seal 7 8 ∈ σK.F ∧ Fact.seal 7 9 ∈ σK.F ∧
    (σK.F.any (fun f => match f with | .guard 10 1 6 _ => true | _ => false)) = true ∧
    rows σ1.F 7 = [[sv 107, sv 118]] ∧
    getK σ2 (sv 107) = [[longV]] ∧
    getK σ2 (sv 120) = [] ∧
    SetEq (evalQ qKeys (progS σ3.F [7]) (obsParams [])) [[sv 107], [sv 106]] ∧
    rows σ4.F 7 = [[sv 106, sv 119]] ∧
    isFail (invRes σ4 9 [sv 107]) = true := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · decide
  · decide
  · decide
  · have h : evalQ qKeys (progS σ3.F [7]) (obsParams []) = [[sv 107], [sv 106]] ∨
        evalQ qKeys (progS σ3.F [7]) (obsParams []) = [[sv 106], [sv 107]] := by decide
    rcases h with h | h <;> rw [h] <;> intro x <;> simp <;> exact Or.comm

end Quintessence.C43.P2.KMapRun
