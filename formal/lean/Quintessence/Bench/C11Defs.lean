import Quintessence.C6.L6

/-!
# Bench B2: V4-C11 (rename/fsync), the post-crash durable-entry query, in L₆

Definitions only. The query is `crash(choice)`'s namespace part in `validation/results/round4/V4-C11.md`
§2: "The durable entry of name `n` in `d` after the prefix is the value of the **last** pending op
on `n` with index `≤ j_d`, if any, else `DEnt(d, n, ·)`. 'Last' is
`PO(d, j, n, x) ∧ j ≤ j_d ∧ ¬∃j′ x′. PO(d, j′, n, x′) ∧ j < j′ ∧ j′ ≤ j_d`."

Heads (numbers arbitrary): `1 DEnt(d, n, i)`, `2 PO(d, j, n, x)`, `3 J(d, j_d)` (the crash
choice's prefix per directory, an argument relation of `crash` presented here as a head).
Encoding choice [Eng]: `PO`'s optional `new` column is an `Ident` column with the
distinguished constant `Ident 0` for "removed" (∅); `≤` is written `¬ (j_d < j)`.

`durQ` returns every `(d, n, i)` that is a durable entry after the crash:
* row 1: the last op on `n` with index `≤ j_d` sets `n` to `i ≠ ∅`;
* row 2: `DEnt(d, n, i)` and no op on `n` has index `≤ j_d`.
-/

namespace Quintessence.Bench.C11

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5 (Params)
open Quintessence.C6

def V (n : Nat) : Term6 := .var n
def NONE : Term6 := .const (.id 0)

def le (a b : Term6) : Formula6 := .neg (.lt b a)

/-- Output 0 `d`, 1 `n`, 2 `i`; bound 3 `j`, 4 `j_d`, 5 `j′`, 6 `x′`. -/
def durF : Formula6 :=
  .disj
    (.ex 3 .int (.ex 4 .int
      (.conj (.rel (.pre 3) [V 0, V 4])
      (.conj (.rel (.pre 2) [V 0, V 3, V 1, V 2])
      (.conj (.neg (.eq (V 2) NONE))
      (.conj (le (V 3) (V 4))
        (.neg (.ex 5 .int (.ex 6 .ident
          (.conj (.rel (.pre 2) [V 0, V 5, V 1, V 6]) (.conj (.lt (V 3) (V 5)) (le (V 5) (V 4)))))))))))))
    (.conj (.rel (.pre 1) [V 0, V 1, V 2])
      (.neg (.ex 4 .int (.ex 3 .int (.ex 6 .ident
        (.conj (.rel (.pre 3) [V 0, V 4]) (.conj (.rel (.pre 2) [V 0, V 3, V 1, V 6]) (le (V 3) (V 4)))))))))

def durQ : Query6 := ⟨[(0, .ident), (1, .str), (2, .ident)], [V 0, V 1, V 2], durF⟩

def P0 : Params := ⟨[], [], [], .prin 0, none⟩

def mkS (dent po j : List (List Val)) : Struct := fun r => match r with
  | .pre 1 => dent | .pre 2 => po | .pre 3 => j | _ => []

def d (n : Nat) : Val := .id n
def nm (c : Char) : Val := .str [c.toNat.toUInt8]
def z (n : Int) : Val := .int n
def none' : Val := .id 0

/-- Durable entries: dir 1 {a→10, b→11, c→12, d→13}, dir 2 {x→20, y→21, z→22, v→24}, dir 3 {q→30}. -/
def dent : List (List Val) :=
  [[d 1, nm 'a', d 10], [d 1, nm 'b', d 11], [d 1, nm 'c', d 12], [d 1, nm 'd', d 13],
   [d 2, nm 'x', d 20], [d 2, nm 'y', d 21], [d 2, nm 'z', d 22], [d 2, nm 'v', d 24],
   [d 3, nm 'q', d 30]]

/-- Pending ops. Dir 1: 0 create e→14; 1 rename a→b (two rows); 2 unlink c; 3 rename e→d (two
rows). Dir 2: 0 rename x→y (two rows); 1 create w→23; 2 unlink z. -/
def po : List (List Val) :=
  [[d 1, z 0, nm 'e', d 14], [d 1, z 1, nm 'a', none'], [d 1, z 1, nm 'b', d 10],
   [d 1, z 2, nm 'c', none'], [d 1, z 3, nm 'e', none'], [d 1, z 3, nm 'd', d 14],
   [d 2, z 0, nm 'x', none'], [d 2, z 0, nm 'y', d 20], [d 2, z 1, nm 'w', d 23],
   [d 2, z 2, nm 'z', none']]

/-- Choice A: dir 1 keeps ops `≤ 2`, dir 2 keeps op 0. 21 facts. -/
def jA : List (List Val) := [[d 1, z 2], [d 2, z 0]]
/-- Choice B: every op kept. 21 facts. -/
def jB : List (List Val) := [[d 1, z 3], [d 2, z 2]]
/-- Choice C: no op kept (`j_d = -1`). 21 facts. -/
def jC : List (List Val) := [[d 1, z (-1)], [d 2, z (-1)]]

def SA : Struct := mkS dent po jA
def SB : Struct := mkS dent po jB
def SC : Struct := mkS dent po jC

def nfacts : Nat := dent.length + po.length + jA.length

/-- Expected, from V4-C11's crash rule (by hand). -/
def expA : List (List Val) :=
  [[d 1, nm 'b', d 10], [d 1, nm 'd', d 13], [d 1, nm 'e', d 14],
   [d 2, nm 'y', d 20], [d 2, nm 'z', d 22], [d 2, nm 'v', d 24], [d 3, nm 'q', d 30]]
def expB : List (List Val) :=
  [[d 1, nm 'b', d 10], [d 1, nm 'd', d 14],
   [d 2, nm 'y', d 20], [d 2, nm 'w', d 23], [d 2, nm 'v', d 24], [d 3, nm 'q', d 30]]
def expC : List (List Val) := dent

def sameSet (a b : List (List Val)) : Bool := a.all b.contains && b.all a.contains

/-- Generated: `n` directories, each with 4 durable entries, a rename and a create pending,
and the choice keeping the rename only. `9n` facts. -/
def bigS (n : Nat) : Struct :=
  let ds := (List.range n).map (fun k => k + 1)
  mkS (ds.flatMap fun k => [[d k, nm 'a', d (100*k+1)], [d k, nm 'b', d (100*k+2)],
          [d k, nm 'c', d (100*k+3)], [d k, nm 'd', d (100*k+4)]])
      (ds.flatMap fun k => [[d k, z 0, nm 'a', none'], [d k, z 0, nm 'b', d (100*k+1)],
          [d k, z 1, nm 'e', d (100*k+5)]])
      (ds.flatMap fun k => [[d k, z 0]])

end Quintessence.Bench.C11
