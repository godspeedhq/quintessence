import Quintessence.C5.L5

/-!
# Regression R2-P-A1 on C-5.6: content-derived ids `H(enc(Tree))` and the collision-explicit guard

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.eval` / `evalQ` (C5 model;
C-5.6 §1.0F) on hand-written states. Nothing is installed or invoked. It does not check A0–A5,
and it is not a cost result.

On C-4.12, P-A1 failed on L-70 (`put(Tree(entries))` takes a map of any size) and on L-12
(no hash, so ids were store-local Idents and a re-put after `gc` got a new id). On C-5.6 the
entries are a `Map(Str; Str, Str)` argument (name ↦ kind, child id), passed as `ARG_0`, and
the id is the output term `H(tag ++ y)` with `[y := CAT_{n,k,c; n}[ser n ++ ser k ++ ser c : ARG_0(n,k,c)]]`
(C-5.6 §4, P-A1 row).

`H` here is a **toy stand-in** `Ht` (length byte, then the input, padded or truncated to 32
bytes). It is admissible in FS-1.3's length sense (32 bytes), injective on inputs shorter than
32 bytes, and collides on longer inputs that share their first 31 bytes and their length mod 256.
It is not `H_dep` (FA-H-impl; C-5.6 L-108). Head `60 = Obj(id, enc)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.R2.PA1

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def Ht (s : Str) : Str := ((UInt8.ofNat s.length) :: s ++ List.replicate 32 0).take 32

def cs (s : Str) : Term := .const (.str s)
def v (n : Nat) : Term := .var n
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))

def tagT : Str := [84]      -- "T", the tree kind tag
def na : Str := [97]        -- "a"
def nb : Str := [98]        -- "b"
def kb : Str := [98]        -- kind "b" (blob)
def x1 : Str := [120]       -- child id "x"
def y1 : Str := [121]       -- child id "y"
def sab : Str := [97, 98]   -- "ab"
def sbc : Str := [98, 99]   -- "bc"
def sc : Str := [99]        -- "c"

/-- `[y := CAT_{n,k,c; n}[ser n ++ ser k ++ ser c : ARG_0(n,k,c)]] ψ`. -/
def encLet (ψ : Formula) : Formula :=
  .letCat 20 [(1, .str), (2, .str), (3, .str)] (v 1)
    (.cat (.ser (v 1)) (.cat (.ser (v 2)) (.ser (v 3)))) (.argRel 0 [v 1, v 2, v 3]) ψ

def encT : Term := .cat (cs tagT) (v 20)

/-- `put(Tree)`'s output: the id `H(T ++ y)`. -/
def idQ : Query := ⟨[], [.hash encT], encLet tt⟩

/-- The same with plain concatenation instead of `ser` (to show why `ser` is needed). -/
def rawQ : Query :=
  ⟨[], [.hash (.cat (cs tagT) (v 20))],
   .letCat 20 [(1, .str), (2, .str), (3, .str)] (v 1) (.cat (v 1) (.cat (v 2) (v 3)))
     (.argRel 0 [v 1, v 2, v 3]) tt⟩

/-- Collision-explicit guard (C-5.6 §4): no stored object has this id with another encoding. -/
def noCollision : Formula :=
  encLet (.neg (.ex 4 .str (.conj (.rel (.pre 60) [.hash encT, v 4]) (.neg (.eq (v 4) encT)))))

def tree (es : List (Str × Str × Str)) : Params :=
  ⟨[.rel (es.map fun (n, k, ch) => [.str n, .str k, .str ch])], [], [], .prin 0, none⟩

def S0 : Struct := fun _ => []

/-! ### Ids are functions of content -/

/-- The map's listing order does not matter (CAT is a function of the set; Fix 52). -/
theorem id_order :
    evalQ Ht idQ S0 (tree [(na, kb, x1), (nb, kb, y1)]) =
    evalQ Ht idQ S0 (tree [(nb, kb, y1), (na, kb, x1)]) := by decide +kernel

/-- The id does not read the state: the same before a `put` and after a `gc` removed the object
(on C-4.12, `Refs.reput_new_id` gave a new Ident here). -/
def Sstored : Struct
  | .pre 60 => [[.str (Ht ([84, 1, 97, 1, 98, 1, 120])), .str [84, 1, 97, 1, 98, 1, 120]]]
  | _ => []

theorem id_state_indep :
    evalQ Ht idQ S0 (tree [(na, kb, x1)]) = evalQ Ht idQ Sstored (tree [(na, kb, x1)]) := by
  decide +kernel

/-- The encoding of `{a ↦ (b, x)}` is `T · ser a · ser b · ser x`. -/
theorem enc_one :
    evalQ Ht ⟨[], [encT], encLet tt⟩ S0 (tree [(na, kb, x1)]) =
      [[.str [84, 1, 97, 1, 98, 1, 120]]] := by decide +kernel

/-- `ser` separates `{a ↦ (b, bc)}` from `{ab ↦ (b, c)}`; plain `++` does not. -/
theorem ser_needed :
    evalQ Ht idQ S0 (tree [(na, kb, sbc)]) ≠ evalQ Ht idQ S0 (tree [(sab, kb, sc)]) ∧
    evalQ Ht rawQ S0 (tree [(na, kb, sbc)]) = evalQ Ht rawQ S0 (tree [(sab, kb, sc)]) := by
  decide +kernel

/-! ### Collision-explicit `put`: a real collision of the toy `Ht` -/

def long1 : Str := List.replicate 30 120 ++ [49]   -- "xx…x1"
def long2 : Str := List.replicate 30 120 ++ [50]   -- "xx…x2"
def enc3 : Str := [84, 1, 97, 1, 98, 31] ++ long1
def enc4 : Str := [84, 1, 97, 1, 98, 31] ++ long2

def Scol : Struct
  | .pre 60 => [[.str (Ht enc3), .str enc3]]
  | _ => []

/-- `Ht` collides on the two encodings (they share 31 leading bytes and their length). -/
theorem collide : Ht enc3 = Ht enc4 ∧ enc3 ≠ enc4 := by decide +kernel
/-- Re-putting the stored tree passes the guard (no change; same id). -/
theorem reput_ok : eval Ht noCollision Scol (tree [(na, kb, long1)]) = true := by decide +kernel
/-- Putting the colliding tree fails the guard: S's `collision` outcome, never a silent merge. -/
theorem collision_detected : eval Ht noCollision Scol (tree [(na, kb, long2)]) = false := by
  decide +kernel
/-- A fresh, non-colliding tree passes. -/
theorem fresh_ok : eval Ht noCollision Scol (tree [(na, kb, x1)]) = true := by decide +kernel

#print axioms id_order
#print axioms id_state_indep
#print axioms enc_one
#print axioms ser_needed
#print axioms collide
#print axioms reput_ok
#print axioms collision_detected
#print axioms fresh_ok

end Quintessence.Validation.RegC5.R2.PA1
