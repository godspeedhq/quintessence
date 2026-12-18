import Quintessence.C5.L5

/-!
# Regression R2-P-A5 on C-5.6: the core computes RFC 6962 node hashes (witnessed right spine)

Status: kernel evaluation (`decide +kernel`) of `Quintessence.C5.eval` / `evalQ` (C5 model;
C-5.6 §1.0F) on a hand-written `V_K` content. Nothing is installed or invoked. It does not
check A0–A5, and it is not a cost result.

On C-4.12 no L₀ term built a byte string (`PA5.Log.evalT_str`, MC on L0E), so `MTH` could not
be computed or checked. On C-5.6, `++` and `H` are Β₅ terms. `append(d)` takes the new right
spine as a witness `WIT_1(a, b, h)` (L-105: iteration only through witnesses), and one guard
checks every witnessed node locally:
- leaf `(n, n+1)`: `h = H(0x00 ++ d)`;
- internal `(a, b)`: `b − a > 1`, the split `m = a + k` with `k` the largest stored power of two
  below `b − a` (`Pow2` table, maintained by `append`), and `h = H(0x01 ++ h_l ++ h_r)` with the
  children read from stored `Node` facts or the witness;
- the root `(0, n+1)` is witnessed, and the witness is functional on `(a, b)`.

`H` is a **toy stand-in** `Hm` (a polynomial fold, 32 bytes), not `H_dep` (FA-H-impl). The
reference `mth` below is RFC 6962 §2.1's recursion over the same `Hm`.
Heads: `80 = Node(a, b, h)`, `81 = Pow2(k)`, `82 = NXT(n)`.
-/

set_option maxRecDepth 100000

namespace Quintessence.Validation.RegC5.R2.PA5

open Quintessence.C43 (Val Srt Str Ref Struct)
open Quintessence.C5

def Hm (s : Str) : Str :=
  let n := s.foldl (fun acc b => (acc * 257 + b.toNat + 1) % 1000000007) 7
  (List.range 32).map (fun i => UInt8.ofNat (n / 256 ^ (i % 4) % 256 + i))

/-- RFC 6962 §2.1 `MTH` over `Hm` (fuel-bounded split search; enough for small `n`). -/
def lpow (n : Nat) : Nat := if n ≤ 2 then 1 else if n ≤ 4 then 2 else if n ≤ 8 then 4 else 8

def mth : Nat → List Str → Str
  | 0, _ => Hm []
  | _ + 1, [] => Hm []
  | _ + 1, [d] => Hm (0 :: d)
  | f + 1, ds =>
    let k := lpow ds.length
    Hm (1 :: (mth f (ds.take k) ++ mth f (ds.drop k)))

def d0 : Str := [65]
def d1 : Str := [66]
def d2 : Str := [67]

def h0 : Str := Hm (0 :: d0)
def h1 : Str := Hm (0 :: d1)
def h01 : Str := Hm (1 :: (h0 ++ h1))
def h2 : Str := Hm (0 :: d2)
def h012 : Str := Hm (1 :: (h01 ++ h2))

/-- The log `[d0, d1]` with its three nodes. -/
def S : Struct
  | .pre 80 => [[.int 0, .int 1, .str h0], [.int 1, .int 2, .str h1], [.int 0, .int 2, .str h01]]
  | .pre 81 => [[.int 1], [.int 2]]
  | .pre 82 => [[.int 2]]
  | _ => []

def c (z : Int) : Term := .const (.int z)
def cs (s : Str) : Term := .const (.str s)
def v (n : Nat) : Term := .var n

/-- `append(d)` with arg `$0 = d` and witness rows `(a, b, h)`. -/
def app (d : Str) (w : List (Int × Int × Str)) : Params :=
  ⟨[.atom (.str d)], w.map (fun (a, b, h) => (1, [.int a, .int b, .str h])), [], .prin 0, none⟩

/-- A child hash: stored or witnessed. -/
def child (a b h : Term) : Formula := .disj (.rel (.pre 80) [a, b, h]) (.wit 1 [a, b, h])

/-- `split(a, b, m)`: `m = a + k`, `k` the largest stored power of two `< b − a`. `k = 9, k′ = 10`. -/
def split (a b m : Term) : Formula :=
  .ex 9 .int (.conj (.rel (.pre 81) [v 9]) (.conj (.eq m (.add a (v 9))) (.conj (.lt (v 9) (.sub b a))
    (.neg (.ex 10 .int (.conj (.rel (.pre 81) [v 10]) (.conj (.lt (v 9) (v 10)) (.lt (v 10) (.sub b a)))))))))

/-- A witnessed node is correct. `a = 1, b = 2, h = 3, m = 4, hl = 5, hr = 6`. -/
def nodeOK : Formula :=
  .disj
    (.conj (.eq (.sub (v 2) (v 1)) (c 1))
      (.conj (.rel (.pre 82) [v 1]) (.eq (v 3) (.hash (.cat (cs [0]) (.arg 0))))))
    (.conj (.lt (c 1) (.sub (v 2) (v 1)))
      (.ex 4 .int (.conj (split (v 1) (v 2) (v 4))
        (.ex 5 .str (.ex 6 .str (.conj (child (v 1) (v 4) (v 5)) (.conj (child (v 4) (v 2) (v 6))
          (.eq (v 3) (.hash (.cat (cs [1]) (.cat (v 5) (v 6))))))))))))

def guard : Formula :=
  .conj
    (.neg (.ex 1 .int (.ex 2 .int (.ex 3 .str (.conj (.wit 1 [v 1, v 2, v 3]) (.neg nodeOK))))))
    (.conj
      -- the root `(0, n+1)` is witnessed
      (.ex 7 .int (.conj (.rel (.pre 82) [v 7]) (.ex 3 .str (.wit 1 [c 0, .add (v 7) (c 1), v 3]))))
      -- functional on `(a, b)`
      (.neg (.ex 1 .int (.ex 2 .int (.ex 3 .str (.ex 8 .str
        (.conj (.wit 1 [v 1, v 2, v 3]) (.conj (.wit 1 [v 1, v 2, v 8]) (.neg (.eq (v 3) (v 8)))))))))))

/-- `head()` after the append: the root over the witnessed rows (the post-state's `Node`). -/
def headQ : Query :=
  ⟨[(3, .str)], [v 3], .ex 7 .int (.conj (.rel (.pre 82) [v 7]) (.wit 1 [c 0, .add (v 7) (c 1), v 3]))⟩

def honest : List (Int × Int × Str) := [(2, 3, h2), (0, 3, h012)]

theorem ref_root : mth 4 [d0, d1, d2] = h012 := by decide +kernel
theorem ref_root2 : mth 4 [d0, d1] = h01 := by decide +kernel

theorem accept_honest : eval Hm guard S (app d2 honest) = true := by decide +kernel
/-- A root computed from the wrong leaf is rejected. -/
theorem reject_wrong_leaf : eval Hm guard S (app d1 honest) = false := by decide +kernel
/-- A forged root string is rejected. -/
theorem reject_forged_root : eval Hm guard S (app d2 [(2, 3, h2), (0, 3, h01)]) = false := by
  decide +kernel
/-- A wrong split (`(0,3)` from `(0,1)` and `(1,3)`) is rejected, even with consistent hashes. -/
theorem reject_wrong_split :
    eval Hm guard S (app d2 [(2, 3, h2), (1, 3, Hm (1 :: (h1 ++ h2))),
      (0, 3, Hm (1 :: (h0 ++ Hm (1 :: (h1 ++ h2)))))]) = false := by decide +kernel
/-- A missing root is rejected. -/
theorem reject_no_root : eval Hm guard S (app d2 [(2, 3, h2)]) = false := by decide +kernel
/-- The published root is RFC 6962's `MTH` of the three leaves. -/
theorem head_is_mth : evalQ Hm headQ S (app d2 honest) = [[.str (mth 4 [d0, d1, d2])]] := by
  decide +kernel

#print axioms ref_root
#print axioms accept_honest
#print axioms reject_wrong_leaf
#print axioms reject_forged_root
#print axioms reject_wrong_split
#print axioms reject_no_root
#print axioms head_is_mth

end Quintessence.Validation.RegC5.R2.PA5
