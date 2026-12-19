import Quintessence.Checker.Template
import Quintessence.Bench.I6A4Defs

/-!
# A0–A6 checker (2/4): V4-I6 (Tethered Overlay Map) as a `Template6`

Definitions only. The specification is the S-level model `Validation/V4/I6/Overlay.lean`
(`Overlay.step`, `Overlay.read`, `orphansDef`), with the template's orphan index stripped from the
S-state (`strip`): the index is the template's business and is checked through the `orphans`
observer, whose S-level answer is the definitional `orphansDef`.

The template (`validation/results/round4/V4-I6.md` §2) is written as Core6 programs [Eng]:
* heads (V_K): `11 Bv(k, v)`, `12 Bval(k, x)`, `13 Ov(k, kind, x, t)`, `14 Orph(k)`, `15 Down(part)`
  (the heads `1..5` of `Queries.lean`, shifted past the genesis Idents `0..6`);
* programs `21..30`: `B.put`, `B.delete`, `O.override`, `O.hide`, `O.retether`, `O.release`, and the
  four availability toggles, each a `Code` with guards (labels `NF`, `TM`, `NO`), `Dl`/`In`
  queries, no mints, no outputs;
* the observer `read(k)` is the template's `readQ` (`Queries.lean`) with heads shifted
  (`Query6.ren hm`), decoded by `Bench/I6A4Defs.decRead`; the observer `orphans()` reads `Orph`;
* `σ₀`: the five heads registered (frozen, owner `pK = 100`), the ten programs installed, every
  head sealed to exactly the programs that write it. (`A0.lean` produces this state by a script.)
* `alpha`: parses the rows of heads 11, 12, 13, 15 into an S-state (`none` on a malformed or
  duplicated row).
Arguments: key `k ↦ Int (k+1)`, value `v ↦ Str [v]`, expect `e ↦ Int e`.
-/

namespace Quintessence.Checker.I6

open Quintessence.C43 (Val Srt Str Mode)
open Quintessence.C5 (AVal ASrt Code Fact State rows)
open Quintessence.C6
open Quintessence.Validation.V4.I6 (St Op R Rd read orphansDef ops)
open Quintessence.Bench.I6A4 (key vstr decRead)

/-! ## The specification -/

def strip {K : Nat} (s : St K) : St K := { s with idx := [] }

inductive Ob where
  | read (k : Nat)
  | orphans
  deriving DecidableEq, Repr

inductive Ans where
  | rd (r : Rd)
  | ks (l : List Nat)
  deriving DecidableEq, Repr

def sstep {K : Nat} (s : St K) (o : Op) : List (SRes (St K) Unit R) :=
  let x := Quintessence.Validation.V4.I6.step s o
  if x.1 = .ok then [.ok (strip x.2) ()] else [.fail x.1]

def sobs {K : Nat} (s : St K) : Ob → Ans
  | .read k => .rd (read s k)
  | .orphans => .ks (orphansDef s)

def sys (K : Nat) : TSys where
  St := St K
  Op := Op
  Ob := Ob
  Ret := Unit
  Ans := Ans
  Lab := R
  decSt := inferInstance
  decRet := inferInstance
  decAns := inferInstance
  step := sstep
  obs := sobs
  ents := fun _ => []
  init := St.init K

/-! ## Heads, formulas, queries, programs -/

def hB : Nat := 11
def hV : Nat := 12
def hO : Nat := 13
def hI : Nat := 14
def hD : Nat := 15
def heads : List Nat := [hB, hV, hO, hI, hD]

/-- The shift of `Queries.lean`'s heads `1..5` to `11..15`. -/
def hm (i : Nat) : Nat := if 1 ≤ i ∧ i ≤ 5 then i + 10 else i

def I (n : Int) : Term6 := .const (.int n)
def V (n : Nat) : Term6 := .var n
def Kt : Term6 := .arg 0
def Es : Term6 := .const (.str [])
def tt : Formula6 := .eq (I 0) (I 0)

def ovAnyH : Formula6 := .ex 5 .int (.ex 6 .str (.ex 7 .int (.rel (.pre hO) [Kt, V 5, V 6, V 7])))
def bvalAnyH : Formula6 := .ex 9 .str (.rel (.pre hV) [Kt, V 9])
/-- `bv(k) = t`: a `Bv` fact, or none and `t = 0`. -/
def bvIsH (t : Term6) : Formula6 :=
  .disj (.rel (.pre hB) [Kt, t]) (.conj (.eq t (I 0)) (.neg (.ex 8 .int (.rel (.pre hB) [Kt, V 8]))))

def qBvDel : Query6 := ⟨[(1, .int)], [Kt, V 1], .rel (.pre hB) [Kt, V 1]⟩
def qBvInc : Query6 := ⟨[(1, .int)], [Kt, .add (V 1) (I 1)], bvIsH (V 1)⟩
def qBvalDel : Query6 := ⟨[(1, .str)], [Kt, V 1], .rel (.pre hV) [Kt, V 1]⟩
def qBvalSet : Query6 := ⟨[], [Kt, .arg 1], tt⟩
def qOrphIns : Query6 := ⟨[], [Kt], ovAnyH⟩
def qOrphDel : Query6 := ⟨[], [Kt], .rel (.pre hI) [Kt]⟩
def qOvDel : Query6 :=
  ⟨[(1, .int), (2, .str), (3, .int)], [Kt, V 1, V 2, V 3], .rel (.pre hO) [Kt, V 1, V 2, V 3]⟩
def qOvVal : Query6 := ⟨[], [Kt, I 0, .arg 1, .arg 2], tt⟩
def qOvTomb : Query6 := ⟨[], [Kt, I 1, Es, .arg 1], tt⟩
def qOvRet : Query6 :=
  ⟨[(1, .int), (2, .str)], [Kt, V 1, V 2, .arg 1], .ex 3 .int (.rel (.pre hO) [Kt, V 1, V 2, V 3])⟩
def qDown (n : Int) : Query6 := ⟨[], [I n], tt⟩

def lNF : Str := [78, 70]
def lTM : Str := [84, 77]
def lNO : Str := [78, 79]

def mk (asig : List ASrt) (G : List (Str × Formula6)) (Dl In : List (Nat × Query6)) :
    Code Formula6 Query6 :=
  ⟨asig, heads, heads, [], (0, 0, 0), G, [], Dl, In, []⟩

def aI : ASrt := .atom .int
def aS : ASrt := .atom .str

def cBput : Code Formula6 Query6 :=
  mk [aI, aS] [] [(hB, qBvDel), (hV, qBvalDel)] [(hB, qBvInc), (hV, qBvalSet), (hI, qOrphIns)]
def cBdel : Code Formula6 Query6 :=
  mk [aI] [(lNF, bvalAnyH)] [(hB, qBvDel), (hV, qBvalDel)] [(hB, qBvInc), (hI, qOrphIns)]
def cOverride : Code Formula6 Query6 :=
  mk [aI, aS, aI] [(lTM, bvIsH (.arg 2))] [(hO, qOvDel), (hI, qOrphDel)] [(hO, qOvVal)]
def cHide : Code Formula6 Query6 :=
  mk [aI, aI] [(lTM, bvIsH (.arg 1))] [(hO, qOvDel), (hI, qOrphDel)] [(hO, qOvTomb)]
def cRetether : Code Formula6 Query6 :=
  mk [aI, aI] [(lNO, ovAnyH), (lTM, bvIsH (.arg 1))] [(hO, qOvDel), (hI, qOrphDel)] [(hO, qOvRet)]
def cRelease : Code Formula6 Query6 :=
  mk [aI] [(lNO, ovAnyH)] [(hO, qOvDel), (hI, qOrphDel)] []
def cDown (n : Int) : Code Formula6 Query6 := mk [] [] [] [(hD, qDown n)]
def cUp (n : Int) : Code Formula6 Query6 := mk [] [] [(hD, qDown n)] []

/-- Program Idents. -/
def tauOp : Op → Nat
  | .bput .. => 21 | .bdel .. => 22 | .override .. => 23 | .hide .. => 24 | .retether .. => 25
  | .release .. => 26 | .downB => 27 | .upB => 28 | .downO => 29 | .upO => 30

def inpOp : Op → List AVal
  | .bput k v => [.atom (key k), .atom (vstr v)]
  | .bdel k => [.atom (key k)]
  | .override k v e => [.atom (key k), .atom (vstr v), .atom (.int e)]
  | .hide k e => [.atom (key k), .atom (.int e)]
  | .retether k e => [.atom (key k), .atom (.int e)]
  | .release k => [.atom (key k)]
  | _ => []

def pK : Nat := 100

/-- The program table: `(Ident, code, heads it writes)`. -/
def progs : List (Nat × Code Formula6 Query6 × List Nat) :=
  [(21, cBput, [hB, hV, hI]), (22, cBdel, [hB, hV, hI]), (23, cOverride, [hO, hI]),
   (24, cHide, [hO, hI]), (25, cRetether, [hO, hI]), (26, cRelease, [hO, hI]),
   (27, cDown 0, [hD]), (28, cUp 0, [hD]), (29, cDown 1, [hD]), (30, cUp 1, [hD])]

def headSorts : List (Nat × List Srt) :=
  [(hB, [.int, .int]), (hV, [.int, .str]), (hO, [.int, .int, .str, .int]), (hI, [.int]), (hD, [.int])]

/-- The installed state (`A0.lean` produces the same fact set by a script). -/
def σ₀ : State Formula6 Query6 :=
  ⟨headSorts.map (fun e => Fact.rel e.1 pK .frozen e.2) ++
    progs.map (fun e => Fact.op e.1 pK e.2.1) ++
    progs.flatMap (fun e => e.2.2.map (fun h => Fact.seal h e.1)),
   Quintessence.C43.genesisIds ++ heads ++ progs.map Prod.fst⟩

/-! ## Labels, decoders, abstraction -/

def labOf : R → Str
  | .notFound => lNF
  | .tetherMismatch _ => lTM
  | .noOverlay => lNO
  | .ok => []

def keyOf (K : Nat) : Val → Option Nat
  | .int z => if 1 ≤ z ∧ z ≤ K then some (z.toNat - 1) else none
  | _ => none

def pBv (K : Nat) : List Val → Option (Nat × Nat)
  | [k, .int v] => do let k ← keyOf K k; if 1 ≤ v then some (k, v.toNat) else none
  | _ => none

def pBval (K : Nat) : List Val → Option (Nat × Nat)
  | [k, .str [b]] => do let k ← keyOf K k; some (k, b.toNat)
  | _ => none

def pOv (K : Nat) : List Val → Option (Nat × (Option Nat × Nat))
  | [k, .int 0, .str [b], .int t] => do let k ← keyOf K k; if 0 ≤ t then some (k, (some b.toNat, t.toNat)) else none
  | [k, .int 1, .str [], .int t] => do let k ← keyOf K k; if 0 ≤ t then some (k, (none, t.toNat)) else none
  | _ => none

def pDown : List Val → Option Nat
  | [.int 0] => some 0
  | [.int 1] => some 1
  | _ => none

def look {β} (l : List (Nat × β)) (k : Nat) : Option β := (l.find? (fun e => e.1 = k)).map Prod.snd

/-- α: the S-state represented by the rows of `Bv`, `Bval`, `Ov`, `Down` (`none` if a row is
malformed or a key has two rows in one head). -/
def alpha (K : Nat) (σ : State Formula6 Query6) : Option (St K) := do
  let bv ← (rows σ.F hB).mapM (pBv K)
  let bval ← (rows σ.F hV).mapM (pBval K)
  let ov ← (rows σ.F hO).mapM (pOv K)
  let dn ← (rows σ.F hD).mapM pDown
  if (bv.map Prod.fst).Nodup ∧ (bval.map Prod.fst).Nodup ∧ (ov.map Prod.fst).Nodup ∧ dn.Nodup then
    some ⟨(List.range K).map (fun k => (look bv k).getD 0), (List.range K).map (look bval),
      (List.range K).map (look ov), decide (0 ∉ dn), decide (1 ∉ dn), []⟩
  else none

def readQh : Query6 := Query6.ren hm Quintessence.Validation.V4.I6.Queries.readQ
def orphQh : Query6 := ⟨[(0, .int)], [V 0], .rel (.pre hI) [V 0]⟩

def decQ (K : Nat) : Ob → List (List Val) → Option Ans
  | .read _, rs => (decRead rs).map .rd
  | .orphans, rs =>
    if rs.Nodup ∧ rs.all (fun r => (List.range K).any (fun k => decide (r = [key k]))) then
      some (.ks ((List.range K).filter (fun k => rs.contains [key k])))
    else none

/-- **The V4-I6 template.** -/
def tmpl (K : Nat) : Template6 (sys K) where
  σ₀ := σ₀
  p := pK
  VK := heads
  tau := tauOp
  inp := inpOp
  WK := fun _ _ => []
  zf := fun _ _ _ => 0
  qry := fun q => match q with | .read _ => readQh | .orphans => orphQh
  inpQ := fun q => match q with | .read k => [.atom (key k)] | .orphans => []
  decQ := decQ K
  decO := fun _ outs => if outs = [] then some () else none
  lam := fun _ ℓ r => decide (r = .fail (labOf ℓ))
  alpha := alpha K
  dom := fun s => ops s
  obsDom := fun _ => (List.range K).map Ob.read ++ [.orphans]

end Quintessence.Checker.I6
