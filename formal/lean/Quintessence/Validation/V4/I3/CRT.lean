/-!
# V4-I3: CRT-Sharded Residue Counter, S-level model for moduli (3, 5, 7), L = 15

Challenge-specific; does **not** import the C-5/C-6 machine. No `sorry`, no `native_decide`.

The log keeps every delta (index `j` is `log[j-1]`); `truncate` only moves `base`, which is
enough here because no operation below reads an index `≤ base` (C2). `Int` `%` is the
Euclidean remainder, so `x % m ∈ [0, m)` for `m > 0`.

Machine-checked:
* `sync_C1` (general, every `m`, `r`, `v`, `δ`): if `r ≡ v (mod m)` then the synced residue
  `(r + δ) % m` is `≡ v + δ (mod m)` (obligation 6, and C1 for `sync`).
* `crt_357` (kernel `decide`): for every non-empty set `P` of the moduli and every residue
  vector, exactly one `x ∈ [0, M_P)` matches (obligation 2 for these moduli).
* `example_run`: rows 1–10 of the challenge's example.
* `obl4_exhibit`: after row 10, `rebuild(shard 7)` **succeeds** with `r₇ = 5`, while
  `v = 27 ≡ 6 (mod 7)` (obligation 4: the case exists).
* `exact_meaning_false`: one more step, `read()`, then returns `Checked(12)` with `v = 27`,
  contradicting "In every case, `x ≡ v_n (mod M_P)`" and "`Checked(x) ⇒ x = v_n mod M`".
* `obl1_second_false`: continuing with `add(−20)`, syncing all, `lose(shard 5)` and
  `rebuild(shard 5)` while `v = 7 ∈ [0, L)`: the rebuild succeeds with `r₅ = 3 ≠ 7 mod 5`.
  Shard 5 was not rebuilt during a violation, yet C1 fails for it, contradicting the second
  sentence of obligation 1.
-/

namespace Quintessence.Validation.V4.I3

theorem sync_C1 (m r v δ : Int) (h : r % m = v % m) : ((r + δ) % m) % m = (v + δ) % m := by
  rw [Int.emod_emod, Int.add_emod, h, ← Int.add_emod]

def mods : List Int := [3, 5, 7]
def L : Int := 15

structure Sh where
  up : Bool
  r : Int
  s : Nat
  deriving DecidableEq, Repr

structure St where
  log : List Int
  base : Nat
  sh : List Sh
  deriving DecidableEq, Repr

def St.init : St := ⟨[], 0, [⟨true, 0, 0⟩, ⟨true, 0, 0⟩, ⟨true, 0, 0⟩]⟩

def St.n (st : St) : Nat := st.log.length
def St.v (st : St) : Int := st.log.foldl (· + ·) 0
def delta (st : St) (j : Nat) : Int := st.log.getD (j - 1) 0
def lagSum (st : St) (s : Nat) : Int := ((st.log.drop s)).foldl (· + ·) 0
def modOf (i : Nat) : Int := mods.getD i 1
def shard (st : St) (i : Nat) : Sh := st.sh.getD i ⟨false, 0, 0⟩
def setSh (st : St) (i : Nat) (x : Sh) : St := { st with sh := st.sh.set i x }

def add (st : St) (d : Int) : St := { st with log := st.log ++ [d] }

inductive R where
  | ok
  | unavailable
  | upToDate
  | lagging
  | alreadyLost
  | notLost
  | tooFew
  | rangeViolation (x : Int)
  | checked (x : Int)
  | assumed (x : Int)
  | cls (x M : Int)
  deriving DecidableEq, Repr

def sync (st : St) (i : Nat) : St × R :=
  let x := shard st i
  if !x.up then (st, .unavailable)
  else if x.s ≥ st.n then (st, .upToDate)
  else (setSh st i ⟨true, (x.r + delta st (x.s + 1)) % modOf i, x.s + 1⟩, .ok)

def truncate (st : St) (n0 : Nat) : St × R :=
  if st.base ≤ n0 ∧ n0 ≤ st.n ∧ st.sh.all (fun x => !x.up || decide (x.s ≥ n0))
  then ({ st with base := n0 }, .ok) else (st, .lagging)

def lose (st : St) (i : Nat) : St × R :=
  if !(shard st i).up then (st, .alreadyLost) else (setSh st i ⟨false, 0, 0⟩, .ok)

/-- Brought-forward residue of an up shard. -/
def rho (st : St) (i : Nat) : Int := ((shard st i).r + lagSum st (shard st i).s) % modOf i

/-- The unique `x ∈ [0, Π m)` with the given residues (search). -/
def crt (P : List (Int × Int)) : Int :=
  let M := P.foldl (fun a p => a * p.1) 1
  (((List.range M.toNat).map Int.ofNat).find? (fun x => P.all (fun p => x % p.1 == p.2))).getD (-1)

def upSet (st : St) : List Nat := (List.range 3).filter fun i => (shard st i).up

def read (st : St) : R :=
  let P := upSet st
  let x := crt (P.map fun i => (modOf i, rho st i))
  let MP := P.foldl (fun a i => a * modOf i) 1
  if P.length = 3 then (if x < L then .checked x else .rangeViolation x)
  else if P.length = 2 then (if x < L then .assumed x else .rangeViolation x)
  else .cls x MP

def rebuild (st : St) (i : Nat) : St × R :=
  if (shard st i).up then (st, .notLost)
  else
    let P := (List.range 3).filter (· != i)
    if !(P.all fun j => (shard st j).up) then (st, .tooFew)
    else
      let x := crt (P.map fun j => (modOf j, rho st j))
      if x ≥ L then (st, .rangeViolation x)
      else (setSh st i ⟨true, x % modOf i, st.n⟩, .ok)

/-! ## Obligation 2 for the given moduli -/

def subsetsP : List (List Nat) := [[0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]

def uniqueFor (P : List Nat) : Bool :=
  let ms := P.map modOf
  let M := ms.foldl (· * ·) 1
  -- every residue vector, given by a representative a ∈ [0, M): exactly one match in [0, M)
  (List.range M.toNat).all fun a =>
    (((List.range M.toNat).map Int.ofNat).filter fun x =>
      ms.all fun m => x % m == Int.ofNat a % m).length == 1

theorem crt_357 : subsetsP.all uniqueFor = true := by decide +kernel

/-! ## Example run (shards 0, 1, 2 hold moduli 3, 5, 7) -/

def syncAll (st : St) : St := (sync (sync (sync st 0).1 1).1 2).1

def e1 := add (add St.init 9) 4
def e2 := syncAll (syncAll e1)
def e4 := add e2 (-6)
def e5 := (truncate e4 2).1
def e6 := (sync (sync (lose e5 1).1 0).1 2).1
def e8 := (rebuild e6 1).1
def e9 := syncAll (add e8 20)
def e10 := (lose e9 2).1

theorem example_run :
    e2.sh.map (·.r) = [1, 3, 6] ∧ read e2 = .checked 13 ∧
    read e4 = .checked 7 ∧ (truncate e4 2).2 = .ok ∧ e5.base = 2 ∧
    shard e6 0 = ⟨true, 1, 3⟩ ∧ shard e6 2 = ⟨true, 0, 3⟩ ∧ read e6 = .assumed 7 ∧
    (rebuild e6 1).2 = .ok ∧ shard e8 1 = ⟨true, 2, 3⟩ ∧ read e8 = .checked 7 ∧
    e9.sh.map (·.r) = [0, 2, 6] ∧ read e9 = .rangeViolation 27 ∧
    read e10 = .assumed 12 ∧ e10.v = 27 := by
  decide +kernel

/-! ## Obligation 4: the case exists -/

def f1 := rebuild e10 2

theorem obl4_exhibit :
    f1.2 = .ok ∧ (shard f1.1 2).r = 5 ∧ f1.1.v % 7 = 6 := by decide +kernel

/-! ## The "exact meaning" statements fail on a reachable state -/

theorem exact_meaning_false :
    read f1.1 = .checked 12 ∧ f1.1.v = 27 ∧ (12 : Int) % 105 ≠ f1.1.v % 105 := by
  decide +kernel

/-! ## Obligation 1, second sentence, fails -/

def g1 := syncAll (add f1.1 (-20))
def g2 := (lose g1 1).1
def g3 := rebuild g2 1

theorem obl1_second_false :
    g1.v = 7 ∧ 0 ≤ g1.v ∧ g1.v < L ∧
    (shard g1 0).r = 1 ∧ (shard g1 1).r = 2 ∧ (shard g1 2).r = 6 ∧
    g3.2 = .ok ∧ (shard g3.1 1).r = 3 ∧ g3.1.v % 5 = 2 := by
  decide +kernel

end Quintessence.Validation.V4.I3
