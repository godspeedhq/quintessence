import Quintessence.C412.Cost
import Quintessence.C49.MachineL

/-!
# Stage D round 2, challenge A3 (offset log, retention, key compaction): fragment `K_log` on L0E

Status: **NOT CERTIFIED.** The watchdog check was **killed** (`lowfree`, peak 14 588 MB, 254 s)
before it finished; it had reported no error up to then. Lean work was then stopped (P-A3.md §6).
No `sorry`, `admit`, `axiom` or `native_decide`. Treat every theorem here as unverified.
Result file: `validation/results/round2/P-A3.md`. Not a theorem over all reachable states.

**Fragment only.** A3's `append(batch)` takes an unbounded list, which FS-13 cannot pass (L-70;
round-1 recurring limit 1). Encoded here: batches of exactly one (`append1`) and exactly two
(`append2`) records. The recorded outcome for A3 does not rest on this file.

Heads (frozen): `Nxt(n:Int)` 7 (next offset; absent = 0), `Sta(s:Int)` 8 (log start; absent = 0),
`Cpt(c:Int)` 9 (cleaner point; absent = 0), `Rec(o:Int, hk:Bool, k:Str, del:Bool, v:Str, τ:Int)` 10
(`hk = false` is a null key; `del = true` a tombstone), `Pos(g:Str, o:Int)` 11.
Programs: `append1` 12, `append2` 13, `truncate_before` 14, `compact` 15, `commit_pos` 16.
Delete retention `d = 10` (a template constant). Times `τ` and `now` are explicit `Int` arguments
(FS-13 has no ambient clock; interpretation choice P-A3 §1).
-/

namespace Quintessence.Validation.PA3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Quintessence.C43
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C412 (L0E)

def NXT : Nat := 5001
def STA : Nat := 5002
def CPT : Nat := 5003
def REC : Nat := 5004
def POS : Nat := 5005

def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def cI (z : Int) : Term := .const (.int z)
def cB (b : Bool) : Term := .const (.bool b)
def ar (i : Nat) : Term := .arg i
def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)
def cS (s : String) : Term := .const (sv s)

/-- `n` is the value of the counter head `h` (absent = 0); uses variable `m`. -/
def isV (h : Nat) (n : Term) (m : Nat) : Formula :=
  .disj (R h [n]) (.conj (.eq n (cI 0)) (.neg (.ex m .int (R h [v m]))))
def le (a b : Term) : Formula := .neg (.lt b a)

def lBadCp : Str := lbl "BadCleanerPoint"
def RETAIN : Int := 10

/-- one record tuple from arguments `i .. i+3` (hk, k, del, v) at offset `o`, time `$τ` -/
def recOut (o : Term) (i τ : Nat) : List Term := [o, ar i, ar (i+1), ar (i+2), ar (i+3), ar τ]

def codeAppend1 : Code Formula Query :=
  { Asig := [.bool, .str, .bool, .str, .int], W := [NXT, REC], Rd := [NXT, REC], Wsig := [],
    β := (0, 0, 0), G := [], N := [],
    Dl := [(NXT, ⟨[(0, .int)], [v 0], R NXT [v 0]⟩)],
    In := [(NXT, ⟨[(0, .int)], [.add (v 0) (cI 1)], isV NXT (v 0) 1⟩),
           (REC, ⟨[(0, .int)], recOut (v 0) 0 4, isV NXT (v 0) 1⟩)],
    Out := [⟨[(0, .int)], [.sub (v 0) (cI 1)], R NXT [v 0]⟩] }

/-- a batch of two records, atomically, at consecutive offsets `n, n+1`. `In` keys are distinct
(FS-5.2(5)), so both records come from one query; the offset is `n + j` with `j ∈ {0, 1}` (both
constants occur in the query, so they are in its local domain, R-DOM). -/
def codeAppend2 : Code Formula Query :=
  { Asig := [.bool, .str, .bool, .str, .bool, .str, .bool, .str, .int], W := [NXT, REC], Rd := [NXT, REC],
    Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(NXT, ⟨[(0, .int)], [v 0], R NXT [v 0]⟩)],
    In := [(NXT, ⟨[(0, .int)], [.add (v 0) (cI 2)], isV NXT (v 0) 1⟩),
           (REC, ⟨[(0, .int), (1, .int), (2, .bool), (3, .str), (4, .bool), (5, .str)],
              [.add (v 0) (v 1), v 2, v 3, v 4, v 5, ar 8],
              .conj (isV NXT (v 0) 6)
                (.disj (.conj (.eq (v 1) (cI 0)) (.conj (.eq (v 2) (ar 0)) (.conj (.eq (v 3) (ar 1))
                          (.conj (.eq (v 4) (ar 2)) (.eq (v 5) (ar 3))))))
                       (.conj (.eq (v 1) (cI 1)) (.conj (.eq (v 2) (ar 4)) (.conj (.eq (v 3) (ar 5))
                          (.conj (.eq (v 4) (ar 6)) (.eq (v 5) (ar 7)))))))⟩)],
    Out := [⟨[(0, .int)], [.sub (v 0) (cI 2)], R NXT [v 0]⟩, ⟨[(0, .int)], [.sub (v 0) (cI 1)], R NXT [v 0]⟩] }

/-- `x = max(start, min(o, next))` for `o = $0`; uses variables `y .. y+3` -/
def newStart (x : Term) (y : Nat) : Formula :=
  .ex y .int (.ex (y+1) .int (.ex (y+2) .int (.conj (isV STA (v y) (y+3)) (.conj (isV NXT (v (y+1)) (y+3))
    (.conj (.disj (.conj (le (ar 0) (v (y+1))) (.eq (v (y+2)) (ar 0)))
                  (.conj (.lt (v (y+1)) (ar 0)) (.eq (v (y+2)) (v (y+1)))))
           (.disj (.conj (.lt (v y) (v (y+2))) (.eq x (v (y+2))))
                  (.conj (le (v (y+2)) (v y)) (.eq x (v y)))))))))

/-- `truncate_before(o)`: `start := max(start, min(o, next))`; records below it are removed;
`cp := max(cp, start)` (interpretation choice P-A3 §1, keeping `start ≤ cp`). -/
def codeTruncate : Code Formula Query :=
  { Asig := [.int], W := [STA, CPT, REC], Rd := [NXT, STA, CPT, REC], Wsig := [], β := (0, 0, 0),
    G := [], N := [],
    Dl := [(STA, ⟨[(0, .int)], [v 0], R STA [v 0]⟩),
           (CPT, ⟨[(0, .int)], [v 0], .conj (R CPT [v 0]) (.ex 1 .int (.conj (newStart (v 1) 2) (.lt (v 0) (v 1))))⟩),
           (REC, ⟨[(0, .int), (1, .bool), (2, .str), (3, .bool), (4, .str), (5, .int)], [v 0, v 1, v 2, v 3, v 4, v 5],
              .conj (R REC [v 0, v 1, v 2, v 3, v 4, v 5]) (.ex 6 .int (.conj (newStart (v 6) 7) (.lt (v 0) (v 6))))⟩)],
    In := [(STA, ⟨[(0, .int)], [v 0], newStart (v 0) 1⟩),
           (CPT, ⟨[(0, .int)], [v 0], .conj (newStart (v 0) 1) (.ex 5 .int (.conj (isV CPT (v 5) 6) (.lt (v 5) (v 0))))⟩)],
    Out := [] }

/-- a later record with the same key as the record at `o` with key `k` (variables `y .. y+4`) -/
def laterSame (o k : Term) (y : Nat) : Formula :=
  .ex y .int (.ex (y+1) .bool (.ex (y+2) .str (.ex (y+3) .int
    (.conj (R REC [v y, cB true, k, v (y+1), v (y+2), v (y+3)]) (.lt o (v y))))))

/-- `compact(cp', now)` with `cp ≤ cp' ≤ next` (`$0 = cp'`, `$1 = now`). -/
def codeCompact : Code Formula Query :=
  { Asig := [.int, .int], W := [CPT, REC], Rd := [NXT, CPT, REC], Wsig := [], β := (0, 0, 0),
    G := [(lBadCp, .conj (.ex 0 .int (.conj (isV CPT (v 0) 1) (le (v 0) (ar 0))))
                         (.ex 2 .int (.conj (isV NXT (v 2) 3) (le (ar 0) (v 2)))))],
    N := [],
    Dl := [(CPT, ⟨[(0, .int)], [v 0], R CPT [v 0]⟩),
           (REC, ⟨[(0, .int), (1, .bool), (2, .str), (3, .bool), (4, .str), (5, .int)], [v 0, v 1, v 2, v 3, v 4, v 5],
              .conj (R REC [v 0, v 1, v 2, v 3, v 4, v 5])
                (.conj (.lt (v 0) (ar 0))
                  (.disj (.eq (v 1) (cB false))
                    (.conj (.eq (v 1) (cB true))
                      (.disj (laterSame (v 0) (v 2) 10)
                        (.conj (.eq (v 3) (cB true))
                          (.conj (.neg (laterSame (v 0) (v 2) 10)) (le (cI RETAIN) (.sub (ar 1) (v 5)))))))))⟩)],
    In := [(CPT, ⟨[], [ar 0], tt⟩)], Out := [] }

def codeCommitPos : Code Formula Query :=
  { Asig := [.str, .int], W := [POS], Rd := [POS], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(POS, ⟨[(0, .int)], [ar 0, v 0], R POS [ar 0, v 0]⟩)],
    In := [(POS, ⟨[], [ar 0, ar 1], tt⟩)], Out := [] }

def slots : List (Nat × PH) :=
  [(NXT, .ph 0 0), (STA, .ph 0 1), (CPT, .ph 0 2), (REC, .ph 0 3), (POS, .ph 0 4)]
def sealOn (o : Nat) (hs : List Nat) : List MetaOpR := hs.map fun i => .base (.seal (.ph 0 i) (.ph o 0))

def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.int], [.int], [.int], [.int, .bool, .str, .bool, .str, .int], [.str, .int]] .frozen),
   .installOpS codeAppend1 slots, .installOpS codeAppend2 slots, .installOpS codeTruncate slots,
   .installOpS codeCompact slots, .installOpS codeCommitPos slots]
  ++ sealOn 1 [0, 3] ++ sealOn 2 [0, 3] ++ sealOn 3 [1, 2, 3] ++ sealOn 4 [2, 3] ++ sealOn 5 [4]
def M0 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

def stR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def outR : Res Formula Query → Option (List (List (List Val)))
  | .ok _ _ o => some o
  | _ => none
def failR : Res Formula Query → Option Str
  | .fail l => some l
  | _ => none
def mstR : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
theorem ok_eta {r : Res Formula Query} (h : (outR r).isSome = true) :
    ∃ Z, r = .ok (stR r) Z ((outR r).getD []) := by
  cases r <;> simp_all [outR, stR]

def z0 : Nat × List Val → Nat := fun _ => 0
def mc0 : MRes Formula Query := Quintessence.C49.metaCommitRL L0E genesis pK script M0
def σ0 : St := mstR mc0
theorem install_ok : mc0 = .ok σ0 M0 := rfl

/-! ## Observers (`V_K = {7..11}`) -/

def VK : List Nat := [7, 8, 9, 10, 11]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩
def Ro (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def isO (h : Nat) (n : Term) (m : Nat) : Formula :=
  .disj (Ro h [n]) (.conj (.eq n (cI 0)) (.neg (.ex m .int (Ro h [v m]))))

/-- `lo = max(o, start)` into variable `x` (uses `y`) -/
def loIs (x : Term) (y : Nat) : Formula :=
  .ex y .int (.conj (isO 8 (v y) (y+1)) (.disj (.conj (.lt (v y) (ar 0)) (.eq x (ar 0)))
                                               (.conj (le (ar 0) (v y)) (.eq x (v y)))))
/-- `x` is the `max`-th surviving record at or after `lo` (`$1 = max`): exactly `max − 1`
records lie in `[lo, x)`. The count is compared with the **ground** term `max − 1`, so no count
value has to lie in the local domain (R-DOM). Uses variables `y .. y+6`. -/
def nth (lo x : Term) (y : Nat) : Formula :=
  .conj (.ex y .bool (.ex (y+1) .str (.ex (y+2) .bool (.ex (y+3) .str (.ex (y+4) .int
      (Ro 10 [x, v y, v (y+1), v (y+2), v (y+3), v (y+4)]))))))
    (.conj (le lo x)
      (.sum (.sub (ar 1) (cI 1)) [(y+5, .int)] (cI 1)
        (.ex y .bool (.ex (y+1) .str (.ex (y+2) .bool (.ex (y+3) .str (.ex (y+4) .int
          (.conj (Ro 10 [v (y+5), v y, v (y+1), v (y+2), v (y+3), v (y+4)])
            (.conj (le lo (v (y+5))) (.lt (v (y+5)) x))))))))))

/-- `read(o, max)` (`$0 = o`, `$1 = max`): `{(-1, false, "oor", false, "")}` if `o > next`;
otherwise the records `(o, hk, k, del, v)` with offset `≥ max(o, start)`, up to and including the
`max`-th one (all of them if there are fewer than `max`); `∅` if `max < 1`. Decoder `sort(0)`. -/
def Qread : Query :=
  ⟨[(0, .int), (1, .bool), (2, .str), (3, .bool), (4, .str)], [v 0, v 1, v 2, v 3, v 4],
    .disj
      (.conj (.ex 20 .int (.conj (isO 7 (v 20) 21) (.lt (v 20) (ar 0))))
        (.conj (.eq (v 0) (cI (-1))) (.conj (.eq (v 1) (cB false)) (.conj (.eq (v 2) (cS "oor"))
          (.conj (.eq (v 3) (cB false)) (.eq (v 4) (cS "")))))))
      (.conj (.neg (.ex 20 .int (.conj (isO 7 (v 20) 21) (.lt (v 20) (ar 0)))))
        (.conj (le (cI 1) (ar 1))
          (.ex 5 .int (.conj (Ro 10 [v 0, v 1, v 2, v 3, v 4, v 5])
            (.ex 6 .int (.conj (loIs (v 6) 7)
              (.conj (le (v 6) (v 0))
                (.disj (.neg (.ex 9 .int (nth (v 6) (v 9) 10)))
                       (.ex 9 .int (.conj (nth (v 6) (v 9) 10) (le (v 0) (v 9))))))))))))⟩

/-- `keymap(L)` as a set of `(k, v)` (latest surviving keyed record per key, tombstones removed). -/
def Qkeymap : Query :=
  ⟨[(0, .str), (1, .str)], [v 0, v 1],
    .ex 2 .int (.ex 3 .int (.conj (Ro 10 [v 2, cB true, v 0, cB false, v 1, v 3])
      (.neg (.ex 4 .int (.ex 5 .bool (.ex 6 .str (.ex 7 .int
        (.conj (Ro 10 [v 4, cB true, v 0, v 5, v 6, v 7]) (.lt (v 2) (v 4))))))))))⟩

/-- `(start, cp, next)` -/
def Qbounds : Query :=
  ⟨[(0, .int), (1, .int), (2, .int)], [v 0, v 1, v 2],
    .conj (isO 8 (v 0) 3) (.conj (isO 9 (v 1) 3) (isO 7 (v 2) 3))⟩
def Qpos : Query := ⟨[(0, .int)], [v 0], Ro 11 [ar 0, v 0]⟩
/-- the surviving offsets -/
def Qoffs : Query :=
  ⟨[(0, .int)], [v 0], .ex 1 .bool (.ex 2 .str (.ex 3 .bool (.ex 4 .str (.ex 5 .int
    (Ro 10 [v 0, v 1, v 2, v 3, v 4, v 5])))))⟩

/-! ## Run -/

def pC : Nat := 2
def rec1 (k : String) (del : Bool) (val : String) : List Val := [.bool true, sv k, .bool del, sv val]
def nul (val : String) : List Val := [.bool false, sv "", .bool false, sv val]

def r1 := invoke L0E σ0 pC 12 (rec1 "a" false "1" ++ [.int 0]) [] z0
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 12 (rec1 "b" false "1" ++ [.int 1]) [] z0
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 13 (rec1 "a" false "2" ++ nul "n" ++ [.int 2]) [] z0   -- batch [2, 3]
def σ3 := stR r3
def r4 := invoke L0E σ3 pC 12 (rec1 "b" true "" ++ [.int 3]) [] z0                -- tombstone b @4
def σ4 := stR r4
def r5 := invoke L0E σ4 pC 12 (rec1 "c" false "1" ++ [.int 4]) [] z0
def σ5 := stR r5

theorem appends_out :
    outR r1 = some [[[.int 0]]] ∧ outR r2 = some [[[.int 1]]] ∧ outR r3 = some [[[.int 2]], [[.int 3]]] ∧
    outR r4 = some [[[.int 4]]] ∧ outR r5 = some [[[.int 5]]] := by
  decide +kernel

theorem keymap5 : obs Qkeymap σ5 [] = [[sv "a", sv "2"], [sv "c", sv "1"]] := by decide +kernel

-- compaction below 4 at now = 5
def r6 := invoke L0E σ5 pC 15 [.int 4, .int 5] [] z0
def σ6 := stR r6

/-- **L2 and L3 on the run**: offsets 0 (`a`, superseded), 1 (`b`, superseded by the tombstone)
and 3 (null key) are removed; 2, 4, 5 survive with their offsets and contents; `keymap` unchanged;
`cp = 4`. A read at a removed offset returns the next surviving record. -/
theorem compact1 :
    outR r6 = some [] ∧ obs Qoffs σ6 [] = [[.int 2], [.int 4], [.int 5]] ∧
    obs Qkeymap σ6 [] = obs Qkeymap σ5 [] ∧ obs Qbounds σ6 [] = [[.int 0, .int 4, .int 6]] ∧
    obs Qread σ6 [.int 0, .int 1] = [[.int 2, .bool true, sv "a", .bool false, sv "2"]] := by
  decide +kernel

-- tombstone retention: at now = 12 (12 - 3 < 10) the tombstone at 4 stays; at now = 13 it goes
def r7 := invoke L0E σ6 pC 15 [.int 5, .int 12] [] z0
def σ7 := stR r7
def r8 := invoke L0E σ7 pC 15 [.int 5, .int 13] [] z0
def σ8 := stR r8

theorem compact_tomb :
    obs Qoffs σ7 [] = [[.int 2], [.int 4], [.int 5]] ∧ obs Qoffs σ8 [] = [[.int 2], [.int 5]] ∧
    obs Qkeymap σ8 [] = obs Qkeymap σ5 [] ∧
    failR (invoke L0E σ8 pC 15 [.int 3, .int 20] [] z0) = some lBadCp ∧
    failR (invoke L0E σ8 pC 15 [.int 7, .int 20] [] z0) = some lBadCp := by
  decide +kernel

-- consumer position, truncation, and an append after both: offset 6 (never reused)
def r9 := invoke L0E σ8 pC 16 [sv "g", .int 4] [] z0
def σ9 := stR r9
def r10 := invoke L0E σ9 pC 14 [.int 3] [] z0
def σ10 := stR r10
def r11 := invoke L0E σ10 pC 12 (rec1 "a" false "3" ++ [.int 20]) [] z0
def σ11 := stR r11

theorem tail_run :
    obs Qpos σ9 [sv "g"] = [[.int 4]] ∧
    obs Qread σ9 [.int 4, .int 5] = [[.int 5, .bool true, sv "c", .bool false, sv "1"]] ∧
    obs Qoffs σ10 [] = [[.int 5]] ∧ obs Qbounds σ10 [] = [[.int 3, .int 5, .int 6]] ∧
    outR r11 = some [[[.int 6]]] ∧ obs Qbounds σ11 [] = [[.int 3, .int 5, .int 7]] ∧
    obs Qread σ11 [.int 8, .int 5] = [[.int (-1), .bool false, sv "oor", .bool false, sv ""]] ∧
    obs Qread σ11 [.int 0, .int 1] = [[.int 5, .bool true, sv "c", .bool false, sv "1"]] := by
  decide +kernel

/-! ## Reachability -/

open Quintessence.C49 (StepL StepsL ReachableL)

theorem okOf {r : Res Formula Query} (h : (outR r).isSome = true) {p o args w zf σ}
    (he : r = invoke L0E σ p o args w zf) : StepL L0E σ (stR r) := by
  obtain ⟨Z, hZ⟩ := ok_eta h
  subst he
  exact .inv p o args w zf Z _ hZ

theorem allOk :
    (outR r1).isSome ∧ (outR r2).isSome ∧ (outR r3).isSome ∧ (outR r4).isSome ∧ (outR r5).isSome ∧
    (outR r6).isSome ∧ (outR r7).isSome ∧ (outR r8).isSome ∧ (outR r9).isSome ∧ (outR r10).isSome ∧
    (outR r11).isSome := by
  decide +kernel

theorem log_reachable : ReachableL L0E σ11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := allOk
  have s0 : StepL L0E genesis σ0 := .mc pK script M0 install_ok
  exact .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.refl _) s0)
    (okOf h1 rfl)) (okOf h2 rfl)) (okOf h3 rfl)) (okOf h4 rfl)) (okOf h5 rfl)) (okOf h6 rfl))
    (okOf h7 rfl)) (okOf h8 rfl)) (okOf h9 rfl)) (okOf h10 rfl)) (okOf h11 rfl)

end Quintessence.Validation.PA3
