import Quintessence.C413.PersistE

/-!
# Stage D round 2, challenge A5 (append-only verifiable log, RFC 6962 Merkle tree hash)

Status: see `validation/results/round2/P-A5.md` §6 (watchdog result, peak memory). No `sorry`,
`admit`, `axiom` or `native_decide`. Adds nothing to the frozen core.

Two parts.

1. **The core manufactures no byte string** (`evalT_str`, `evalT_str_of_bound`). Every `Str` value an
   L₀ term denotes is the value of a variable, a constant of the term, an argument, or the
   principal parameter: `+`, `−` and `len` produce `Int` or `⊥`, and `z_j(t̄)` produces an Ident or
   `⊥`. Variables of a query range over the local domain (FS-4.3). So a Merkle node hash
   `H(0x01 ‖ l ‖ r)` (a fresh byte string) can enter the store, a response or an observer answer
   only as a client-supplied argument or witness value. This is the machine-checked half of P-A5's
   negative result; the other half (no guard can *check* such a value) is informal.
2. **The hash-free skeleton** `K_log0` on L0E: `append(d) → index`, `get(i)`, `size()`. A short run,
   the append-only prefix (T1 restricted to leaves), and a crash during `append` for every
   admissible backend: the recovered log has size ≥ the published size and the same prefix.

Heads (one MO1, frozen): `LEAF(i:Int, d:Str)` 7, `NXT(n:Int)` 8 (absent = 0). Program `append` 9.
-/

namespace Quintessence.Validation.PA5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Quintessence.C43
open Quintessence.C43.P2 (St MetaOpR)
open Quintessence.C412 (L0E)

/-! ## Part 1: L₀ terms construct no byte string -/

theorem addV_ne_str (a b : Val) (s : Str) : addV a b ≠ .str s := by
  cases a <;> cases b <;> simp [addV]

theorem subV_ne_str (a b : Val) (s : Str) : subV a b ≠ .str s := by
  cases a <;> cases b <;> simp [subV]

theorem lenV_ne_str (a : Val) (s : Str) : lenV a ≠ .str s := by
  cases a <;> simp [lenV]

theorem mintLookup_ne_str (P : Params) (j : Nat) (t : List Val) (s : Str) : mintLookup P j t ≠ .str s := by
  unfold mintLookup
  split <;> simp

/-- **No term builds a byte string.** If an L₀ term denotes the string `s`, then `s` is the value
of a variable, a constant of the term, an argument, or the principal parameter. -/
theorem evalT_str (P : Params) (env : Nat → Val) (t : Term) (s : Str) (h : evalT P env t = .str s) :
    (∃ x, env x = .str s) ∨ Val.str s ∈ t.consts ∨ (∃ i, P.args.getD i .bot = .str s) ∨
      P.principal = .str s := by
  cases t with
  | var x => exact Or.inl ⟨x, h⟩
  | const c =>
    simp only [evalT] at h
    subst h
    exact Or.inr (Or.inl (by simp [Term.consts]))
  | arg i => exact Or.inr (Or.inr (Or.inl ⟨i, h⟩))
  | mint j xs => exact absurd h (mintLookup_ne_str _ _ _ _)
  | principal => exact Or.inr (Or.inr (Or.inr h))
  | add a b => exact absurd h (addV_ne_str _ _ _)
  | sub a b => exact absurd h (subV_ne_str _ _ _)
  | len a => exact absurd h (lenV_ne_str _ _)

/-- `bindL` only ever binds variables to values of the bound tuple. -/
theorem bindL_mem (env : Nat → Val) (xs : List Nat) (a : List Val) (x : Nat) :
    bindL env xs a x = env x ∨ bindL env xs a x ∈ a := by
  induction xs generalizing env a with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    cases a with
    | nil => exact Or.inl rfl
    | cons w ws =>
      show bindL (setE env y w) ys ws x = env x ∨ bindL (setE env y w) ys ws x ∈ w :: ws
      rcases ih (setE env y w) ws with h | h
      · rw [h]
        unfold setE
        by_cases hx : x = y
        · subst hx; simp
        · simp [hx]
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Members of an enumerated tuple come from the local domain (or are counting numbers). -/
theorem tuples_mem (D : List Val) (N : Nat) (ss : List Srt) (a : List Val) (ha : a ∈ tuples D N ss)
    (u : Val) (hu : u ∈ a) : u ∈ D ∨ ∃ n, u = .num n := by
  induction ss generalizing a with
  | nil =>
    simp [tuples] at ha
    subst ha
    simp at hu
  | cons s ss ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map] at ha
    obtain ⟨w, hw, b, hb, rfl⟩ := ha
    rcases List.mem_cons.1 hu with h | h
    · subst h
      unfold domS at hw
      split at hw
      · simp at hw
        obtain ⟨n, _, rfl⟩ := hw
        exact Or.inr ⟨n, rfl⟩
      · exact Or.inl (List.mem_filter.1 hw).1
    · exact ih b hb h

/-- **Corollary for bound variables.** Under an environment that binds every variable either to
`⊥` or to a value of the local domain `D` (as `evalQC` does), every string a term denotes is in `D`,
is a constant of the term, an argument, or the principal parameter. -/
theorem evalT_str_of_bound (P : Params) (D : List Val) (env : Nat → Val)
    (henv : ∀ x, env x = .bot ∨ env x ∈ D ∨ ∃ n, env x = .num n) (t : Term) (s : Str)
    (h : evalT P env t = .str s) :
    Val.str s ∈ D ∨ Val.str s ∈ t.consts ∨ (∃ i, P.args.getD i .bot = .str s) ∨ P.principal = .str s := by
  rcases evalT_str P env t s h with ⟨x, hx⟩ | h' | h' | h'
  · rcases henv x with h1 | h1 | ⟨n, h1⟩
    · rw [hx] at h1; cases h1
    · rw [hx] at h1; exact Or.inl h1
    · rw [hx] at h1; cases h1
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr h'))

/-- The environments `evalQC` uses satisfy the hypothesis of `evalT_str_of_bound`. -/
theorem query_env_bound (D : List Val) (N : Nat) (xs : List (Nat × Srt)) (a : List Val)
    (ha : a ∈ tuples D N (xs.map Prod.snd)) (x : Nat) :
    bindL env0 (xs.map Prod.fst) a x = .bot ∨ bindL env0 (xs.map Prod.fst) a x ∈ D ∨
      ∃ n, bindL env0 (xs.map Prod.fst) a x = .num n := by
  rcases bindL_mem env0 (xs.map Prod.fst) a x with h | h
  · exact Or.inl h
  · rcases tuples_mem D N _ a ha _ h with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)

/-! ## Part 2: the hash-free skeleton `K_log0` -/

def LEAF : Nat := 6001
def NXT : Nat := 6002

def R (h : Nat) (ts : List Term) : Formula := .rel (.pre h) ts
def v (x : Nat) : Term := .var x
def tt : Formula := .eq (.const (.int 0)) (.const (.int 0))
def cI (z : Int) : Term := .const (.int z)
def a0 : Term := .arg 0
def lbl (s : String) : Str := s.toList.map (fun c => c.toNat.toUInt8)
def sv (s : String) : Val := .str (lbl s)

/-- `n` is the log size (absent fact = 0); uses variable `m`. -/
def nxtIs (h : Nat) (n : Term) (m : Nat) : Formula :=
  .disj (R h [n]) (.conj (.eq n (cI 0)) (.neg (.ex m .int (R h [v m]))))

/-- `append(d) -> index`: `LEAF(n, d)`, `NXT := n + 1`, returns `n`. Never deletes a leaf. -/
def codeAppend : Code Formula Query :=
  { Asig := [.str], W := [LEAF, NXT], Rd := [LEAF, NXT], Wsig := [], β := (0, 0, 0), G := [], N := [],
    Dl := [(NXT, ⟨[(0, .int)], [v 0], R NXT [v 0]⟩)],
    In := [(LEAF, ⟨[(0, .int)], [v 0, a0], nxtIs NXT (v 0) 1⟩),
           (NXT, ⟨[(0, .int)], [.add (v 0) (cI 1)], nxtIs NXT (v 0) 1⟩)],
    -- `Out` reads the post-state (FS-7 step 10), where `NXT = n + 1`: return the `i` with
    -- `i + 1 = NXT`; the `LEAF` atom puts `i` in the query's local domain (R-DOM)
    Out := [⟨[(0, .int)], [v 0], .conj (.ex 3 .str (R LEAF [v 0, v 3]))
      (.ex 1 .int (.conj (nxtIs NXT (v 1) 2) (.eq (.add (v 0) (cI 1)) (v 1))))⟩] }

def slots : List (Nat × PH) := [(LEAF, .ph 0 0), (NXT, .ph 0 1)]
def pK : Nat := 1
def script : List MetaOpR :=
  [.base (.register [[.int, .str], [.int]] .frozen), .installOpS codeAppend slots,
   .base (.seal (.ph 0 0) (.ph 1 0)), .base (.seal (.ph 0 1) (.ph 1 0))]
def M0 : List Nat := [7, 8, 9]

def stR : Res Formula Query → St
  | .ok σ _ _ => σ
  | _ => genesis
def outR : Res Formula Query → Option (List (List (List Val)))
  | .ok _ _ o => some o
  | _ => none
def mstR : MRes Formula Query → St
  | .ok σ _ => σ
  | _ => genesis
theorem ok_eta {r : Res Formula Query} (h : (outR r).isSome = true) :
    ∃ Z, r = .ok (stR r) Z ((outR r).getD []) := by
  cases r <;> simp_all [outR, stR]

def zc (z : Nat) : Nat × List Val → Nat := fun _ => z
def mc0 : MRes Formula Query := Quintessence.C49.metaCommitRL L0E genesis pK script M0
def σ0 : St := mstR mc0
theorem install_ok : mc0 = .ok σ0 M0 := rfl

def VK : List Nat := [7, 8]
def obs (q : Query) (σ : St) (args : List Val) : List (List Val) :=
  L0E.evalQ q (progS σ.F VK) ⟨args, [], [], .prin 0, none⟩
/-- `get(i)`. -/
def Qget : Query := ⟨[(0, .str)], [v 0], R 7 [a0, v 0]⟩
/-- `size()`: the `n` of the tree head `(n, ·)`. -/
def Qsize : Query := ⟨[(0, .int)], [v 0], nxtIs 8 (v 0) 1⟩

def pC : Nat := 2
def r1 := invoke L0E σ0 pC 9 [sv "x"] [] (zc 99)
def σ1 := stR r1
def r2 := invoke L0E σ1 pC 9 [sv "y"] [] (zc 99)
def σ2 := stR r2
def r3 := invoke L0E σ2 pC 9 [sv "z"] [] (zc 99)
def σ3 := stR r3
def r4 := invoke L0E σ3 pC 9 [sv "w"] [] (zc 99)
def σ4 := stR r4

/-- Indices are `0, 1, 2, 3`; the published size after `r3` is 3; after `r4` the first three
leaves are unchanged (T1 on leaves) and the size is 4. -/
theorem run :
    outR r1 = some [[[.int 0]]] ∧ outR r2 = some [[[.int 1]]] ∧ outR r3 = some [[[.int 2]]] ∧
    outR r4 = some [[[.int 3]]] ∧
    obs Qsize σ3 [] = [[.int 3]] ∧ obs Qsize σ4 [] = [[.int 4]] ∧
    obs Qget σ3 [.int 0] = [[sv "x"]] ∧ obs Qget σ3 [.int 1] = [[sv "y"]] ∧ obs Qget σ3 [.int 2] = [[sv "z"]] ∧
    obs Qget σ4 [.int 0] = [[sv "x"]] ∧ obs Qget σ4 [.int 1] = [[sv "y"]] ∧ obs Qget σ4 [.int 2] = [[sv "z"]] ∧
    obs Qget σ4 [.int 3] = [[sv "w"]] := by
  decide +kernel

open Quintessence.Persistence

/-- **Crash during `append`, every admissible backend, every fault schedule of its failure model**
(FS-16.4 `Correct`; under FA-1 + FA-2, which is model D at block granularity,
`PA1.MediumD.D_iff_crashSubset`). The size 3 was published (released by `r3`'s response, so `σ3`
is durable, D3). A crash at any point of `append("w")`, any interrupted recoveries, and a complete
recovery give `σ3` or `σ4`: size `≥ 3` and the same first three leaves. This is A5's
`n' ≥ n_pub ∧ D'[0:n_pub] = D[0:n_pub]` for this history, **for the leaves only**: the skeleton has
no tree hash. -/
theorem append_crash_all {V : Type} {fm : FailureModel V} {M : Mechanism St V} (hC : Correct fm M)
    {d img e : Img V} {k : Nat} {dev : Dev V}
    (hcl : M.clean d) (hd : M.recover d = some σ3)
    (hcr : CrashAfter fm d (M.prog d σ4) k img) (hi : Interrupted fm M img e)
    (hx : Exec fm ⟨e, []⟩ (M.repair e) dev) :
    ∃ r, M.recover dev.dur = some r ∧ (r = σ3 ∨ r = σ4) ∧
      (∃ n, obs Qsize r [] = [[.int n]] ∧ 3 ≤ n) ∧
      obs Qget r [.int 0] = [[sv "x"]] ∧ obs Qget r [.int 1] = [[sv "y"]] ∧ obs Qget r [.int 2] = [[sv "z"]] := by
  obtain ⟨_, _, _, _, s3, s4, g30, g31, g32, g40, g41, g42, _⟩ := run
  obtain ⟨_, hor, _⟩ := crash_event hC hcl hd hcr hi hx
  rcases hor with h | h
  · exact ⟨σ3, h, Or.inl rfl, ⟨3, s3, by decide⟩, g30, g31, g32⟩
  · exact ⟨σ4, h, Or.inr rfl, ⟨4, s4, by decide⟩, g40, g41, g42⟩

end Quintessence.Validation.PA5
