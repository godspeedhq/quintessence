import Quintessence.C45Cost.KMap

/-!
# `K_slowfail` (MC-T22(c)) and `K_junk` (MC-T22(b)): the guard charges (F-016)

Status: **Machine-checked concrete instances** (kernel `decide`).

* `γ := ¬(¬∃v:Str. Map($1, v) ∧ ¬ψ)`, `ψ := ∃x₁…x₆:Str. (x₁ = x₁ ∧ … ∧ x₆ = x₆ ∧ x₁ < x₁)`
  (§3.6 `K_slowfail`). `slow_cost_N1`: on a map with one entry `(a, b)` and an
  absent key `c`, `γ` is false and its `E₀^{64}` charge is at least `3⁶ = (2N+1)⁶`,
  against `time_R(remove c) = 1 + cells_w(c) = 2`.
* `junkGuard := ∀s:Str. Junk(s) → s = s` (§3.6 `K_junk`'s `putJ` guard).
  `junk_cost_grows`: its charge with `J` junk strings is at least `J` (checked for
  `J = 0 … 6`), while `n` (the map) is fixed.
-/

namespace Quintessence.C45Cost

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

def eqv (i : Nat) : Formula := .eq (.var i) (.var i)

/-- `ψ := ∃x₁…x₆:Str. (x₁ = x₁ ∧ … ∧ x₆ = x₆ ∧ x₁ < x₁)`. -/
def psiS : Formula :=
  .ex 1 .str (.ex 2 .str (.ex 3 .str (.ex 4 .str (.ex 5 .str (.ex 6 .str
    (.conj (eqv 1) (.conj (eqv 2) (.conj (eqv 3) (.conj (eqv 4) (.conj (eqv 5) (.conj (eqv 6)
      (.lt (.var 1) (.var 1)))))))))))))

/-- `γ := ¬(¬∃v:Str. Map($1, v) ∧ ¬ψ)` on head `m`. -/
def gammaS (m : Nat) : Formula :=
  .neg (.conj (.neg (.ex 0 .str (.rel (.pre m) [.arg 0, .var 0]))) (.neg psiS))

/-- a one-byte string -/
def sB (b : UInt8) : Val := .str [b]

def F1 : List FactL := [.user 7 [sB 97, sB 98]]

/-- **MC-T22(c), N = 1**: `γ` fails on the absent key and costs `≥ 3⁶`. -/
theorem slow_cost_N1 :
    eval (gammaS 7) (progS F1 [7]) (P0of 2 [sB 99] []) = false ∧
      3 ^ 6 ≤ costU 64 (gammaS 7) (progS F1 [7]) (P0of 2 [sB 99] []) := by
  decide

/-- `∀s:Str. Junk(s) → s = s`, i.e. `∀s. ¬Junk(s) ∨ s = s`. -/
def junkGuard (j : Nat) : Formula := .all 0 .str (.disj (.neg (.rel (.pre j) [.var 0])) (.eq (.var 0) (.var 0)))

def junkF (J : Nat) : List FactL :=
  .user 7 [sB 107, sB 118] :: (List.range J).map (fun i => .user 11 [.str (List.replicate i 120)])

/-- **MC-T22(b) mechanism**: the honest `putJ`'s guard charge grows with `|Junk|`
while the map (hence `n`) is fixed. -/
theorem junk_cost_grows :
    ∀ J ∈ List.range 7, J ≤ costU 64 (junkGuard 11) (progS (junkF J) [7, 11]) (P0of 2 [sB 107, sB 119] []) := by
  decide

end Quintessence.C45Cost
