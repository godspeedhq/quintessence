import Quintessence.C45Cost.Defs

/-!
# §3.6 `R_hash` and the FS-12.3 word-size defect (F-016 D1)

Status: **Machine-checked.**

* `RHash`: the annotated reference of §3.6 for `S_KV`, with its **exact** charges
  "where `w = w_ρ` and `m` is the number of entries before the step" (row S-RHASH).
  Operation codes: `0 = put`, `1 = remove`, `2 = get`, `3 = keys`.
* `RHash_antitone`: its total time does not increase with `w`.
* **D1 (`wrho_undefined`)**: for the one-step S-run `ρ_bad = [put(k, v)]` with
  `|k| = 7`, `|v| = 923` bytes, **no** word size satisfies FS-12.3
  (`¬ ∃ w, WRhoSpec RHash ρ_bad w`): at `w ≤ 13` the right-hand side is `14`, at
  `w ≥ 14` it is `13`. So `w_ρ`, `w_H`, every `cells_{w_H}` charge, and with them
  every FS-12.9 inequality, are undefined on `ρ_bad`, and MC-T16/MC-T22 quantify
  over runs on which their subject is undefined.
* **Repair**: `wRep` (least `w ≥ 1` with `2 + |ρ|_bits + T_R^{(w)}(ρ) ≤ 2^w`) is
  well defined for every antitone reference (`wRep_spec`) and gives `14` on `ρ_bad`.

`R_hash` leaves `wlive_R` of observer steps unspecified (FS-12.9 never reads it:
`obs_H` is compared with `time_R`); it is set to `0` here.
-/

namespace Quintessence.C45Cost

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2

abbrev KVMap := List (Val × Val)

def kvGetR (m : KVMap) (k : Val) : List Val := (m.filter (fun e => decide (e.1 = k))).map Prod.snd

/-- "`space = 1 + Σ_{(k,v)} (2 + cells_w(k) + cells_w(v))`". -/
def rhSpace (w : Nat) (m : KVMap) : Nat := 1 + (m.map (fun e => 2 + cellsV w e.1 + cellsV w e.2)).sum

/-- FS-12.4 `size` of a map (no entities; one tuple per entry; `cells₆₄` of each
value occurrence). -/
def kvSize (m : KVMap) : Nat := (m.map (fun e => 1 + cellsV 64 e.1 + cellsV 64 e.2)).sum

/-- One step of `R_hash`: charges and the next abstract map. -/
def rhStep (w : Nat) (m : KVMap) : SStep → StepCharge × KVMap
  | ⟨0, [.val k, .val v]⟩ =>
    -- "`put(k, v)`: `time = wlive = 1 + cells_w(k) + cells_w(v)`"
    let m' := m.filter (fun e => decide (e.1 ≠ k)) ++ [(k, v)]
    (⟨1 + cellsV w k + cellsV w v, 1 + cellsV w k + cellsV w v, rhSpace w m', kvSize m'⟩, m')
  | ⟨1, [.val k]⟩ =>
    match kvGetR m k with
    -- "`remove(k)`: `time = wlive = 1 + cells_w(k)` if absent"
    | [] => (⟨1 + cellsV w k, 1 + cellsV w k, rhSpace w m, kvSize m⟩, m)
    -- "`1 + cells_w(k) + cells_w(v_old)` if present"
    | vo :: _ =>
      let m' := m.filter (fun e => decide (e.1 ≠ k))
      (⟨1 + cellsV w k + cellsV w vo, 1 + cellsV w k + cellsV w vo, rhSpace w m', kvSize m'⟩, m')
  -- "`get(k)`: `time = 1 + cells_w(k) + Σ_{v ∈ get(k)} cells_w(v)`"
  | ⟨2, [.val k]⟩ =>
    (⟨1 + cellsV w k + ((kvGetR m k).map (cellsV w)).sum, 0, rhSpace w m, kvSize m⟩, m)
  -- "`keys()`: `time = 1 + Σ_k cells_w(k)`"
  | ⟨3, []⟩ => (⟨1 + (m.map (fun e => cellsV w e.1)).sum, 0, rhSpace w m, kvSize m⟩, m)
  -- ill-formed step: no charge
  | _ => (⟨0, 0, rhSpace w m, kvSize m⟩, m)

def rhExec (w : Nat) : KVMap → SRun → List StepCharge
  | _, [] => []
  | m, s :: ρ => (rhStep w m s).1 :: rhExec w (rhStep w m s).2 ρ

/-- **§3.6 `R_hash`** (exact charges, from the empty map). -/
def RHash : RefModel := ⟨fun w ρ => rhExec w [] ρ⟩

/-! ## Antitonicity in `w` -/

theorem cellsV_anti (v : Val) {w w' : Nat} (h1 : 1 ≤ w) (h : w ≤ w') : cellsV w' v ≤ cellsV w v := by
  cases v with
  | int z =>
    simp only [cellsV]; have := Nat.div_le_div_left (a := bitlen z.natAbs) h (by omega); omega
  | str s =>
    simp only [cellsV]; have := Nat.div_le_div_left (a := 8 * s.length) h (by omega); omega
  | _ => simp [cellsV]

theorem sum_le_sum {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

/-- The abstract map does not depend on `w`. -/
theorem rhStep_snd (w w' : Nat) (m : KVMap) (s : SStep) : (rhStep w m s).2 = (rhStep w' m s).2 := by
  unfold rhStep
  split
  · rfl
  · split <;> rfl
  · rfl
  · rfl
  · rfl

theorem rhStep_time_anti (m : KVMap) (s : SStep) {w w' : Nat} (h1 : 1 ≤ w) (h : w ≤ w') :
    (rhStep w' m s).1.time ≤ (rhStep w m s).1.time := by
  have a := fun v => cellsV_anti v h1 h
  have sa : ∀ l : List Val, (l.map (cellsV w')).sum ≤ (l.map (cellsV w)).sum :=
    fun l => sum_le_sum _ _ _ (fun v _ => a v)
  have sk : ∀ l : KVMap, (l.map (fun e => cellsV w' e.1)).sum ≤ (l.map (fun e => cellsV w e.1)).sum :=
    fun l => sum_le_sum _ _ _ (fun e _ => a e.1)
  unfold rhStep
  split
  · exact Nat.add_le_add (Nat.add_le_add_left (a _) 1) (a _)
  · split
    · exact Nat.add_le_add_left (a _) 1
    · exact Nat.add_le_add (Nat.add_le_add_left (a _) 1) (a _)
  · exact Nat.add_le_add (Nat.add_le_add_left (a _) 1) (sa _)
  · exact Nat.add_le_add_left (sk _) 1
  · exact Nat.le_refl _

theorem rhExec_time_anti {w w' : Nat} (h1 : 1 ≤ w) (h : w ≤ w') :
    ∀ (ρ : SRun) (m : KVMap), ((rhExec w' m ρ).map StepCharge.time).sum ≤ ((rhExec w m ρ).map StepCharge.time).sum
  | [], _ => Nat.le_refl _
  | s :: ρ, m => by
    simp only [rhExec, List.map_cons, List.sum_cons]
    rw [rhStep_snd w' w m s]
    exact Nat.add_le_add (rhStep_time_anti m s h1 h) (rhExec_time_anti h1 h ρ _)

theorem RHash_antitone : Antitone RHash := fun ρ w w' h1 h => rhExec_time_anti h1 h ρ []

/-! ## D1: a run on which FS-12.3 has no solution -/

def kBad : Str := List.replicate 7 0
def vBad : Str := List.replicate 923 0

/-- `ρ_bad = [put(k, v)]`, `|k| = 7`, `|v| = 923`. -/
def ρBad : SRun := [⟨0, [.val (.str kBad), .val (.str vBad)]⟩]

theorem kBad_len : kBad.length = 7 := List.length_replicate ..
theorem vBad_len : vBad.length = 923 := List.length_replicate ..

theorem bits_ρBad : bitsRun ρBad = 7616 := by
  simp [bitsRun, ρBad, stepBits, cArg, cellsV, kBad_len, vBad_len]

theorem TR_ρBad (w : Nat) : TR RHash ρBad w = 3 + 56 / w + 7384 / w := by
  simp [TR, RHash, rhExec, rhStep, ρBad, cellsV, kBad_len, vBad_len]
  omega

theorem Xw_ρBad (w : Nat) : Xw RHash ρBad w = 7621 + 56 / w + 7384 / w := by
  rw [Xw, bits_ρBad, TR_ρBad]; omega

/-- **D1 [MC]: FS-12.3's `w_ρ` does not exist for `R_hash` on `ρ_bad`.** -/
theorem wrho_undefined : ¬ ∃ w, WRhoSpec RHash ρBad w := by
  rintro ⟨w, hw⟩
  unfold WRhoSpec at hw
  rw [Xw_ρBad] at hw
  rcases Nat.lt_or_ge w 14 with hl | hg
  · -- `w ≤ 13`: the quantity exceeds `2^13`, so `clog2 ≥ 14 > w`
    have hw0 : w ≠ 0 := by
      intro e; subst e
      have : ¬ clog2 (7621 + 56 / 0 + 7384 / 0) ≤ 0 := by rw [clog2_le_iff]; decide
      omega
    have hdiv : 7384 / 13 ≤ 7384 / w := Nat.div_le_div_left (by omega) (by omega)
    have hdiv' : 56 / 13 ≤ 56 / w := Nat.div_le_div_left (by omega) (by omega)
    have : ¬ clog2 (7621 + 56 / w + 7384 / w) ≤ 13 := by
      rw [clog2_le_iff]
      have : (7384 / 13 : Nat) = 568 := by decide
      have : (56 / 13 : Nat) = 4 := by decide
      have : (2 : Nat) ^ 13 = 8192 := by decide
      omega
    omega
  · -- `w ≥ 14`: the quantity is at most `2^13`, so `clog2 ≤ 13 < w`
    have hdiv : 7384 / w ≤ 7384 / 14 := Nat.div_le_div_left hg (by omega)
    have hdiv' : 56 / w ≤ 56 / 14 := Nat.div_le_div_left hg (by omega)
    have : clog2 (7621 + 56 / w + 7384 / w) ≤ 13 := by
      rw [clog2_le_iff]
      have : (7384 / 14 : Nat) = 527 := by decide
      have : (56 / 14 : Nat) = 4 := by decide
      have : (2 : Nat) ^ 13 = 8192 := by decide
      omega
    omega

/-- The right-hand side jumps over the diagonal: `14` at `w = 13`, `13` at `w = 14`. -/
theorem wrho_jump : clog2 (Xw RHash ρBad 13) = 14 ∧ clog2 (Xw RHash ρBad 14) = 13 := by
  rw [Xw_ρBad, Xw_ρBad]
  constructor
  · apply Nat.le_antisymm
    · rw [clog2_le_iff]; decide
    · have : ¬ clog2 (7621 + 56 / 13 + 7384 / 13) ≤ 13 := by rw [clog2_le_iff]; decide
      omega
  · apply Nat.le_antisymm
    · rw [clog2_le_iff]; decide
    · have : ¬ clog2 (7621 + 56 / 14 + 7384 / 14) ≤ 12 := by rw [clog2_le_iff]; decide
      omega

/-- **Repair on `ρ_bad`**: the least admissible word size is `14`. -/
theorem wRep_ρBad : wRep RHash ρBad = 14 := by
  obtain ⟨h1, h2, h3⟩ := wRep_spec RHash RHash_antitone ρBad
  rw [Xw_ρBad] at h2
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    apply h3 14 (by decide) hlt
    rw [Xw_ρBad]; decide
  · apply Nat.le_of_not_lt
    intro hlt
    have hw : wRep RHash ρBad ≤ 13 := by omega
    have hdiv : 7384 / 13 ≤ 7384 / wRep RHash ρBad := Nat.div_le_div_left hw (by omega)
    have hdiv' : 56 / 13 ≤ 56 / wRep RHash ρBad := Nat.div_le_div_left hw (by omega)
    have : (56 / 13 : Nat) = 4 := by decide
    have hp : 2 ^ wRep RHash ρBad ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) hw
    have : (7384 / 13 : Nat) = 568 := by decide
    have : (2 : Nat) ^ 13 = 8192 := by decide
    omega

end Quintessence.C45Cost
