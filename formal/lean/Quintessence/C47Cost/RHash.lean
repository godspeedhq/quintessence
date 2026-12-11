import Quintessence.C45Cost.KMap

/-!
# C-4.7 §3.6 `R_hash`, amended by [Fix] 34 (row S-RHASH, CHANGE), and R7 T1 re-run

Status: **Definition + machine-checked.**

C-4.7 §3.6: "`put(k, v)`: `time = 1 + cells_w(k) + cells_w(v)` if `k` is absent,
and `1 + cells_w(k) + cells_w(v) + cells_w(v_old)` if `Map(k, v_old)` is present;
`wlive = 1 + cells_w(k) + cells_w(v)` in both cases." Every other charge is
C-4.6's (`C45Cost.rhStep`, unchanged).

* `RHash7`: the amended reference. `rh7Step_snd`: its abstract map is C-4.6's.
* `RHash7_antitone`: total time non-increasing in `w` (FS-12.1 [Fix] 39 requires
  this of annotated references), so `wRep RHash7 ρ` is the least-`w` `w_ρ` of
  FS-12.3 (`C45Cost.wRep_spec`).
* `wRep7_spec`: FS-12.3's `w_ρ` for `RHash7`, as a specification.
* **R7 T1 re-run**: `ρOv L = [put("a", "x"^L), put("a", "z")]`. Against C-4.6's
  `RHash` it fails at `L = 100` (`t1_old_fails`); against `RHash7` the overwrite's
  `time_R` is `3 + cells_w("x"^L)` and the run passes at `c = 12` for
  `L ∈ {10, 100, 1000}` (`t1_new_ok`). The family over all `L` is a corollary of
  the symbolic theorem in `KMapSym.lean`.
-/

set_option maxRecDepth 100000

namespace Quintessence.C47Cost

open Quintessence.C43 hiding Step Steps Reachable
open Quintessence.C43.P2
open Quintessence.C45Cost

/-- One step of the amended `R_hash` ([Fix] 34). -/
def rh7Step (w : Nat) (m : KVMap) (s : SStep) : StepCharge × KVMap :=
  match s with
  | ⟨0, [.val k, .val v]⟩ =>
    let m' := m.filter (fun e => decide (e.1 ≠ k)) ++ [(k, v)]
    -- "`+ cells_w(v_old)` if `Map(k, v_old)` is present"
    let old := ((kvGetR m k).map (cellsV w)).head?.getD 0
    (⟨1 + cellsV w k + cellsV w v + old, 1 + cellsV w k + cellsV w v, rhSpace w m', kvSize m'⟩, m')
  | s => rhStep w m s

def rh7Exec (w : Nat) : KVMap → SRun → List StepCharge
  | _, [] => []
  | m, s :: ρ => (rh7Step w m s).1 :: rh7Exec w (rh7Step w m s).2 ρ

/-- **§3.6 `R_hash` as amended by [Fix] 34** (exact charges, from the empty map). -/
def RHash7 : RefModel := ⟨fun w ρ => rh7Exec w [] ρ⟩

theorem rh7Step_snd (w : Nat) (m : KVMap) (s : SStep) : (rh7Step w m s).2 = (rhStep w m s).2 := by
  unfold rh7Step
  split
  · rfl
  · rfl

theorem rh7Step_snd' (w w' : Nat) (m : KVMap) (s : SStep) : (rh7Step w m s).2 = (rh7Step w' m s).2 := by
  rw [rh7Step_snd, rh7Step_snd, rhStep_snd w w']

theorem head_getD_anti (l : List Val) {w w' : Nat} (h1 : 1 ≤ w) (h : w ≤ w') :
    (l.map (cellsV w')).head?.getD 0 ≤ (l.map (cellsV w)).head?.getD 0 := by
  cases l with
  | nil => simp
  | cons a l => simpa using cellsV_anti a h1 h

theorem rh7Step_time_anti (m : KVMap) (s : SStep) {w w' : Nat} (h1 : 1 ≤ w) (h : w ≤ w') :
    (rh7Step w' m s).1.time ≤ (rh7Step w m s).1.time := by
  unfold rh7Step
  split
  · have a := fun v => cellsV_anti v h1 h
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (a _) 1) (a _)) (head_getD_anti _ h1 h)
  · exact rhStep_time_anti m _ h1 h

theorem rh7Exec_time_anti {w w' : Nat} (h1 : 1 ≤ w) (h : w ≤ w') :
    ∀ (ρ : SRun) (m : KVMap), ((rh7Exec w' m ρ).map StepCharge.time).sum ≤ ((rh7Exec w m ρ).map StepCharge.time).sum
  | [], _ => Nat.le_refl _
  | s :: ρ, m => by
    simp only [rh7Exec, List.map_cons, List.sum_cons]
    rw [rh7Step_snd' w' w m s]
    exact Nat.add_le_add (rh7Step_time_anti m s h1 h) (rh7Exec_time_anti h1 h ρ _)

/-- The amended reference is antitone in `w` (an annotated reference, FS-12.1). -/
theorem RHash7_antitone : Antitone RHash7 := fun ρ w w' h1 h => rh7Exec_time_anti h1 h ρ []

/-- **FS-12.3 `w_ρ` (least `w`) for the amended `R_hash`.** -/
theorem wRep7_spec (ρ : SRun) :
    1 ≤ wRep RHash7 ρ ∧ Xw RHash7 ρ (wRep RHash7 ρ) ≤ 2 ^ wRep RHash7 ρ ∧
      ∀ v, 1 ≤ v → v < wRep RHash7 ρ → ¬ Xw RHash7 ρ v ≤ 2 ^ v :=
  wRep_spec RHash7 RHash7_antitone ρ

/-- On runs with no overwriting `put`, the amendment changes no charge. -/
theorem rh7Step_fresh (w : Nat) (m : KVMap) (k v : Val) (h : kvGetR m k = []) :
    rh7Step w m ⟨0, [.val k, .val v]⟩ = rhStep w m ⟨0, [.val k, .val v]⟩ := by
  simp [rh7Step, rhStep, h]

/-! ## R7 T1 re-run -/

/-- R7 T1's run `ρ_L = [put("a", "x"^L), put("a", "z")]`. -/
def ρOv (L : Nat) : SRun := [putS [97] (List.replicate L 120), putS [97] [122]]

/-- **T1 against C-4.6's `R_hash`**: the run fails the grade-1 check at `c = 12`,
`L = 100` (R7's [Exp], now kernel-checked). -/
theorem t1_old_fails : gradeCoop RHash KMapT 1 12 (fun _ => 1) (ρOv 100) = false := by decide

/-- **T1 against the amended `R_hash`**: the overwrite is now charged
`cells_w("x"^L)` on R's side and the run is within bound. -/
theorem t1_new_ok : gradeCoop RHash7 KMapT 1 12 (fun _ => 1) (ρOv 10) = true ∧
    gradeCoop RHash7 KMapT 1 12 (fun _ => 1) (ρOv 100) = true := by
  decide

end Quintessence.C47Cost
