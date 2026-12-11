import Quintessence.C47Cost.KMapSym

/-!
# FS-12.9 μ = am (row C-12.9-AM), on coop runs

FS-12.9: "**Amortised grade (μ = am).** The same inequalities, summed over every prefix,
with `g(n_k)` for the prefix end `k`. A6-w stays per step."

Reading (recorded in F-020): for each prefix `1..k` of the event records, the sum of the
host charges of the honest invocations in the prefix is bounded by `c·g(n_k)` times the sum
of the corresponding right-hand sides (`time_R + 1`, `wlive_R + 1`, `space_R + n_t + 1`)
over the same invocations; observer calls are summed separately (`obs_H` against
`time_R + 1`). A6-w is checked per invocation.
-/

namespace Quintessence.C47Cost
open Quintessence.C45Cost

/-- One prefix's amortised inequalities, with `nk` the prefix end's `n`. -/
def amPrefix (c : Nat) (g : Nat → Nat) (nk : Nat) (es : List EvRec) : Bool :=
  let inv := es.filter (fun e => !e.isObs)
  let obs := es.filter (fun e => e.isObs)
  decide ((inv.map (fun e => e.h.work)).sum ≤ c * g nk * (inv.map (fun e => e.r.time + 1)).sum) &&
  decide ((inv.map (fun e => e.h.wbits)).sum ≤ c * g nk * (inv.map (fun e => e.r.wlive + 1)).sum) &&
  decide ((inv.map (fun e => e.h.space)).sum ≤ c * g nk * (inv.map (fun e => e.r.space + e.n + 1)).sum) &&
  decide ((obs.map (fun e => e.obs)).sum ≤ c * g nk * (obs.map (fun e => e.r.time + 1)).sum)

/-- **C-12.9-AM** on coop runs: every prefix satisfies the summed inequalities, and A6-w
holds per invocation. -/
def gradeAMCoop (R : RefModel) (K : CoopT) (cw c : Nat) (g : Nat → Nat) (ρ : SRun) : Bool :=
  let es := coopRecords R K cw ρ
  (induced K K.σ₀ ρ).length == ρ.length &&
  (List.range es.length).all (fun k =>
    match es[k]? with
    | some ek => amPrefix c g ek.n (es.take (k + 1))
    | none => true) &&
  es.all (fun e => e.isObs || decide (e.h.wit ≤ c * (e.ca + e.r.wlive + 1)))

theorem gradeAMCoop_prefix {R : RefModel} {K : CoopT} {cw c : Nat} {g : Nat → Nat} {ρ : SRun}
    (h : gradeAMCoop R K cw c g ρ = true) (k : Nat) (ek : EvRec)
    (hk : (coopRecords R K cw ρ)[k]? = some ek) :
    amPrefix c g ek.n ((coopRecords R K cw ρ).take (k + 1)) = true := by
  unfold gradeAMCoop at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hl : k < (coopRecords R K cw ρ).length := by
    rcases Nat.lt_or_ge k (coopRecords R K cw ρ).length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hk; cases hk
  have := h.1.2 k hl
  rw [hk] at this
  exact this

/-- R7's observation, machine-checked: under μ = am, the **unamended** `R_hash` passes T1's
run (`ρOv 100`) at `c = 12`, where μ = wc fails (`t1_old_fails`). -/
theorem t1_old_am_ok : gradeAMCoop RHash KMapT 1 12 (fun _ => 1) (ρOv 100) = true := by decide

/-- …and so does the amended one. -/
theorem t1_new_am_ok : gradeAMCoop RHash7 KMapT 1 12 (fun _ => 1) (ρOv 100) = true := by decide

/-- Non-vacuity: `c = 0` fails. -/
theorem t1_am_c0 : gradeAMCoop RHash7 KMapT 1 0 (fun _ => 1) (ρOv 100) = false := by decide

/-! ## C-12.12-DRV: the driver commit -/

/-- FS-12.12 "the driver commit `register (replicate m [bool]) owner`" (by `p_D ≠ p_K`),
as a one-operation script. -/
def driverScript (m : Nat) : List Quintessence.C43.P2.MetaOpR :=
  [.base (.register (List.replicate m [.bool]) .owner)]

/-- For `S_KV`, `m = 0`: the driver commit registers no relation (an empty batch). -/
theorem driverScript_zero : driverScript 0 = [.base (.register [] .owner)] := rfl

end Quintessence.C47Cost
