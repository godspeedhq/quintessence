import Quintessence.C5.KMapAcc5

/-!
# RC-19 / RC-20: a state-carrying witness for the Th-G operation half (`K_map`, `put`)

Status: **Machine-checked** (phase 12). Spec: `foundations/candidates/C-5.4.md` §3.3 RC-19, RC-20.

`thG_op_nonvacuous5` (`ThGW5.lean`) discharged Th-G's operation half with the degenerate witness
`Kid` (α constant, the operation changes nothing). Here every hypothesis of `thG_op5_full` is
discharged for **`K_map`'s `put`** — a template whose α reads a frozen head written by a sealed
program, accommodated with FS-14's complete body (`accKFull5_KMap`):

* `kmap_run05`: under `Alloc05`, θ = [[7, 8, 9, 10]], σ₀ = `σK5 7 8 9 10`;
* **`thG_op_nonvacuous_KMap`** (every `k v : Str`): the Th-G operation-half conclusion for
  `put(k, v)` with π = (7 5000); the invocation of `τ(put)` at σ₀ succeeds and **writes the row**
  `(k, v)` into the (previously empty) frozen head; π moves σ₀.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C5.KM

open Quintessence.C43 (Val Srt Str Ref Struct dedup SetEq renLL genesisIds Mode SELF)
open Quintessence.C43.P2 (Spec SSt SOut OutEq Dec SEq Outcome SKV KVOp KVOb MAPR)

theorem alloc05_script5 : (Alloc05 (LK id)).mc genesis C44.Acc.pK script5 = [7, 8, 9, 10] := by decide

theorem kmap_run05 :
    instantiate5 (LK id) genesis (KMap5 id).toTmpl5 (Alloc05 (LK id)) = some (thK5 7 8 9 10, σK5 7 8 9 10) := by
  have hA := adm5_Alloc05 (LK id)
  obtain ⟨m, o1, o2, c, hM, -, hok⟩ := mc_script5 id (hA.1 genesis C44.Acc.pK script5)
  rw [alloc05_script5] at hM hok
  simp only [List.cons.injEq, and_true] at hM
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hM
  show runScript5 (LK id) (Alloc05 (LK id)) genesis []
    [fun θ => (Commit5.mc C44.Acc.pK script5).subst (LK id) (instS5 kslots5 θ)] = _
  simp only [runScript5, script_subst5, runC5, alloc05_script5, hok]
  rfl

theorem kmap_ids_fix : ∀ x ∈ KMapS.ids (LK id), swap5 7 5000 x = x := by decide

theorem kmap_q_fix : ∀ q, ∀ x ∈ (LK id).identsQ (KMapS.Q q), swap5 7 5000 x = x := by
  intro q; cases q <;> decide

/-- **Non-vacuity of the Th-G operation half with a state-carrying witness** (RC-19/RC-20): for
`K_map`'s `put(k, v)` under `Alloc05` and π = (7 5000), every hypothesis of `thG_op5_full` is
discharged and its conclusion holds; the invocation of `τ(put)` at σ₀ succeeds and writes the
row `(k, v)` into the frozen head, which was empty; π moves σ₀. -/
theorem thG_op_nonvacuous_KMap (k v : Str) :
    instantiate5 (LK id) genesis (KMap5 id).toTmpl5 (Alloc05 (LK id)) = some (thK5 7 8 9 10, σK5 7 8 9 10) ∧
    (∃ s₁ r₁ s₂ r₂, SKV.ops KVOp.put ((KMap5 id).alpha (thK5 7 8 9 10) (σK5 7 8 9 10)) [.str k, .str v] (.ok s₁ r₁) ∧
      SKV.ops KVOp.put ((KMap5 id).alpha (thetaRen5 (swap5 7 5000) (thK5 7 8 9 10))
        ((renL5E (inj_of_linv5 (swap5_inv (a := 7) (b := 5000))) id).st (σK5 7 8 9 10)))
        ([Val.str k, .str v].map (Val.ren (swap5 7 5000))) (.ok s₂ r₂) ∧
      SEq s₂ (SSt.ren (swap5 7 5000) s₁) ∧ OutEq r₂ (SOut.ren (swap5 7 5000) r₁)) ∧
    (∃ σ₁, invoke (LK id) (σK5 7 8 9 10) 1 8 (argsPut k v) [] (fun _ => 0) = .ok σ₁ [] [] ∧
      [Val.str k, .str v] ∈ rows σ₁.F 7 ∧ rows (σK5 7 8 9 10).F 7 = []) ∧
    (renL5E (inj_of_linv5 (swap5_inv (a := 7) (b := 5000))) id).st (σK5 7 8 9 10) ≠ σK5 7 8 9 10 := by
  have hr0 : Reachable (LK id) (σK5 7 8 9 10) := runScript5_steps _ _ _ _ _ kmap_run05
  have hK : KF5 id 7 8 9 (FK5 7 8 9 10) := (kinv5 id hr0 (Steps.refl _)).2.1
  refine ⟨kmap_run05, ?_, ⟨_, invoke_put5 id 1 k v (fun _ => 0) (FK5 7 8 9 10) hK _,
    (rows_put5 id hK k v _ _).2 (Or.inr rfl), rfl⟩, by decide⟩
  have hF : KFix5 (renL5E (inj_of_linv5 (swap5_inv (a := 7) (b := 5000))) id) (KMap5 id).toTmpl5 :=
    KMapS.kfix (renL5E _ id) (metaOK_L5E _ id) kmap_ids_fix kmap_q_fix
  have h := thG_op5_full (S := SKV) id (π := swap5 7 5000) (ρ := swap5 7 5000) swap5_inv swap5_inv
    (accKFull5_KMap id) (adm5_Alloc05 _) kmap_run05 .refl
    (fun i hi => swap5_gen i (by simpa [genesis] using hi)) (by decide) hF KVOp.put rfl [.str k, .str v] rfl rfl
    (by simp [C43.Val.ident?]) 1 trivial ⟨_, _, C43.P2.kvPut_spec _ _ _⟩
  exact h.2

end Quintessence.C5.KM
