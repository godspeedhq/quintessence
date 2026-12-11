# F-015: positive accommodation of the remaining visible structures (S_TB, S_GR, S_TR) and Th-G on Model-C4.4

Date: 2026-12-11. Branch `research/stage-0-orientation`. Not committed.

All Lean is new and lives in `formal/lean/Quintessence/C44/Accommodation2/`. The axiom audit is the new file `formal/lean/AuditAcc2.lean`. `Quintessence.lean` and `Audit.lean` were **not** edited, because concurrent agents own them; the import lines to add are listed at the end. Toolchain: `leanprover/lean4:v4.36.0`, core only. No file contains `sorry`, `admit`, `axiom` or `native_decide`. Every module builds with `lake build Quintessence.C44.Accommodation2.<Mod>`. `lake env lean AuditAcc2.lean` shows every target depending only on (a subset of) `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`.

The work follows F-013's method. Every condition is proved over the choice-free relations: reach is `C44.Steps σ₀` (every admitted commit by any principal, with any admissible choice), and the commit relation is `AdmC`. The proofs therefore hold for every state-based allocator (`Acc`) and every FS-0 history-based allocator (`AccH`). Each script is instantiated for every admissible mint list by transporting one concrete closed run along an injective renaming (`Common.script_transport`, using `metaCommit_ren`). No `resolveR_slot_alpha` is needed.

## Status table

| Item | C-4.5 target | Status | Lean (main names) |
|---|---|---|---|
| S_TB accommodated by K_tb: τ = frozen, κ = **transparent**, ν = strict, Γ = genesis, Model-C4.4, ∀ admissible state-based allocator, with A0–A5, T1, T2 and `lamDisjoint` | **MC-T23** | **proved** | `Acc2.acc_tb : Acc mrunR .frozen .transparent .strict genesis STB` |
| The same with history-based allocators | MC-T23 (R6 S10) | **proved** | `Acc2.acc_tb_hist : AccH .frozen .transparent .strict genesis STB` |
| K_tb is not strictly transparent: `V_K = {Row, Total} ≠ V_S = {Row}` | §3.2 note | proved | `Acc2.tb_not_strict` |
| Maintained `Total`: the §3.2 constraint `C_tot` with its L₀ `SUM`, evaluated symbolically on every structure | §3.2 note | proved | `Acc2.eval_cTot_iff` (`TBSum.lean`) |
| Key uniqueness by an own state constraint (T2) | MC-T23 | proved | `Acc2.t2_tb` (C1 for Inv(1), C2 for Inv(2)) |
| S_TB FS-13 obligations | §3 conventions | proved | `STB_total`, `STB_detFail`, `STB_entsOK`, `STB_closedA` (with `Spec.closedA`), `STB_permClosed` |
| S_TB non-vacuity | | proved | `Acc2.tb_nonvacuous` |
| S_GR accommodated by K_gr: frozen, **strictly transparent**, strict, ∀A, both allocator forms | **MC-T20** | **proved** | `AccGR.acc_gr`, `AccGR.acc_gr_hist` |
| MC-T20's extra clauses (allocated non-vertex `x`, the template's own heads included) | MC-T20 | proved | `AccGR.gr_absent` |
| S_GR obligations and non-vacuity | | proved | `SGR_total`, `SGR_closedA`, `SGR_detFail`, `SGR_entsOK`, `SGR_permClosed`, `SGR_init`, `gr_nonvacuous` |
| S_TR (ordered tree) | **MC-T24** | see §S_TR below | `AccTR.*` (`TRDefs`, `TRTmpl`, `TRRun`) |
| Th-G, observer half | **MC-T10b** | **proved, with one added hypothesis** (π also fixes `Lit(K)`; see §Th-G) | `ThG.thG_obs`, `ThG.thG_obs_clean` |
| Th-G, operation half: realised `ok` outcome renames (ν = strict) | MC-T10b | proved | `ThG.thG_op_ok` |
| Th-G, operation half: the `{fail ℓ}` clause | MC-T10b | **open** | none |
| The renaming-closure lemma for K-reachable states (conjugate allocator) | MC-T10b route | proved | `ThG.kreach_conj`, `ThG.instantiate_conj`, `ThG.admAlloc_conj`, `ThG.metaCommitR_ren` |
| Th-G instance for S_KV, with non-vacuity | MC-T10b | proved | `ThG.thG_kv`, `ThG.thG_kv_nonvacuous`, `ThG.thG_op_kv_nonvacuous` |
| `S_cl^≺` is not accommodated (any κ; τ = frozen, ν = strict, Γ = genesis) | **MC-T10c** | **proved (narrowed)** | `ThG.not_acc_cl`, `ThG.not_acc_cl_lt` |

## S_TB (MC-T23)

### The template K_tb (`TBDefs.lean`, `TBAcc.lean`)

- **Script.** A single meta-commit by `p_K = 1`. It does `register([[Ident, Str, Int], [Int]], frozen)` (Row, Total), installs `code_insert`, `code_update` and `code_delete`, and seals both heads to all three programs. It then installs three own state constraints with `installGuardS`, all `self`: `C1 = Inv_TB(1)^post`, `C2 = Inv_TB(2)^post` (key uniqueness), and `C_tot`, which is exactly §3.2's constraint. The mint list is `[Row, Total, insert, update, delete, c₁, c₂, c_tot]`. Inside the codes, the heads are batch slots 1000 and 1001, bound to `#(0,0)` and `#(0,1)`. The template slot names are 2000–2007.
- **`code_insert(k, v)`.**
  - Guard: `dup := ¬∃r v. Row(r, $1, v)`.
  - One invention clause, `N = [{() : $1 = $1}]`.
  - `Dl = [(Total, {t : Total(t)})]`.
  - `In = [(Row, {(z₀(), $1, $2)}), (Total, {t + $2 : Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))})]`.
  - `Out = [{z₀()}]`, decoded with `dec = single ∘ out(0)`.
- **`code_update(x, v)` and `code_delete(x)`.**
  - Guard: `absent := ∃k v. Row($1, k, v)`.
  - Both delete the row of `x` and the old `Total`.
  - They insert `(x, k, $2)` and `t − v + $2` (update), or `t − v` (delete).
- **Observers.**
  - `Q_lookup = {(r, v) : Row(r, $1, v)}` with `dec = set`.
  - `Q_total = {t : Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))}` with `dec = single`. These are the §3.2 definitions verbatim.
- **Other components.** `α = F|Row`; `η(Row) = Row`; entity column `(Row, 0)`; `W_K ≡ ∅`. The label maps are `λ_insert(dup) = {fail "dup"}` and `λ_update(absent) = λ_delete(absent) = {fail "absent"}`; `Λ_w = {malformed}`.

**Forced design point (FS-5.2(5)).** The `In` keys of a code must be distinct, so `insert` cannot carry two `Total` entries (one for "a total exists" and one for "first insert"). The single query `Total(t) ∨ (t = 0 ∧ ¬∃t′. Total(t′))` covers both cases. It is the same formula as §3.2's `Q_total`, and the constant `0` puts `0` in the local domain.

### Proof structure

- **Evaluation (`TBEval`, `TBSum`).** Every query, guard and constraint is evaluated symbolically, on every structure and parameter tuple.
  - `eval_cTot_iff` is the new piece. L₀'s `SUM` ranges over the sorted tuples of the local domain, which are duplicate-free (`tuples_nodup`). Restricted to `Row^post`, the sum is therefore `sumSet vOf (F|Row)`, the sum over the **set** of rows (`sum_rows`).
- **Invocations (`TBInvoke`).**
  - `insert` returns `ok` and mints a fresh entity, or `inadmissible` (`invoke_ins`, `invoke_ins_any`), or fails with `dup` (`invoke_ins_dup`).
  - `update` and `delete` on a present row return `ok`; on an absent entity they return `fail absent`.
  - In each `ok` case the post-state satisfies `C1`, `C2` and `C_tot`, so no veto fires (`vetoes_nil`). `Total` becomes `Σ ± v` (`rowsT_ins`, `rowsT_upd`, `rowsT_del`, via `sumSet_add` and `sumSet_remove`).
- **Run invariant (`TBInv`).**
  - `tinv`: the `TF` invariant holds on every reachable state.
  - The three semantic constraints come from MC-T8 (`inv_state_holds`) together with `guard_persist`, which says own guards on a frozen head are never removed.
  - Typing comes from `inv_type'`.
  - "Every guard touching Row or Total is one of ours" comes from `frozen_noninterference`.
  - `tb_effect` classifies every admitted invocation.
- **A1(iv) (`TBAcc.rid`).** A row entity is never a registered head. The argument is an induction over `Steps`:
  - minted entities are fresh against `live(F)`;
  - invocations never change `REL` facts (`rel_invoke`);
  - meta-commits add `REL` facts only for `M`, and `M ∩ live(F) = ∅`.
- **A2, A3, A4, A5, T1, T2, A0 and labels.** These are `a2_core` … `t2_tb`, `a0_tb` and `lam_tb`.
  - A5 is derived from A2, because `ents` is invariant under `SEq`.
  - A4 `total`: `dedup` of the answer is exactly `[[Σ]]` (`dedup_single`), so `single` decodes it to `val (int Σ)`.

### Non-vacuity (`tb_nonvacuous`)

1. `AdmAlloc Alloc0` holds.
2. Under **every** admissible allocator, principal 2 (not the owner) runs `insert("k", 5)` and reaches a K-reachable state in which:
   - a fresh entity `z` is in `ents`;
   - `Row(z, "k", 5)` is in `α`;
   - `Total(5)` is in `F`.
3. At `σ₀`, `update(Row, 0)` fails with `absent` for every principal and every `zf` (the failure branch of A3(b) is live). `Row` is allocated but not an entity.

## S_GR (MC-T20)

The S_GR fork proved all of it (`GRDefs` → `GREval` → `GRInvoke` → `GRInv` → `GRSpec` → `GRAcc` → `GRHist`, namespace `AccGR`). No counterexample was found.

**Template K_gr.** `Vtx[Ident, Str]` and `Edge[Ident, Str, Ident]` are registered frozen. Four programs are installed, with seals per write-set.

- **`removeVertex`** deletes the vertex and its incident edges in **one** `Dl` query, `u = $1 ∨ w = $1`. FS-5.2(5) again forces one entry per head.
- **Constraints.** C1 (one label per vertex) and C2 (edge endpoints are vertices) are own state constraints.
- **Strict transparency.** `V_K = V_S`, so the accommodation is strictly transparent.
- **Reading choice.** §3.3 does not give the return types of `removeVertex`, `addEdge` and `removeEdge`; they are read as `()`.

`gr_absent` proves MC-T20's extra clauses at every K-reachable state, for every allocated non-vertex `x`, including the template's own heads.

## S_TR (MC-T24)

(See the S_TR section appended below.)

## Th-G (MC-T10b) and MC-T10c

### The missing closure lemma and the correct statement

Th-G needs `π·σ` to be K-reachable whenever `σ` is. It is, but under a **different allocator**, the conjugate `π∘A∘π⁻¹`:

- `admAlloc_conj`: the conjugate is admissible whenever `A` is.
- `runC_conj` and `kreach_conj`: K-reachability transports to the conjugate allocator.
- `runScript_conj` and `instantiate_conj`: instantiating with the conjugate gives `(π∘θ_A, π·σ₀(A))`.

These all rest on `metaCommitR_ren`: repaired meta-commits commute with injective renamings that fix Gen.

That is the correct quantifier structure: **∀A** in the Acc hypothesis is used at `conjA π A`, not at `A`.

**Statement proved** (`thG_obs`, `thG_obs_clean`). Assume K accommodates S with τ = frozen, at any κ and ν. Let π be a permutation fixing `Alloc(Γ) ∪ Gen ∪ Lit(K)`. Here `Lit(K)` is the finite set of Idents written in K: script literals, batch slot keys, template slot names, and the Idents of `V_K`, each `Q_q` and each `τ(o)`. Assume `in`/`in_q` are equivariant at the argument. Then for every admissible A and every K-reachable σ, `q(π·α(θ,σ), π·arg) ≡ π·q(α(θ,σ), arg)`. The clean form also needs observers to respect `SEq` (`ObsResp`).

**Repair of FS-15 G1b (a narrowing, not a refutation).** Replace "fixing `Alloc(Γ) ∪ Gen`" with "fixing `Alloc(Γ) ∪ Gen ∪ Lit(K)`", and require `in`, `in_q` to be equivariant.

- At spec level, placeholders are not Idents and a well-formed script's literals lie in `Alloc(Γ) ∪ Gen`, so the added condition is vacuous there.
- In the Lean encoding, slot names and batch keys **are** Idents that an allocator is allowed to mint; for example, batch key 1000 is not among the literals an allocator must avoid. So the original wording is not derivable without the extra hypothesis.
- No counterexample to the original wording was found.
- Removing the hypothesis would need `resolveR` to be invariant under renaming slot keys together with their occurrences. That is not done.

**Operation half.**

- `thG_op_ok` (ν = strict, `π(τ(o)) = τ(o)`): if `o` has an `ok` outcome at `(α(θ,σ), arg)`, there are realised outcomes `ok(s₁, r₁)` there and `ok(s₂, r₂)` at the renamed point with `s₂ ≡ π·s₁` and `r₂ ≡ π·r₁`.
- G1b's full outcome-set equivariance is **not derivable** from A2/A3. `ops` is a relation, and FS-14 only constrains realised outcomes, which are chosen nondeterministically by minting.
- The `{fail ℓ}` iff clause is **open**. It would need λ to be invariant under renaming, to contain no `ok`, and `lamDisjoint`.

**S_KV instance.** `thG_kv` holds for every admissible A, every K-reachable σ and every π fixing `Gen ∪ kvIds`. It is non-vacuous: with `π = (7 5000)` (`thG_kv_nonvacuous`), π moves the map head, so `π∘θ ≠ θ` and `π·σ₀ ≠ σ₀`.

**MC-T10c** (`not_acc_cl`): `¬ Acc mrunR .frozen κ .strict genesis (SCl srt)` holds for every κ and every listing function `srt` that depends only on the set and is duplicate-free (`ListFn`). `not_acc_cl_lt` is the instance for `<`.

The proof:

1. An admissible allocator `AllocB` mints above every Ident written in K.
2. A0(ii) gives `ents = ∅` at `σ₀`.
3. A3(a) (ν = strict) and A2 run `addVertex` twice, giving distinct vertices.
4. A1(iv), Inv-ENT and Inv-ID place both vertices outside `Gen ∪ Lit(K)`.
5. `thG_obs_clean` with π swapping the two vertices forces `list(s) = π·list(s)`, which is impossible for a two-element sequence.

**Narrowed relative to C-4.5:** τ = frozen, ν = strict, Γ = genesis only (C-4.5 says "any τ, κ, ν, Γ").

### A finding to carry forward: A3 can be vacuous under ν = up-to-veto

A3(a) under ν = up-to-veto is satisfied when the invocation returns a veto whose every guard sits under a grant meeting `V_K` (`vetoByGrant`). The template chooses its own `λ_o`, its own guards and its own grants. A template that grants a non-SELF guard over `V_K` and lets it veto everything therefore satisfies A3(a) with no operation ever succeeding. In that case MC-T10c's route (which needs two successful `addVertex` calls) breaks.

This is recorded at IA level only; no Lean counterexample was built. **Repair to consider:** in A3(a) under up-to-veto, require the vetoing grant to exist in `Γ` (pre-existing), or to be issued by a principal other than `p_K`. All results in this finding use ν = strict, where this does not arise.

## Transfer to Model-C4.5

None of the proofs inspects an `install` label or a meta-commit response. They use:

- `.ok` outcomes of `invoke` and `metaCommitR`;
- `admissibleMR_iff`, `metaCommitR_ok`, `metaCommit_ren` (inside `script_transport`) and `metaCommitR_ren` (Th-G);
- the Model-C4.4 invariants `inv_state_holds`, `frozen_steps`, `frozen_noninterference`, `steps_perm_op`, `inv_type'`, `inv_uniq`, `inv_meta`, `rel_new_meta` (Common) and `meta_rows`.

Under C-4.5's re-check rule (§4), these are the lemmas to re-prove on Model-C4.5. The accommodation files should then port by changing imports. **This has not been checked against `formal/lean/Quintessence/C45/`.**

## Open items

1. **Th-G.** The fail clause of the operation half; τ = owner (`kreach_conj` would need owner-mode exclusions to be renaming-invariant); dropping `Lit(K)` (needs a slot-key renaming lemma for `resolveR`).
2. **MC-T10c.** Extend to general Γ and to ν = up-to-veto (see the A3 vacuity finding above).
3. **General `Acc ⇒ AccH`.** Still unproved as a meta-theorem. Every template here is proved in both forms directly.
4. **Transfer** to Model-C4.5 is unchecked.

## Import lines for `Quintessence.lean`

```
import Quintessence.C44.Accommodation2.Common
import Quintessence.C44.Accommodation2.TBDefs
import Quintessence.C44.Accommodation2.TBEval
import Quintessence.C44.Accommodation2.TBSum
import Quintessence.C44.Accommodation2.TBInvoke
import Quintessence.C44.Accommodation2.TBInv
import Quintessence.C44.Accommodation2.TBAcc
import Quintessence.C44.Accommodation2.TBMain
import Quintessence.C44.Accommodation2.GRHist
import Quintessence.C44.Accommodation2.ThGRen
import Quintessence.C44.Accommodation2.ThGDec
import Quintessence.C44.Accommodation2.ThG
import Quintessence.C44.Accommodation2.ThGKV
import Quintessence.C44.Accommodation2.ThGOp
import Quintessence.C44.Accommodation2.ThGCl
```

(`GRHist` imports the rest of the GR chain. The S_TR lines are given in the S_TR section.) The `#print axioms` lines are in `formal/lean/AuditAcc2.lean`.
