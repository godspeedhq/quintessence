# F-011: Machine-checking C-4.3's phase-2 targets (accommodation, Th-NV, costs)

**Status:** Finding (phase 2, partial). Lean 4.36 core, no Mathlib. There is no `sorry`, `admit`, custom `axiom` or `native_decide`.
**Code:** `formal/lean/Quintessence/C43/Phase2/` (6 new files, 1968 lines): `Repair.lean`, `Framework.lean`, `Specs.lean`, `FrozenLit.lean`, `KMapRun.lean`, `ThNV.lean`. All are imported from `formal/lean/Quintessence.lean`. No existing C43 file was edited.
**Axiom audit:** `formal/lean/Audit.lean` has 28 new `#print axioms` lines (section "C-4.3 phase 2 (F-011)"). Each name depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`:
- 23 depend on all three;
- 4 on `propext` and `Quot.sound` (`kvPut_spec`, `resolveGo_installOp`, `orb_fA`, `fA_recovers`);
- `SKV_detFail` on `propext` only.
`lake build` completes (198 jobs) and `lake env lean Audit.lean` reports no `sorryAx`.
**Subject:** `foundations/candidates/C-4.3.md`: FS-11, FS-13, FS-14, §3 and the §4 phase-2 targets (part A rows marked "absent", part B rows B-T10b, B-T11, B-T12, B-T13, B-T16, B-T20, B-T22, B-T23, B-T24).
**Date:** 2026-12-10.

## Verdict

1. **Key result K1: MC-T12′ is false in Model-C4.3 as encoded.** The same holds for every frozen, `ν = strict` accommodation of a subject that has an operation which is enabled at `init`, takes no Ident arguments, and always changes the state. The cause is in FS-6 as encoded by F-009. A batch placeholder `#(i′, j)` may appear only in an Ident *argument* position. A code is a literal, and an admissible mint list avoids `lits(κ)`, which contains every Ident written in a code. MO3 `seal(r, o)` needs `r ∈ W(code_o)`, and for a frozen `r` it also needs `r ∈ regc_ws`, so `r` must be minted by the same batch. The code of `o` would therefore have to name an Ident that the batch mints, which is impossible. Hence:
   - `frozen_unsealed`: on every reachable state, no frozen head is sealed;
   - `frozen_rows_const`: an admitted invocation never changes a frozen head's rows;
   - `frozen_lit_static`: under A0(iii), A1(i), A2 and A3 with `ν = strict`, every operation enabled at `α(σ₀)` with Ident-free arguments has an outcome that leaves `α(σ₀)` unchanged;
   - `not_acc_kv_lit`: for every reachable Γ (including `σ_g`) and every κ, `¬ Acc mrunL frozen κ strict Γ S_KV`.

   §3.6's own `K_map` script writes `W = Rd = {Map}` inside `code_put`, where `Map = ⟨1,1⟩` is minted by the same batch. So the script already presupposes the repair below.
2. **Minimal clause repair (FS-6), proposed as an Edit:** "An Ident argument of `op_i`, **including an Ident constant or head name inside a code or a constraint**, may be a placeholder `#(i′, j)` with `i′ < i`." FS-0 already excludes placeholders from `lits(κ)`. This is modelled as **Model-C4.3′** (`metaCommitR`). It is a conservative extension: `metaCommitR_base` shows every Model-C4.3 meta-commit is a Model-C4.3′ meta-commit with the same result. Inv-FROZEN still holds along every admitted step of either model (`inv_frozenX`).
3. **The repair is non-vacuous (`KMapRun.kmap_repaired_runs`, by `rfl`/`decide`):**
   - Under the allocator `Alloc0`, §3.6's script installs `Map` frozen, seals `put` and `remove` on it, and installs `T_KV`. The installation check passes.
   - `put`, overwrite, `get` (present key, unmapped key → `∅`, and a 100-byte value), `keys`, and `remove` (present, then absent → `fail`) behave as §3.1 says.
   - In Model-C4.3, the same batch is not a commit, and its literal form is `inadmissible` (`kmap_lit_rejected`).
4. **FS-11, FS-13 and FS-14 are formalised** (`Framework.lean`): `Spec`, `Sigma`, `entsOK`, `total`, `closed`, `detFail`, `permClosed`, the decoder library `Dec` (`run`, `charge`), templates `Tmpl`, script instantiation `runScript`/`instantiate`, `Runs_τ` (`allowedC`), `KReach`, A0–A5, T1, T2, `Acc`, and `acc_def` (by `rfl`). `Acc` is parameterised by the meta-commit semantics `mr ∈ {mrunL, mrunR}`.
5. **Th-NV (MC-T11): the Lean-core part is proved.** This is `orb_fA` and `fA_recovers` for §3.5's `f_A`, and the reduction `thnv_core`. Under `Acc` with `ν = strict` (any τ, κ, Γ, either model), for every admissible allocator, a trajectory of successful `τ(step)` invocations of every length exists. Along **every** such trajectory, with **any** successful witnesses, the `Q_get` answer at step `t` decodes to `orb_f(t)`. Two steps cannot be expressed in core Lean without computability theory: "therefore `orb_f` is computable" and "an uncomputable `A` exists". They stay [IA]/[Known].
6. **Still open (not proved in this round):**
   - positive accommodation on the repaired model: MC-T12′ (`acc_kv_kmap`), MC-T13, MC-T20, MC-T23, MC-T24;
   - Th-G (MC-T10b);
   - every cost theorem: MC-T16, MC-T22, and the C-12 rows.

   Reasons are in part B below. None of these targets is infeasible in core Lean in principle. They are the next round's work.

## Counterexamples and repairs

| Id | Claim refuted | Lean | Minimal repair |
|---|---|---|---|
| K1 | MC-T12′ in Model-C4.3: `A^{frozen,strict,strict}(F₄.₃, M, σ_g, S_KV)` | `not_acc_kv_lit` (all reachable Γ, all κ), `frozen_unsealed`, `frozen_lit_static`, `kmap_lit_rejected` | FS-6: placeholders also inside codes and constraints (Model-C4.3′, `metaCommitR`) |
| K1-T13/T20/T23 | MC-T13, MC-T20, MC-T23 in Model-C4.3 | **[hand]** `frozen_lit_static` applies to `S_TB.insert(key, val)` and `S_GR.addVertex(l)`. Both are Ident-free, enabled at `init`, and grow `ents`. The `S_tk` operation that issues a ticket is the same kind. Lean instances are not written because `STB`, `SGR` and `STK` are not yet encoded | same |
| K1-T24 | MC-T24 in Model-C4.3 | **[hand]** In Model-C4.3 a frozen head's rows are always empty: rows are written only by invocations, and those need a `SEAL` (Inv-SEAL, `frozen_unsealed`). So `ents(α(σ₀)) = ∅` by A1(iv), while `π·init` contains `root`. A0(ii) and A1(iv) contradict each other | same |
| K1-T22 | MC-T22(a–c) in Model-C4.3 | **[hand]** `K_map`, `K_junk` and `K_slowfail` all use §3.6's script, which is not a Model-C4.3 commit (`kmap_lit_rejected`). So `σ₀(A)` is undefined and the statements are false or vacuous as encoded | same |
| E-T22 | (observation) `S_TB.total` | — | `total` is a sum, which is not in L0's domain and not in the decoder library. MC-T23 therefore needs a maintained `Total` head (κ = transparent, as §4 states). It cannot read `total` off `Row` alone |

Every other claim checked was not refuted.

## Part A: phase-2 rows

| Row | Status | Lean name(s) | Notes |
|---|---|---|---|
| C-11.1-SCRIPT | **Def (encoding differs)** | `SCommit`, `Tmpl.script`, `Tmpl.slots` | E-Slot: script placeholders are slot names mapped by `slots : List (slot, k, j)` instead of a `sph k j` constructor. Invocation programs are `Ident`s with slots |
| C-11.1-SPH | **Def** | `instS`, `slotsOK`, `clauseIds`, `thetaGet` | `resolveS_meta`/`resolveS_inv` are not stated separately: `runScript` fails iff some slot is unresolvable or a commit fails, by definition |
| C-11.1-INST | **Def + partial spec** | `runScript`, `instantiate`; `runScript_steps` (a Model-C4.3 script run is `Steps`), `runScript_stepX` | |
| C-11.1-OBJ | **Def** | `Tmpl.inst`, `Tmpl.VKθ`, `Tmpl.VS` | `inst_lits` not proved |
| C-11.2-REP | **Def** | `Tmpl.script` | |
| C-11.2-OP, -IN, -WIT, -OBS | **Def, side conditions not imposed** | `Tmpl.tau`, `inp`, `inpQ`, `WK`, `Q` | `tau_inj`, `inp_structural`, `WK_matches` and `Q_heads` are **not** fields of `Tmpl`. So `Acc` ranges over a *larger* template class. Negative results (K1) hold a fortiori. Positive results will need these conditions |
| C-11.2-OUT | **Def** | `Dec`, `Dec.run`, `Dec.charge`, `DV`, `Dec.runO`, `Dec.runQ` | `single` identifies a 1-tuple with its value. The per-row `run_*`/`charge_*` lemmas are not written |
| C-11.2-FORB | **By typing** | `Tmpl.alpha`, `rz` and `Q` take `θ` and a state, never an allocator | |
| C-12.* | **Absent** | — | not attempted (see B-T16, B-T22) |
| C-13-SIG, -OPS, -OBS, -INV, -PRIN, -ID | **Def** | `Spec` (`rels`, `sorts`, `ents`, `inv`, `init`, `argS`, `argQ`, `prin`, `ops`, `obs`), `SSt`, `SEq`, `SOut`, `OutEq`, `Outcome`, `holdsS`, `Spec.Sigma`, `Spec.entsOK`, `Spec.permClosed` | E-SSt: a structure is `Nat → List (List Val)`, compared by `SEq`. Outcome relations are stated by membership |
| C-13-TOT | **Def + S_KV instance** | `Spec.total`, `Spec.closed`, `Spec.detFail`; `SKV_total`, `SKV_detFail` | `SKV_closed` not proved (it needs `eval` lemmas for `Inv_KV`). Failure leaves the state unchanged by the form of `Outcome` |
| C-14-RUNS, -KR | **Def** | `allowedC`, `opExcluded` (the five owner-mode MO forms), `KReach`; `kreach_steps`, `kreach_stepX` | E-Own: exclusions are checked on the written operations against the pre-state |
| C-14-TMPL | **Def** | `Tmpl` (11 components + `eta`, `entCol`), `Tmpl.lamDisjoint` | λ and Λ_w are predicates on core results |
| C-14-ACC | **Def + spec** | `Acc`, `acc_def` (by `rfl`) | `∃K ∀A, AdmAlloc A → …`. `AdmAlloc` is FS-0 admissibility. `admAlloc_A0` shows an admissible allocator exists, so `∀A` is not vacuous |
| C-14-A0 … A5, T1, T2, STRICT | **Def** | `A0` (fields `init`, `vk`, `seals`, `strictG`), `A1` (`local_`, `defined`, `equiv`, `ents`), `A2`, `A3`, `A4`, `A5`, `T1`, `T2` | A3(a) "returns ok" is read as "ok for every admissible mint choice". `inadmissible` is not a core label, and it is excluded by the allocator |
| C-14-A6, -ACCG, -ORD | **Absent** | — | need C-12 |
| S-CONV | **Def** | `Spec.Sigma`, `Spec.entsOK`, `Spec.closed` | |
| S-KV | **Def + spec** | `SKV`, `invKV`, `kvOps`, `kvObs`, `kvPut_spec`, `SKV_total`, `SKV_detFail` | `SKV_closed` and the `SKV_ops` vec are open |
| S-REGF | **Def (deviation)** | `RegF`, `orbI`, `iter` | `Inv_RegF` is taken as `[]`. Th-NV's reduction does not use A1(ii), so this only weakens a hypothesis that is not used |
| S-FA | **Spec, proved** | `fA`, `orb`, `orb_fA`, `fA_recovers` | exactly the row's statement, for `t ≥ 1` |
| S-KMAP | **Vec (concrete)** | `KMapRun.codePut`, `codeRemove`, `qDl` (point delete), `qIn`, `TKV` (¬∃ form), `script` (repaired form), `kmap_repaired_runs` | `KMap : Tmpl`, `TKV_T2` and `TKV_cost` are not written. `T_KV`'s installation check passes on the concrete run |
| S-TB, S-GR, S-TR, S-TR-AUX, S-TR-ROOT, S-TK, S-CL, S-KBLOB, S-KJUNK, S-KSLOW, S-RHASH | **Absent** | — | not attempted |

## Part B: phase-2 theorems

"Matches" means the Lean statement is the §4 statement, or implies it, with no extra hypothesis.

| Row | §4 target | Lean | Proved? | Matches §4? | Status |
|---|---|---|---|---|---|
| B-T12 | MC-T12′ | `not_acc_kv_lit` (refutation, Model-C4.3) | **refuted** | The refutation is unconditional: any reachable Γ (σ_g included), any κ | **False as encoded (K1).** Repaired model: open, with concrete non-vacuity from `kmap_repaired_runs` |
| B-T13 | MC-T13 | — | no | — | Open. False in Model-C4.3 by `frozen_lit_static` [hand] |
| B-T20 | MC-T20 | — | no | — | Open. False in Model-C4.3 by `frozen_lit_static` (`addVertex`) [hand] |
| B-T23 | MC-T23 | — | no | — | Open. False in Model-C4.3 (`insert`) [hand]. Needs a `Total` head (E-T22) |
| B-T24 | MC-T24 | — | no | — | Open. False in Model-C4.3 (A0(ii) against A1(iv); frozen rows are always empty) [hand] |
| B-T11 | MC-T11 Th-NV | `thnv_core`, `thnv_traj`, `thnv_traj_exists`, `thnv_alpha`, `orb_fA`, `fA_recovers` | Lean-core part: yes | **No:** "computable" is not expressible in core Lean. The proved statement is the reduction (every successful-witness trajectory decodes `orb_f`), and it needs `ν = strict` (the §4 route also uses A3(a) unconditionally). The existence of an uncomputable `A` is [Known] | **Partial** |
| B-T10b | MC-T10b Th-G | — | no | — | Open. `coreEquivariant` and `mintRenaming` (other agent, C43/Equiv*) are now available. The proof needs A1(iii), A2, A4 and `invoke_ren` on K-reachable states |
| B-T16 | MC-T16 (a, b1, b2′) | — | no | — | Open. Needs the C-12 apparatus (S-runs, annotated references, `T_R`, `w_ρ`, charges, host and induced runs). That is about 25 part-A rows, none of which exists yet. Not infeasible in core Lean (`Nat.log2` exists, and limits can be stated as ∀ε∃N over ℕ). In Model-C4.3 `K_blob`'s frozen script cannot install its blob code either: K1 applies to every frozen template whose code names its own head |
| B-T22 | MC-T22 (a–c) | — | no | — | Open (as B-T16). As encoded in Model-C4.3: vacuous or false, because §3.6's scripts are not commits (K1-T22) |

## Non-vacuity (N2-style)

| Theorem | Hypotheses satisfiable? | Witness |
|---|---|---|
| `not_acc_kv_lit` | yes. Γ = `genesis` is reachable (`Steps.refl`), and the `∀A` of `Acc` is not vacuous | `admAlloc_A0` (admissible allocator: mints above every allocated, live or literal Ident, in request order) |
| `frozen_unsealed`, `frozen_rows_const` | yes | reachable states with frozen heads exist; `kmap_lit_rejected` shows the sealing batch is rejected |
| `frozen_lit_static` | yes for its premises separately. Their conjunction is what `not_acc_kv_lit` refutes, so the lemma is used only to derive a contradiction | — |
| `metaCommitR_base`, `inv_frozenX` | yes | `kmap_repaired_runs` (an admitted repaired meta-commit that seals a frozen head) |
| `orb_fA`, `fA_recovers` | yes (`t ≥ 1`) | — |
| `thnv_core` | conditional on `Acc … (RegF f)`. Whether that holds for some f (for example a computable orbit, L-33) is not proved | the trajectory existence is proved from A3(a), not assumed |
| `SKV_total`, `SKV_detFail` | yes (`init` ∈ Σ) | `kvPut_spec` |
| `kmap_repaired_runs` | closed term | — |

## Encodings (accepted, recorded)

- **E-SSt / E-Out / E-Lab / E-Slot / E-Alloc / E-Own:** as documented in the header of `Framework.lean`.
- **E-A3:** A3(a)'s "returns ok" holds for every admissible mint choice: ok, or `inadmissible` (not a core label), or, when ν = up-to-veto, a veto by guards under grants on `V_K`.
- **E-Step:** positive results are to be proved over `StepX` (any admitted invocation, or any admitted resolved meta-commit). `StepX` contains both models' step relations (`stepX_of_step`, `runC_stepX`). `Good`, Inv-SEAL and Inv-FROZEN hold along it (`stepX_good`, `stepX_seal`, `inv_frozenX`).

## Next round

1. Prove `acc_kv_kmap` on Model-C4.3′. This needs:
   - an invariant `KInv`;
   - symbolic evaluation of `invoke` for `code_put` and `code_remove` on arbitrary K-reachable states (the point `Dl`, and `In` under `T_KV`);
   - `TKV_T2`;
   - A1(iii) from `invoke_ren`.
2. Encode `S_TB`, `S_GR`, `S_TR` and `S_tk`, and turn the [hand] Model-C4.3 refutations into Lean instances of `frozen_lit_static`.
3. Build the C-12 rows, then MC-T16 and MC-T22.
4. Prove Th-G from `coreEquivariant` and A1(iii).
5. Decide on the FS-6 Edit (K1). Until it is adopted, every frozen accommodation target in §4 is false as written.
