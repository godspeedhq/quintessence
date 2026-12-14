# Stage D result: P-B3, interrupted, nested and repeated recovery (idempotence, decision stability, bounded resources)

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §B3; SHA-256 `f23f5fad…9569`, equal to the committed hash |
| Template | None of its own. B3 is a property of recovery, which sits in the backend below the core. It is stated once for every state type (so for B1's accounts and for every A-representation) |
| Lean | `Quintessence.Validation.PB3.Nested` (checked: 0 errors, **peak 259 MB**, 2 s); `Quintessence.Validation.PB3.Patch` (checked: 0 errors, **peak 305 MB**, 4 s) |
| **Outcome** | **Accommodated (informal).** The idempotence and decision-stability halves of B3 are **guaranteed by the frozen spec itself**. FS-16 D6 together with SC-5/SC-6 (`RepairSafe`, `RepairCompletes`) is exactly restartable recovery. From `Correct fm M` alone, for **every** failure model and **every** admissible backend, the following is machine-checked (`b3_nested`, `b3_depth3`, `b3_idem`). The member of `Allowed(m₀)` is fixed by the crash image itself. Every image produced by crashing recovery after any of its actions, at **any** nesting depth (B3's depth 3 included), recovers that member. Every completion yields it, and `α(recover(recover m)) = α(recover m)`. **The resource half is not in the frozen spec.** FA-4 assumes an unbounded address space, and D7 makes resource exhaustion a *fault*, so FS-16 allows a recovery that fails with `NoSpace` or never resumes (L-50). It is delivered only by backends. Shadow-root CoW recovers with **zero** actions (`cow_repair_nil`). The repository's whole-state redo log recovers within its layout, but with `|state| + 4` actions (`redo_repair_length`), which is **not** independent of the structure size. A **new backend below the core**, the incremental redo log `predo`, is proved admissible (`predo_correct`, FA-1/FA-2). Its recovery issues **≤ m + 4** actions for `m` log entries, the un-checkpointed region (`repair_length`), and writes only blocks the recovered state already owns, never a log or free block (`repair_bound`). So it cannot fail for lack of space at zero free blocks. Informal: the transport to F₄.₉ states (`comap`), D_T for a recovery that *writes* (only `cowT`, which writes nothing, is proved under D_T), and the uncounted reads |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control, and the model's prior knowledge of ARIES-style redo recovery and of shadow paging was not removed. The construction uses only FS¹¹ and the candidate-neutral persistence model. No frozen file or existing file was changed. P-B3 was built on its own. It cites P-B1's `cowT_correct` by name only: Validation modules are not built, so they cannot import each other.

## 1. Subject and the frozen failure model

**The subject.** B3 starts from a crash image `m₀`, either from B1 or from an A-challenge's failure semantics. It runs `recover`, crashes it after every one of its primitive actions, recovers again with crashes again, to depth 3, and then completes. In the persistence model:
- `m₀` is `CrashAfter fm d (M.prog d s') k m₀`, a crash at **any** action `k` of **any** commit `s → s'` from a clean image. Its allowed set is `Allowed(m₀) = {s, s'}`, or `{s'}` once `ackAt ≤ k`. This is B1's set and the A-challenges' crash set (D1–D3).
- A crash during recovery is `CrashAfter fm e (M.repair e) kᵢ e'`, for every `kᵢ` and every crash outcome `fm` admits. A chain of these is `Interrupted fm M m₀ e`, of any length. Depth 3 is the instance `b3_depth3`.
- The final fault-free recovery is `Exec fm ⟨e, []⟩ (M.repair e) dev`.

**Each B3 failure, against the frozen spec:**

| B3 element | Expressible in the model? | Frozen spec | Treatment here |
|---|---|---|---|
| Crash (D) at every action of recovery, nested | Yes (`Interrupted`, `CrashAfter … (M.repair e) …`) | **Handled**: D6, SC-5, SC-6 | MC, generic |
| Crash (D_T) during recovery | Yes (`fmDT`, P-B1) | Handled by any backend admissible under D_T (FS-16.5's first sentence) | MC generic in `fm`. The only D_T backend, `cowT`, writes nothing during recovery |
| Service termination | Same crash relation (P-B1 §1 item 3) | Handled | IA |
| Zero free blocks at `m₀`; recovery within reserve `r`; never `NoSpace` | **No**: `Img V = Nat → V`, unbounded (FA-4 "unbounded address space"; F-010 limitation) | **Assumed away** (FA-4). Exhaustion is a D7 fault, so FS-16 **permits** a recovery that faults or does not resume (L-50) | Stated as a **footprint** theorem about a backend: the set of addresses recovery writes, inside a fixed format-time layout |
| Recovery action count `≤ f(un-checkpointed region)` | Writes and barriers yes (`(M.repair e).length`). **Reads no**: the device model has no read action | Not addressed (FS-12 counts E₀ steps, not device actions) | Backend theorem on writes + barriers; reads argued |
| No client served until a recovery completes | `SysReach`'s crash rule continues only after a complete repair | FS-16.4: responses are released only at quiescent configurations | IA (structural) |

So B3 asks of the frozen spec two different kinds of thing:
- **The safety part:** idempotence, decision stability, and an outcome in `Allowed(m₀)` at every depth. The spec guarantees this for every admissible backend.
- **The resource part.** The spec deliberately does not express it. It assumes it away (FA-4) and classifies its failure as an allowed fault (D7).

**Interpretation choices.**
1. **Decision point.** Every admissible backend has a recovery that decides nothing: `recover m₀` already denotes the member, and SC-5 keeps it. The declared durable decision point is therefore **the end of the crash**, before recovery's first action. Every attempt has passed it, and B3's stability clause becomes "every completion yields `recover m₀`". This is the strongest reading, and G5 allows narrowing. For the redo backends the decision was made durable by the commit's header write. For `cow` it was made by the root write.
2. **Reserve `r` and "zero free blocks".** A backend with a fixed layout pre-allocates its areas. For `predo` with capacity `C` pages, the layout is blocks `0 .. 2C+1`:
   - the header (block 0);
   - the home metadata (block 1);
   - the home area: even blocks `2 .. 2C`;
   - the log area: odd blocks `3 .. 2C+1`.

   The declared reserve is the log area plus the header, `r = C + 1`. "Zero free blocks" means the home area is full. Recovery writes only the header, the home metadata and home pages `j < |r|` (`repair_bound`), so it uses no free block and not even the log area.
3. **`f`.** `f(m) = m + 4` for `predo`, where `m` is the header's entry count: the un-checkpointed changed pages. The actions are `m` page writes, the home metadata, the truncation, and two barriers. For `cow`, `f = 0`.
4. **Reads.** `pRepair` reads only block 0 and the `m` log entries (by inspection of its definition), so `m + 1` reads, also within `f`. `recover` *as the abstraction α* reads the whole state. That is the denotation, not recovery's work (IA).

## 2. Construction

### 2.1 Generic (every admissible backend; `PB3.Nested`)

No construction is needed. The theorems take an arbitrary `fm`, `M` and `Correct fm M`:
- `b3_nested`: there is a single `r` with `recover m₀ = some r`, `r ∈ {s, s'}`, `r = s'` once acknowledged, and for every `e` with `Interrupted fm M m₀ e`: `recover e = some r`, and every complete recovery from `e` ends clean with `r`.
- `b3_depth3`: B3's literal schedule `m₀ → m₁ → m₂ → m₃ → completion`, with every `kᵢ` arbitrary.
- `b3_idem`: two successive complete recoveries give the same state and a clean image.
- `exec_exists`: under FA-3 every finite program has a complete execution. Recovery terminates, with exactly `(M.repair e).length` actions.

### 2.2 Backends and their recovery resources

| Backend | Admissible under | Recovery writes | Recovery actions | Meets B3's size bound? |
|---|---|---|---|---|
| `cow` (spec's own) | FA-1, FA-2 (`cow_correct`) | none | 0 (`cow_repair_nil`) | yes |
| `cowT` (P-B1) | D_T with SA (`cowT_correct`) | none | 0 (by definition, `repair _ := []`) | yes |
| `redo` (spec's own) | FA-1, FA-2 (`redo_correct`) | blocks 0, 1, `homeA j` for `j < \|r\|` (`redo_repair_footprint`) | `≤ \|r\| + 4` (`redo_repair_length`) | **no**: the log holds the whole state |
| **`predo`** (new, `PB3.Patch`) | FA-1, FA-2 (`predo_correct`) | blocks `< 2\|r\| + 2`, never a log block (`repair_bound`) | **`≤ m + 4`** (`repair_length`) | **yes** |

**`predo`** (incremental redo log; full description in the file header):
- **Commit** `s → s'` from a clean image `d`:
  - `es := delta d 0 s'`, the pages whose home block differs (`delta_changed`, `delta_length`: `|es| ≤ |s'|`);
  - log entries `entry j x` at `logA i`; barrier;
  - header `logged |s'| |es|`; barrier; **acknowledge**;
  - patch the home area and write `home |s'|`; barrier;
  - header `clear`; barrier.
- **α:** if logged, the home area *read through the patch* (`applyW img (patchW n es)`); otherwise the home area.
- **Recovery:** steps 3–4 from the logged entries.
- **Why it is restartable** (`patch_absorb`): a block that the patch writes does not depend on the image underneath (`applyW_indep`). So any partial application of the patch, in any subset, order or repetition (FA-2), is absorbed by α.
- A commit writes `2m + O(1)` blocks for `m` changed pages, **not** `Θ(|s'|)` (`prog_bound` bounds the footprint; the count is by inspection).

## 3. Obligations

### 3.1 B3's obligations

| Obligation | How | Status |
|---|---|---|
| Final α after fault-free completion ∈ `Allowed(m₀)` | `b3_nested`, `b3_depth3` (also `crash_event`) | **MC** (generic) |
| Crash after **every** recovery action `q_u`, every D/D_T outcome | `CrashAfter fm e (M.repair e) kᵢ`, for all `kᵢ : ℕ` and all images `fm` admits | **MC** (generic in `fm`) |
| Nesting to depth 3 | `b3_depth3`; any depth: `Interrupted` | **MC** |
| Start state: any crash state of B1 or A1–A5 | Any `CrashAfter` image of any commit, any state type `σ` | **MC** (generic); hosting per A-challenge as in their results |
| Decision stability (declared point) | Point = end of the crash; every completion yields `recover m₀` (`b3_nested`) | **MC** |
| Idempotence `α(recover(recover m)) = α(recover m)` | `b3_idem` | **MC** |
| Intermediates `m'`: `α(recover(m')) ∈ Allowed(m₀)` and stable | `b3_nested` (every `Interrupted` image) | **MC** |
| Termination | `exec_exists` (needs FA-3) | **MC** |
| Resource: within reserve `r`, never `NoSpace`, at zero free blocks | Not expressible in FS-16 (FA-4). Backend: `cow` writes nothing; `predo` writes only header, home metadata and home pages of the recovered state (`repair_bound`, second conjunct); `redo` likewise (`redo_repair_footprint`) | **MC (backend)**; **assumed away** by the frozen spec |
| Resource: `≤ f(un-checkpointed region)` actions | `predo`: `≤ m + 4`, and `0` from a clean image (`repair_length`); `cow`: 0; `redo`: `≤ \|r\| + 4` (fails size independence) | **MC (backend)**; reads IA |
| "Works only because recovery cannot crash" (G3 FAIL) | Not used: every theorem quantifies over crashes inside recovery | **MC** |
| No client served before a recovery completes | `SysReach` continues only after `Exec … (M.repair e) dev`; FS-16.4 releases only at quiescence | IA |
| Service termination | Same crash relation | IA |
| `α` depends only on durable content | `α = recover`, a function of the image | **MC** (by construction) |
| Finite, complete case split (G4) | Symbolic over all `k`, `kᵢ`, images, depths | **MC** |

### 3.2 FS-16 contract and failure assumptions

| Item | Finding | Status |
|---|---|---|
| D6 Restartable recovery | Is SC-5 + SC-6. B3's idempotence and stability follow from them with no other hypothesis | MC (generic) |
| D1–D3 after nested recovery | `crash_event` / `b3_nested` give `{s, s'}`, and `s'` once acknowledged. With MC-T26 (fm-generic) this lifts to the committed sequence | MC + existing MC-T26 |
| FA-1, FA-2 | Hypotheses of `predo_correct` (and of `cow`, `redo`) | Declared |
| FA-3 | Used only for termination (`exec_exists`) | Declared |
| FA-4 | "Unbounded address space; resource exhaustion is a fault". **This is what removes B3's resource clause from the frozen spec.** | Assumed away (frozen); handled by backend |
| D7 / L-50 | A recovery that faults on exhaustion is **allowed** by FS-16 and forbidden by B3 | Gap: the frozen spec is weaker than B3 here |
| FA-5, FA-6, FA-7 | Not exercised | — |
| D_T for a writing recovery | `predo` is proved under FA-2 only. A torn header could mix `logged` and `clear`. SA plus a replicated header (as in `cowT`) is the obvious route; it is **not** done | Open |
| Transport to F₄.₉ states | `C44.Persist.correct_comap_spec` (fm-generic) gives `predo.comap enc dec` admissible on F₄.₉ states. Not instantiated | IA |

## 4. Costs

- **Recovery** (`predo`): `≤ m + 4` writes and barriers, and `m + 1` reads, where `m ≤` the number of pages changed by the in-flight commit. It is independent of `|state|`. From a clean image: 0.
- **Commit** (`predo`): `2m + 7` actions for `m` changed pages (`m` log entries, header, `m` patches, home metadata, truncation, four barriers). Computing `delta` compares `s'` with the home area. That is a read of `|s'|` blocks, which the model does not charge: `prog` is a function of the image. A real system knows its dirty pages from volatile state (IA).
- **Storage:** `2C + 2` blocks for capacity `C`. The reserve is `C + 1`.
- **E₀:** none. B3 touches no formula.
- With a sorted fact encoding, inserting one fact shifts later pages, so "changed pages" can still be `Θ(|σ|)` for some commits. `predo` is incremental at the **page** level. An encoding with stable page positions (for example, slots per fact) is needed for the A-challenges' per-commit bounds. That is not done (IA).

## 5. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | Recovery returns the member fixed by `m₀`, at any depth (MC) |
| 2 | Identity preservation | Unchanged: recovery restores the whole state (D1), so FS-16.7(3) applies |
| 3 | Relationship preservation | As for the hosted structure. Recovery is state-agnostic |
| 4 | Operational completeness | recover, repair and nested repair all modelled. Termination MC |
| 5 | Semantic correctness | `Allowed(m₀)` exactly, ack ⇒ `s'` (MC) |
| 6 | Invariant preservation | Every recovered state is a committed state (D1, MC-T26), so FS-8 invariants hold |
| 7 | Composability | Generic over every `fm`, every admissible `M` and every state type (MC) |
| 8 | Computational complexity | Recovery `≤ m + 4` device actions with `predo` (MC); 0 with `cow` (MC); `\|r\| + 4` with `redo` (MC, fails the size bound) |
| 9 | Storage complexity | Fixed layout `2C + 2`, reserve `C + 1`. Recovery allocates nothing (MC, backend) |
| 10 | Failure semantics | Nested crashes (D) at every recovery action, any depth: **MC, guaranteed by FS-16 itself**. D_T: MC for `cowT` (no recovery writes), open for `predo`. Exhaustion during recovery: **assumed away by FA-4**, handled by backends (MC) |

## 6. Machine-checked artefacts

- **Checked** with the watchdog (`scripts/leancheck.ps1`, 20 GB cap, 5 GB free-RAM floor), each file after its last edit:

  | File | Result | Peak | Time |
  |---|---|---|---|
  | `formal/lean/Quintessence/Validation/PB3/Nested.lean` | 0 errors | **259 MB** | 2 s |
  | `formal/lean/Quintessence/Validation/PB3/Patch.lean` | 0 errors | **305 MB** | 4 s |

- `#print axioms` (in the files):
  - `b3_nested`, `b3_depth3`, `b3_idem`, `exec_exists`: **no axioms**;
  - `redo_repair_footprint`, `redo_repair_length`, `predo_correct`, `predo_b3`, `repair_length`, `delta_length`: `propext`, `Quot.sound`;
  - `repair_bound`, `prog_bound`: also `Classical.choice`;
  - `delta_changed`: `propext`.
- Imports: only `Quintessence.Persistence.RedoLog` (and `.ShadowRoot` for `Nested`).
- Main declarations:
  - generic: `b3_nested`, `b3_depth3`, `b3_idem`, `exec_exists`, `b3_allowed_any_depth`;
  - existing backends: `cow_repair_nil`, `redo_repair_footprint`, `redo_repair_length`;
  - `predo`: `PBlk`, `patchW`, `pRecover`, `pRepair`, `delta`, `predo`, `applyW_indep`, `applyW_all_val`, `patch_absorb`, `ckpt_mid`, `ckpt_done`, `published`, `predo_crash`, `predo_correct`, `predo_b3`, `repair_length`, `repair_bound`, `prog_bound`, `delta_changed`, `delta_length`.
- No `sorry`, `admit`, `axiom` or `native_decide`. Nothing is `#guard`-only. No check was killed.

**Open / informal:**
- `predo` under D_T;
- the `comap` transport to F₄.₉ states;
- reads as device actions;
- the cost of computing `delta`;
- a page encoding stable under insertion;
- the release discipline during recovery (structural).

## 7. What this says about the foundation

- **Positive.** B3's central demands are already FS-16 D6. They hold for **every** admissible backend under **every** failure model, with no other hypothesis: idempotent, restartable recovery whose outcome cannot flip after any number of nested crashes. The proofs are a few lines on top of `RepairSafe`/`RepairCompletes`. The contract shape (recovery as `M.repair`, with crashes inside it quantified) was the right one.
- **Negative (precise).** The frozen spec says nothing about the **resources** of recovery:
  - FA-4 assumes an unbounded address space;
  - D7 classifies exhaustion as a fault;
  - so an FS-16-conforming implementation may fail to recover at zero free space;
  - the action count of recovery is not a notion in FS-12 or FS-16.

  B3's resource clause is therefore met by **a choice of backend**: `cow` (0 actions) or the new `predo` (`m + 4`). It is not met by the spec, and not by its own redo backend, which fails the size independence.
- **Suggested contract (for a future candidate, not applied).** Add to FS-16.4 an optional resource clause: "`M.repair e` writes only addresses in a footprint fixed by the layout and the recovered state, and has length bounded by a declared `f` of the un-checkpointed region". Both are properties of `M` that the persistence model can state, as `repair_bound` and `repair_length` do here.

> **Orchestrator-style note (per the P-B2 precedent).** The positive resource result depends on a **new backend below the core** (`predo`). Its admissibility is proved against the frozen FS-16 contract, which takes the backend as a parameter, so it adds no core primitive. What C-4.12 itself guarantees is the safety half of B3 (idempotence, decision stability, outcome in `Allowed(m₀)` at any depth). The resource half ("never `NoSpace`", "≤ f(un-checkpointed) actions") is guaranteed only by the chosen backend (`cow` or `predo`). The frozen spec assumes it away (FA-4) and permits its failure as a fault (D7).
