# R2-P-B2: corruption, stale and misdirected writes (detect, correct or report, never lie), regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E). Disclosed case: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R2-P-B2.md`; not changed by F-028: **Accommodated (informal)**, with the finding that FS-16 admits a lying backend (`cow_admissible_but_lies`; R-INT not met) |
| **C-6 verdict** | **Accommodated (informal), unchanged**. Sub-item: integrity becomes **claimable** through FA-6′/SC-INT, but only for the per-block-detectable part of B2's faults. **K2 (stale) and the stale half of K3 stay outside every admissible CM** |
| PREDICTION row | §4.9.1 **row 11**: "P-B2 R-INT gap … [Hyp] integrity becomes claimable; `cow` claims nothing; `vcow` can claim it; Δ-P5; medium; Miss if: otherwise" |
| Prediction | **Partial miss.** "Integrity becomes claimable" and "`cow` claims nothing" hit. "`vcow` can claim it" holds only for K1 (restricted to never-valid contents) and K3's misplaced copy. It **fails for K2 and K3's stale target**, which B2 requires explicitly. Verdict unchanged |
| Lean | none new. Round 2's `Validation/PB2/Detect.lean` was read [Src], not re-run |

**Labels.** [Text] · [Src] · [IA] · [MC, as reported] · [Unres], as in `R2-P-A1.md`.

## 1. Which C-6 changes touch the case

The shared FS-16 reading is in `R2-P-A1.md` §1. The deciding change is **Δ-P5** [Text]:
- **FA-6′ DeclaredCorruption** (A85, A86). This is a **block-local** CM: corruption replaces the durable content of some non-pending blocks. It requires **per-block detectability**: "No corrupted content of a block `b` is a content that `b` can hold without corruption, in any execution under the declared crash model." It also requires **PerfectDetection** (the G-3 analogue).
- **SC-INT** (A87, A88). The backend verifies every block it reads; a rejected block means repair from redundancy or fault (D7). Under these conditions D1 and D2′ hold with CM corruption.
- **R-8's L-122**: "Rollback-type corruption is outside every admissible CM."
- A CM is declared "if any" (A41), so a backend that declares none claims nothing about corruption.

## 2. Case-specific check

**B2's faults against FA-6′** [IA, from the case text, lines 292–296, and `Detect.lean`'s header]:

| Fault | Per-block detectable (FA-6′)? | SC-INT claimable by `vcow`? |
|---|---|---|
| K1 bit corruption: "content replaced by an arbitrary different value" | only for replacement contents that the block can never hold. "Arbitrary" includes earlier valid contents, which are not detectable per block | **yes for that restriction.** The CM must exclude valid contents, and PerfectDetection replaces B2's "≤ 2^-w" statement for the checksum |
| K2 lost write: `a` holds "its previous, self-consistent content" | **no**: that content is one `a` held without corruption in this very execution. This is rollback-type corruption | **no**: outside every admissible CM (L-122, R-8) |
| K3 misdirected write, target side: `a` keeps its previous content | **no** (as K2) | **no** |
| K3 misdirected write, landing side: `a′` receives a block that belongs at `a` | **yes** if the check binds the address, as `vcow`'s address field does [Src] | **yes** |
| K4 zeroing | only if the all-zero content is never a valid content of that block in any execution. `vcow`'s block type has a `zero` constructor [Src: `VB.zero`, `Detect.lean` line 56]. Whether some execution leaves a block holding `zero` without corruption (for example in an initial image) was not checked | **[Unres]**: yes iff `zero` is never a valid content of the block. `fault_k4` (deterministic detection) is a backend theorem either way [MC, as reported] |

**What `vcow` proves.** Round 2's `vcow` detects K2 and K3 deterministically **through parent-held generations and tags**: `fault_k2`, `fault_k3`, `k2_after_commit`, `k3_after_commit` [MC, as reported]. That mechanism is not per-block: the check of a page uses the root's active generation. FA-6′ requires detectability by the block's content alone. So `vcow`'s K2/K3 guarantees remain **backend theorems outside FS-16's claims**, as in the baseline. They are not SC-INT claims.

**`cow`.** It declares no CM, so it claims nothing about corruption. `cow_admissible_but_lies` is still true of FS-16-admissible backends that declare no CM [Text; MC, as reported]. What changes is that FS-16 now **offers** a claimable integrity clause. A backend that declared a CM containing K1 and then returned wrong data would violate SC-INT.

**Other conditions.**
- `vcow` is proved under FA-1/FA-2 (HonestFlush, CrashSubset) [Src]. Under an FA-1′ deployment the A34 reduction applies [IA].
- SC-INT's "rejected block → repair or fault (D7)" compared with B2's per-read `IntegrityError`: B2 allows refusing the reads that depend on the damaged block. Whether a per-read refusal counts as a D7 fault is not stated in C-6 [Unres]. `vcow`'s root replicas give repair for root faults (`fault_root`) [MC, as reported].

| Obligation | Baseline | C-6 |
|---|---|---|
| K1–K4 detection/correction by `vcow` | MC (generic) | unchanged as backend theorems |
| FS-level glue | IA | SC-INT claimable for K1 (restricted) and K3's landing side only; K2 and K3's target side rollback-type, outside FS-16 |
| `2^-w` bound | IA | under SC-INT it becomes PerfectDetection, an external assumption. B2's probabilistic statement is still a backend-level analysis |
| `cow_admissible_but_lies` | MC; true of the frozen contract | still true for CM-less deployments |

## 3. Regression?

None: the verdict rests, as before, on a chosen backend (`vcow`). The R-INT gap **narrows** for K1, and **stays open by design** for K2 and K3: C-6 classifies stale and misdirected-stale contents as rollback-type corruption, which no admissible CM may contain. Row 11 is a partial miss for that reason.
