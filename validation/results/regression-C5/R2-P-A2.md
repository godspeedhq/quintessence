# R2-P-A2: MVCC with snapshot isolation, time travel and horizon GC, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §A2 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-A2.md` (against C-4.12 v1): **Accommodated (informal)** |
| Lean | none new. Round 2's `PA2.SI` (partly kernel-checked on L0E), `PA2.Crash` and `PA2.Vacuum` (never checked), `PA1.MediumD` (checked) were not re-run |
| **Outcome on C-5.6** | **Accommodated (informal)**, carried over |

## 1. Why it carries over

Round 2's template `K_mv` is **atom-only**: every operation takes atoms, there are no witnesses, and it uses no `·`, `++`, `ser`, `H` or let.

**Machine side.** By `invoke_up_L0E5`, `metaCommitR_up_L0E5` and `reachableR_up_L0E5` [MC-C5], its round-2 kernel runs on L0E embed into C-5's machine with the same labels, post-states and outputs (SUMMARY-round2.md §2). That covers the write-skew history (both commit) and the lost-update history (the second aborts). Applying the theorems to these runs is [IA]; they were not re-run.

**FS-16 side.** FS-16 is unchanged except for one disclaimer sentence in FS-16.5 (C-5.6 §3.1(j)). FA-1..FA-7 are C-4.12's (§1.0F F-61, EXACT). So every crash obligation that round 2 derived from D1–D7 for every admissible backend still holds [IA]. `MediumD` (D = FA-2 at block granularity) is a lemma about the medium, independent of the candidate.

## 2. Obligations

| Obligation | Round-2 status | C-5.6 status |
|---|---|---|
| SI exact: write-skew allowed, lost update rejected | kernel-checked on L0E | transfers [IA instantiation of MC-C5 embedding] |
| V1, V2, V3, V4, vacuum safety | IA | unchanged [IA] |
| crash: S ⊇ acked, ⊆ requested, no holes; timestamps after recovery | IA from FS-16 + MC `MediumD` | unchanged |
| `as_of` logarithmic in versions of `k` | IA: needs a jump-pointer chain, not encoded (the encoded template is linear) | unchanged. LET-Σ/CAT give no search structure. FS-12.7 still has hash indexes only, and range indexes are deferred to R-COST (C-5.6 §5) |
| commit writes O(\|W_T\|) + O(1) blocks | not expressible in FS-12; only the whole-state backends are proved | **unchanged.** R-INT and R-COST are deferred (C-5.6 §5), so with the proved backends alone the grade would be *unacceptable cost*, as in round 2 |
| D_T | outside FA-2 | unchanged |
| shared subresults (round 2 §4: no `let`) | recomputed per inserted fact | **narrowed**: C-5.6's let binds aggregates (Σ, CAT) once per binding of the query prefix (Δ9). General subformula sharing is still absent [IA]. No grade claim changes |

**Cost.** Round 2's positive grade claims survive: the input allowance only enlarges right-hand sides (C-5.6 §3.1(d)) [IA]. Round 2 made no negative FS-12.9 grade claim for P-A2. Its "unacceptable with the proved backends" is a backend observation, outside FS-12.9.

## 3. Regression?

None.

**Limits that still bite:**
- No proved incremental backend (R-INT is not met).
- Device-block bounds are inexpressible in FS-12.
- No range index (R-COST).
- D_T.
- χ = nc is unencoded (L-96).
