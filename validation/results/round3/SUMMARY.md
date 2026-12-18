# Stage D, round 3: summary

- **Frozen version:** C-5.6 v1 (`foundations/frozen/C-5.6-v1/C-5.6.md`), freeze commit 045c877, tag `freeze/C-5.6-v1`, SHA-256 of the committed blob `31b3bc1d…cad72a`. The frozen files were not modified.
- **Challenge sets** (sealed before the freeze, disclosed after it, commit e2f498c; hashes match `validation/commitments.md`):
  - withheld v3: C1–C12, recorded as V3-C1..V3-C12 (`validation/disclosed/withheld/challenges-v3.md`, SHA-256 `AAF74144…`);
  - blind invention v3: I1–I8, recorded as V3-I1..V3-I8 (`validation/disclosed/blind-invention/inventions-v3.md`, SHA-256 `DDCCD714…`).
- **Method:** one validation agent per batch of three or four cases, at most two agents at a time, using only the frozen spec's mechanisms. Lean files were checked one at a time with `scripts/leancheck.ps1` (20 GB cap, stops Lean when free RAM falls below 5 GB) under a shared lock. The orchestrator scanned every Lean file for `sorry`/`admit`/`axiom`/`native_decide` (none outside comments) and spot-checked the witness theorems of V3-I3 and V3-I8. The general acceptance criteria 1–9 of the withheld set were applied to the inventions by analogy (declared in each result).
- **Commits:** f180ea3, 5ed32fc, 37a435a, 568d2dc, 412bf43, dbcf4c2.
- **Date:** 2026-12-18.

## Outcomes

| Id | Structure | Outcome | Main reason / limit |
|---|---|---|---|
| V3-C1 | Monoid-annotated 2-3 finger tree | Not accommodated (inherent) | The monoid is a function argument; C-5.6 has no function-valued arguments. |
| V3-C2 | Cuckoo filter with deletion and victim slot | Accommodated (informal) | Cost bounds stated at meta level only (see Stage E question Q1). |
| V3-C3 | Link-cut tree | Accommodated at unacceptable cost | The encoded template reproduces the example run on the C5 machine but costs Θ(depth), up to Θ(n), per operation against amortised O(log n). The only design that could meet it (`K_lct`) is sketched, not encoded, and would need client witnesses per splay. |
| V3-C4 | Suffix automaton, online | Accommodated (informal) | The challenge's invariant 4 is false at n = 1 (noted, not grounds for ill-posed). |
| V3-C5 | LSM-tree with merge operators, range tombstones, WAL, leveled compaction | Accommodated (informal) | The iterator run on the C5 machine was killed for memory (11.8 GB) and is **not machine-checked**. Cost at meta level only (Q1). |
| V3-C6 | Segmented inverted index, NRT search, commit points | Not accommodated (inherent) | BM25 needs logarithm, division and reals (L-12). |
| V3-C7 | ARIES-recoverable B+-tree | Accommodated (informal) | — |
| V3-C8 | ABD multi-writer atomic register | Not accommodated (inherent) | Linearizability over overlapping operations: serial commit stream (L-1), no concurrent histories (L-18). |
| V3-C9 | Multi-value register with dotted causal contexts | Accommodated (informal) | Obligations proved over reachable states. |
| V3-C10 | Michael–Scott queue with hazard pointers | Not accommodated (inherent) | L-1/L-18, and no progress (lock-freedom) vocabulary. |
| V3-C11 | fsync error semantics ("fsyncgate") | Accommodated (informal) | All six obligations machine-checked at S level. Finding: FS-16 FA-1 (honest flush) is exactly the assumption fsyncgate violates. |
| V3-C12 | Leases with pauses, clock drift, fencing tokens | Accommodated (informal) | Fencing safety and token monotonicity machine-checked for every run. No clock (L-13): real and local time are environment data advanced by a drift-guarded `tick`. |
| V3-I1 | Graceful-Forgetting Ledger | Accommodated (informal) | Obligation 6 ("no residue on disk") cannot be stated: FS-16 hides the disk image. |
| V3-I2 | Twin-Inverse Permutation Store | Accommodated at unacceptable cost | `order()` is an lcm; query outputs are polynomially bounded, so it must be maintained, costing Θ(n) per swap against O(1). |
| V3-I3 | Preisach Memory Bank | Challenge ill-posed | Machine-checked witness: `memory()` is not a function of the declared state. |
| V3-I4 | Equitable Kempe-Coloured Store | Accommodated (informal) | Component listing up to O(n·(n+\|E\|)); the invention gives no bound. |
| V3-I5 | Tolerance-Chained Identity Store | Accommodated at unacceptable cost | No spatial index (R-COST), cost off by a factor of n; general monoid M needs folds (L-105, L-12). |
| V3-I6 | Quantile-Contract Multiset | Accommodated at unacceptable cost | O(\|C\|·distinct) against O(\|C\| log m); `Breach(ids)` must be success-shaped because FS-13 failures carry no data. The C5-machine example run timed out and is **not machine-checked**; it is checked at S level. |
| V3-I7 | Homotopy-Class Route Store | Accommodated at unacceptable cost | Free reduction needs an IFP over pairs, and there is no Int→Str key hashing; the L₅ template is design-only. |
| V3-I8 | Tiered Retention Composite | Challenge ill-posed | Machine-checked witness `ex_watermark_conflict`: after the first `append` in Durable mode, the literal `durable_watermark` is −1 but the invention says it equals `nx − 1` = 0. Under the minimal repair the obligations are checked at S level; Volatile mode is not expressible (FS-16 has no non-durable tier). |

## Totals

| Outcome | Withheld (12) | Inventions (8) | All (20) |
|---|---|---|---|
| Accommodated (machine-checked) | 0 | 0 | 0 |
| Accommodated (informal) | 7 | 2 | 9 |
| Accommodated at unacceptable cost | 1 | 4 | 5 |
| Not accommodated (construction failure) | 0 | 0 | 0 |
| Not accommodated (inherent) | 4 | 0 | 4 |
| Challenge ill-posed | 0 | 2 | 2 |

No case is "machine-checked" because the accommodation clauses A0–A6 of FS-14 are themselves informal; the machine-checked parts of each result are listed in its file.

## Limits that bit (input to Stage E)

- **Expressiveness of operations:** no function-valued arguments (C1); no division, logarithm, reals or Int→Str (C6, I5, I7; L-12 in its amended form); no product/lcm aggregate (I2); no folds of a general monoid over unbounded sets in observers (L-105; I5).
- **Concurrency and time:** serial commit stream and no concurrent histories (L-1, L-18; C8, C10); no progress vocabulary (C10); no clock (L-13; C12, worked around with environment time).
- **Cost:** no ordered, range, spatial or rank index and no amortised or probabilistic grades (R-COST, R-ORD; C3, I2, I5, I6).
- **Failure and persistence:** FS-13 failure labels carry no data (I6); FS-16 cannot declare a volatile tier (I8) or state erasure/no residue (I1); no model of silent data corruption; FS-16 FA-1 is an assumption real fsync breaks (C11).
- **Observers:** observers cannot change state; no I/O.
- **Relieved, mostly:** L-70 in its original form (unbounded structured arguments) bit in no round-3 case; V3-C1 records a new form of it (function-valued arguments). L-12 is relieved by `·` except as listed above. [Corrected after F-028.]
- **Stage E grading decisions** (F-028, `research/findings/F-028-stage-e-failure-analysis-C56.md`) move V3-C5 and V3-I1 to "Accommodated at unacceptable cost"; the result files above are left as graded.

## Open question for Stage E

- **Q1 (criterion 5 strictness).** Does a cost bound proved only at meta level (about the template, not as an FS-12 grade) satisfy acceptance criterion 5? If not, V3-C2 and V3-C5 move to "Accommodated at unacceptable cost".
