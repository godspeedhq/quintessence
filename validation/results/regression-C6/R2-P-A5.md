# R2-P-A5: append-only verifiable log (RFC 6962), regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E). Disclosed case: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R2-P-A5.md` (as graded: informal, conditional on U-8) read under F-028: D-3 accepts U-8 (G-3, with T3's CR reduction an external, undischarged obligation); D-6 (G-6) gives **Accommodated at unacceptable cost**, because the O(1) amortised block-write bound rests on an argued incremental backend |
| **C-6 verdict** | **Accommodated at unacceptable cost, unchanged**. One **new cost sub-item miss attributable to C-6 (Fix 96)**: proof generation as a witnessed read-only operation fails A6-w (§2). The category does not change |
| PREDICTION row | §4.9.3 blanket row (P-A5) |
| Prediction | **hit** on the verdict. The Fix 96 sub-item change is **not pre-registered** (§4.9.4 lists no P-A5 sub-item) |
| Lean | none (the baseline's `RegC5/R2/PA5/Spine.lean` evaluates L₅ guards that C-6 does not change; not re-run) |

**Labels.** [Text] · [Src] · [IA] · [Unres], as in `R2-P-A1.md`.

## 1. Which C-6 changes touch the case

The shared persistence reading is in `R2-P-A1.md` §1:
- FS-16 reduces to C-4.12's under D's declaration;
- every proved backend is whole-state, so G-6 still decides;
- Δ-K8 does not apply to the medium's block bounds, or to "proof generation O(log n) reads", because both are I/O of the construction's own storage [Text, A15; FS-0 B3].

Two C-6 changes do bear on this case:
- **FS-12.5, Fix 96** (A14): "A block that becomes live at `t̂` only to hold R's canonical output is not counted in `wlive_R`." It bears on A6-w for the witnessed read-only operations.
- **FA-6′ and SC-INT (Δ-P5)** (A85–A88). They bear on the corruption clause.

## 2. Case-specific check

| Baseline item (R2-P-A5) | C-6 effect |
|---|---|
| `append` with a witnessed right spine; guard checks each node locally; `head_is_mth` on an instance | **Fix 96 does not change it** [IA]. `append`'s output is the index. The blocks R writes hold state (the leaf, any completed nodes, the head root), not canonical output, so `wlive_R` of `append` is the same under C-6 as under C-5.6. Whether R's per-step `wlive_R` covers the Θ(log n) spine witness is a **pre-existing** A6-w question, which neither R2-P-A5 nor this file settles. It depends on whether the reference keeps the right-spine hashes in mutable cells, and C-6 does not touch it [Unres, not C-6-caused] |
| `verify_inclusion`, `verify_consistency` (witnessed, `proof : Seq(Str)` argument) | none. The witness is O(log n) hashes, bounded by `cells(ā)`, since the proof argument itself has O(log n) hashes. So A6-w holds whatever `wlive_R` is [IA] |
| **`inclusion_proof(i, n)`, `consistency_proof(m, n)`**: state-preserving operations whose witness carries the O(log n) incomplete-subtree hashes [IA, not built] | **New miss under Fix 96** [IA]. These operations change no state, and their output is the proof. R's only newly live blocks hold its canonical output, so under Fix 96 `wlive_R = O(1)` (R's scratch is not live at the step boundary). Arguments `(i, n)` are O(1) cells. The witness is Θ(log n) hashes, so **A6-w (`wit_H ≤ c·(cells(ā) + wlive_R + 1)`) fails for large n**, and the FS-12.9 grade for proof generation fails. There is no witness-free route: an observer cannot chain O(log n) hash applications in one L₅ evaluation (L-105). Storing every historical size's incomplete-subtree hashes would break "O(1) amortised block writes" per append. Under C-5.6 this was the SQ §10 item 2 ambiguity [Unres there]. C-6 resolves it against the witnessed form (the same resolution as PREDICTION row 5 for SQ `scanWit`) |
| T3 reduced to CR | unchanged: an external lemma (G-3); L-106 holds |
| durability ordering; crash `n′ ≥ n_pub` | unchanged under the declaration of `R2-P-A1.md` §1 [IA] |
| **corruption → `Corrupt`, never served as valid** (A5: "B2 faults applied to this structure") | **Text changes, outcome route unchanged** [IA]. C-6 lets a backend declare a block-local, per-block-detectable CM with PerfectDetection, and then claim SC-INT. The backend verifies every block it reads; a rejected block means repair or fault (A85–A88). That covers B2's K1 (restricted to contents that are never valid at that block), and the `a′` side of K3 when the address is bound into the check. B2's **K2 (stale block)**, and the `a` side of K3, leave contents that the block **did** hold without corruption. They fail FA-6′'s per-block detectability, so they are "rollback-type corruption, outside every admissible CM" (R-8's L-122). So A5's corruption clause still rests on a chosen backend's own theorems (P-B2's `vcow`, which detects K2/K3 through parent-held generations), not on an FS-16 claim. This is the baseline's route (i). See `R2-P-B2.md` |
| block bound | unchanged miss on whole-state backends (G-6) |
| D_T | open (no FA-2T backend, L-127) |

## 3. Does the case get worse?

**No.** The baseline category is already "Accommodated at unacceptable cost" (G-6). The Fix 96 miss adds a second cost reason in the same category. It does not move the case.

**Recorded as C-6-caused:** the proof-generation operations lose A6-w under Fix 96 (Δ-K6). On C-5.6 the question was open; on C-6 the witnessed route is excluded. If the block-bound reason were ever removed (an incremental backend proved), this sub-item alone would keep the case at unacceptable cost. That would be "bound missed", not "not expressible": A6-w is an expressed FS-12.9 inequality.

## 4. Regression?

No category change. One unpredicted, C-6-caused sub-item miss (above).
