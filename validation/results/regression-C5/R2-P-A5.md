# R2-P-A5: append-only verifiable log (RFC 6962), regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §A5 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-A5.md` (against C-4.12 v1): **Not accommodated (inherent)** |
| Lean | `Quintessence.Validation.RegC5.R2.PA5.Spine` (`formal/lean/Quintessence/Validation/RegC5/R2/PA5/Spine.lean`): **checked**: errors 0, peak 657 MB, 9 s, not killed; axioms `propext` only (7 theorems printed). The first run reported 1 parse error (a surplus parenthesis after a definition); fixed and re-run |
| **Outcome on C-5.6** | **Accommodated (informal), conditional on U-8** (T3's reduction to CR is an external lemma, accepted here, §3). The corruption clause is met only through an integrity backend, as in P-B2 (§4) |

## 1. What changed

Round 2 had these reasons:
- (a) Β₀ had no hash and no concatenation, and no L₀ term builds a byte string (`PA5.Log.evalT_str`, MC on L0E). So `MTH` could not be computed, and no guard could check a client-supplied hash.
- (b) `verify_*` take a proof sequence (L-70).
- (c) `CR` cannot be stated, so T3 cannot be reduced to it.
- (d) Corruption detection was assumed (FA-6), not built.

On C-5.6, (a) and (b) are gone [Text, C-5.6 §4 P-A5 row]:
- `++` and `H` are Β₅ terms, so `evalT_str` is false for L₅, as C-5.6 §3.1(l) expects.
- `proof : Seq(Str)` is an argument.

(c) is unchanged in the foundation (U-8). (d) is unchanged in the foundation (R-INT deferred).

## 2. Construction [IA unless marked]

**Heads.**
- `Leaf(i, d)`.
- `Node(a, b, h)` for the **complete** subtrees `[a, a + 2^j)`.
- `Head(n, r)` for every published head.
- `Pow2(k)`, extended by `append` when `n + 1` reaches the next power of two.
- `NXT(n)`.

**`append(d)`.**
- The new right spine is a witness `WIT_1(a, b, h)`.
- One guard checks every witnessed node **locally**:
  - a leaf has `h = H(0x00 ++ d)`;
  - an internal node splits at `a + k`, with `k` the largest stored power of two below `b − a`, and has `h = H(0x01 ++ h_l ++ h_r)`, its children read from `Node` or the witness.
- The guard also requires that the root `(0, n+1)` is witnessed and that the witness is functional.
- The program inserts `Leaf`, the newly completed `Node`s (amortised O(1)), and `Head(n+1, root)`.
- That costs O(log n) hash computations and amortised O(1) facts, which is A5's cost shape.
- L-105 forces the witness: an L₅ formula cannot chain hashes.

**`head()`** is an observer on `Head`/`NXT`. `get(i)` is an observer.

**`inclusion_proof(i, n)` and `consistency_proof(m, n)`** are **state-preserving operations**: A5 lists them as operations.
- Their witness carries the incomplete-subtree hashes of the size-`n` tree, which are not stored.
- Guards check each witnessed hash locally against stored `Node`s.
- The output is the RFC path as `(position, hash)` rows: O(log n) hashes (T4) and O(log n) reads.

**`verify_inclusion` and `verify_consistency`** are state-preserving operations with `proof : Seq(Str)`.
- The witness carries the intermediate hashes, the subtree ranges and the power-of-two chain for the split points of a possibly foreign `n`.
- Each step is checked locally.
- The output is `true` iff the recomputed root equals the argument root.
- This is the recomputation itself, so `H` is used only as a function.

**Machine-checked** (`Spine.lean`, kernel evaluation of the append guard and `head()`, toy `H` = `Hm`, not `H_dep`: FA-H-impl, L-108), on the log `[d0, d1]` appending `d2`:
- `accept_honest`: the honest spine passes.
- `head_is_mth`: the published root equals RFC 6962's `MTH` of the three leaves, computed by an independent Lean reference. `ref_root` and `ref_root2` check that reference against the hand-computed node hashes.
- `reject_wrong_leaf`, `reject_forged_root`, `reject_wrong_split` (consistent hashes over the wrong split), `reject_no_root`: bad spines fail.

Nothing is installed or invoked, and A0–A5 are not checked. Round 2's barrier (a) is refuted on C-5.6's evaluator on an instance.

## 3. Obligations

| Obligation | Round-2 status | C-5.6 status |
|---|---|---|
| `MTH` exactly as RFC 6962 | not expressible | computed in the core with a witnessed spine; MC on an instance (§2), IA in general |
| `head() → (n, root)` | `n` only | yes (stored `Head`) |
| proofs, verifiers | not expressible | witnessed operations [IA, not built] |
| T1 append-only on published heads | leaves only (IA; MC-inst on L0E) | leaves and heads: no program deletes `Leaf`, `Node` or `Head` [IA]; the round-2 L0E instance transfers for the leaf layer [IA instantiation] |
| T2 completeness | not expressible | [Known, UNVERIFIED (high)]: RFC 6962's algorithm; the honest witness passes every local check [IA] |
| **T3 soundness, "reduced to CR explicitly"** | not statable | **Not statable in F₅** (L-106, U-8). Given here as an **external lemma about S's verification function** [Known, UNVERIFIED (high)]: if `verify_inclusion(d, i, n, r, π)` accepts, `r = MTH(D[0:n])` and `d ≠ D[i]`, then the two recomputations differ at the leaf and agree at the root. So at the first level where they agree, the two different inputs `0x01 ++ l ++ r` (or `0x00 ++ d` at the leaf) collide under `H`, found with O(log n) evaluations of `H`. Consistency is analogous. Accepting this external reduction as meeting A5's deliverable is U-8; this grader accepts it |
| T4 proof size O(log n) | shape only | O(log n) witness and output rows [IA] |
| durability ordering (head published only after leaves and proof state are durable) | IA for leaves | IA for leaves, nodes and heads: one commit (SC-1), response after durability (D2/D3) |
| crash: `n′ ≥ n_pub`, same prefix | MC-inst on L0E (`append_crash_all`, leaves) | that instance transfers for the leaf layer [IA instantiation]. The full template is IA from FS-16 (unchanged) |
| **corruption → `Corrupt`, never served as valid** | **not provided** (FA-6 assumed below the core) | **unchanged in the foundation**: R-INT is deferred (C-5.6 §5), and FA-6 is still an assumption. Two routes, both IA: (i) **an integrity backend**, as constructed for exactly these fault kinds in P-B2 (`vcow`, generic over A1–A5; built separately and cited, not shared); (ii) **template-level local checks**, now definable because `H` is in the core: an observer can test `h = H(0x01 ++ h_l ++ h_r)` on every node along a TC path and answer `Corrupt` on a mismatch. Route (ii) does not cover corruption of the stored `Head` itself |
| append: amortised O(log n) hashes, O(1) block writes | not applicable / not expressible | hashes: yes [IA]. Blocks: **not expressible in FS-12**; whole-state backends only (as P-A2) |
| D_T | open | open |

## 4. Grading

This grader counts A5 as accommodated informally on three judgements:
- **U-8** (the external T3 reduction) is accepted.
- **The corruption clause** is accepted as met by a backend. P-B2's precedent supplies one (FA-6's extension point).
- **The block bound** is accepted on an argued incremental backend, as in P-A2.

A grader who rejects U-8 would grade **Not accommodated (inherent)**: the deliverable cannot be stated in F₅. A grader who requires corruption detection inside the core would grade **Not accommodated (construction failure)** at most: route (ii) is buildable for nodes but not for the head.

## 5. Regression?

None.

**Limits that still bite:**
- U-8 and L-106 (no collision vocabulary).
- L-105: proofs and verifiers must be witnessed operations, which A5 permits.
- R-INT (corruption, incremental backend).
- Device-block bounds.
- D_T.
