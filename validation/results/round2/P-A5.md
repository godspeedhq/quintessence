# Stage D result: P-A5, append-only verifiable log (RFC 6962 Merkle tree hash, inclusion and consistency proofs)

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §A5; SHA-256 `f23f5fad…9569`, equal to the committed hash |
| Template | `K_log0` (τ = frozen, κ = opaque, ν = strict): the **hash-free skeleton** only (`append`, `get`, `size`) |
| Lean | `Quintessence.Validation.PA5.Log` (checked: 0 errors, peak 356 MB); `PA1.MediumD` (checked in P-A1) |
| **Outcome** | **Not accommodated (inherent).** A5 is defined by a hash `H` and the RFC 6962 tree hash `MTH`. Β₀ is closed and has no hash and no string concatenation (L-12). The core cannot even build a new byte string: every `Str` an L₀ term denotes is a variable's value, a constant, an argument or the principal (**MC**, `evalT_str`, `evalT_str_of_bound`, `query_env_bound`). So `head()` cannot return `MTH(D[0:n])` unless a client supplies it. No guard can check a supplied hash, because L₀ sees strings only through equality, order and length (IA, a genericity argument like P-GEN). An unchecked client value breaks FS-14 A2/A4. In addition, `verify_*` take a proof sequence (L-70); FS-2.6/FS-16.6 forbid any digest or root computed by a layer below the core from reaching a formula or a client; `CR` cannot be stated in FS¹¹, so T3 cannot be reduced to it; and `Corrupt` detection is assumed (FA-6), not built. What is accommodated is the hash-free skeleton: leaf identity = index, append-only leaves, and the published-size guarantee across a crash (`n′ ≥ n_pub`, same prefix), machine-checked on an instance for every admissible backend |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control, and the model's prior knowledge of RFC 6962 and Certificate Transparency was not removed. The construction uses only FS¹¹. No frozen file or existing file was changed. P-A5 was built on its own; it cites `PA1/MediumD.lean`, which is challenge-independent.

## 1. Subject (FS-13) and interpretation choices

**The literal subject `S_ct`.**
- State: the leaf sequence `D = (d_0, …, d_{n−1})` of byte strings (`Str`), and the set of published heads.
- `append(d) → index`; `head() → (n, root)` with `root = MTH(D[0:n])`; `get(i)`.
- `inclusion_proof(i, n)`, `consistency_proof(m, n)`: responses that are lists of hashes (expressible as sets of `(position, hash)` tuples, if the hashes existed).
- `verify_inclusion(d, i, n, root, proof)`, `verify_consistency(m, root_m, n, root_n, proof)`: **`proof` is a sequence argument. This is not an FS-13 argument domain** (L-70: M-in is encoded for atoms and entities only).
- `H`, `MTH`: functions on byte strings. **`H` is not in Β₀** (L-12), and `MTH` needs `H` and `‖` (concatenation), neither of which L₀ has.

**Why there is no workaround.** Each candidate fails for a stated reason:
1. **The core computes `H`.** Impossible: Β₀ is closed (L-12). A conservative upgrade of Β (FS-4.6) is excluded: "no validation step may invoke a conservative upgrade of L₀" (L-97).
2. **The core builds the hash input and the hash comes from elsewhere.** The core cannot build `0x01 ‖ l ‖ r`: no term constructs a byte string (`evalT_str`, MC). Every `Str` in any state, response or answer was supplied by a client (argument or witness), is a constant of the template, or is the principal.
3. **The client supplies each node hash (argument or witness) and a guard checks it.** A guard is an L₀ formula. On `Str` values it can use `=`, `<` (lexicographic, FS-1.3) and `len`; it cannot apply `H`. Take the correct hash `h = H(x)` and another string `h′` of the same length that lies in the same gap of the order among the finitely many strings of the local domain. Every guard then has the same truth value for `h` and `h′` (IA; P-GEN proves the corresponding fact for Ident renamings, MC-T10a′, and the string case is the same induction over formulas, not encoded here). So a guard cannot reject `h′`. The program admits both, and `head()` then answers a root that is not `MTH(D)`. That violates FS-14 A2 (the template's outcome must be S's outcome for every argument) and A4 (observer answers must equal S's). Making the root a client-supplied value is a different subject (bending the challenge).
4. **The client supplies an "oracle table" `H(input, output)` as data.** The same check problem, plus the input would have to be a tuple `(tag, l, r)` instead of the byte string `0x01 ‖ l ‖ r`. That is not RFC 6962 "exactly".
5. **A backend below the core keeps a Merkle tree and the core serves its root.** FS-2.6 and FS-16.6: no formula, decoder, guard or admission rule reads "any digest, checksum or root computed from" a state, and "Clients are not given these either". Integrity digests are explicitly not claimed (FS-15, FS-16.8; L-56).

**Interpretation choices (skeleton).**
1. The skeleton keeps A5's leaf layer and drops every hash: `append(d) → index`, `get(i)`, `size()` (the `n` of `head()`).
2. "Published" = returned in a response. `size()` is an observer, and `append`'s returned index `i` publishes size `i + 1`.
3. T3 ("under CR") and the corruption clause are recorded as obligations that the foundation cannot state or discharge (§3), not as interpretation choices.

## 2. Template `K_log0` (skeleton)

**Heads** (one MO1, frozen; absent `NXT` reads 0): `LEAF(i:Int, d:Str)` 7, `NXT(n:Int)` 8.

**Program `append(d)`** (9), L₀, no witnesses, no guards:
- deletes `NXT(n)` and inserts `LEAF(n, d)` and `NXT(n+1)`;
- `Out` returns `n`. It reads the post-state (FS-7 step 10), so it is written as "the `i` with `i + 1 = NXT` and a `LEAF(i, ·)`". The `LEAF` atom puts `i` in the query's local domain (R-DOM). Without it the first version returned `∅` from the third append on, because `2` was not in the domain; this is the same R-DOM trap noted in P-A3 and P-A4.
- No program deletes a `LEAF` fact.

**Observers:** `get(i) = {d : LEAF(i, d)}`; `size() = n` with `NXT(n)` (or 0).

## 3. Obligations

### 3.1 FS-14 clauses for the skeleton (τ = frozen, ν = strict, κ = opaque)

| Clause | Argument | Status |
|---|---|---|
| A0 | One meta-commit; `α(σ₀)` is the empty log | MC (`install_ok`, by `rfl`) |
| A1 | `α` reads `V_K` (`LEAF`, `NXT`); no entities | IA |
| A2 | `append` is one S-outcome; no witnesses | IA |
| A3 | Every append is admitted; S has no failures | IA |
| A4 | `get`, `size` equal S's observers | MC-inst (`run`: indices 0..3, sizes 3 and 4, every leaf) |
| A5 | No entities | — |

For the **literal** subject, A2 and A4 fail as in §1 (items 2, 3).

### 3.2 A5's obligations

| Obligation | Status |
|---|---|
| `MTH` exactly as RFC 6962 §2.1 | **Not expressible**: no `H`, no `‖` (L-12); no term builds a string (MC `evalT_str`) |
| `head() → (n, root)` | `n`: yes (`size`). `root`: **not expressible** (above; FS-16.6 for a backend root) |
| `inclusion_proof`, `consistency_proof` | Not expressible (their content is hashes). The tree *shape* (RFC 6962's split at the largest power of two `< n`, node positions as `(level, index)`) is definable from `n` with `+`, `−`, `<` and verified witnesses for the split points (no multiplication or division in Β₀) [IA, not encoded] |
| `verify_inclusion`, `verify_consistency` | Not expressible: sequence argument (L-70), and verification is a hash computation |
| T1 append-only (on published heads) | **Leaves: yes.** No program deletes `LEAF`, and `NXT` only increases [IA]; MC-inst (`run`: the first three leaves are the same at sizes 3 and 4). Roots: not expressible |
| T2 completeness | Not expressible (no proofs) |
| T3 soundness, reduced to CR | **Not expressible.** `CR` is a statement about `H` and an adversary; FS¹¹ has neither. FS-14 has no computational-security notion; its obligations are exact equalities |
| T4 proof size `O(log n)` | Shape only [IA, not encoded]; no hashes to count |
| Leaf identity = index | Yes: `LEAF(i, ·)`, never deleted or rewritten |
| Head identity, equivocation | With no root there is one candidate head per `n`. A serial store with whole-state recovery (FS-16 D1) presents one sequence, so equivocation cannot occur in the skeleton [IA] |

### 3.3 Persistence obligations (§0 and A5's failure semantics) against FS-16

| Obligation | How | Status |
|---|---|---|
| Medium D | D = FA-2's crash relation, barrier = FA-1 | MC (`PA1.MediumD.D_iff_crashSubset`) |
| D_T | Outside FA-2 | Open / informal (P-A2 §3.3) |
| Crash at any point, including between computing a head and returning it: `n′ ≥ n_pub`, `D′[0:n_pub] = D[0:n_pub]` | A response is released only after its state is durable (D2/D3), and one append is one commit (SC-1). So a crash before the response loses at most the unpublished append | **MC-inst** (`append_crash_all`: for **every** backend with `Correct fm M`, every crash point, any interrupted recoveries and a complete recovery, after size 3 was published, the recovered state is `σ3` or `σ4`, its size is ≥ 3 and its first three leaves are `x, y, z`). General statement IA from MC-T26 and `Persistence.crash_event`. **Leaves only**: there is no root |
| Durability ordering: a head is published only after leaves `[0, n)` and enough state to regenerate proofs are durable, proven from the D barrier | Leaves: follows from D2/D3 (FS-16.3), whose barrier is FA-1 (= D's barrier, `D_iff_crashSubset`) | IA for leaves (used in `append_crash_all`); proof state not expressible |
| Rolling back below a published head is equivocation | FA-7 assumes no rollback; under rollback D2 is not claimed | Assumption (FA-7), not a guarantee of the structure |
| Corruption (B2 faults) detected and reported as `Corrupt`, never served as valid; outcome `Unavailable(Corrupt)` | FA-6: corruption is absent or "detected by a layer below the core and reported as a fault (D7)". Nothing in L₀ can detect it (P-GEN, L-56), and no digest may reach a formula or client (FS-16.6). The detected branch of FA-6 has no Lean model (C-16.5-FA6D: NOT-MODELLED) | **Not provided by the structure.** Assumed below the core; the D7 fault plays the role of `Unavailable(Corrupt)` only under that assumption |
| G3 assumptions | FA-1..FA-7; FA-4's unbounded address space and FA-5 are extra beyond D (P-A2 §3.3) | Declared |

## 4. Costs (skeleton; FS-12, χ = coop; L-96: nc unvalidated)

- **`append`.** E₀ O(1): the `NXT` lookup is one ground fact, the insert is ground, and `Out` enumerates `NXT` (one fact) and then looks `LEAF(i, ·)` up by the ground `i`. Facts written: 3.
- **A5's cost obligations.** "Append amortised O(log n) hash computations": no hash computations exist. "O(1) amortised block writes": **not expressible in FS-12** (device blocks are below the core), and the only proved backends (`cowSt`, `redoSt`) rewrite the whole state per commit, Θ(|σ|) (as in P-A2 §5). "Proof generation O(log n) reads": no proofs.
- **Storage.** Θ(n) facts.

## 5. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | **Fails for the literal subject**: roots and proofs cannot be represented. Complete for the leaf layer |
| 2 | Identity preservation | Leaf = index, stable across crash (MC-inst). Head = `(n, root)`: root not expressible |
| 3 | Relationship preservation | Leaf order is the index; the tree is not stored |
| 4 | Operational completeness | `append`, `get`, `size` only; `head`'s root, both proof generators and both verifiers are missing |
| 5 | Semantic correctness | Skeleton: MC-inst on the run |
| 6 | Invariant preservation | T1 on leaves (IA, MC-inst); T2–T4 not expressible |
| 7 | Composability | Sealed frozen heads; nothing special |
| 8 | Computational complexity | Skeleton O(1) E₀ per append; hash-count bounds not applicable |
| 9 | Storage complexity | Θ(n) facts; blocks per append Θ(\|σ\|) with the proved backends |
| 10 | Failure semantics | Crash guarantee on leaves for every admissible backend (MC-inst); corruption detection only by assumption (FA-6); rollback excluded by assumption (FA-7); D_T open |

## 6. Machine-checked artefacts

- **`formal/lean/Quintessence/Validation/PA5/Log.lean`**: watchdog `scripts/leancheck.ps1` (20 GB cap, 5 GB free-RAM floor), **0 errors, peak 356 MB, 3 s**, not killed. Re-checked after its last edit. Contents:
  - Part 1, general (MC): `addV_ne_str`, `subV_ne_str`, `lenV_ne_str`, `mintLookup_ne_str`; **`evalT_str`** (if an L₀ term denotes the string `s`, then `s` is a variable's value, a constant of the term, an argument, or the principal); `bindL_mem`, `tuples_mem`; **`evalT_str_of_bound`** (with variables bound to local-domain values, `s` is in the domain, a constant, an argument or the principal); **`query_env_bound`** (`evalQC`'s environments satisfy that hypothesis).
  - Part 2, instance (MC-inst on L0E): `install_ok` (`rfl`); `run` (`decide +kernel`: four appends return 0..3; size 3 then 4; the first three leaves unchanged); **`append_crash_all`** (every `Correct fm M` backend; crash during the fourth append after size 3 was published).
- No `sorry`, `admit`, `axiom` or `native_decide`. Nothing is `#guard`-only.
- **Informal (IA):** the string-genericity argument that no guard can check a hash (§1 item 3); T1 for all histories; the tree-shape definability (T4).
- **Open:** D_T; χ = nc; a proved incremental backend; the FA-6 detected branch has no model.

## 7. What this says about the foundation

- **Positive.**
  - The persistence layer gives A5's crash guarantee on the data that the structure can hold: published size and prefix survive every crash point for every admissible backend. The durability ordering is a theorem of FS-16 (D2/D3), not an assumption of the template.
  - `evalT_str` is a small, reusable fact: L₀ never invents a byte string. It sharpens L-12 from "Β₀ has no hash" to "no Str-valued computation at all".
- **Negative.**
  - Authenticated data structures are outside FS¹¹ by design: Β₀ is closed (L-12), upgrades are excluded for validation (L-97), and digests are forbidden from the logical layer (FS-2.6, FS-16.6) and placed below it (L-56). The foundation deliberately leaves integrity to a lower layer, and A5 asks for integrity as a logical, client-verifiable property. The outcome is decided by that design choice, not by an encoding difficulty.
  - Cryptographic assumptions such as `CR` have no place in FS-14's exact-equality obligations, so T3 cannot even be stated.
  - Sequence-valued arguments (L-70) block the verifiers independently of hashing, the same limit as P-A1, P-A3 and round 1.
  - As in P-A1 to P-A4, block-level cost bounds are outside FS-12, and the only proved backends rewrite the whole state.
