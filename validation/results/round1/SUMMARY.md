# Stage D, round 1: summary

- Frozen version: C-4.12 v1 (`foundations/frozen/C-4.12-v1/C-4.12.md`, SHA-256 `41f8f085…743f`, freeze commit 3b97afc). The frozen files were not modified.
- Challenge sets: withheld v1 (C1–C9) and blind invention v1 (B1–B6, recorded here as BI-1..BI-6). Both were disclosed only after the freeze (commit 5172bb0).
- Method: one validation agent per three challenges, each challenge built separately, using only the frozen spec's mechanisms. Results were checked by the orchestrator: Lean files were re-checked one at a time under a memory watchdog (`scripts/leancheck.ps1`), and each file was scanned for sorry, admit, axiom and native_decide.
- Date: 2026-12-11.

## Outcomes

| Id | Structure | Outcome | Main reason / limit |
|---|---|---|---|
| C1 | Bitemporal relation | Accommodated (informal) | Pointwise SUM/COUNT is not an observer (R-DOM); only the maintained-aggregate design works. The "unique normal form" obligation is false as stated. |
| C2 | RGA sequence CRDT | Accommodated (informal) | Shown in a single store; distribution and concurrency are outside the foundation (L-1/L-18). Insert is O(n). |
| C3 | Count-Min sketch | Accommodated (informal) | The probabilistic bound is meta-level only (no randomness). Inner product is not built (Β₀ has no multiplication, L-12). |
| C4 | Abstract simplicial complex | Not accommodated (construction failure) | d=2 is kernel-checked. Unbounded dimension, Betti numbers and simplicial maps are not built; FS-13 has no set arguments. |
| C5 | Union-find | Accommodated (informal) | Grade holds under χ = coop and only relative to a reference; FS-12 cannot state the α(n) bound itself. |
| C6 | ROBDD | Accommodated at unacceptable cost | Hash-consing is native, but with no order on Idents canonical choice is polynomial; sat_count, uniformly in n, is argued not accommodated. |
| C7 | R-tree | Accommodated at unacceptable cost | Euclidean `nearest` needs multiplication: impossible as an observer (informal); as an operation it carries a Θ(log U) overhead. |
| C8 | Rational trees with bisimulation | Accommodated at unacceptable cost | Ident equality is exactly bisimilarity (fix example machine-checked); canonicalisation is polynomial in the store. |
| C9 | Meldable heap | Accommodated (informal) | O(1) amortised grade under χ = coop; under χ = nc it is open (L-96). decrease_key and delete are specified only. |
| BI-1 | Flat torsor graph FT(G) | Accommodated (informal) | Finite G with Str vertex handles only. With Ident handles it is not accommodated; infinite G is sketched or open. |
| BI-2 | Bisimulation-canonical store | Not accommodated (inherent) | FS-13 cannot pass list or formula arguments (L-70). |
| BI-3 | Polyhedral envelope store | Not accommodated (inherent) | Envelope output needs a product; L₀ queries cannot multiply. |
| BI-4 | Matroid-independent store | Accommodated (informal) | Every finite M with injective w. FS-12 cannot state a cost claim uniform across the family. |
| BI-5 | Trace-identity event store | Not accommodated (inherent), literal reading | `eq(t, t′)` takes a client trace, which FS-13 cannot pass. If `eq` is read as the state-identity predicate, it would be Accommodated (informal); the literal reading is the recorded outcome. |
| BI-6 | Closure-generated concept store | Not accommodated (inherent) | Handles and arguments are unbounded finite sets, which FS-13 cannot pass. The re-anchoring identity itself is reproduced on a bounded fragment. |

Totals: Accommodated (machine-checked) 0 · Accommodated (informal) 7 · Accommodated at unacceptable cost 3 · Not accommodated (construction failure) 1 · Not accommodated (inherent) 4 · Challenge ill-posed 0.

Machine-checked content is limited to concrete runs on L0E: install, operations, observers, rejected inputs and reachability of the run's states. No result has a machine-checked proof of the accommodation clauses over all reachable states. Some steps were checked by `#eval`/`#guard` only because a kernel check exceeded the memory budget; each results file names them.

## Recurring limits of C-4.12 (Empirical observation)

1. **Structured arguments.** FS-13 operations and observers take tuples of atoms only, so sets, lists, traces and formulas cannot be passed. This caused or contributed to C4, BI-2, BI-5 and BI-6. The spec also mentions an M-in set/sequence translation that has no counterpart in FS-13, which is an internal inconsistency (C4, BI-6).
2. **No multiplication in Β₀/L₀ (L-12).** Affects C3 (inner product), C7 (Euclidean distance) and BI-3 (envelopes).
3. **No order on Idents for canonical choice.** Forces witness-chosen or polynomial canonicalisation (C6, C8).
4. **Cost statements.** FS-12 cannot express amortised, probabilistic or family-uniform bounds on its own (C3, C5, C9, BI-4), and χ = nc remains unvalidated (L-96).
5. **FS-7 step 10 reads Out on the post-state.** Returning a value that the operation removes needs an extra head (BI-4, C2).

## Errors found in the challenge texts (recorded, not corrected)

- C1: the "unique normal form" obligation is false as stated (see C1.md).
- B5: in the example, `[bca]` ≠ `[abc]` because `c` and `a` are dependent; `acb` was presumably meant (see BI-5.md).

## Consequence

Under PROTOCOL Stage D, C-4.12 v1 does **not** accommodate every withheld structure. Four inherent failures and one construction failure stand against it, and none of the positive results is machine-checked in full. Any revision is a new candidate (C-4.13 or later); C-4.12 v1 stays frozen as is. Round 2 (persistence sets v2) has not been run.
