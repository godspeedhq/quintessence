# Amendment P3 (draft): checker shortfall and benchmark ruling for the C-7 freeze

**Status:** draft, orchestrator, 2026-12-19. P3 takes effect only after review by an agent who drafted no part of C-7 (PROTOCOL Stage C, last bullet of the freeze conditions). It applies to the freeze of C-7 and to round 5. It does not change any other rule.

## P3-1. Which reading of the checker precondition applies [Eng]

The PROTOCOL Stage C precondition is "an **A0–A6 checker** that runs on the benchmark templates, with its output recorded". It is read **strictly**, as a checker of the A0–A6 clauses as FS-14 states them. The lenient reading, "a sound bounded checker exists", is rejected. That reading would let the precondition be met by any bounded check, and so empty it of meaning.

## P3-2. The recorded attempt, and the shortfall it shows [Emp]

The recorded attempt consists of:
- `formal/lean/Quintessence/Checker/` (commit `94dd8bd`);
- its report `CHECKER.md`;
- the orchestrator's re-checks (agent-log row 183).

| Item | Detail |
|---|---|
| Templates | V4-I6 (all operations); V4-C11 (namespace fragment and the crash query only) |
| States | V4-I6 to depth 2 (K=1, 38 states) and depth 1 (K=2, 11 states); V4-C11 N=2 to depth 2 (13 states) |
| Evaluator | the kernel evaluates `evalQE6`; statements are about `evalQ6` via `L6E_eq` and `evalQE6_eq_evalQ6` |
| Peak memory | I6Check 7581 MB, C11Check 4317 MB (as re-checked by the orchestrator) |

What is machine-checked, all on runs of length ≤ d only:
- `checker_sound`, `table_sound`: A1(ii), A2, A3(a), A3(b) for the template's witness, A4 and A5;
- restricted to the template's own invocations, by one principal, with enumerated arguments and one allocator choice;
- A0 for the canonical allocator only;
- A6 wired to `gradeCoop6L` with a toy reference only;
- two negative tests that the checker rejects.

**The shortfall, named:**
1. A1(i) locality, A1(iii) equivariance, A1(iv) entities, A3(c), T1 and T2 are not checked.
2. A0 is not checked for every admissible allocator. That needs an L₆ renaming instance (`LRen`), which does not exist.
3. A2 and A5 are not checked for every commit: other principals and non-template programs are not covered.
4. Unbounded runs are not checked. `invariant_sound` and `closed_sound` exist but are instantiated for neither template.
5. A6 has no challenge reference model, and χ = nc is not wired.
6. V4-C11 is covered only as a fragment: no data writes, fsync of data or file descriptors.

**Why the attempt stops here** [IA, CHECKER.md §6 and BENCH.md §3]:
- No decision procedure for A0–A6 exists: the clauses range over every allocator and every reachable state, and Th-NV.
- The bounded route is limited by kernel memory. I6Check needs 7.6 GB.
- Under the programme's plan (round 5 is the last round), closing items 1–6 is not scheduled. This is an engineering decision, not a proof of impossibility for each item.

## P3-3. Consequence for round 5 (required by the Stage C last bullet) [Eng]

**No case of round 5 may be graded "Accommodated (machine-checked)".** This sentence must be repeated wherever round-5 results are reported.

A round-5 result may still report a bounded check run with `Checker/` (or a Bench-style kernel evaluation) as **supporting evidence**, under the label "bounded-checked (P3)". It must state the depth, the argument domain and the clauses covered. That label is not a grade, it does not raise an "informal" grade, and it cannot stand in for the checklist of PROTOCOL Stage D.

## P3-4. Ruling on the evaluator benchmark [Eng]

The benchmark condition is **met**, by the route "the candidate's evaluator", for these reasons:
- B1 (V4-I6 `readQ`, 21–22 facts, 1216 MB as reported; 1218 MB in the orchestrator's re-check) and B2 (V4-C11 durable query, 21 facts, 445 MB / 441 MB) are kernel theorems **about `evalQ6`**, the C-6 reference evaluator. C-7 changes no evaluator.
- They are obtained through the machine-checked equality `evalQE6_eq_evalQ6`.
- No compiled evaluator is used, so the cross-check clause does not apply.
- The 3026 MB run (`I6RefTiny`, the reference decided directly on the empty state) was a supplementary cross-check. It was not part of the benchmark, so its exceeding 3 GB does not affect the ruling.

Benchmark templates and states are recorded in `formal/lean/Quintessence/Bench/BENCH.md` (commit `60f9753`).

## P3-5. Where this is recorded

On adoption:
- this file is copied to `validation/amendments/P3.md`;
- the PROTOCOL status line names P3;
- the C-7 freeze entry in `validation/commitments.md` cites P3 and repeats P3-3.
