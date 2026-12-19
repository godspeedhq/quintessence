# Stage D, round 4: summary

- **Frozen version:** C-6 v1 (`foundations/frozen/C-6-v1/C-6.md`), freeze commit 66e544c, tag `freeze/C-6-v1`, SHA-256 of the committed blob `4ab39b3e…5c278`. It incorporates C-5.6 v1 and C-4.12 v1 by reference. The frozen files were not modified.
- **Challenge sets.** Both were sealed on 2026-12-19, before any C-6 text, and disclosed after the freeze (commit 84a36f5). Their hashes match `validation/commitments.md`.
  - withheld v4: C1–C12, recorded as V4-C1..V4-C12 (`validation/disclosed/withheld/challenges-v4.md`, SHA-256 `549DDA44…`);
  - blind invention v4: I1–I8, recorded as V4-I1..V4-I8 (`validation/disclosed/blind-invention/inventions-v4.md`, SHA-256 `E8D3F204…`).
- **Isolation caveat.** The orchestrator knew the 20 item names, but not their contents, before the freeze (`validation/commitments.md` line 40). C-6 drafting and review agents were not given them.
- **Method.**
  - Four grading agents, each taking a batch of four to six cases, at most two at a time, graded under PROTOCOL G-1..G-8 including the C6-G1 amendment.
  - An independent strictness audit followed (`research/reviews/round4-audit-part1.md`, `part2.md`). The orchestrator decided its questions in `research/findings/F-030-round4-grading-decisions.md`, which governs the outcomes below.
  - Lean files were checked one at a time with `scripts/leancheck.ps1` under a shared lock. The orchestrator re-ran every round-4 Lean file: all had 0 errors, with peaks of 225–2,970 MB. It also scanned them for `sorry`, `admit`, `axiom` and `native_decide`, and found none outside comments.
- **Commits:** f00433b, a433102, 7b7b8d3, e92a183 (results); fbf0082 (audit part 1); this commit (audit part 2, F-030, summary).
- **Process incidents, all recorded in the agent log:**
  - a grader deleted another grader's lock once, through a chained cleanup, and re-created it within seconds;
  - one commit by the orchestrator included a grader's in-progress Lean file, which was identical to its final version.

## Outcomes (governing, after F-030)

| Id | Structure | As graded | Governing outcome | Main reason |
|---|---|---|---|---|
| V4-C1 | PostgreSQL heap, HOT chains, VM | informal | **Unacceptable cost** | G-5: vacuum costs O(C·pages + entries) against a bound stated without page capacity C |
| V4-C2 | LMDB COW B+tree, reader table | informal | **Unacceptable cost** | The get page-read bound is not expressible: L-136 / C6-G1 (b) need index state declared memory-resident |
| V4-C3 | Kafka idempotent and transactional producer | informal | **Unacceptable cost** | read_committed fetch bound missed; the `sort` decoder costs Θ(r log r) |
| V4-C4 | FDB versionstamps under commit_unknown_result | informal | **Unacceptable cost** | The range read's `sort` decoder costs Θ(m log m) against O(log n + m) |
| V4-C5 | InnoDB doublewrite, torn pages | informal | **Unacceptable cost** | G-5: recovery costs O(S) per slot and page, with S sectors per page. The recovery core is machine-checked at S level |
| V4-C6 | PostgreSQL asynchronous commit | informal | **Accommodated (informal)** | Obligations machine-checked at S level. The crash is simulated at S level (L-117) |
| V4-C7 | Look-aside cache with lease tokens | ill-posed | **Challenge ill-posed** | G2 is false for the defined protocol (Lean counterexample) |
| V4-C8 | 2PC over two PostgreSQL participants | informal | **Challenge ill-posed** | G1 is false under the gid reuse the challenge allows. The only repair adds an error the challenge does not list |
| V4-C9 | van Emde Boas tree | informal | **Accommodated (informal)** | O(u) split tables stand in for div/mod |
| V4-C10 | Indexable skip list | informal | **Unacceptable cost** | Levels are passed as an argument, so the expected O(log n) bound is not expressed (G-1) |
| V4-C11 | Atomic rename plus directory fsync | informal | **Accommodated (informal)** | Checked at S level for every crash point and choice |
| V4-C12 | numeric(7,2) and timestamptz ledger | unacceptable cost | **Unacceptable cost** | Sequence decoders cost n log n against O(n) ordered scans (C-4.12 FS-11.2) |
| V4-I1 | Deferred-Choice Bag | ill-posed | **Accommodated (informal)**, defect recorded | Missing "for x ∈ E" (F-030 Q-1) |
| V4-I2 | Observer-Quotient Store | ill-posed | **Challenge ill-posed** | Obligation 5 fails after a merge followed by observer re-registration |
| V4-I3 | CRT-Sharded Residue Counter | ill-posed | **Challenge ill-posed** | The "exact meaning" claims and obligation 1 are false (Lean). Under repair it would be unacceptable cost |
| V4-I4 | Clock-Fed Vesting Ledger | informal | **Accommodated (informal)** | Invariants proved in general over `Rat` (challenge-level) |
| V4-I5 | Checkpointed journal | informal | **Challenge ill-posed** | A1's reading fails F-030 Q-1 (c): garbage can be acknowledged |
| V4-I6 | Two-owner overlay | informal | **Accommodated (informal)** | Ownership read as write authority (F-030 Q-6) |
| V4-I7 | Twin journals | informal | **Challenge ill-posed** | Obligation 5 is unsatisfiable under the persistence reading (Q-9) |
| V4-I8 | Resumable range counter | ill-posed | **Accommodated (informal)**, defect recorded | Adding (l, r) to the token repairs it (Q-1) |

## Totals

| Outcome | Withheld (12) | Inventions (8) | All (20) |
|---|---|---|---|
| Accommodated (machine-checked) | 0 | 0 | 0 |
| Accommodated (informal) | 3 | 4 | 7 |
| Accommodated at unacceptable cost | 7 | 0 | 7 |
| Not accommodated (construction failure) | 0 | 0 | 0 |
| Not accommodated (inherent) | 0 | 0 | 0 |
| Challenge ill-posed | 2 | 4 | 6 |

As graded, before the audit: 0 / 14 / 1 / 0 / 0 / 5.

## Reading the result [IA]

- **No case is machine-checked on the C-6 machine.** All round-4 Lean is at challenge level. The C-6 Lean evaluator could not decide realistic template queries within 3 GB.
- **No case is inherently not accommodated.** Every non-ill-posed case is accommodated at least at unacceptable cost. The failures are cost failures, and three of them (C3, C4, C12) share one cause: ordered output is charged n log n, and no limitation records it.
- **C-6's own mechanisms barely decided anything.**
  - The probe count (Δ-K8) was used in C2 only, where it failed under L-136.
  - FS-16's crash kinds and commit classes were not exercised, because every crash-specifying challenge needs an S-level crash (L-117).
  - Several graders state that their case would grade the same on C-5.6 (e.g. V4-C1, C3) [as reported, not checked for every case].
- **6 of 20 challenges are ill-posed**, and 2 more carry recorded defects.

The causes are analysed in F-030 §4 for the next candidate.
