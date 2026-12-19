# Round 4 audit, part 1: V4-C1..C12 and V4-I1..I4 against frozen C-6 v1

- **Date:** 2026-12-19.
- **Role:** independent, adversarial auditor of the Stage D round-4 grades. I did not build any of these cases.
- **Subject:** `validation/results/round4/V4-C1.md` … `V4-C12.md` and `V4-I1.md` … `V4-I4.md` (16 results).
- **Rules applied:** `validation/PROTOCOL.md` (outcome categories lines 87–90; G-1 lines 119–130; C6-G1 lines 132–172, conditions (a)–(c) at lines 153–165; G-2 lines 173–176; G-5 lines 187–191; G-7 lines 195–197; G-8 lines 198–200). Round-3 precedents: `research/findings/F-028-stage-e-failure-analysis-C56.md` (D-1 lines 79–109, D-2 lines 111–119, D-5 lines 146–157, table §3 lines 45–66). Frozen C-6 v1 (`foundations/frozen/C-6-v1/C-6.md`), with C-5.6 v1 and C-4.12 v1 by reference (§0.0, lines 107–139).
- **Challenge texts:** `validation/disclosed/withheld/challenges-v4.md` (acceptance criteria lines 1105–1121); `validation/disclosed/blind-invention/inventions-v4.md`.
- **Lean:** none run for this audit. I read the V4 Lean files as text only. Every [MC] item is **as reported** by the cited result file. Statements of the counterexample theorems for C7, I1, I2 and I3 were read against the challenge text (§3).
- **Files changed:** this file only. No commit. `research/agent-log.md` was not read.

**Labels.** [Def] definition · [IA] informal argument · [MC-rep] machine-checked as reported by the result (not re-run) · [Emp] observation from the files (read or grepped) · [Eng-prop] proposed engineering decision for the orchestrator · [Unres] unresolved.

---

## 0. Summary

| Result | Recorded | Proposed | Direction | Decidable now? |
|---|---|---|---|---|
| V4-C1 | Accommodated (informal) | **Accommodated at unacceptable cost** (vacuum bound, G-5) | too lenient | needs **Q-3** (and Q-2 for a lookup caveat) |
| V4-C2 | Accommodated (informal) | **Accommodated at unacceptable cost (bound not expressible)** | too lenient | yes, by L-136's text; Q-5 only if L-136 is to be relaxed |
| V4-C3 | Accommodated (informal) | **Accommodated at unacceptable cost** (read_committed fetch) | too lenient | yes |
| V4-C4 | Accommodated (informal) | **Accommodated at unacceptable cost** (range read) | too lenient | yes |
| V4-C5 | Accommodated (informal) | **Accommodated at unacceptable cost** (recovery bound, G-5) | too lenient | needs **Q-3** |
| V4-C6 | Accommodated (informal) | confirmed | — | — |
| V4-C7 | Challenge ill-posed | confirmed (counterexample valid) | — | category subject to **Q-1** |
| V4-C8 | Accommodated (informal) | **Challenge ill-posed** (consistency with C7) | too lenient | tied to **Q-1** |
| V4-C9 | Accommodated (informal) | confirmed | — | — |
| V4-C10 | Accommodated (informal) | **Accommodated at unacceptable cost (bound not expressible)** | too lenient | yes, by G-1's text; Q-4 only if the exception is widened |
| V4-C11 | Accommodated (informal) | confirmed | — | — |
| V4-C12 | Accommodated at unacceptable cost | confirmed; the claimed text gap is confirmed | — | — |
| V4-I1 | Challenge ill-posed | **Accommodated (informal)**, with a challenge defect recorded | too harsh | yes, by the F-028 precedent; see Q-1 |
| V4-I2 | Challenge ill-posed | confirmed | — | subject to **Q-1** |
| V4-I3 | Challenge ill-posed | confirmed. **Its conditional result must be corrected** to unacceptable cost (§2, I3) | — | subject to **Q-1** |
| V4-I4 | Accommodated (informal) | confirmed | — | — |

**Counts** [Emp]: 8 confirmed (C6, C7, C9, C11, C12, I2, I3, I4); **7 too lenient** (C1, C2, C3, C4, C5, C8, C10); **1 too harsh** (I1).

**Totals for these 16 items**

| Outcome | As recorded | If every proposal here is accepted (strict) | Q-3 lenient | Q-1 "defect" rule | Q-3 lenient and Q-1 "defect" |
|---|---|---|---|---|---|
| Accommodated (machine-checked) | 0 | 0 | 0 | 0 | 0 |
| Accommodated (informal) | 11 | **5** | 7 | 7 | 9 |
| Accommodated at unacceptable cost | 1 | **7** | 5 | 9 | 7 |
| Not accommodated (either kind) | 0 | 0 | 0 | 0 | 0 |
| Challenge ill-posed | 4 | **4** | 4 | 0 | 0 |

Each of Q-4 (C10) and Q-5 (C2), if decided leniently, moves one case from unacceptable cost to informal in any column.

**The orchestrator's concern about C1–C6** [IA]: it is justified. Four of the six withheld "real engine" cases (C2, C3, C4, C5) and C1 each have at least one cost row that is re-read, conditioned or charged more cheaply than C-6's text allows (L-136, the FS-11.2 decoder charge, G-5). None of the six is machine-checked at template level. Only C5 and C6 have Lean files, and both are challenge-level S models. C6 is the only one of the six that survives this audit unchanged.

---

## 1. Rules and precedents this audit uses

1. **Strict reading is the headline** where a result's interpretation choice is not supported by the challenge text (the brief; F-028 D-2's logic). A lenient reading is recorded as a sensitivity.
2. **G-2 / D-2:** a case is graded on the template it presents. A fix that is argued but not built is recorded as "fix argued" and does not change the grade.
3. **G-5** (PROTOCOL lines 187–191): "A bound the challenge states uniformly in the parameter must hold with a constant independent of it, or the case is at unacceptable cost for that bound."
4. **G-1** (lines 119–130): a bound over a quantity the construction does not define is not expressed. The only exception is "a probabilistic **accuracy** bound over an idealised hash … if its deterministic core is stated". F-028 D-1 (line 89): meta-level proofs do not count.
5. **C-6 L-136** (C-6 line 1405): "A 'met' `probe_𝔅` grade must show that the challenge declares the corresponding index state memory-resident …; **otherwise the grade does not stand**."
6. **FS-11.2 decoders** (C-4.12 line 1193): `seq(pos)` costs `‖R‖_u + |R|·⌈log₂(|R|+1)⌉ + 1`. `sort` has the same charge, and LET-CAT carries an ordering charge (C-5.6 line 1071, Fix 55). V4-C12 applies this as a missed O(n) bound.
7. **Ill-posed vs defect.** PROTOCOL line 90 defines ill-posed as "the specification turns out to be contradictory or unsatisfiable". F-028 line 50 (V3-C4): "A false claimed invariant is recorded as a defect, not as ill-posed." F-028 line 66 (V3-I8) and line 61 (V3-I3) were graded ill-posed because their definitions were contradictory.

---

## 2. Per-result audit

### V4-C1 — PostgreSQL HOT. Recorded: informal. Proposed: **unacceptable cost**, needs Q-3.

**Bounds, item by item** (challenge lines 90–96):

| Bound | Result's row | Audit |
|---|---|---|
| HOT: 0 index insertions, 1 heap page | Δ count | met [IA]. Reading "touches" as "modifies" is declared and harmless: the program reads only page `p`'s heads |
| non-HOT: 1 insertion per index | Δ count | met |
| `prune(p)` O(line pointers on p) | E₆ work, using the `NS` counters | met [IA]. The cost is moved to `commit`/`abort`, which have no stated bound. This is disclosed (V4-C1 line 142), so it is not hidden |
| `lookup` O(descent + chain length, counting after pruning only versions some snapshot can still see) | "a walk starts at the Redirect target, so dead prefixes are not walked" (line 138) | **Re-read.** See (b) |
| `index_only_scan` 0 heap fetches | S-defined output | met |
| `vacuum` O(pages + index entries) | "met for fixed `C` (G-5 …; the constant depends on `C`)" (line 140) | **G-5 misapplied.** See (a) |

**(a) Vacuum and G-5** [Def + IA].
- V4-C1 line 9 says the vacuum bound "needs `C` fixed, which G-5 already gives". G-5 says the opposite: per-parameter templates are accepted for correctness, and a bound stated uniformly must hold with a constant independent of the parameter (PROTOCOL lines 189–191).
- The challenge states `vacuum` O(pages + index entries) with no `cap` term (line 96), while `cap` is a per-page challenge parameter (line 46).
- The result's own count is O(C·pages + entries). A page with one indexed root and C−1 heap-only versions has pages + entries = 2 and Θ(C) work.
- Strict outcome: **unacceptable cost for that bound**.
- Mitigation [IA]: I believe no worst-case implementation meets the bound uniformly in `cap`, since pruning C−2 dead versions is Θ(C) state change. If so, the bound presupposes a constant `cap`. C-6's own precedent for a bound that is "unattainable as written" (L-137, line 1406; §4.9 row 2) still grades it **not met**. This is Q-3.

**(b) Lookup after "dead-prefix" pruning** [IA].
- Choice 5 (line 45) prunes only the dead **prefix** of each chain. An old snapshot `x` sees `v₀`. Updates `v₁..v_j` are then committed after `x` began; each is invisible to every snapshot, and `v_{j+1}` is live. These middle members stay on the page, and `lookup(fresh)` walks them.
- The bound says "after pruning, chain length counts only versions that some snapshot can still see" (line 94). That bound is missed by a factor of j, which is unbounded.
- The result is right that the challenge text pulls in two directions:
  - the literal pruning rule (line 41: remove "intermediate versions that nobody can see"), combined with the literal walk (line 68: follow `ctid` while `hot_updated`), breaks obligation 3 (`lookup` = full scan);
  - but a template with an auxiliary skip link past removed members would meet the pruning text, obligation 3 and the bound, at the cost of departing from the walk's wording.
- So the defect is **in the challenge** (the V3-C4 kind). The §4 lookup row should have disclosed that it is conditional. I do not make this decisive. It is Q-2.

**(c) Interpretation choices.**
- Environment `pin`/`unpin` (choice 3): supported. `pins` is challenge state (line 53), and no operation changes it.
- 40001 as a tagged outcome with an effect (choice 1): consistent with the P-A2 and V3-C7 precedents. G-8 does not cover it, as the result itself says.
- Prefix pruning: see (b).

**Label.** No Lean. "Informal" is the right label for semantics.

### V4-C2 — LMDB. Recorded: informal. Proposed: **unacceptable cost (bound not expressible)**. Decidable now.

**Bounds** (challenge lines 204–209):
- put/del page copies: met [IA].
- commit writes: met [IA].
- space: met [IA].
- read-only `begin` O(maxreaders): met. The constant is independent of R, so G-5 is fine.
- `get` O(h) page reads: the only device-read bound, carried by `probe_𝔅`. This is the problem.

**L-136** [Def]:
- The result's within-page index on `PE(pg, k, ·)` is index state over a device head. L-136 (C-6 line 1405) requires the challenge to declare such index state memory-resident, "otherwise the grade does not stand". Challenge 2 declares nothing memory-resident.
- The result concedes this: "A grader who applies L-136 literally would grade this sub-item unexpressed" (V4-C2 line 126); "Grade risk" (line 171).
- Under the strict-reading rule the headline is **G-7, unacceptable cost (bound not expressible)**.

**Coverage, condition (b)** (PROTOCOL lines 156–160) [IA]:
- (b) requires every non-device head the operation reads to hold "only state the challenge **declares** memory-resident … with a size bound".
- The challenge places only meta and tree pages in the mapped file (line 152). It never declares the handles or the reader table memory-resident. The result admits this ("it does not say 'memory-resident' in so many words", line 124).
- I regard the reading "not on the device ⇒ memory" as substantively reasonable. It is not what (b) literally asks. This is a second, independent strict-reading failure of the same sub-item.

**Substance** [IA]: the within-page index avoids no device I/O, because the whole page is the unit that is read. If the orchestrator wants that to count, L-136 and (b) need a clarification (C-6's own U-35, line 1476). That is Q-5. It does not change the grade as frozen.

**Other notes.**
- **Height 1** (choice 3) rests on "Node splits and fanout (height fixed at 1 in the example)" (line 240), a parenthetical about the example only. With height 1, every O(h) bound is O(1) and a page holds the whole map. I record this as a weakly supported reading. It does not change the proposed grade.
- **NOSYNC history heads** (Θ(Σ states)): any S-level simulation of "any earlier committed state" must keep them, so this is a cost the challenge imposes, as the result says (§4.3) [IA].

### V4-C3 — Kafka. Recorded: informal. Proposed: **unacceptable cost**. Decidable now.

**Bounds** (challenge lines 306–310):
- dedup O(1): met.
- markers O(partitions): met.
- broker state: met. `Dec`/`TxOf` are counted as log annotations, which is acceptable.
- read_committed fetch O(returned + aborted entries skipped): **missed as presented**, for two independent reasons.

**(a) Choice 6, "skipped" includes markers, is not supported** [IA].
- The challenge's `Entry` type separates `Data` from `Marker` (line 265). The bound counts "aborted entries skipped", and a COMMIT marker is not an aborted entry.
- The result says the literal bound "is unattainable by every implementation" (line 107). That is false. A template can keep `PrevData(P, marker_off, data_off)`, set in O(1) when a marker is appended, and `NextData(P, d, d′)`, set in O(1) when data is appended. The walk then visits only Data entries in `[from, LSO)`, which are exactly the returned and the aborted ones. The worst case is O(1) per append.
- Counter-run: 1000 single-entry transactions on P, then 1000 commits; `fetch(from = 1000)` returns nothing but walks 1000 markers.
- So the literal bound is attainable and the presented template misses it. G-2: **fix argued**.

**(b) Decoder charge** [Def].
- Both fetch observers decode with "`sort` by `off`" (V4-C3 line 32), which charges `|R|·⌈log₂(|R|+1)⌉` (C-4.12 line 1193).
- Against O(returned + skipped), the grade is log(returned). This is exactly V4-C12's reason for its own unacceptable-cost grade.
- Emitting a set of `(off, …)` instead would move the ordering cost to the consumer, which V4-C12 rightly refuses under criterion 13 (V4-C12 line 87).

Either (a) or (b) suffices.

**Other notes.** The two-serial-orders presentation of the in-flight race is acceptable under G-4 (state-based denotation).

### V4-C4 — FoundationDB versionstamps. Recorded: informal. Proposed: **unacceptable cost**. Decidable now.

**Bounds** (challenge lines 392–395):
- `set_versionstamped_key` O(|key|), no read range: met.
- appends do not conflict: met.
- range read O(log n + m): **missed**.

**(a) Decoder.**
- `scan` and `get_range` output `Seq(k, v)` decoded by `sort` on `k` (V4-C4 lines 23, 70, 90). That is Θ(m log m), so the grade is log m (as for C12 and C3).
- §4's row (line 126) omits the decoder charge entirely.

**(b) Pending writes.**
- The result itself adds "plus O(those writes)" for buffered writes in the range (lines 9, 126). For `clear`s this is not covered by m: 1000 clears of absent keys in `[lo, hi)` followed by `get_range` return 0 entries and walk 1000 `TWn` nodes.
- A per-transaction path-copied tree (`set`/`clear` have no bound) would meet the bound. So this is also "fix argued".

**Interpretation choices checked.**
- The byte table (256 installed facts) is a constant-size template table. This is the D-5 precedent for V3-C2's `Gm` table. Supported.
- The witness-certified byte decompositions are pinned, so A3(b) is exact [IA]. The commit witness is O(|W| log n) within A6-w [IA]. Supported.
- Commit versions as environment arguments: needed to reproduce the determinized example (line 425).
- Observation, not a dispute: if `(cv, ord)` comes from the **invoker**, the identity semantics "assigned by the database" (lines 384–385) is met only if that argument is read as the environment's, as the result does (choice 3).

### V4-C5 — InnoDB doublewrite. Recorded: informal. Proposed: **unacceptable cost** (G-5), needs Q-3.

**Bounds** (challenge lines 483–484):
- **2 fsyncs per batch, 2 writes per page:** met. [MC-rep] `batch_fsyncs`, `batch_writes` on the S-level action list. This is a G-1(b) count, correctly labelled.
- **Recovery O(doublewrite slots + redo records after the checkpoint):**
  - the result: "O(S) per slot (`DINTACT`) … O(S) per page checked … met for fixed `S` (G-5)" (V4-C5 line 107);
  - G-5 requires a constant independent of S, which is the sectors per page, a challenge parameter (line 444, "S sectors"; example S = 2). The bound has no S term.
  - Strict outcome: **unacceptable cost for that bound**, as in C1(a).
- Mitigation [IA]: a uniform bound looks attainable only by moving per-page intactness bookkeeping into the S-level crash operation, which has no stated bound. This is a "fix argued" route, or the bound presupposes a constant page geometry. That is Q-3.

**Label.** The Lean model is S-level per page, and the lifting to batches is [IA]. "Informal" is the right semantic label.

### V4-C6 — asynchronous commit. Confirmed (informal).

- Bounds (lines 556–559):
  - async O(1), no flush: met; `async_no_flush` [MC-rep];
  - sync waits for one flush: met; `sync_group` [MC-rep];
  - recovery O(WAL after checkpoint): checkpoints are abstracted (line 576), so "whole WAL" is the natural reading.
- Splitting the synchronous commit into `commit` + `syncReturn` follows the serial-stream precedent (V3-C7).
- The outcome set is exact both ways (`crash_sound`, `crash_complete` [MC-rep]).
- LSNs as arguments with a "domain" guard is a minor presentation point and decides nothing.
- No dispute.

### V4-C7 — look-aside cache with leases. Recorded: ill-posed. **Confirmed**, category subject to Q-1.

- **Counterexample valid** [IA, checked against the text]:
  - `C.set` accepts iff `lease[k].token = τ` (line 594), with no age check;
  - a lost delete (lines 604, 617) leaves lease 1 in place;
  - so the `set` at t = 4 of version 1 (read before write w = 2) is Accepted and expires at 64;
  - a read at 63 > ack(w) + T = 62 hits version 1 < 2;
  - G2's exception (line 612) applies only to entries with `ver_read ≥ w`.
- The Lean statement `cex_g2` (`Lease.lean` lines 280–286) encodes this trace. Its `set` (lines 77–81) checks only the token, as the challenge does.
- G2 is a required obligation (obligation 2) and a central composite guarantee. It is false for every faithful construction. That fits PROTOCOL's "unsatisfiable" (line 90).
- Tension with F-028 line 50 (V3-C4: a false invariant is a defect): see Q-1. I propose **ill-posed stands**, because the false requirement is the case's main guarantee, not an edge.
- Cost rows: expressed and met [IA]. "O(1) expected" is expressed as a worst-case grade against an expected-cost reference (D-1, V3-C2 route). Acceptable.

### V4-C8 — two-phase commit. Recorded: informal. Proposed: **ill-posed** (tied to Q-1).

- The result's own machine-checked `cex_gid_reuse` [MC-rep] shows G1 **false** under the literal protocol when a committed gid is reused. The challenge permits reuse: "A gid may be reused after resolution … the candidate must not treat gids as globally unique over time" (line 719); `Co.run(g, work)` (line 701) lists no error.
- The construction avoids it with choice 4, a new client-level error `GidCommittedBefore` (V4-C8 line 38). That error is **not in the challenge text** (criterion 1, line 1109).
- The result states the consequence itself: "If a grader reads the identity clause as requiring Co to accept such reuse, G1 is false … and the outcome would be Challenge ill-posed" (line 97).
- Under the strict-reading rule, and for **consistency with V4-C7** (same shape: a required composite guarantee false for the protocol as written, with a minimal repair available), the headline is **ill-posed**.
- If Q-1 is decided the other way, then C7 and C8 should **both** be "Accommodated (informal) with defect".
- Secondary: choice 5 (no `recover` interleaved with an in-flight `run` of the same gid) is a further unstated restriction. It is weakly supported by "running `Co.recover()` … interleaved with crashes" (G4).
- Cost rows: expressed as counts and met. The recovery row's "message count" reading is acceptable.

### V4-C9 — van Emde Boas. Confirmed (informal).

- O(lg lg u) worst case: an E₆ work bound O(d(k)) with a per-level constant independent of k, so G-5 is respected [IA].
- Space O(u): the `Spl` tables have at most 2u rows plus O(u) nodes, inside the challenge's own O(u) (line 803). The O(u) split tables do **not** break any space bound.
- The per-u template is allowed by G-5 (u fixed for the instance's life; one uniform construction).
- Lean is a reference model, exhaustive for u ≤ 8 [MC-rep]. It is correctly not credited to the C-6 machine.

### V4-C10 — indexable skip list. Recorded: informal. Proposed: **unacceptable cost (bound not expressible)**. Decidable now.

- The challenge demands expected bounds over the coin flips for oblivious sequences, "stated as expectations over randomness" (lines 873–875). Its randomness is part of the state ("the random source", line 842). Supplying levels explicitly is a determinization **for the example only** (line 839).
- The template takes `ℓ` as an invocation argument (V4-C10 line 7).
  - The in-foundation statement is a worst-case grade **against R given the same levels**.
  - The expectation is "a meta-level statement: Pugh's analysis (Known, external, not re-proved)" (line 9).
- By G-1 (lines 119–130) and F-028 D-1 (line 89), a bound proved only at meta level over a quantity the construction does not define (a distribution over its arguments) is **not expressed**. G-1's exception covers only a probabilistic **accuracy** bound over an idealised hash; this is a **cost** bound.
- Criterion 6 (line 1114) also forbids changing the kind of bound, and the in-foundation claim is a worst-case relative bound.
- The F-028 D-1 route for V3-C2 (an expected-cost reference R, with the host deterministic under an external assumption on `H`) was available. The result rejected it (choice 1). G-2 grades the presented template.
- So: **G-7, unacceptable cost (bound not expressible)**.
- Round-1 C3 (seed as argument, meta-level probability, informal) predates the G-rules and concerned an accuracy bound. It does not override G-1.
- Q-4 asks whether the orchestrator wants to widen G-1's exception to expected-cost bounds of randomised structures.
- Everything else (span bookkeeping and rank/select: exhaustive small-model [MC-rep]; G-5 per MaxLevel) is fine.

### V4-C11 — rename + directory fsync. Confirmed (informal).

- Bounds (lines 966–969): O(1) namespace operations (hash indexes; counters for `Size`, `NL`), exactly 2 fsyncs (invocation count), and a linear statement of the post-crash set (a choice quantifier). All are expressed and met.
- Paths as component sequences and content as block lists are forced by FS-0 A3. Nothing in the challenge depends on byte-level splitting below block granularity.
- `close` is added because I2 and obligation 6 need it. Supported.
- Lean: a one-directory S model [MC-rep]. Correctly not credited to C-6.

### V4-C12 — numeric/timestamptz ledger. Confirmed (unacceptable cost).

- The `orderBy*` O(n) bound is missed by the `seq(pos)` decoder charge (C-4.12 line 1193). The result's refusal to emit a position-tagged set instead (criterion 13) is correct.
- All other bounds are argued met [IA]: B+-trees per X-ORD (program level), limb arithmetic, and materialised per-zone totals (L-115).
- **Claimed text gap confirmed** [Emp, grep]: no limitation row in C-6 §7, C-5.6 §7 or C-4.12 §7 records that every sequence-valued output of n items costs Ω(n log n) under FS-11.2. C-4.12's L-31 (line 2639) records only distinct keys.
- This gap is the root cause of my C3(b) and C4(a) disputes. The three cases must be graded alike.

### V4-I1 — Deferred-Choice Bag. Recorded: ill-posed. Proposed: **Accommodated (informal) with a challenge defect recorded**. Too harsh.

- The counterexample is valid [IA]: for x ∉ E, every world leaves x unused (worlds map into E), yet `remove(x) = Absent` (inventions line 61 vs line 23). `obl4_literal_false` [MC-rep] encodes it.
- It is a **missing scope qualifier**:
  - the repair "for x ∈ E" agrees with the operation definition and every example row (V4-I1 §0);
  - it is the same kind of slip as V3-C4's invariant false at n = 1, which F-028 line 50 rules "a defect, not ill-posed";
  - the specification of the structure is neither contradictory nor unsatisfiable;
  - only an obligation is stated one case too broadly.
- So the precedent decides this now. The grade is the result's own conditional one, **Accommodated (informal)**: every bound is expressed and argued met [IA], and A4 is checked exhaustively on small models for every stored world [MC-rep].
- I re-checked the conditional cost rows (one search per `remove`/`resolve`/`contains`; `pick` copy; O(1) `size`) and found no miss.

### V4-I2 — Observer-Quotient Store. Recorded: ill-posed. **Confirmed**, subject to Q-1.

- The counterexample is valid [IA]:
  - register `d`; put two records that differ only in decade; unregister `d`, which merges 1 into 0;
  - re-register `d`; then `get(1) = Gone(0)` with `S(0)` not equivalent to the original record "under the current O" (inventions line 146);
  - the challenge itself makes merges permanent (lines 95–96).
- The false obligation is substantive and reachable, not an edge case. Ill-posed is consistent with C7.
- If Q-1 adopts the "defect" rule, the case should be graded on its **strict** conditional, **unacceptable cost**: `fold` needs per-byte witnesses, so A6-w fails and the put/register grade is Θ(w_H) (V4-I2 §4).
- The reading "O(1)-word strings" does not rescue it, as the result correctly notes. This differs correctly from I3, where O(1)-word deltas do rescue the witness bound.

### V4-I3 — CRT-Sharded Residue Counter. Recorded: ill-posed. **Confirmed**. **Conditional result corrected.**

- Both counterexamples are valid [IA]. I read `CRT.lean`'s `rebuild`, `read`, `exact_meaning_false` and `obl1_second_false` against inventions lines 194–234. The encoding is faithful (rebuild from the other k−1 shards, CRT in `[0, M_P)`, range promise L = 15).
  - (1) The "exact meaning" bullets (line 213) are unconditional, and they fail after the rebuild that obligation 4 itself asks to exhibit.
  - (2) Obligation 1's second sentence (line 234) ignores taint propagated by a later rebuild.
- (2) is substantive. Ill-posed is consistent with C7 and I2, under Q-1.
- **Correction to the conditional result** [IA]. If Q-1 makes the case gradable, the conditional "Accommodated (informal) under O(1)-word deltas" does not stand, because of `read`'s bound O(Σ lag + k²) (line 230):
  - the presented `read`/`rebuild` compute each shard's lag sum by LET-Σ over `Log(l, δ) ∧ s_j < l` (V4-I3 line 64);
  - E₅'s conjunction row enumerates every `Log` tuple for that, since `<` gets no index (C-6 has no ordered-index row: ledger K4, C-6 lines 309–311);
  - so the cost is Θ(k·(n − base)), not Θ(Σ lag); with every shard up to date, Σ lag = 0 while the work is Θ(k·(n − base));
  - a ground-started TC along consecutive log indices (as V4-C3 does for offsets) would meet the bound: **fix argued**;
  - the conditional grade is therefore **unacceptable cost** under either delta reading.
- The O(1)-word-delta reading itself is **supported**. `sync` is stated O(1) (line 229), and no implementation can reduce an unbounded δ in O(1).

### V4-I4 — Clock-Fed Vesting Ledger. Confirmed (informal).

- "O(1) rational operations per grant" is expressed as a count of Β₆ arithmetic operations per event (G-1(b), the challenge's own unit). "Polynomial sizes" is shown by reduced storage with Bézout-certified writes (A6-w within the reference's writes) [IA].
- Non-reduced output pairs are explicitly allowed by obligation 2 ("any representation … order-preserving and lossless").
- `ClockRegression` first is supported by example row 5.
- V3 (Settled is stable), τ monotonicity and clawback are proved in general at S level [MC-rep].

---

## 3. Ill-posed calls: validity and category

| Case | Counterexample valid against the challenge's own definitions? | Lean statement faithful? | Nature | Proposed category |
|---|---|---|---|---|
| C7 | yes (lines 594, 612) | yes (`Lease.lean` 77–81, 280–286) | central guarantee false | ill-posed (Q-1) |
| C8 | yes, by the result's own `cex_gid_reuse` (not re-read in Lean) | not re-read | central guarantee false; avoided only by an unlisted error | ill-posed (Q-1), for consistency with C7 |
| I1 | yes | `obl4_literal_false` (described; not re-read line by line) | missing scope qualifier | **defect, not ill-posed** (F-028 line 50) |
| I2 | yes | described in V4-I2 §0; not re-read | substantive obligation false | ill-posed (Q-1) |
| I3 | yes, both | yes (read) | (1) scope slip, (2) substantive | ill-posed (Q-1) |

---

## 4. Machine-checked vs informal labels

- **All 16 labels are correct** [Emp]. No result claims "Accommodated (machine-checked)".
- Every V4 Lean file is self-contained, with no `import` lines; I grepped all twelve case files. So none of them can support a claim about a C-6 mechanism. The results say so: "does not import the C5/C6 machine".
- The [MC] items are S-level or reference-model facts. The template ≡ S link and A0–A6 are informal everywhere, as in round 3 (F-028 line 17).
- C-6 L-108 (amended) states that nothing in C-6 is machine-checked on a C-6 machine.
- C5 and C6 are the only withheld C1–C6 cases with any Lean. C1–C4 have hand traces only.

---

## 5. Consistency checks across cases and with round 3

| Topic | Finding |
|---|---|
| Sequence-valued outputs vs O(n)/O(m) bounds | **Inconsistent.** C12 charges the FS-11.2 decoder and misses its bound; C3 (read_committed) and C4 (range read) ignore the same charge. Resolved by C3, C4 → unacceptable cost |
| G-5 for challenge parameters | **Inconsistent.** I3 applies G-5 correctly (`add` independent of k). C1 (`cap`) and C5 (sectors S) cite G-5 as **permitting** parameter-dependent constants, which its text forbids. Q-3 |
| False required guarantees | **Inconsistent.** C7 is ill-posed; C8 (same shape) is informal via an unlisted error; I1 (edge slip) is ill-posed against the V3-C4 precedent. Resolved here: C8 → ill-posed, I1 → informal; Q-1 for the rule |
| Randomness | C10 uses meta-level expectation over argument levels. V3-C2 (F-028 D-1) put the expectation in R's coins (FS-12.5). C10 does not meet G-1 as written |
| Witness size (A6-w) | Consistent: C4 (commit witness O(\|W\| log n)), I2 (fold fails strict), I3 (quotient witness under O(1)-word deltas) all apply A6-w the same way |
| S-level crash simulation (L-117) | Consistent across C1, C2, C5, C6, C7, C8, C11 and I3, and with V3-C7/V3-C11 |
| Blocking as a tag (serial stream, B1) | Consistent: C2 `("blocked")`, C8 `"blocked"`, C1 `WouldBlock` (the challenge's own abstraction), V3-C7 |
| Composition across owners | C7 and C8 compose at client level over individually accommodated templates (FS-9.1/9.2; no FS-9.6). I3's `rebuild` reads other owners' heads, and the result correctly says this is outside FS-14's single-owner relation (C-4.12 FS-14 line 1426ff; FS-9.6 [Conj], line 1107). Not an inconsistency, but I3's grade (if gradable) rests on an argument outside FS-14 |

---

## 6. C-6 text gaps and observations confirmed

1. **Sequence-decoder Ω(n log n), no limitation row** (V4-C12 line 91). **Confirmed** [Emp: grep of the C-4.12, C-5.6 and C-6 limitation sections; only L-31 on distinct keys]. It affects C3, C4 and C12 in this round. Recommend a limitation row, or a decoder for relations already ordered by a position head.
2. **L-136 vs within-unit indexes** (V4-C2 line 174). **Confirmed as an open gap.** L-136 does not distinguish an index inside one charged unit from one across units. C-6's own U-35 (line 1476) leaves it to the coordinator. As frozen, it decides C2 against the grade.
3. **Delayed classes do not protect Int counters** (V4-C7 §5). **Confirmed** [Emp + IA]: D8′ (C-6 line 742) concerns Idents in `Alloc`, and L-118 (revised) lets discarded states "impose nothing further". So a token counter that is not an Ident may regress under `delayed(δ)`, and only durable classes are safe. No limitation row names this. It is an observation, not a defect.
4. **C-6 class map is per program, not per transaction** (V4-C6 line 118). Confirmed as an observation, not a defect.
5. **FS-14 has no multi-owner accommodation relation** (V4-I3 §2.3). Confirmed [Emp: FS-14 is defined for one template by one owner; FS-9.6 is a conjecture]. This bears on every "composition across owners" case in which a program reads another owner's heads.
6. **Challenge defects confirmed:**
   - C1: pruning and walk text vs obligation 3 and the lookup bound (§2, C1(b));
   - C7: G2;
   - C8: gid reuse;
   - I1: obligation 4 scope;
   - I2: obligation 5;
   - I3: exact meanings and obligation 1;
   - C2: the height-1 parenthetical is ambiguous (minor).
7. **Not confirmed:** V4-C3's claim that the literal read_committed bound is unattainable. A skip-link template attains it (§2, C3(a)).

---

## 7. Questions for the orchestrator (F-028 Q-style)

- **Q-1. False required properties: ill-posed or defect?** PROTOCOL line 90 ("contradictory or unsatisfiable") vs F-028 line 50 (V3-C4: a false invariant is a defect).
  - [Eng-prop] **Defect** when the false item is a scope slip with an evident repair that agrees with the author's own definitions and examples (V3-C4, V4-I1). **Ill-posed** when a central required guarantee or obligation is false on reachable runs of the protocol as written (V4-C7, V4-C8, V4-I2, V4-I3; V3-I8).
  - Either way, C7 and C8 must be graded alike.
  - Affects C7, C8, I1, I2, I3.
- **Q-2. V4-C1 lookup after prefix pruning.** Should the §4 lookup row be recorded as "met only where invisible members form a prefix", with the challenge's pruning/walk tension recorded as a defect?
  - [Eng-prop] Yes, record both. This does not decide the grade (Q-3 does).
- **Q-3. G-5 and device geometry** (page capacity in C1, sectors per page in C5). G-5's text requires constants independent of the parameter. I believe neither bound is attainable uniformly in the worst case without moving costs into unbounded operations.
  - [Eng-prop] Apply G-5 as written, so C1 and C5 are **at unacceptable cost**. Record each bound as "presupposes constant geometry" in the Stage E analysis, as C-6 did for L-137.
  - The lenient alternative (geometry is not a G-5 parameter) would restore both to informal, and needs a PROTOCOL amendment.
- **Q-4. Expected-cost bounds of randomised structures** (C10). G-1's exception covers only accuracy bounds over idealised hashes.
  - [Eng-prop] Keep G-1 as written: C10 is at unacceptable cost (bound not expressible).
  - If widened, the deterministic core should be required in the expected-cost form of V3-C2 (FS-12.5 expectations over R's coins), not as a per-argument relative grade.
- **Q-5. L-136 for within-unit indexes** (C2; C-6 U-35).
  - [Eng-prop] As frozen, C2 is at unacceptable cost (bound not expressible).
  - A PROTOCOL clarification ("an index confined to one device tuple's unit, reached only after that tuple is charged, is part of reading the unit") would be a new rule. It would apply to later rounds and to regression re-runs, not retroactively as independent evidence.

---

## 8. What this audit does not claim

- It edits no result file and changes no grade. The proposals are for the orchestrator.
- It re-ran no Lean. Every [MC] item is as reported, except that I read the statements in `C7/Lease.lean` and `I3/CRT.lean` against the challenge text.
- Several cost arguments here are [IA]: the C3 skip links, the C4 per-transaction tree, the I3 LET-Σ enumeration, and the attainability claims in Q-3. Each is a program-level sketch, not a built template.
- It audits only these 16 results. V4-I5..I8 are out of scope.
