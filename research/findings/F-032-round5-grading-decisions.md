# F-032: Round 5 grading decisions (orchestrator)

**Engineering decision, orchestrator, 2026-12-19.** These decisions answer the Q-list in the independent audit `research/reviews/round5-audit.md` (§ Q-list). Together with that audit, they govern the round-5 grades, as F-030 did for round 4.

The audit's recommended answer is adopted for every question. Where this file adds a condition, the condition is stated. PROTOCOL as amended by P2 and P3 applies throughout.

| Q | Question (short form) | Decision | Cases affected |
|---|---|---|---|
| Q-1 | Does a G-9 repair that raises a promised cost fail (c)? | **No**, if the challenge's own text or examples already imply the raised cost. In that case the promise "in its stated sense" never included the lower cost, so the repair corrects a scope or wording slip and the item is a **defect**. A repair that lowers what the client was promised in substance still fails (c). Applied: C1 (m = 0 is forced by line 61 and example T3), C5 C3 and C1-run (repaired to the item's own self-check counting), C8 (σ = 1 scope). All are defects. | C1, C5, C8 (no headline change) |
| Q-2 | How to read O(f) when f vanishes (log Q at Q = 1)? | **FS-12.9 form with its +1.** By G-9, the literal reading contradicts the item's own PO-2. | I7 stays informal |
| Q-3 | A witness cap β that is unstated, or stated wrong? | A stated β is graded as stated. An unstated β is a recorded presentation gap if a fitting β is shown [IA]; it is not a construction failure. | C9, C10 stay construction failures; C1 and C3 record the gap |
| Q-4 | Is a durable log write a synchronous write for G-11? | **Yes.** | C12's client-level sensitivity becomes unacceptable cost |
| Q-5 | Must FS-12.10's ∀R hold for G-10 grades? | **No.** The named reference suffices. | none |
| Q-6 | Does C6-G1 (c) constrain write effects? | **No**, as written. | I3's cause label only |
| Q-7 | Is a G-11 → G-6 failure "criterion 5 only"? | **No.** It is a cost failure, so "(bound not expressible)" is dropped. | C7 qualifier |
| Q-8 | Read unqualified counts and complete I/O accounts strictly? | **Yes.** | C3 merge read missed (no headline change) |
| Q-9 | Does L-142's "or at client level" accommodate a client-level composite? | **No.** FS-14 relates one template with one owner to S, and M-op forbids client-side control flow. L-142's wording is a confirmed text defect of frozen C-7 (recorded for future work). | C11, C12, I5, I6 stay inherent |
| Q-10 | Are one-change repairs construction failures under G-2? | **Yes.** What is graded is what is presented, and fixes are "argued". | the 9 construction failures stand |
| Q-11 | Which cause label applies to undeclared helper state? | The consistency reviewer's rule: CH for the challenge's own state, FL where the foundation forces it, CG otherwise. | labels only |
| Q-12 | Does an all-delayed(∞) commit class escape G-11? | **No.** | no headline change |

**Checklist corrections.** The audit lists entries to correct: C7 (i) R7-5, C3 (a) merge, I6 (d) writes, C8 headline (rebuild miss) and I3 (h) line 238. They are adopted as stated in the audit, which governs those entries. The graders' files are not rewritten.

**Governing round-5 totals** (strict headline; machine-checked / informal / unacceptable cost / not accommodated inherent / not accommodated construction failure / ill-posed):

- All 20: **0 / 2 / 5 / 4 / 9 / 0**
- Withheld 12: 0 / 0 / 4 / 2 / 6 / 0
- Inventions 8: 0 / 2 / 1 / 2 / 3 / 0

Lists:

| Grade | Cases |
|---|---|
| Informal | I7, I8 |
| Unacceptable cost | C2, C3, C7, C8, I4 |
| Inherent | C11, C12, I5, I6 |
| Construction failure | C1, C4, C5, C6, C9, C10, I1, I2, I3 |

**P3 (repeated as required).** No case of round 5 is graded "Accommodated (machine-checked)". The P3-2 shortfall: the bounded A0–A6 checker does not check A1(i)/(iii)/(iv), A3(c), T1 or T2, all-allocator A0, all commits, unbounded runs, or A6 against a challenge reference. Its arguments are enumerated, and its encodings were written by the checker's author (`validation/amendments/P3.md` P3-2, items 1–9).
