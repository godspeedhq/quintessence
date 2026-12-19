# H-020 audit (independent auditor)

- Date: 2026-12-19. Auditor did not write any of the mapped material.
- Read: `research/hypotheses/H-020-three-primitives.md` (T3, grades, decision rule, A1, A2, N1); `validation/results/H020/batch-A.md` … `batch-D.md`; challenge and invention texts under `validation/disclosed/withheld/` and `validation/disclosed/blind-invention/` where a grade was checked (v1 C2, C6 and cost lines; v2 B2-3; v3 C2, C9, C12; v4 Ch. 3, Ch. 10, invention cost lines; v5 Items 2, 6, 11, 12, V5-2).
- Not read: `validation/results/round*`, `research/findings/`, `research/reviews/`, `research/FINAL-REPORT.md`, the sealed folder.
- Tallies were done with a Python script outside the repo (per-item grade table below is its input).
- Evidence labels: **[Emp]** = counted from the files; **[IA]** = informal argument / auditor judgement.

## Headline

| Reading | E | C | G | O | X | Z | N | E/N | Decision (A1 rule) |
|---|---|---|---|---|---|---|---|---|---|
| Mappers as filed (lenient, arithmetic corrected) | 64 | 0 | 2 | 3 | 8 | 13 | 69 | 92.8% | Supported |
| **R1 audited, lenient** (registered rule) | **65** | 0 | 2 | 2 | 8 | 13 | 69 | **94.2%** | **Supported** |
| R1 audited, strict | 65 | 0 | 2 | 2 | 8 | 13 | 69 | 94.2% | (Supported) |
| R2 (post hoc), lenient | 65 | 0 | 2 | 2 | 8 | 13 | 69 | 94.2% | Supported, but vacuous (see B) |
| R2 (post hoc), strict, count metric | 42 | 23 | 2 | 2 | 8 | 13 | 69 | 60.9% | (Supported) |
| R2 (post hoc), strict, word-step metric | 35 | 30 | 2 | 2 | 8 | 13 | 69 | 50.7% | (Inconclusive) |

Original 82-item rule (continuity): R1 lenient E = 65 of 82 (79.3%) ≥ 46 → Supported. R2 strict: 42/82 (51.2%) or 35/82 (42.7%) → Inconclusive. [Emp]

**Bottom line [IA].** R1 is Supported, but no item in it is graded C, and that follows from the reading, not from evidence. The same holds for R2 lenient: the O(log n) allowance is exactly the cost of using P1 as RAM (key = address), so the vacuity N1 points at only moves into the allowance. The only reading that can fail is **R2 strict**. It lands at 51–61% depending on the cost metric for counted bounds, or 44–56% if the 14 items with no stated bound are left out. That is near the 55% line, so call it Inconclusive.

---

## A. R1 (as registered, with A1/A2)

### A.1 Recount from the per-item tables [Emp]

| Batch | Prose totals (lenient) | Recount from table (lenient) | Recount (strict) | Discrepancy |
|---|---|---|---|---|
| A (rounds 1–2, 30) | E25 Z5 | E25 Z5 | E22 C3 Z5 | none |
| B (round 3, 20) | E13 G1 O3 X2 Z1 | E13 G1 O3 X2 Z1 | same | none |
| C (round 4, 20) | **E13** G1 X6 Z3 (sums to 23) | **E10** G1 X6 Z3 | same | **prose overstates E by 3**. E items are V4-C1, C2, C3, C4, C9, C12, I1, I4, I6, I8 (10) |
| D (round 5, 20) | E16 Z4 | E16 Z4 | same | none |
| All 90 | E67 (from prose) | **E64** C0 G2 O3 X8 Z13 | E61 C3 | −3, all from batch C |

### A.2 Grade corrections under R1

**One dictionary rule for all 90 items (issue 2) [IA].** R1 allows any layer layout in P3. A fixed-depth radix trie in P3 is a deterministic dynamic dictionary. Lookup, insert and delete cost O(|k|) word steps in the worst case (16-ary: 16 steps per 64-bit word), and space is O(16·total key nibbles) words, which is linear in key bytes. That is exactly the cost model batch A gives its candidate P4, O(|k|+|v|).
- Batch A's claim that "no such dictionary is known" is wrong for this cost model. Tries are textbook. The open question about deterministic dictionaries concerns O(1) per *key* for keys longer than a word with near-linear space, which no item requires.
- Rule applied everywhere: under R1, a key-to-value map (keys of bounded or stated length) meets an expected-O(1) hash bound strictly, using the P3 trie.
- Effect: C6, P-A2 and P-A3 go from **strict C to strict E**.
  - C6: the unique-table key (var, lo, hi) is 3 words and the memo key (u, v) is 2 words, so each lookup is O(1).
  - P-A2: the lookup head(k) is O(|k|), independent of other keys, followed by a search over the versions of k only.
  - P-A3: the key → latest-offset map is O(|k|) per append and per compacted record.

**Replication and CRDT consistency (issue 3, V5-C12, V4-C3, and V3-C9) [IA].** The batches disagree with each other:
- C2 (an RGA CRDT) is graded E;
- V3-C9 (a dotted multi-value register CRDT) is graded O;
- V5-C11 and V5-C12 (protocols over an unreliable network modelled as data) are graded E.

Consistent rule: **O applies only if some required guarantee depends on components that are really separate.** That means independent failure domains, quorum or majority liveness, real message passing, or concurrency inside one transaction (lock-freedom).
- Items whose obligations are properties of per-node state transitions, with the network or delivery as environment nondeterminism, are graded on cost.
- CRDT convergence, for example, is a theorem about `merge`, and partitions only make the sync order arbitrary.

Under this rule:
- **V3-C9 goes O → E**, strict E as well. Per-replica (Sib, CC) sits in P1 under a replica prefix. put, sync and get cost O(|R|+|Sib|) layer steps plus O(log n) to locate the prefix. The metadata bound is met.
- **V5-C12 stays E.** The item itself abstracts timeouts as real time and orchestrator replication, models the network as a multiset, and asks only for local atomic handlers.
- **V4-C3 stays E.** The text says "Replication … multiple brokers … abstracted". The core is a per-partition log, a coordinator table and epoch fencing, all data.
- **V3-C8 (ABD) stays O**: linearizability over crash-prone replicas with majority liveness.
- **V3-C10 (MS queue) stays O**: lock-freedom and hazard pointers.
- Sensitivity: grading C2 O instead, so that both CRDTs are O, gives E = 64. Grading V5-C12 O gives E = 64. Neither changes the decision.

**Other rulings on issue 3 [IA]:**
- **V3-C2 cuckoo eviction: E stands.** The challenge treats h and g as given hash functions, and the expected-O(1) insert analysis is over them as idealised random functions. A kick slot drawn from a further fixed hash r(φ, i, step) rests on the same idealisation and needs no source T3 lacks. Deterministic BFS insertion is another option. Neither needs a secret.
- **V3-C12 leases: non-E stands.** G as filed, with O equally defensible.
  - With clocks fed in by the caller (as V4-C3, V4-C4 and V4-I4 do), the clocks stop being the gap. What remains is the item's core: partitions, consensus-backed failover and clients pausing in separate failure domains. That is distribution, so O.
  - Without fed-in clocks it is G.
  - Either way it is not E, so E/N is unaffected.
- **V4-C10 skip list: G stands.**
  - The interface `insert(k)` takes no coin argument, and the state includes "the random source".
  - C3's seed is different: it is an explicit argument of `new`, so treating it as input was legitimate.
  - The mapper's impossibility sketch holds. With levels fixed at insertion (I4) and chosen deterministically, an adversary who knows the rule (T3 has no secrets) can force long level-1 runs, giving Θ(n). That breaks even the lenient O(log² n).
- **A-batch items with no stated cost bound (14 non-Z: C1, C2, C4, BI-1..BI-6, PB2-1, PB2-2, PB2-4, PB2-5, PB2-6).**
  - Their E grades rest on a convention batch A invented: the textbook algorithm serves as the reference. H-020 defines E only against "the challenge's reference bounds".
  - These grades test only that the layout is not wholesale. Under R1 that cannot fail, so they carry almost no information.
  - Kept as E, as the most reasonable reading of the vacuity guard, with this sensitivity: without them, R1 is E = 51 of N = 55 (92.7%). [Emp]
- **Z boundary.** P-B1..B4, PB2-3, V3-C11, V4-C5, V4-C6, V4-C11, V5-C1, V5-C2, V5-C6 and V5-I2: Z stands for all 13. In each case, what survives A1 is a plain map or array with no data-structure content of its own. Borderline cases:
  - **V5-C2 (RAID-1).** I1 and G2–G4 are crash clauses, C2 is the resync cost and the bitmap exists only for recovery. Left: "write to two arrays". Clean Z.
  - **V5-I2 (stamped map).** Epochs, F, LOST and VOLATILE exist only because of crashes, so without crashes F stays empty. Clean Z. Note: modelling `crash()` as an ordinary operation, as the mapper's pre-A1 note does, would give E/E; A1 rules that out.
  - **PB2-3 (polynomial seal).** Z under A1's "storage-integrity requirements". The secret uniform r exists only to detect tampering. If an auditor reads the secrecy requirement as surviving A1, it is G (secret randomness), giving N = 70 and E/N = 92.9%. Still Supported.
  - **V5-C6 (FTL).** Borderline. Greedy GC with the C1 bound is a real log-structured cleaning structure, but it exists only because of erase-before-program, which is media semantics, explicitly dropped. Z accepted. If graded instead, it would be E/E (P3 device image), giving E/N = 66/70.
  - **V4-C11 (rename).** Borderline. A volatile namespace remains: rename errors, hard links, exchange, nlink. The mapper judged it "not the item". Accepted. As an E it would give 66/70.

### A.3 R1 totals [Emp]

| Batch | E | C | G | O | X | Z | Strict E |
|---|---|---|---|---|---|---|---|
| A | 25 | 0 | 0 | 0 | 0 | 5 | 25 |
| B | 14 | 0 | 1 | 2 | 2 | 1 | 14 |
| C | 10 | 0 | 1 | 0 | 6 | 3 | 10 |
| D | 16 | 0 | 0 | 0 | 0 | 4 | 16 |
| **All** | **65** | **0** | **2** | **2** | **8** | **13** | **65** |

- N = 90 − 8 − 13 = 69. E/N = 65/69 = **94.2%**, which is at least 55%: **Supported** (desk evidence only).
- 82-item rule: 65 ≥ 46, so Supported.
- Net change from the corrected filed totals: +1 lenient (V3-C9), +4 strict (C6, P-A2, P-A3, V3-C9).

## B. Vacuity assessment of R1

- **[IA] Yes.** For in-memory structures, R1's E grades follow from "P3 + layer code = word RAM".
  - Under R1 the only ways to get a non-E grade are G (randomness, clocks) and O. There is no C anywhere after audit: 0 of 69 [Emp].
  - A mechanism that cannot produce a C on in-memory items is not testing them.
  - Batch D says this outright in its conventions ("P3 + layer = word RAM … this is what gives strict E"). Batches B and C rely on it under other names ("P3 heap", "P3 radix trie").
- **Count [Emp], from the per-item classification below.** Of the 65 R1 E grades:
  - **23** reach strict E only because pointer or dictionary structures sit in P3 as RAM (tag P). They drop to strict C under R2.
  - **7 more** used P3 pointer layouts but are stated in counted units (node or page visits, bucket or block writes, rational operations). P1 meets those counts too (tag K). In word steps they also depend on RAM.
  - So **23 to 30** R1 strict-E grades depend on word-RAM emulation.
  - The rest:
    - 20 use P3 for bit-level or numeric-column content (tag B);
    - 12 are native to P1/P2 (tag N);
    - 3 meet their bound by bulk-loading the whole structure with one range read and computing in layer RAM (tag U), which works only when the bound is at least the structure's size.
- **The lenient allowance does not rescue the test [IA].** P1 with integer keys is a pointer machine at O(log n) per access, the textbook RAM simulation. So every RAM algorithm meets its bound within one log factor using P1 alone, even if P3 were removed entirely.
  - R1 lenient and R2 lenient are therefore **both** universal for in-memory structures.
  - Of the 65 lenient E grades, the same 23–30 follow from "P1 + layer = RAM with log slowdown".
  - Only a strict reading with P3 restricted (R2 strict) can discriminate.

## C. R2 (post hoc, labelled; per Note N1)

**Interpretation used [IA].** N1 lists what may go in P3: bit-level content, namely bitmaps, sketches, filters, succinct structures (rank/select directories included) and fixed-width numeric columns. Auditor's reading of "numeric column":
- P3 words may hold **data values of the abstract content**: counts, numbers, colour labels, fixed-size payloads, sorted key columns, a permutation's own entries, entity-to-entity mappings that are part of the abstract state (for example V5-I4's `pred`), and pointer-free implicit layouts of numeric aggregates (heap-indexed segment trees, vEB static layout, a Merkle post-order array).
- P3 words may **not** hold representation pointers: links, child or parent indices, adjacency offsets, trie nodes, hash buckets or free lists.
- Without this line, "numeric column" would admit any array of integers, and R2 would collapse back into R1.

Other conventions:
- Dense integer ids are allowed where the item hands them out or can assign them: V4-C3 PIDs, V5-C11 outbox ids, V5-C12 saga ids.
- Layer RAM is still allowed as transient scratch within one operation.
- **Count metric:** where a bound is stated in node, page, block or bucket operations, one primitive operation counts as one unit, following batch A's convention.
- **Word-step metric:** those bounds are instead charged in word steps, so a P1 access costs O(log n).
- Lenient means within an O(log n) factor.

**Totals [Emp]:**

| Batch | R2 lenient E | R2 strict E (count) | R2 strict C | G | O |
|---|---|---|---|---|---|
| A | 25 | 17 | 8 | 0 | 0 |
| B | 14 | 5 | 9 | 1 | 2 |
| C | 10 | 8 | 2 | 1 | 0 |
| D | 16 | 12 | 4 | 0 | 0 |
| All | **65** | **42** | **23** | 2 | 2 |

- R2 lenient: 65/69 = 94.2%, Supported. But it is vacuous for the reason in B. [IA]
- R2 strict, count metric: 42/69 = **60.9%**.
- R2 strict, word-step metric: the 7 K items also become C, giving 35/69 = **50.7%**, Inconclusive.
- Leaving out the 14 no-bound items, N = 55:
  - count metric: 31/55 = **56.4%**;
  - word-step metric: 24/55 = **43.6%**.
  - Both are borderline to Inconclusive. [Emp]
- G and O are unchanged (V3-C12, V4-C10; V3-C8, V3-C10). Under R2, V4-C10 would still be G. With coins it would be lenient E and strict C, since its pointer nodes would sit in P1.

**Grade changes from R1 (all are strict E → strict C; lenient stays E) [IA]:**

| Item | Rd | One-line reason |
|---|---|---|
| C2 | 1 | DFS `read` over the child index in P1 is O(n log n), against the textbook O(n). It needs P3 first-child and sibling pointers. |
| C5 | 1 | `parent[]` is a representation pointer, so it goes to P1. m ops cost O(m α(n) log n). |
| C6 | 1 | Node fields lo/hi and the unique and memo tables move to P1. `apply` costs O(\|u\|\|v\| log n). |
| C9 | 1 | Binomial-heap links move to P1. `extract_min`/`meld` cost O(log² n) and amortised `insert` costs O(log n). |
| BI-1 | 1 | Small-to-large relabel walks adjacency in P1, O(log² n) amortised against the textbook O(log n). This item has no stated bound. |
| P-A2 | 2 | head(k) sits in P1, so `read`/`as_of` cost O(log n_total) and depend on other keys, which the bound forbids. |
| P-A3 | 2 | The key → latest-offset map sits in P1, so compaction costs O(range · log n). |
| PB2-4 | 2 | Refcounted heap nodes move to P1, so the sweep costs O(freed · log n). No stated bound; the reference is the textbook. |
| V3-C1 | 3 | Finger-tree nodes and thunks move to P1. cons/viewl cost amortised O(log n), against O(1). |
| V3-C3 | 3 | Splay pointers move to P1. Operations cost amortised O(log² n). |
| V3-C4 | 3 | Transition rows and suffix links move to P1. `extend` costs amortised O(log n), against O(1). |
| V3-C6 | 3 | The double-array trie is not succinct, so the term dictionary goes to P1. A term query costs O(log n + \|t\| + \|postings\|). An FST counted as succinct would give E. |
| V3-I1 | 3 | prev/next live links and level pointers move to P1. `append` costs O(log n), against O(1), and sum_bounds costs O(log n + k log n). |
| V3-I4 | 3 | Adjacency is a variable-length pointer structure and goes to P1. move/swap cost O(log n + deg), against O(deg). |
| V3-I5 | 3 | The grid-bucket dictionary goes to P1. `put` costs O(3^d(d + log n)). |
| V3-I6 | 3 | P1 has no rank operation, so the order-statistic tree is built of P1 nodes. Each query costs O(log² m). |
| V3-I7 | 3 | The reduced-word dictionary goes to P1, adding log n to each put and rekey. |
| V4-I1 | 4 | The value → id dictionary goes to P1. Matching and free-element bookkeeping cost O(log n) per access. pick and size are no longer O(1). |
| V4-I6 | 4 | The key → slot dictionary goes to P1, against "O(1) expected". `orphans()` costs O(log n + k). |
| V5-C4 | 5 | The path → node map goes to P1, against expected O(1). Child and watch lists move to P1 too. |
| V5-I6 | 5 | The (e, v) → slot index goes to P1, so `add_ref` costs O(log n), against O(1). |
| V5-I7 | 5 | Holder unit lists are links and go to P1, so `transfer` costs O(log n), against O(1). |
| V5-I8 | 5 | The bid list goes to P1 (ordered by (amount, seq)), so place/retract cost O(log n), against O(1). |

R2 strict-E items that hold only under the count metric (tag K): C7, P-A4, V4-C1, V4-C2, V4-I4, V5-C7, V5-C9. All of these are pointer or page structures moved into P1. Their counted bounds survive, but the word-step cost gains a log n. [IA]

R2 strict-E grades that rest on the auditor's content-versus-representation call: V3-I2 (permutation entries), V5-I4 (asset and chain identity columns), V5-C12 (dense saga ids), V4-C9 (implicit vEB layout). If all four were ruled representation, R2 strict would be 38/69 (55.1%) under the count metric. [Emp/IA]

## D. Missing primitives (A2)

| Candidate | Prompted by | Irreducible | General | Small (storage, stated cost) | Ruling |
|---|---|---|---|---|---|
| P4 unordered keyed map, O(\|k\|+\|v\|) | C6 (batch A); also P-A2, P-A3 | R1: **no**, the P3 trie gives it. R2 lenient: **no**, P1 is within the allowance. R2 strict: yes | yes; R2 strict improves C6, P-A2, P-A3, V3-I5, V3-I7, V4-I1, V4-I6, V5-C4, V5-I6 | yes on its face | R1: rejected. R2 lenient: rejected. R2 strict: passes A2 as written, **but** with word-sized integer keys it is O(1) random-access memory, so it brings back exactly the unrestricted word RAM that R2 removed; admitting it turns R2 back into R1. Auditor: **rejected on A2's anti-vacuity purpose**, and reports this openly. |
| Coin source `coin() → 64 bits`, O(1) | V4-C10 | yes in all readings (T3 is deterministic) | **no**. No other gradable item changes grade: C3's seed is an input and V3-C2 is E via a fixed hash. Deterministic hash maps would gain under batch A's old convention, but the trie already covers them (R1), and under R2 hashing is bound to P1 either way. | **no**. It is not a storage primitive, and T3 lists randomness under "Not in T3" on purpose. | Rejected (R1, R2) |
| Bounded-drift clock `now()` | V3-C12 | yes | **no**. Every other time-dependent gradable item works with time fed in by the caller (V4-C3, V4-C4, V4-I4). The lease item V4-C7 is X and V4-C6 is Z. | **no**. It is not a storage primitive, as the mapper itself flags. | Rejected (R1, R2) |
| P1 order statistics (`count_range`/`select_index` in O(log n)), found by the auditor under R2 | V3-I6 | R1: no (P3 order-statistic tree). R2 lenient: no (augmented P1 tree, log² n). R2 strict: yes | weak: it also helps V4-C10's rank/select, but that item stays G | yes: an extension of P1's cost model | Rejected: fails generality among gradable items |

Final primitive-set size [IA]:
- **R1: 3.**
- **R2 lenient: 3.**
- **R2 strict: 3** under the auditor's ruling, or 4 if P4 is admitted under A2's letter, which makes R2 strict collapse back into R1.
- Items covered at E with three primitives: 65/69 (R1 and R2 lenient) and 42/69 (R2 strict, count metric).

## E. Growth signal (rounds 1–5 as discovery order)

Two counts per round. **First-appearance** counts items needing a primitive not named in an earlier round, assuming each candidate is available once named. **Unserved** counts items left non-E for want of a primitive, with every candidate rejected. [Emp from the tables, rulings IA]

| Reading | Round 1 | Round 2 | Round 3 | Round 4 | Round 5 |
|---|---|---|---|---|---|
| Mappers as filed, strict, first-appearance | 1 (C6: P4) | 0 (P-A2, P-A3 use P4) | 1 (V3-C12: clock) | 1 (V4-C10: coin) | 0 |
| R1 audited, first-appearance = unserved | 0 | 0 | 1 (V3-C12) | 1 (V4-C10) | 0 |
| R2 lenient (same as R1) | 0 | 0 | 1 | 1 | 0 |
| R2 strict, first-appearance (P4/RAM named in round 1) | 5 | 0 | 1 | 1 | 0 |
| R2 strict, unserved | 5 | 3 | 10 | 3 | 4 |

Reading [IA]:
- Under R1 the count is 0-0-1-1-0. The "falling towards zero" claim looks supported, but only because R1 cannot produce C.
- The two non-zero rounds come from things T3 excludes by design (clocks, coins), not from storage.
- Under R2 strict, the need first appears in round 1. Every later strict C needs the same thing, O(1) addressable memory. So first-appearance falls to 0, while unserved items do not fall (5, 3, 10, 3, 4).
- The one missing piece is the word RAM itself.

## F. Other grades or claims judged wrong or weak

1. **Batch C totals (Emp).** "E 13" should be E 10. The row sums to 23 of 20 items.
2. **Batch A, three strict C items (IA).** C6, P-A2 and P-A3 should be strict E under R1. The irreducibility argument for P4 is wrong for an O(|k|) cost model, because tries give it deterministically. Batches B, C and D already use that rule.
3. **V3-C9 (IA).** Should be E, not O, for consistency with C2. Both are CRDTs whose obligations concern merge algebra on local state. Alternatively both should be O; the mappers' mixed treatment is inconsistent.
4. **V4-I1 pick (IA).** The mapper satisfies "amortised O(1) + O(|E|)" with "one augmenting search … within the allowance". An augmenting search is O(|T||E|), not within the allowance. The grade survives, because a new ticket whose candidates are all of E can take any free element: a free-element list (R1) or a bitmap (R2, O(log_64 n)) does it.
5. **V3-C12 (IA).** G against O is unresolved. With time fed in by the caller, as three batch-C items use, the residue is distribution (O). The grade is non-E in both cases.
6. **No-bound E grades in batch A (IA).** 14 items. Their E grades rest on a "textbook reference" convention that the registration does not contain. They should be reported as a separate class, not folded into the headline E count.
7. **Batch D's convention claim (IA).** "It is not vacuous, because each item names the arrays and the operation that binds the cost." This does not answer F-001 at the cost level. Naming the arrays does not create any chance of failure.
8. **V3-C2 and C3 (IA).** Correct as E, but they depend on accepting idealised fixed hashes or a seed supplied by the caller. If T3 had to draw randomness itself, both would be G. That would give E = 63 under R1, still Supported.
9. **V4-C12 (IA).** E stands only because precision is bounded. Decimal multiply is O(digits²), against the reference O(digits).
10. **Z borderline cases (IA).** V5-C6 and V4-C11 keep some non-persistence content: GC cleaning, and a volatile namespace. Grading them E would move R1 to 67/71 (94.4%). No decision changes.

## Per-item grade table (input to the tally)

Tags: N = native to P1/P2; B = bit-level or numeric-column content in P3; K = counted-unit bound (count metric); U = whole-structure op met by bulk load; P = pointer or dictionary structure (strict C under R2); NB = no stated cost bound.

| Id | Rd | Filed L/S | R1 L/S | R2 L/S | Tag |
|---|---|---|---|---|---|
| C1 | 1 | E/E | E/E | E/E | N,NB |
| C2 | 1 | E/E | E/E | E/C | P,NB |
| C3 | 1 | E/E | E/E | E/E | B |
| C4 | 1 | E/E | E/E | E/E | U,NB |
| C5 | 1 | E/E | E/E | E/C | P |
| C6 | 1 | E/C | E/E | E/C | P |
| C7 | 1 | E/E | E/E | E/E | K |
| C8 | 1 | E/E | E/E | E/E | U |
| C9 | 1 | E/E | E/E | E/C | P |
| BI-1 | 1 | E/E | E/E | E/C | P,NB |
| BI-2 | 1 | E/E | E/E | E/E | U,NB |
| BI-3 | 1 | E/E | E/E | E/E | N,NB |
| BI-4 | 1 | E/E | E/E | E/E | B,NB |
| BI-5 | 1 | E/E | E/E | E/E | B,NB |
| BI-6 | 1 | E/E | E/E | E/E | B,NB |
| P-A1 | 2 | E/E | E/E | E/E | N |
| P-A2 | 2 | E/C | E/E | E/C | P |
| P-A3 | 2 | E/C | E/E | E/C | P |
| P-A4 | 2 | E/E | E/E | E/E | K |
| P-A5 | 2 | E/E | E/E | E/E | B |
| P-B1..P-B4 | 2 | Z | Z | Z | — |
| PB2-1 | 2 | E/E | E/E | E/E | N,NB |
| PB2-2 | 2 | E/E | E/E | E/E | B,NB |
| PB2-3 | 2 | Z | Z | Z | — |
| PB2-4 | 2 | E/E | E/E | E/C | P,NB |
| PB2-5 | 2 | E/E | E/E | E/E | N,NB |
| PB2-6 | 2 | E/E | E/E | E/E | N,NB |
| V3-C1 | 3 | E/E | E/E | E/C | P |
| V3-C2 | 3 | E/E | E/E | E/E | B |
| V3-C3 | 3 | E/E | E/E | E/C | P |
| V3-C4 | 3 | E/E | E/E | E/C | P |
| V3-C5 | 3 | E/E | E/E | E/E | N |
| V3-C6 | 3 | E/E | E/E | E/C | P |
| V3-C7 | 3 | E/E | E/E | E/E | N |
| V3-C8 | 3 | O | O | O | — |
| V3-C9 | 3 | O | **E/E** | E/E | N |
| V3-C10 | 3 | O | O | O | — |
| V3-C11 | 3 | Z | Z | Z | — |
| V3-C12 | 3 | G | G | G | — |
| V3-I1 | 3 | E/E | E/E | E/C | P |
| V3-I2 | 3 | E/E | E/E | E/E | B |
| V3-I3 | 3 | X | X | X | — |
| V3-I4 | 3 | E/E | E/E | E/C | P |
| V3-I5 | 3 | E/E | E/E | E/C | P |
| V3-I6 | 3 | E/E | E/E | E/C | P |
| V3-I7 | 3 | E/E | E/E | E/C | P |
| V3-I8 | 3 | X | X | X | — |
| V4-C1 | 4 | E/E | E/E | E/E | K |
| V4-C2 | 4 | E/E | E/E | E/E | K |
| V4-C3 | 4 | E/E | E/E | E/E | B |
| V4-C4 | 4 | E/E | E/E | E/E | N |
| V4-C5, C6, C11 | 4 | Z | Z | Z | — |
| V4-C7, C8, I2, I3, I5, I7 | 4 | X | X | X | — |
| V4-C9 | 4 | E/E | E/E | E/E | B |
| V4-C10 | 4 | G | G | G | — |
| V4-C12 | 4 | E/E | E/E | E/E | N |
| V4-I1 | 4 | E/E | E/E | E/C | P |
| V4-I4 | 4 | E/E | E/E | E/E | K |
| V4-I6 | 4 | E/E | E/E | E/C | P |
| V4-I8 | 4 | E/E | E/E | E/E | B |
| V5-C1, C2, C6, I2 | 5 | Z | Z | Z | — |
| V5-C3 | 5 | E/E | E/E | E/E | B |
| V5-C4 | 5 | E/E | E/E | E/C | P |
| V5-C5 | 5 | E/E | E/E | E/E | B |
| V5-C7 | 5 | E/E | E/E | E/E | K |
| V5-C8 | 5 | E/E | E/E | E/E | B |
| V5-C9 | 5 | E/E | E/E | E/E | K |
| V5-C10 | 5 | E/E | E/E | E/E | B |
| V5-C11 | 5 | E/E | E/E | E/E | B |
| V5-C12 | 5 | E/E | E/E | E/E | B |
| V5-I1 | 5 | E/E | E/E | E/E | N |
| V5-I3 | 5 | E/E | E/E | E/E | B |
| V5-I4 | 5 | E/E | E/E | E/E | B |
| V5-I5 | 5 | E/E | E/E | E/E | B |
| V5-I6 | 5 | E/E | E/E | E/C | P |
| V5-I7 | 5 | E/E | E/E | E/C | P |
| V5-I8 | 5 | E/E | E/E | E/C | P |
