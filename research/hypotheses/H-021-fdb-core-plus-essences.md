# H-021 — An ordered key-value core plus a small family of essences

*Opened 2026-12-20. Status: **Paused** (mapping done; audit paused 2026-12-20 at the user's request). Folded into phase 2 as WP5 (`research/phase-2/README.md`). Follows H-020 (`validation/results/H020/SUMMARY.md`).*

## Idea

[Hyp] No single structure is sacred.
- Take FoundationDB's core, an ordered key-value store with transactions, as the base **B**.
- For every structure that B serves well, nothing more is needed.
- For every structure that B fails, find that structure's **essence**: the smallest general primitive that, added to B, makes it succeed.

The foundation is then **B plus the family of essences that survive**. The hypothesis is that this family is small and stops growing.

## Lesson from H-020 built in

With arbitrary layer code, any store with unit-cost random access imitates a word RAM, so asymptotic step counts against RAM bounds cannot fail (H-020 Note N1; AUDIT §B). This test therefore does **not** grade RAM step counts. It grades the properties that distinguish a shared transactional key-value store from private memory:
- concurrency conflicts;
- data moved per operation;
- dependent round trips;
- hard limits.

## Base B (the only thing given)

**Ordered key-value space.**
- Byte-string keys, kept in lexicographic order. Keys are at most 10 KB and values at most 100 KB.
- Operations: `get`, `set`, `clear`, `clear_range`, and `get_range(a, b, limit, reverse)`.

**Transactions.**
- Strictly serializable, with optimistic concurrency.
- A transaction aborts at commit if any key or range it **read** was written by a transaction that committed after its read version.
- A transaction sees its own writes.
- Limits: at most 10 MB written and at most 5 s from first read to commit.

**Clients.**
- Many clients run concurrently. Layer code inside a transaction is arbitrary.
- No client state survives between transactions except what is in B.
- No code runs on the server.

**Held out of B on purpose.** FoundationDB's own extras are not in B:
- atomic mutations (add, min/max, bitwise, append);
- versionstamped keys and values;
- watches;
- snapshot (non-conflicting) reads;
- read and write conflict-range control.

They serve as the **rediscovery check** below.

**Set aside as in H-020 A1.** Crash, corruption, device and recovery requirements are dropped. Items whose core is only such behaviour are graded Z. The same 13 Z items as H-020 are used: P-B1..P-B4, PB2-3, V3-C11, V4-C5, V4-C6, V4-C11, V5-C1, V5-C2, V5-C6 and V5-I2. A mapper may argue otherwise.

## Grades (per item; "typical operations" taken from the challenge text)

An item is **E** if every required operation meets all four of the following on B plus layer code.

- **(a) Data moved.** The bytes read and written per operation are O(result size + O(log n) keys). An operation does not have to read Θ(n) data when the structure's natural design touches o(n) items. A count over a range is an example.
- **(b) Round trips.** Dependent round trips per operation are O(log n), and O(1) where the natural design is O(1) or constant-depth.
- **(c) Concurrency.** Concurrent operations whose order does not matter to the specification, or which commute, must not conflict through a shared key or range in B. Examples are increments, appends to a queue or log, inserts of unrelated elements, and readers alongside writers. An **avoidable hot spot** fails (c). This criterion assumes many concurrent clients. Items that state a single writer pass (c) trivially, and that is recorded.
- **(d) Limits.** No operation the specification requires to be atomic has to exceed 10 MB, 5 s or 100 KB per value at the sizes the challenge states, or at reasonable sizes if it states none.

The other grades:
- **C(x)** means it fails criterion x, where x is one or more of a, b, c and d.
- **G** means it needs something no storage primitive gives: randomness, a clock, or secrets.
- **O** means distribution, consensus, or lock-free shared memory is the core.
- **X** means ill-posed. The same 8 as H-020 stay X.
- **Z** means persistence-only, as above.

## Essences (the growth rule, carried over from H-020 A2)

For each C item, the mapper names the **smallest primitive** that, added to B, makes it E, and gives a one-line cost and conflict model. An essence is **accepted** only if it is:
1. **Irreducible:** it cannot be layered on B (plus the other accepted essences) at E.
2. **General:** it is stated without reference to any one structure, and needed by at least 2 items.
3. **Small:** one operation or a small group, with a stated cost and conflict model. It is not a whole data structure.

The auditor merges equivalent proposals and rules on the three conditions.

## Pre-registered predictions and decision rule

**P-1 (rediscovery)** [IA]. The accepted essences will include close equivalents of at least two of FoundationDB's held-out features:
- commutative atomic mutation (≈ atomic ops);
- a commit-ordered unique stamp (≈ versionstamps);
- change notification (≈ watches);
- non-conflicting reads (≈ snapshot reads).

I also expect an essence that FoundationDB lacks: **an ordered-statistics or range aggregate** (count, or select the k-th key, in O(log n) without a hot counter).

**P-2 (size).** Between 3 and 8 essences will be accepted.

**P-3 (convergence).** Taking rounds 1 to 5 as discovery order, rounds 4 and 5 together will introduce at most 1 new accepted essence.

**Decision rule** (applied by the auditor):
- **Supported:** at most 8 accepted essences **and** P-3 holds **and** B plus the essences gives E on at least 80% of the non-Z well-posed items.
- **Rejected:** more than 12 accepted essences, **or** rounds 4 and 5 each introduce at least 2 new essences, **or** B plus the essences gives E on at most 55%.
- **Inconclusive:** anything else.
- P-1 is reported separately as a check on whether the method finds real essences.

**Also reported:**
- the share of items E on bare B;
- each accepted essence with the items that need it;
- the per-round growth table.

## Limits of this test, stated in advance

- **Not independent.** All 90 items were disclosed earlier, and the base was chosen knowing FoundationDB.
- **Informal desk grading** [IA]. Criteria (a)–(d) need judgement, especially "natural design" and "order does not matter".
- **P-1 is checkable but not blind.** The designer knows FoundationDB's features. Mappers get a spec without the predictions or the held-out list, and they may not read this file.
