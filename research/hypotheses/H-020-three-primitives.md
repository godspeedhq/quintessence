# H-020 — Three storage primitives (T3) cover most structures cost-faithfully

*Opened 2026-12-19, after the research phase closed. Status: **Inconclusive** (tested 2026-12-19; see `validation/results/H020/SUMMARY.md`). The registered reading R1 is formally Supported (65/69) but vacuous; the discriminating post-hoc reading R2-strict gives 51–61%.*

## Statement

[Hyp] A foundation made of three storage primitives, with transactions that span all three and with every other guarantee moved into layers, covers a much larger share of the 90 sealed structures cost-faithfully than C-7 v1 did (30 of 82 well-posed, 37%; `research/FINAL-REPORT.md` §3.1).

The idea comes from FoundationDB, whose core is one ordered key-value space with multi-key transactions. It also comes from the round-5 analysis: C-7 lacked ordering, cross-owner transactions, word-level operations and crash events (FINAL-REPORT §7, R8-1, R8-2, R8-7).

## T3, defined

The test uses only the definitions below.

**P1. Ordered key-value space.**
- Keys and values are byte strings, and keys are kept in lexicographic order.
- Operations: `get(k)`, `set(k, v)`, `clear(k)`, `clear_range(a, b)`, and `range(a, b, limit, reverse)`.
- Cost:
  - a point operation costs O(log n + |k| + |v|) word steps;
  - a range read returning m pairs costs O(log n + total bytes returned);
  - `clear_range` costs O(log n) (a range tombstone).
- Space is O(total bytes of live pairs).

**P2. Append-only logs.**
- Any number of named logs.
- Operations: `append(log, bytes) → offset`, `read(log, offset, count)`, and `trim_prefix(log, offset)`.
- Cost:
  - `append` costs O(|bytes|);
  - `read` costs O(1 + bytes returned);
  - `trim_prefix` costs O(1) amortised.
- Space is O(bytes retained).

**P3. Word arrays.**
- Any number of named, growable arrays of 64-bit words.
- Operations:
  - read and write one word;
  - AND, OR, XOR, NOT and shifts;
  - add, subtract and multiply modulo 2^64;
  - popcount, and count of leading and trailing zeros;
  - bulk copy, at O(words) cost.
- Every other operation costs O(1).
- Space is 8 bytes per word.

**T. Transactions and failure.**
- Every transaction is strictly serializable and may touch any keys, logs and arrays.
- After a crash, each committed transaction is either wholly present or, if it was never acknowledged, wholly absent. Acknowledged transactions survive.
- Reads see a consistent snapshot.
- The base grade assumes no size or duration limits on transactions. A sensitivity check applies FoundationDB's limits (about 5 s and about 10 MB per transaction).

**Layers.**
- Layers are deterministic client code in the RAM model, running inside transactions. Their computation is charged as RAM word steps, in addition to the primitive costs.
- Invariants such as sealing, ownership and schema are enforced by layers. That requires every writer to go through the layer, which is recorded per item as the **trusted-layer** flag.
- **Not in T3:**
  - randomness and secrets;
  - clocks;
  - distribution, replication and consensus;
  - concurrency inside one transaction;
  - protection against a party that can rewrite storage.
- If an item needs one of these, that is recorded as such.

**Vacuity guard (F-001).** With arbitrary layer code, any structure can be *represented*, for example as one serialized value. Representation alone therefore counts for nothing. Every grade turns on cost, space and guarantees.

## Grades

Each well-posed item gets exactly one grade.

- **E (efficient).** Every required operation and the space bound meet the challenge's reference bounds within an O(log n) factor, and every required guarantee is achievable.
  - The *strict* sensitivity requires the same asymptotic bound as the reference, with no log factor.
  - Expected and amortised bounds may be matched as expected or amortised. Randomness is unavailable, so an expected bound that relies on randomness is matched only if a deterministic method meets it within the allowance.
- **C (covered at cost).** The structure can be represented, but some required operation or the space bound misses by more than the allowance.
- **G (guarantee gap).** A required guarantee cannot be met by T3 plus layers. Examples:
  - secret randomness;
  - detecting corruption by a storage adversary;
  - real-time or clock semantics;
  - confidentiality.
- **O (out of scope).** The item's core is distribution, consensus, or concurrency semantics that T3 declares outside itself.
- **X (ill-posed).** The 8 items found ill-posed earlier stay ill-posed: V3-I3, V3-I8, V4-C7, V4-C8, V4-I2, V4-I3, V4-I5 and V4-I7. They are excluded from the 82.

For each item, mappers also record:
- the primitives used;
- the key, log or array layout in one or two lines;
- the operation that binds the cost;
- the trusted-layer flag;
- the FoundationDB-limit sensitivity, if it bites.

## Pre-registered prediction and decision rule

Made before any mapping.

- **Prediction** [IA]:
  - E on at least 55% of the 82 well-posed items, that is at least 46, against C-7's 30.
  - Most non-E items will be O (distributed protocols: V3-C8, V3-C10, V4-C3 and the like) or G (randomness or adversarial storage: PB2-3 and the like). Few will be C.
- **Decision rule:**
  - E ≥ 46 of 82 → **Supported** (desk evidence only).
  - E ≤ 30 → **Rejected**: no better than C-7.
  - Otherwise → **Inconclusive**.
  - The rule is applied to the audited lenient count. The strict count is reported alongside it.

## Limits of this test, stated in advance

- **Not independent.** All 90 items were disclosed earlier and graded under C-7. Mappers read only the challenge texts, not earlier results, but the hypothesis was formed after seeing those results.
- **Desk exercise.** The arguments are informal [IA], with no Lean and no executable models unless a mapper chooses to write one.
- **The log-factor allowance may be more lenient than C-7's grading.** The strict count is the closer comparison with C-7's 30.
- **Layers sit outside the foundation.** T3 moves guarantees out of the core. A high E share therefore says those guarantees cost little to provide in layers. It does not say the core guarantees them.

## Amendment A1 (2026-12-19, before any batch result was returned)

[Eng] By the user's direction, durability and storage-integrity requirements (the ZFS-directive concerns) are set aside for this test. The question is whether the 90 structures can be **rebuilt cost-faithfully from the three primitives**.

**Grading change:**
- Requirements about crash behaviour, torn or misdirected writes, corruption detection, media or device semantics, fsync behaviour and recovery procedures are **dropped** before grading. Each mapper lists the dropped requirements in a separate column, `Z-dropped`.
- An item whose core is *only* such behaviour gets the new grade **Z** (persistence-only). P-B1..P-B4 are examples. Z items are excluded from the headline denominator.
- The vacuity guard stays: a grade still turns on time and space cost, not on representability.

**Decision rule restated over the non-Z well-posed items (N):**
- E ≥ 55% of N → **Supported**.
- E ≤ 37% of N → **Rejected** (C-7's rate).
- Otherwise → **Inconclusive**.
- The original rule over 82 items is also reported, for continuity.

## Amendment A2 (2026-12-19, before any batch result was returned): the growth rule

[Eng] The user's framing of the goal: the primitive set should represent every existing data structure and every one still to be discovered. If a structure does not fit, the missing piece becomes a **new primitive**.

To keep that rule from being vacuous (every structure its own primitive, the analogue of F-001), a proposed new primitive must meet three conditions:
1. **Irreducible.** It cannot be built cost-faithfully (grade E) from the existing primitives plus layers.
2. **General.** It is stated without reference to any one structure, and it makes at least one other item E, or improves one, beyond the item that prompted it.
3. **Small.** It is a storage primitive with a stated cost model, in the style of P1–P3. It is not a whole data structure.

**What the test now also measures:**
- For every item graded C or G, the mapper names the smallest missing primitive that would make it E, or says that none would. Those names are grouped into candidate primitives P4, P5 and so on.
- **The size of the final set.** Three plus the candidates that meet conditions 1–3, compared against the number of items covered.
- **The growth signal.** The order is rounds 1 → 5, read as discovery order. In each round, how many structures needed a primitive not already present after the earlier rounds? The claim "a small set suffices" is supported if that count falls towards zero.

## Note N1 (2026-12-19): second reading R2. Prompted by results, so not pre-registered.

[Eng] Recorded after batches C and D returned and before batches A and B and the audit.

Batch D reached strict E by laying in-memory structures out in P3 with layer code, and batch C did the same for its expected-O(1) bounds. P3 plus arbitrary layer code is a word RAM, so any RAM data structure meets its RAM bound. The registered reading (**R1**) therefore cannot fail for in-memory structures. It shows that a word RAM is universal for them, which is already known, and not that T3 is a basis. This is the F-001 vacuity again, at the level of cost.

**Reading R2**, reported alongside R1 and not replacing it:
- P3 may be used only for **bit-level content**: bitmaps, sketches, filters, succinct structures and fixed-width numeric columns.
- Pointer-based or general structures must be laid out in P1 (ordered key-value) and P2 (logs). Each P1 point operation costs O(log n), so hash-table and RAM-pointer bounds are met only within the log allowance.
- The auditor re-grades every item under R2. It is post hoc and labelled as such. It is the more meaningful test of whether P1 + P2 + P3 form a basis.
