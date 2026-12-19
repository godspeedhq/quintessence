# H-020 summary: three storage primitives (T3) against the 90 sealed items

*2026-12-19. Desk exercise: informal [IA], not independent (all items were disclosed earlier). Sources: `batch-A..D.md` and the independent audit `AUDIT.md`.*

## Headline figures (from AUDIT.md)

N = 69 well-posed items, after removing 8 ill-posed and 13 durability-only (Z) items under amendment A1.

| Reading | E | E/N | Decision | Meaningful? |
|---|---|---|---|---|
| R1, as registered (lenient) | 65 | 94.2% | Supported | **No: vacuous.** P3 plus layer code is a word RAM, so no in-memory structure can fail (Note N1; AUDIT §B) |
| R2 lenient (post hoc) | 65 | 94.2% | Supported | **No: vacuous.** The O(log n) allowance is exactly the cost of using P1 as RAM |
| R2 strict, count metric (post hoc) | 42 | 60.9% | Supported | Yes |
| R2 strict, word-step metric (post hoc) | 35 | 50.7% | Inconclusive | Yes |
| R2 strict, the 4 "numeric column" calls reversed | 38 | 55.1% | at the threshold | Yes |
| R2 strict, without the 14 items that state no cost bound | about 44–56% | — | Inconclusive | Yes |

**Conclusion** [IA]:
- The registered test is formally Supported, but it is vacuous.
- The only discriminating reading is R2 strict, which is post hoc, and it lands near the 55% line. **H-020 is therefore Inconclusive.**

## What the exercise showed

1. **Representation reduces to addressable memory** [IA]. Every non-E item under R2 strict is short of the same thing: O(1) addressable memory, that is, the word RAM. Adding it as a primitive (P4) brings R1 back. For representing and operating on structures at their textbook cost, the basic primitive is the RAM. This is already known, and it is not a new foundation.
2. **The roles of P1 (ordered key-value) and P2 (log) are elsewhere:** ordered access to large stored data, cross-structure transactions, and persistence. Amendment A1 set those requirements aside, so this exercise did not test the primitives' distinctive value.
3. **Candidate new primitives under A2:**
   - an unordered map (rejected: reducible, or it is the RAM again);
   - a coin source (rejected: it is not storage, and only one item needs it);
   - a clock (rejected: it is not storage, and only one item needs it).

   The primitive set stays at **3** under every reading.
4. **Growth signal.** Under R2 strict, the per-round count of unserved items is 5, 3, 10, 3, 4. It does **not** fall towards zero.
5. **What remains out of reach** under every reading:
   - distributed and lock-free protocols (O: V3-C8, V3-C10);
   - randomness (G: V4-C10);
   - clocks (G: V3-C12).

## Corrections made by the audit

- Batch C's total was 13 E; its own table gives 10.
- Batch A's unordered map P4 was not needed under R1: a P3 radix trie meets its cost.
- V3-C9 changes from O to E (a CRDT in a single store).

## Status

H-020 is **Inconclusive** (see the status line in `research/hypotheses/H-020-three-primitives.md`).
