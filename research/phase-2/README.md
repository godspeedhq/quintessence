# Phase 2: an ordered key-value core plus a family of essences

*Opened 2026-12-20. Phase 1 (single foundation, C-4.12 → C-7, five validation rounds, and the follow-up H-020) is closed. See `research/FINAL-REPORT.md`, Addendum B.*

## Question

No single structure is sacred.
- Start from a base **B**: an ordered key-value store with optimistic serializable transactions, which is FoundationDB's core.
- B serves many data structures well.
- For each structure B fails, find its **essence**: the smallest general primitive that, added to B, makes it succeed.

The candidate foundation is **B plus the essences that survive**. It is good if that family is small and stops growing as new structures are tried.

## What carries over from phase 1

- **Grade on what distinguishes a shared store from memory**, not on RAM step counts. Phase 1 showed that every random-access store imitates a RAM (H-020 Note N1). That leaves four things to grade:
  - concurrency conflicts;
  - data moved per operation;
  - round trips;
  - hard limits.
- **New primitives must earn their place.** Each one must be irreducible, general (needed by at least 2 structures) and small.
- **Discipline:** pre-register before testing, keep builders separate from graders, run an independent audit, and label every claim.
- **The 90 disclosed structures** from phase 1 are the first test set. They are not independent.
- **Durability requirements stay set aside** unless the user restores them.

## Work

| Step | Status | Where |
|---|---|---|
| H-021 pre-registration (base B, grades, predictions, decision rule) | Done, `dbe7967` | `research/hypotheses/H-021-fdb-core-plus-essences.md` |
| Mapping the 90 items (4 batches) | Running | `validation/results/H021/` |
| Independent audit, essence merging, decision | Pending | `validation/results/H021/AUDIT.md` |
| Phase-2 summary | Pending | `validation/results/H021/SUMMARY.md` |
