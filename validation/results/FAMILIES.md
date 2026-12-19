# Data-model families across the 90 sealed items (rounds 1–5)

*2026-12-19. Post-hoc classification by the orchestrator, made at the user's request after the research phase closed.* [IA]

- This is **not** a success measure. Directive §28: "Quintessence should not be evaluated by the number of database models it implements." It is a descriptive count only.
- **Family boundaries are judgement calls.** Splitting the families differently could move the total by one or two. Family 13 is a catch-all: most invented structures were designed not to match a classic model.
- **Grades** are the governing outcomes, from these sources:
  - rounds 1 and 2: their SUMMARY files;
  - round 3: F-028 after its §4 decisions;
  - round 4: SUMMARY, governing column;
  - round 5: F-032.
- The totals reproduce `research/FINAL-REPORT.md` §3.1 (30 / 22 / 10 / 20 / 8).
- None of the 90 is machine-checked.
- **Inventions** are the blind inventions (BI-*, PB2-*, V*-I*), the structures made up to stand in for "future" structures.
- Regenerate with `python validation/results/families.py`; the item ids in each family are listed in the script.

| Family | Items | Inventions | Within cost (informal) | Too costly | Build error | Inherent | Ill-posed |
|---|---|---|---|---|---|---|---|
| Key-value maps and registers | 7 | 2 | 2 | 1 | 2 | 1 | 1 |
| Relational tables | 4 | 0 | 1 | 3 | 0 | 0 | 0 |
| Ordered indexes and priority structures | 9 | 1 | 4 | 3 | 1 | 1 | 0 |
| Spatial | 2 | 1 | 0 | 1 | 0 | 1 | 0 |
| Graphs | 6 | 3 | 3 | 2 | 1 | 0 | 0 |
| Logs, journals and ledgers | 10 | 5 | 1 | 2 | 1 | 4 | 2 |
| Versioned and history | 9 | 4 | 3 | 1 | 1 | 4 | 0 |
| Sequences and queues | 2 | 0 | 1 | 0 | 0 | 1 | 0 |
| Sketches and filters | 2 | 0 | 2 | 0 | 0 | 0 | 0 |
| Bitmaps and succinct | 2 | 0 | 0 | 1 | 1 | 0 | 0 |
| Text and search | 2 | 0 | 1 | 0 | 0 | 1 | 0 |
| Block and device storage | 4 | 1 | 0 | 2 | 1 | 1 | 0 |
| Sets, counters and mathematical | 17 | 15 | 3 | 6 | 2 | 3 | 3 |
| (not a data model) Composition across owners | 6 | 4 | 1 | 0 | 0 | 3 | 2 |
| (not a data model) Failure and durability behaviour | 8 | 0 | 8 | 0 | 0 | 0 | 0 |

**Summary**
- **13 data-model families.** The other 14 items test composition across owners (6) or failure and durability behaviour (8), not data models.
- In **10 of the 13** families, at least one item was accommodated within cost. In all 13, at least one was accommodated at some cost.
- **Inventions:** of 36, 10 were accommodated within cost, 6 at unacceptable cost, 3 failed on construction, 11 failed inherently, and 6 were ill-posed.
