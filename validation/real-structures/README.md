# Real-structure tests

Tests of a frozen candidate against real, public database structures, recommended by F-028 §8 item 4.

**Kind.** The structures are public, so these tests are regression-like and do **not** count as independent validation. Each test is run in two phases:
1. `SPEC.md` (a challenge-style specification from the primary documentation, with citations) and `PREDICTION.md` (the expected Stage D outcome under PROTOCOL rules G-1..G-8), committed **before** any construction;
2. `RESULT.md`, graded strictly, with a section comparing every prediction with the outcome. SPEC and PREDICTION are not edited after phase 1; errors found in them are recorded in RESULT.

Scope (F-028): semantic, single-writer tests. Concurrency is out of scope (gap G2) and recorded only.

| Test | Frozen candidate | Predicted overall | Actual overall | Commits (spec / result) |
|---|---|---|---|---|
| `sqlite/`: b-tree file format, rollback journal and WAL crash behaviour | C-5.6 v1 | Accommodated at unacceptable cost (p = 0.50); informal (p = 0.38) | **Accommodated (informal)** — primary prediction missed | 2bf756c / 8c9bebd |
| `relational-tpcc/`: TPC-C schema, constraints, referential actions, five transactions run serially | C-5.6 v1 | Accommodated at unacceptable cost; TPC-C core alone informal | **Accommodated at unacceptable cost**; core alone informal — as predicted | d7a4122 / d1bf434 |
| `redis-zset/`: sorted sets, key expiry, RDB/AOF persistence modes | C-5.6 v1 | Accommodated (informal) (p = 0.45); unacceptable cost (p = 0.37) | **Accommodated at unacceptable cost** on the committed SPEC (one row: BYLEX + LIMIT on mixed scores, a SPEC over-specification); informal if that row is set aside | d53a14d / (this commit) |
| `rocksdb/`: column families, merge operator, DeleteRange, WAL options and recovery modes, compaction, snapshots | C-5.6 v1 | Accommodated at unacceptable cost (p = 0.60); semantic fit informal (p = 0.85) | **Accommodated at unacceptable cost**; semantic fit informal — as predicted | ddd629f / f30e380 |

Grading rule used here: a test is graded on its SPEC as committed; where a SPEC defect decides the grade, the strict grade is the headline and the alternative reading is noted.

The orchestrator re-checked every proof file of the four tests with `scripts/leancheck.ps1` (errors 0); `#eval`-only cost files were not re-run.

Lean for these tests is under `formal/lean/Quintessence/Validation/Real/`.
