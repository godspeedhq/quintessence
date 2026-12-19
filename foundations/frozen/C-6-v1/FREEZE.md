# Freeze record: C-6, version 1

**Engineering decision (orchestrator, 2026-12-19).** This directory holds the
third frozen candidate foundation, the first of major version C-6. Under
`validation/PROTOCOL.md` Stage C, the files here are never modified. Any
revision is a new candidate with a new version, and it needs fresh validation.
C-4.12 v1 and C-5.6 v1 stay frozen and unchanged; C-6 v1 incorporates them by
reference (C-6.md §0.0, pinned by tag, commit and hash).

| Item | Value |
|---|---|
| Frozen specification | `C-6.md`, a byte-for-byte copy of `foundations/candidates/C-6-final.md` at commit `7454f39` |
| SHA-256 of `C-6.md` (committed blob) | `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278`; also recorded in `validation/commitments.md` |
| Freeze-placeholders in `C-6.md` line 5 | Deliberately left unfilled: filling them would change the hash that the pre-registration names (C-6.md R-9). The values are this file's |
| Assembly | 158 blocks copied word for word from `C-6.md`…`C-6.8.md` (`scripts/verify_c6_assembly.py`: 0 mismatches), orchestrator resolutions R-1..R-12 in §0.F |
| Pre-registration (C6-Pre) | `validation/regression/C-6/PREDICTION.md`, commit `1369940`, naming the hash above, committed before any C-6 re-run |
| Lean model | `formal/lean/Quintessence/C6/` (Lean 4, core only). Every module checked one at a time under `scripts/leancheck.ps1` with 0 errors; `C6/Axioms.lean` audit: 190 lines, all within propext, Classical.choice and Quot.sound, no `sorryAx` (re-checked by the orchestrator, 290 MB). Status: `C6/RECHECK6.md` |
| Faithfulness table | `C6/FAITH6.md`, retargeted to C-6-final: 36 rows; status 29 MATCH, 1 PARTIAL (F-88), 6 NOT-MODELLED; fidelity 21 EXACT, 8 DEV, 1 inherited, 4 NOT-MODELLED, 2 NotInScope (ledger). `check_table.py --strict`: 29 claiming rows, 0 fail |
| Freeze conditions | All done, met, resolved or carried (C-6.md §3): C6-1, C6-E1, C6-K3, C6-P, C6-FT, C6-Pre done; C6-S, C6-R, C6-V16, C6-V19, C6-A1 (moot), C6-A1′, C6-G1′ met; C6-G1 resolved (PROTOCOL amendment adopted, `5435105`) |
| Carried open obligations | C6-2T (only if an FA-2T claim is made); F-79 (D8′ not linked to `Alloc`), F-88 (`PTime6`→`TraceC6` link), F-83.m (Fix 102 by omission); NOT-MODELLED rows F-77 combination, F-81, F-82, F-84, F-B; U-items as listed in C-6.md §8 |
| Reviews | R16, R17 (adversarial), V19, V20 (FS-16 verification), G1 amendment review (independent), C6-final check (independent, fit after listed fixes; all BLOCKING fixed) |
| Validators | C6-A1, C6-A1′ (RocksDB lazy `delete_range`), C6-G1′ (V3-C5 probe bound) |
| Sealed sets at freeze | v4 hashes re-verified by the orchestrator (contents not read) immediately before this freeze; both match `validation/commitments.md` |

**What this freeze is not.** It is not a validated foundation. No v4 withheld
structure has been tried against it. The next steps are Stage D round 4
against the sealed v4 sets (12 withheld challenges, 8 blind inventions), and
the regression of the 50 disclosed cases and 4 real-structure tests against
the pre-registration.
