# FAITH7-final: faithfulness table for C-7-final (freeze item C7-FT)

**Target.** `foundations/candidates/C-7-final.md`: frozen C-6 v1 plus the text deltas Δ7-2 to Δ7-6 and the limitation row L-148. Δ7-1 is withdrawn (C-7-final §0.4).

**What this table claims.** C-7-final adds no mechanism. So this table lists only rows that still apply:
- the inherited C-6 rows (FAITH6);
- one NOT-MODELLED row per text delta or limitation row.

**C-7-final claims nothing from `C7/Charge7.lean` or `C7/Charge71.lean`.** Both files stay in the tree, unchanged. They are evidence about the withdrawn Δ7-1 only (ledger R7-1), and their tables `FAITH7.md` and `FAITH71.md` are history. No row below cites a Lean name.

**Columns.** As FAITH6:
- **Status** uses the closed vocabulary of `scripts/check_table.py`;
- **Fidelity** uses EXACT, DEV, NOT-MODELLED or inherited;
- every NOT-MODELLED row's Note begins `reason:`.

## Table

| Row | Clause (C-7-final) | Lean definition and checks | Status | Fidelity | Note |
|---|---|---|---|---|---|
| F7F-INH | Every clause of frozen C-6 v1 that C-7-final does not amend, including FS-11.2's decoder charges unchanged (C-7-final §0.0) | — | NOT-MODELLED | inherited | reason: no new artefact. Each such clause keeps its FAITH6 row and status (`formal/lean/Quintessence/C6/FAITH6.md`: 36 rows; 29 MATCH, 1 PARTIAL, 6 NOT-MODELLED, per its §Counts) |
| F7F-2 | Δ7-2: L-141 (an observer's ordered output costs Ω(n log n) in its charge, unconditional) and L-146 (operation-return decoders are not charged) | — | NOT-MODELLED | NOT-MODELLED | reason: limitation rows (text). They describe the frozen FS-11.2 and FS-12.6 rows, which the C4.3/C6 models encode as `Dec.charge` and `evCharges6` (inherited rows C-11.2-OUT and FAITH6 F-54); no new statement |
| F7F-3 | Δ7-3: L-142 (no multi-owner relation) | — | NOT-MODELLED | NOT-MODELLED | reason: a limitation row (text) |
| F7F-4 | Δ7-4: L-143 (D8′ covers Idents only) | — | NOT-MODELLED | NOT-MODELLED | reason: a limitation row (text); D8′ itself is FAITH6 F-79 |
| F7F-5 | Δ7-5: L-144 (Θ(log n)-witness read-only operations fail A6-w, Fix 96 kept), the K9 ledger cell and the RC-37 cell | — | NOT-MODELLED | NOT-MODELLED | reason: a limitation row and two text corrections; Fix 96 is FAITH6 F-84 (NOT-MODELLED there too) |
| F7F-6 | Δ7-6: assumption (Gran), sector ≤ g ≤ one block; "FA-2 or FA-2T" at granularity g; per-unit TornDetect; proof scope; line 656 | — | NOT-MODELLED | NOT-MODELLED | reason: an added deployment assumption and a reading (text). The C6 core model has no sub-block device model: its crash models (`fmTorn`, `reorderCrash`) are per block. The round-2 validation model `Validation.PB1.fmDT` is per sector (`cowT_correct`), which is what makes P-B1's sector-granular statement a sector-model proof (C-7.1 final check, nit A-5) |
| F7F-148 | L-148: a `Str` argument whose characters a template must inspect fails A6-w by Θ(w_H) | — | NOT-MODELLED | NOT-MODELLED | reason: a limitation row (text), [IA] from C-5.6 L-12, L-105 and C-4.12 L-14, L-27, evidenced by C7-Show-T7b §1; no model statement of A6-w over `Str` witnesses is built |

## Counts

7 rows. **Status:** 0 MATCH, 7 NOT-MODELLED. **Fidelity:** 1 inherited (F7F-INH), 6 NOT-MODELLED (F7F-2 to F7F-6, F7F-148).

## Check

- `python scripts/check_table.py formal/lean/Quintessence/C7/FAITH7-final.md --strict`: exit 0, with 0 claiming rows. No Lean name is cited before a Status cell, so the result does not depend on the git index.
- No Lean was run for C-7-final; none is needed, because no row claims a Lean artefact.
