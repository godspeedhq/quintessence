# FAITH7: faithfulness table of the C7 Lean model against C-7 (freeze item C7-FT)

**Target.** F₇ as `foundations/candidates/C-7.md` (draft 1) fixes it: frozen C-6 v1 plus Δ7-1 to Δ7-6.

**Model.** `formal/lean/Quintessence/C7/Charge7.lean`, one file. It imports `Quintessence.C43.Phase2.Framework` (the FS-11.2 decoder library `C43.P2.Dec`, `Dec.run`, `Dec.charge`; FAITH row C-11.2-OUT of C-4.12) and `Quintessence.C6.RunLen6` (the C6 model's coop and nc grade checks; FAITH6 rows F-54, F-73, F-85). Every Lean name below is cited with its namespace after `Quintessence.` (`C7.x`). No existing Lean file and nothing under `foundations/frozen/` was changed.

**Columns.** As FAITH6:
- **Status** uses the closed vocabulary of `scripts/check_table.py`:
  - `MATCH`: every name cited before the Status cell is declared, and every cited theorem is proved (no `sorry`, `admit`, added axiom or `native_decide`; the in-file `#print axioms` lines print only subsets of `[propext, Classical.choice, Quot.sound]`);
  - `NOT-MODELLED`: the Note begins `reason:`.
- **Fidelity**: EXACT, DEV (the deviation is stated), NOT-MODELLED, or inherited.

**Conventions** (FAITH6's, unchanged): finite sets as lists read up to order and repetition (`dedup`). `|R|` is `(dedup R).length`. `‖R‖_u` is `C43.P2.cellsR`. An `Int` value `k` is `Val.int k`.

## Table

| Row | Clause (C-7) | Lean definition and checks | Status | Fidelity | Note |
|---|---|---|---|---|---|
| F7-INH | Every clause of frozen C-6 v1 that C-7 does not amend (C-7 §0.0) | — | NOT-MODELLED | inherited | reason: no new artefact; each such clause keeps its FAITH6 row and status (36 rows; 29 MATCH, 1 PARTIAL, 6 NOT-MODELLED, per FAITH6 §Counts) |
| F7-1a | Δ7-1 (a), (c): `Dense(pos, R)`; the `seq(pos)` charge `‖R‖_u + \|R\| + 1` if dense, else the frozen charge; no output changes; Δ7-1 (b): `sort` keeps the frozen charge | `C7.posCol`, `C7.denseRange`, `C7.Dense`, `C7.denseB`, `C7.decCharge7`, `C7.denseB_iff`, `C7.decCharge7_seq_dense`, `C7.decCharge7_seq_not_dense`, `C7.dense_mem`, `C7.dense_range`, `C7.dense_length`, `C7.dense_colDistinct`, `C7.seq_run_dense` | MATCH | EXACT | `Dense` is `List.Perm` of the `pos`-components of `dedup R` with `0..n−1` as `Val.int`, which is the clause's "permutation of the `Int` values 0..n−1". Outputs: `decCharge7` changes charges only; `Dec.run` is reused, so no output changes by construction. `sort`, `nest_map`, `nest_set` and every other row fall through to `Dec.charge` (the frozen rows), so (b) holds by the definition's last case. A dense input passes `seq`'s distinctness test (`dense_colDistinct`), so the decoder outputs a sequence (`seq_run_dense`). Vectors (`decide`): positions {1, 0} dense; {0, 2}, {1, 2} and a `Bool` position not dense; a 3-tuple dense input is charged strictly less than under the frozen row |
| F7-1b | Δ7-1 (d), pointwise conservativity: C-7 charge ≤ frozen charge for every decoder and input; equal on seq-free decoders and non-dense inputs | `C7.SeqFree`, `C7.clog2_succ_pos`, `C7.le_mul_clog2`, `C7.decCharge7_le`, `C7.decCharge7_eq_of_seqFree`, `C7.decCharge7_seq_not_dense` | MATCH | EXACT | By induction on the decoder, compositions included (composition is charged as FS-11.2: first decoder on the input, second on its output). The step is `n ≤ n·clog2(n+1)` |
| F7-1c | Δ7-1 (c), (d): on a dense input the charge is O(‖R‖_u) | `C7.length_le_sum_cellsT`, `C7.length_le_cellsR`, `C7.decCharge7_seq_linear` | MATCH | EXACT | `\|R\| ≤ ‖R‖_u` because every tuple has at least one cell (`cellsT = 1 + …`), so the charge is at most `2·‖R‖_u + 1` |
| F7-1d | Δ7-1 (d), grade-level conservativity: every FS-12.9 check (coop and nc, with and without Fix 99's length test) that passes on C-6 passes on C-7; equality for templates whose observer decoders contain no seq | `C7.evCharges7`, `C7.rec7`, `C7.coopRecords7`, `C7.gradeCoop7`, `C7.gradeCoop7L`, `C7.ncRecords7`, `C7.gradeNc7`, `C7.gradeNc7L`, `C7.ObsSeqFree`, `C7.evCharges7_rel`, `C7.recOK5_mono_obs`, `C7.recOK5_rec7`, `C7.gradeCoop7_of_gradeCoop6`, `C7.gradeCoop7L_of_gradeCoop6L`, `C7.gradeNc7_of_gradeNc6`, `C7.gradeNc7L_of_gradeNc6L`, `C7.evCharges7_eq_of_seqFree`, `C7.rec7_eq_of_seqFree`, `C7.gradeCoop7_eq_of_seqFree`, `C7.gradeNc7_eq_of_seqFree` | MATCH | DEV | Deviation 1: `evCharges7` is a **copy** of C6's `evCharges6` (`Coop6.lean`) with `decCharge7` in place of `Dec.charge`. That they differ only there is checked by reading, and by `evCharges7_rel`'s `rfl` cases for invocations. Deviation 2: the checks are the C6 model's. So the statements inherit FAITH6 F-L6 (the model's `L6` contains `div`/`mod`, a superset of F₇'s logic) and F-54/F-73/F-85's fidelity. Direction: the conservativity statements quantify over every template and reference of the model, so they specialise to F₇'s templates. Only observer charges change (decoder charges enter `obs_H` only, C-4.12 FS-12.6), which `evCharges7_rel` confirms per event |
| F7-1e | Δ7-1 (c): the decoder's check costs O(‖R‖_u) word operations on a RAM (an n-slot direct-address pass) | — | NOT-MODELLED | NOT-MODELLED | reason: no RAM model of decoder execution exists in any model, C-4.12 to C-6 (FS-11.2's charges are [Fix]); the argument is [IA] in C-7 Δ7-1 (c). Obligation OBL-7.6 |
| F7-1f | Δ7-1 (d): the new row is antitone in u, set-extensional and invariant under Ident renaming | — | NOT-MODELLED | NOT-MODELLED | reason: obligation OBL-7.5 is open; [IA] in C-7 Δ7-1 (d) (`\|R\|` does not depend on u; `Dense` is defined on `dedup R`; the test reads only `Int` components). The frozen rows' own properties are as FAITH for C-4.12 C-11.2-OUT |
| F7-2 | Δ7-2: L-141 (ordered output n log n except dense `seq`) | — | NOT-MODELLED | NOT-MODELLED | reason: a limitation row (text). Its "except dense `seq`" half is F7-1a; its other half is the frozen `Dec.charge` rows |
| F7-3 | Δ7-3: L-142 (no multi-owner relation) | — | NOT-MODELLED | NOT-MODELLED | reason: a limitation row (text) |
| F7-4 | Δ7-4: L-143 (D8′ covers Idents only) | — | NOT-MODELLED | NOT-MODELLED | reason: a limitation row (text); D8′ itself is FAITH6 F-79 |
| F7-5 | Δ7-5: L-144 (witnessed read-only operations, Fix 96 kept) and the K9 ledger cell | — | NOT-MODELLED | NOT-MODELLED | reason: a limitation row and a text correction; Fix 96 is FAITH6 F-84 (NOT-MODELLED there too) |
| F7-6 | Δ7-6: "FA-2 or FA-2T" at a declared write granularity (per-sector tearing as FA-2 at sector granularity) | — | NOT-MODELLED | NOT-MODELLED | reason: a reading sentence (text); the crash models (`fmTorn`, `reorderCrash`) are unchanged, and no sector-granular device model is built |

## Counts

13 rows. **Status:** 4 MATCH, 9 NOT-MODELLED. **Fidelity:** 3 EXACT (F7-1a, F7-1b, F7-1c), 1 DEV (F7-1d), 1 inherited (F7-INH), 8 NOT-MODELLED (F7-1e, F7-1f, F7-2 to F7-6).

## Check

- `scripts/leancheck.ps1 -Files Quintessence/C7/Charge7.lean -CapMB 6000`: **errors=0**, peakMB 293 (the sampled working set), not killed, about 3 s. It was run under `formal/lean/.leanlock`.
- The in-file axiom audit printed, for all 23 theorems listed at the end of `Charge7.lean`, only subsets of `[propext, Classical.choice, Quot.sound]`.
- `grep` over `C7/` for `sorry`, `admit`, `native_decide` and `axiom` declarations finds none.
- `python scripts/check_table.py formal/lean/Quintessence/C7/FAITH7.md --strict`: exit 0. It was run with `C7/Charge7.lean` added (intent-to-add) to a **temporary copy** of the git index (`GIT_INDEX_FILE`), because the file is not yet tracked. The real index was not touched. **It must be re-run once the file is committed.**
- The checker checks existence, not adequacy. Statements were matched to clauses by reading.
