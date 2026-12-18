# Freeze record: C-5.6, version 1

**Engineering decision.** This directory holds the second frozen candidate
foundation, the first of major version C-5. Under `validation/PROTOCOL.md`
Stage C, the files here are never modified. Any revision is a new candidate
with a new version, and it needs fresh validation. C-4.12 v1
(`foundations/frozen/C-4.12-v1/`) stays frozen and unchanged.

| Item | Value |
|---|---|
| Frozen specification | `C-5.6.md` (a byte-for-byte copy of `foundations/candidates/C-5.6.md` at commit `2077036f9732d6a44b0f4cdfa8fc49a50640a9d8`) |
| SHA-256 of `C-5.6.md` | see `validation/commitments.md` (computed on the committed file) |
| Source commit | `2077036f9732d6a44b0f4cdfa8fc49a50640a9d8` |
| Lean model | `formal/lean/Quintessence/C5/` (Lean 4, core only). Every module checked one at a time under `scripts/leancheck.ps1` with 0 errors; `C5/Axioms.lean` prints 400 theorem names, all within propext, Classical.choice and Quot.sound, no `sorryAx`. Status per obligation: `C5/RECHECK.md` (done 31, partial 3, paper-only 2, open 1) |
| Faithfulness table | §1.0F: 70 rows; after M-16 and M-17, 45 EXACT, 19 DEV (each deviation stated), 6 ABSENT |
| Freeze conditions (§3.7) | C1 M-16 done; C2 M-17 done (`2077036`, no theorem statement changed, checked by diff); C3 name check re-run on the source commit: 556 Lean-like tokens, the 8 unresolved are FS notation (`Dom_o`, `H_dep`, `WF_T`, `WF_Set`, `WF_Map`), items explicitly not modelled (`K_TB`, `K_GR`) or a proposed module (`Spec5`) |
| Reviews | R12–R15 (adversarial; R15 first with no core defect), V16 (C-5.4), V17 (C-5.5, faithfulness table), V18 (C-5.6, narrow): no open core or non-core finding; V18's editorial E-1..E-5 applied |
| Carried open obligations | Labelled in §3.7: NO-15, RC-23 rest (`K_TB`, `K_GR`, `K_TR`, history forms), RC-36 history half, RC-1/NO-14 linear-time bound, NO-6..NO-10, RC-37 (MC-T16, [Conj, unchanged] under R-CU). RC-22 is labelled [IA] in the text; it was machine-checked on the model after the text was written (phase 13, `Coop5`, `Coop5KMap`), with a stronger constant for MC-T22(c) (RECHECK issue 38). The frozen text is not changed to reflect this |
| Sealed sets at freeze | v3 hashes re-verified (contents not read) immediately before this freeze; both match `validation/commitments.md` |

**What this freeze is not.** It is not a validated foundation. No withheld
structure has yet been tried against it. The next step is Stage D against the
sealed v3 sets (12 withheld challenges, 8 blind inventions) and the 30
regression cases in `validation/regression/`.
