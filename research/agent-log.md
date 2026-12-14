# Agent log

A record of the research agents that were **actually executed**. Each entry
gives: role, date, brief (summarised), information access, output and status.
Agents run as separate subagent contexts of a single orchestrating Claude Code
session. All of them are instances of the same model family. See
`methodology.md` §4 for what "independent" does and does not mean here.

## Round 1 — 2026-12-10

| # | Role | Brief (summary) | Access restrictions given | Output | Status |
|---|---|---|---|---|---|
| 1 | Challenge selection | Pick 7–9 established structures outside the visible set, chosen for diversity of hard properties; full specs and proof obligations | Must not read the repository; report only path, count and hash | Sealed: `quintessence-sealed/withheld/challenges-v1.md` (9 items) | Done; hash committed |
| 2 | Blind invention | Invent 5–7 coherent new structures (at least one family, at least one with non-atomic identity, at least one with non-trivial observations, at least one with a global invariant); prove satisfiability | Must not read the repository; report only path, count and hash | Sealed: `quintessence-sealed/blind-invention/inventions-v1.md` (6 items) | Done; hash committed |
| 3 | Prior art (systems) | FoundationDB from primary sources; essential vs incidental properties; limits | Must not read sealed material | `research/prior-art/foundationdb.md` | Done |
| 4 | Prior art (mathematics) | Survey of database theory, categorical databases, ADTs/algebraic specification, coalgebra, refinement, lenses, persistence, CRDTs, transactions, impossibility results; verify citations | Must not read sealed material | `research/prior-art/mathematical-foundations.md` | Done (~45 works; unverified items marked) |
| 5 | Foundational discovery D1 | First-principles definitions and candidate; *observational / behavioural* framing; visible set only | Must not read sealed material; no coordination with D2 | `foundations/candidates/C-D1-observational.md` | Done |
| 6 | Foundational discovery D2 | First-principles definitions and candidate; *constructive / representational* framing; compare at least three substrates; visible set only | Must not read sealed material; no coordination with D1 | `foundations/candidates/C-D2-constructive.md` | Done |

The orchestrator wrote the Stage 0 framework (`formal/lean/`), finding F-001,
the methodology, the protocol and the README. The orchestrator has **not** read
either sealed file. It has seen only the hashes and item counts returned by
agents 1 and 2.

The orchestrator *did* choose the visible set and wrote all the briefs.
Agents 1 and 2 were briefed before the discovery agents began.

## Round 2 — 2026-12-10

| # | Role | Brief (summary) | Access restrictions given | Output | Status |
|---|---|---|---|---|---|
| 7 | Adversarial review | Invalidate C-D1 and C-D2: accommodation loopholes, tautological theorems, hidden assumptions, composition failures, whether the convergence means anything, cost blow-ups | Must not read sealed material | `research/counterexamples/R1-adversarial-review.md` | Done (18 attacks) |
| 8 | Reduction | Unified primitive inventory; try to eliminate or derive each primitive; minimality notions and conflicts; a proposed minimal kernel K0; one foundation or several? | Must not read sealed material | `research/stages/stage-01-reduction.md` | Done |

## Round 3 — 2026-12-10

| # | Role | Brief (summary) | Access restrictions given | Output | Status |
|---|---|---|---|---|---|
| 9 | Formal verification | Stage 1 non-vacuous accommodation A(F, M, Ctx, S) in Lean: non-vacuity, soundness, composition, context sensitivity, a positive case | No sealed material; own subdirectory | `formal/lean/Quintessence/Stage1/`, `research/findings/F-002-stage1-accommodation.md` | Done |
| 10 | Formal verification | Machine-check the R1 counterexamples and the reduction targets faithfully | No sealed material; own subdirectory | `formal/lean/Quintessence/Counterexamples/`, `research/findings/F-003-machine-checked-counterexamples.md` | Done |
| 11 | Foundational discovery | Repaired candidate C-3 addressing the R1 defects; compare a thin-core alternative | No sealed material; visible set only | `foundations/candidates/C-3.md` | Done |
| 12 | Synthesis | Stage 0 record; working definitions with disagreements preserved; hypotheses | No sealed material | `research/stages/stage-00-orientation.md`, H-002 to H-019 | Done |

The orchestrator rebuilt the Lean project and re-ran the axiom audit
independently after agents 9 and 10 reported.

## Round 4 — 2026-12-10

| # | Role | Brief (summary) | Access restrictions given | Output | Status |
|---|---|---|---|---|---|
| 13 | Adversarial review | Invalidate C-3; verdict on whether it is ready to freeze | No sealed material | `research/counterexamples/R2-adversarial-review-C3.md` | Done (not ready; 5 blocking issues) |
| 14 | Formal verification | Formalise the C-3 core and check its load-bearing claims | No sealed material; own subdirectory | `formal/lean/Quintessence/C3/`, `research/findings/F-004-c3-formalisation.md` | Done |
| 15 | Computational evaluation | Precise cost model; prototype measuring the four visible structures on a C-3-style core, a thin core and references | No sealed material | `experiments/cost-model/`, `research/findings/F-005-cost-evaluation.md` | Done (quick run independently reproduced) |
| 16 | Foundational discovery | Candidate C-4: resolve or scope out the five R2 blocking issues; freeze-ready specification | No sealed material; visible set only | `foundations/candidates/C-4.md` | Done |
| 17 | Adversarial review | R3: attack the C-4 freeze spec FS-0..FS-15; verdict on whether it can be frozen | No sealed material | `research/counterexamples/R3-adversarial-review-C4.md` | Done (freezable only after 9 blocking edits B1–B9) |
| 18 | Formal verification | Lean model of C-4, including L0; the 15 §8 freeze theorems | No sealed material; own subdirectory | `formal/lean/Quintessence/C4/`, `research/findings/F-006-c4-freeze-theorems.md` | Done (5 targets refuted, repairs partly proved) |
| 19 | Spec editor | C-4.1: apply B1–B9, the F-006 repairs and all under-specifications; strengthen §8′ | No sealed material; visible set only | `foundations/candidates/C-4.1.md` | Done |
| 20 | Adversarial review | R4: attack the C-4.1 freeze spec; re-check every earlier attack | No sealed material | `research/counterexamples/R4-adversarial-review-C41.md` | Done (freezable after 4 blocking and 3 important edits). Interrupted by an auth timeout, then resumed with context. |
| 21 | Formal verification | Lean model of C-4.1; blocking §8′ theorems | No sealed material; own subdirectory | `formal/lean/Quintessence/C41/`, `research/findings/F-007-c41-freeze-theorems.md` | Done (interrupted by an auth timeout, then resumed) |
| 22 | Spec editor | C-4.2: apply R4 Q1–Q10 and F-007 repairs; remove mechanisms that keep producing defects; well-formed visible-set subjects; faithfulness table | No sealed material; visible set only | `foundations/candidates/C-4.2.md` | Done |
| 23 | Adversarial review | R5: attack C-4.2; sign off the faithfulness table | No sealed material | `research/counterexamples/R5-adversarial-review-C42.md` | Done (9 blocking and 6 important edits; table not signed: 11 rows need sharpening, about 20 clauses unmapped) |
| 24 | Formal verification | C-4.2 core model and blocking core theorems (phase 1) | No sealed material; own subdirectory | `formal/lean/Quintessence/C42/`, `research/findings/F-008-c42-core.md` | Done (MC-T2c, T2b(a), T14′(d) open; T2b(a) refuted for unreachable states) |
| 25 | Spec editor | C-4.3: R5 and F-008 repairs; core rules that make theorems unconditional; complete faithfulness table (231 + 57 rows) | No sealed material; visible set only | `foundations/candidates/C-4.3.md` | Done (also found a vacuous F-008 theorem, N2) |
| 26 | Formal verification | C-4.3 core model; Part B rows exact; non-vacuity checks | No sealed material; own subdirectory | `formal/lean/Quintessence/C43/`, `research/findings/F-009-c43-core.md` | Done (6 of 7 "no" rows fixed; MC-T8′(g) refuted; MC-T2c, T2b(a), T14′(d) open) |

## Round 5 — ZFS directive (2026-12-10)

| # | Role | Brief (summary) | Access restrictions given | Output | Status |
|---|---|---|---|---|---|
| 27 | ZFS architecture (prior art) | OpenZFS from source and primary docs; DMU deep dive; copy-on-write publication; integrity; snapshots; fundamental vs incidental | No sealed material | `research/prior-art/zfs.md` | Done (OpenZFS source pinned to f8d02e59) |
| 28 | Comparative foundations | FDB key-value vs ZFS DMU vs others as mathematical objects; common derivation or irreducible complementarity | No sealed material | `research/prior-art/comparative-fdb-zfs.md` | Done |
| 29 | Persistence and formal verification | First-principles persistence; failure model; storage contract; Lean model of atomic publication, acknowledged durability, interrupted recovery, mechanism refinement | No sealed material | `research/stages/stage-02-persistence.md`, `formal/lean/Quintessence/Persistence/`, F-010 | Done |
| 30 | Integrity | Validity vs integrity vs authenticity; Merkle, ZFS and authenticated data structures; can integrity emerge from the foundation? | No sealed material | `research/stages/stage-03-integrity.md` | Done |
| 31 | Restartability | Authoritative vs derived state; retryable operations; service isolation; supervision; proof obligations | No sealed material | `research/stages/stage-04-restartability.md` | Done |
| 32 | Challenge selection (sealed) | Round-2 persistence challenges: established persistent structures and failure scenarios | Must not read the repository; report only the hash | `quintessence-sealed/withheld/challenges-v2-persistence.md` (9 items) | Done; hash committed |
| 33 | Blind invention (sealed) | Round-2 persistence and structural inventions | Must not read the repository; report only the hash | `quintessence-sealed/blind-invention/inventions-v2-persistence.md` (6 items) | Done; hash committed |
| 34 | Formal verification | C-4.3 open blocking equivariance theorems MC-T2c, T2b(a), T14′(d) | No sealed material | `formal/lean/Quintessence/C43/Equiv*.lean`, F-009 addendum | Done (all three proved exactly as stated) |
| 35 | Formal verification | C-4.3 phase 2: accommodation of the visible structures, Th-G and Th-NV, cost theorems | No sealed material | `formal/lean/Quintessence/C43/Phase2/`, F-011 | Done (K1: KV not accommodated as written; repair modelled) |
| 36 | Spec editor | C-4.4: FS-6 placeholder repair, MC-T8′(g), persistence contract FS-16 tied to F-010, integrity and restartability placement | No sealed material; visible set only | `foundations/candidates/C-4.4.md` | Done |
| 37 | Adversarial review | R6: attack C-4.4, including the persistence contract and the placeholder repair; table sign-off | No sealed material | `research/counterexamples/R6-adversarial-review-C44.md` | Done (freezable after minimal edits; 5 blocking; table not signed) |
| 38 | Formal verification | Model-C4.4: placeholder meta-commit semantics, re-check of Part B, MC-T26 persistence refinement | No sealed material | `formal/lean/Quintessence/C44/`, `research/findings/F-012-c44-model.md` | Done |
| 39 | Spec editor | C-4.5: R6 and F-012 edits; closed table vocabulary; convergence note | No sealed material; visible set only | `foundations/candidates/C-4.5.md` | Done |
| 40 | Formal verification | Positive accommodation on Model-C4.4 (KV, table, graph, tree), Th-G | No sealed material | `formal/lean/Quintessence/C44/Accommodation/`, F-013 | Done (KV accommodated; SKV_closed refuted and repaired; table, graph, tree and Th-G not done) |
| 41 | Formal verification | Model-C4.5 and MC-T26(f) event-level durability | No sealed material | `formal/lean/Quintessence/C45/`, F-014 | Done (MC-T26(f)/(g) proved; MC-T28(a) observer clause false, repair given) |
| 42 | Formal verification | Accommodation of table, graph and tree; Th-G | No sealed material | `formal/lean/Quintessence/C44/Accommodation2/`, F-015 | Done for TB, GR and Th-G (narrowed); tree unfinished |
| 43 | Formal verification | Cost apparatus (FS-12, MC-T16, MC-T22) | No sealed material | `formal/lean/Quintessence/C45Cost/`, F-016 | Done (D1 blocking: w_rho fixed point can be undefined; repair given) |
| 44 | Spec editor | C-4.6: cost w_rho repair, MC-T28 narrowing, Th-G G1b, closedA, convergence count | No sealed material; visible set only | `foundations/candidates/C-4.6.md` | Done |
| 45 | Formal verification | S_TR (MC-T24) ordered tree | No sealed material | `formal/lean/Quintessence/C44/Accommodation2/TR*` | Done (acc_tr, acc_tr_hist proved on Model-C4.4) |
| 46 | Adversarial review | R7: attack C-4.5 and C-4.6; table sign-off | No sealed material | `research/counterexamples/R7-adversarial-review-C46.md` | Done (no core defect; MC-T22(a) false; table not signed: 44 rows cite missing lemmas) |
| 47 | Formal verification | Port of accommodation to Model-C4.5; side-condition vectors; resolveR_slot_alpha; acc_alloc_history | No sealed material | `formal/lean/Quintessence/C45/Acc/`, F-017 | Done (all targets proved as stated) |
| 48 | Spec editor | C-4.7: R7 edits, table re-tokenised to pass check_table.py, convergence recount | No sealed material; visible set only | `foundations/candidates/C-4.7.md` | Done |
| 49 | Formal verification | C-4.7 blocking theorems: accH_acc, trace_sysReach, serial_D2_eq, frozen_guards_constant, MC-T11 | No sealed material | `formal/lean/Quintessence/C47/Block/`, F-019 | Done (MC-T13, MC-T15′ not done) |
| 50 | Formal verification | Discharge of the 80 MATCH-PENDING-LEMMA rows of C-4.7 | No sealed material | `formal/lean/Quintessence/C47/Faith/`, F-018 | Done (69 proved, 5 with audit part open, 3 false: model diverges from text, 3 not attempted) |
| 51 | Formal verification | Cost theorems on the amended R_hash: MC-T22(a) coop symbolic, MC-T22(c) all N | No sealed material | `formal/lean/Quintessence/C47Cost/`, F-020 | Done (nc halves and MC-T16 informal) |
| 52 | Formal verification | Tree port to Model-C4.5; corrected definitions for the 3 F-018 divergences, with transfer | No sealed material | `formal/lean/Quintessence/C48/`, F-021 | Done (TC transfer at template level only) |
| 53 | Spec editor | C-4.8: F-018..F-021 folded in; divergences adjudicated (model wrong for TC and nest; text wrong for W_K/Alloc) | No sealed material; visible set only | `foundations/candidates/C-4.8.md` | Done |
| 54 | Adversarial review | R8: attack C-4.8; table sign-off with statement comparison | No sealed material | `research/counterexamples/R8-adversarial-review-C48.md` | Done (no core defect; freezable after E1–E6; table signed with listed exceptions) |
| 55 | Spec editor | C-4.9: R8 edits; table passes hardened checker; [by-def] appendix | No sealed material; visible set only | `foundations/candidates/C-4.9.md` | Done |
| 56 | Formal verification | C-4.8 remaining obligations: cost for all allocators, L0C machine, lam_labels, observer space, m=0 driver, up-to-veto | No sealed material | `formal/lean/Quintessence/C49/`, F-022 | Done (5 of 6; L0C transfer open: admission differs on a reachable state) |
| 57 | Adversarial review | R9: attack C-4.9; by-def rows; namespace qualification; checker gaming | No sealed material | `research/counterexamples/R9-adversarial-review-C49.md` | Done (no core defect; freezable after R9-E1..E3; table signed with exceptions) |
| 58 | Formal verification | Accommodation on the corrected-TC machine (L0C); which core theorems carry over | No sealed material | `formal/lean/Quintessence/C410/`, F-023 | Done (all four hold; Inv-STATE false as stated on L0C) |
| 59 | Formal verification | Re-check on the corrected-TC machine: Inv-STATE (evalC), MC-T26, allocator class, history forms, cost, rest | No sealed material | `formal/lean/Quintessence/C411/`, F-024 | Done (all hold; MC-T10b′(i) unconditional only for the L0C allocator class) |
| 60 | Spec editor | C-4.10: table re-anchored to the corrected-TC machine (L0C); allocator class read on L0C; R9 edits | No sealed material; visible set only | `foundations/candidates/C-4.10.md` | Done (E10-1: cost evaluator still uncorrected) |
| 61 | Adversarial review | R10: attack C-4.10 text and decisions; freeze-readiness list | No sealed material | `research/counterexamples/R10-adversarial-review-C410.md` | Done (no core defect, sixth round; not freezable under its own status block; table signed with exceptions) |
| 62 | Formal verification | Corrected cost (L0E), accommodation re-runs, L0-only table rows raised | No sealed material | `formal/lean/Quintessence/C412/`, F-025 | Done (66 of 69 rows raisable; O-1 machine-checked; S_TR Inv not TC-free) |
| 63 | Spec editor | C-4.11 (first freeze candidate): anchored to L0E; R10 edits; limitations L-87..L-102; plain-language claim page | No sealed material; visible set only | `foundations/candidates/C-4.11.md` | Done |
| 64 | Adversarial review | R11 freeze gate for C-4.11 | No sealed material | `research/counterexamples/R11-freeze-gate-C411.md` | Done (FREEZE AFTER edits E-1..E-9; no core defect, seventh round; table signed with exceptions) |
| 65 | Formal verification | Close C-4.11 L0-only rows on L0E: persistence, E-Alloc, dependence, equivariance, Inv-STATE, responses, Th-G, Th-NV | No sealed material | `formal/lean/Quintessence/C413/`, F-026 | Done (36/38 part-B and 14/14 part-A rows on L0E; nothing false) |
| 66 | Spec editor | C-4.12 (freeze version): C-4.11 + R11 E-1..E-9 + F-026 upgrades + checker fixes | No sealed material; visible set only | `foundations/candidates/C-4.12.md` | Done (A 204/270, B 81/97 signable) |
| 67 | Verification | V-12: C-4.11 to C-4.12 diff accounted; raised rows read against Lean; rebuild and audit | No sealed material | `research/counterexamples/V12-verification-C412.md` | Done (VERIFIED AFTER text-only edits V-1..V-8) |
| 68 | Validation (Stage D, round 1) | C1 bitemporal, C2 RGA, C3 Count-Min against frozen C-4.12 | Frozen spec and disclosed v1 set | `validation/results/round1/C1..C3.md`, `formal/lean/Quintessence/Validation/C1..C3/` | Done (all three Accommodated (informal), with declared gaps; Run kernel checks deferred, memory) |
| 69 | Validation (Stage D, round 1) | C4 simplicial complex, C5 union-find, C6 ROBDD against frozen C-4.12 | Frozen spec and disclosed v1 set | `validation/results/round1/C4..C6.md`, `formal/lean/Quintessence/Validation/C4..C6/` | Done (C4 Not accommodated (construction failure); C5 Accommodated (informal); C6 Accommodated at unacceptable cost). Files re-checked at -M6144: 0 errors |
| 70 | Validation (Stage D, round 1) | C7 R-tree, C8 rational trees, C9 meldable heap against frozen C-4.12 | Frozen spec and disclosed v1 set | `validation/results/round1/C7..C9.md`, `formal/lean/Quintessence/Validation/C7..C9/` | Done (C7, C8 Accommodated at unacceptable cost; C9 Accommodated (informal)). Re-checked one file at a time: 0 errors |
| 71 | Validation (Stage D, round 1) | BI-1 torsor graph, BI-2 bisimulation store, BI-3 polyhedral store (blind v1) against frozen C-4.12 | Frozen spec and disclosed blind v1 set | `validation/results/round1/BI-1..BI-3.md`, `formal/lean/Quintessence/Validation/BI1..BI3/` | Done (BI-1 Accommodated (informal), finite G, Str handles; BI-2, BI-3 Not accommodated (inherent)). Per-step files, peak 6.9 GB; spot-checked under watchdog |
| 72 | Validation (Stage D, round 1) | BI-4 matroid, BI-5 trace store, BI-6 concept store (blind v1) against frozen C-4.12; round-1 summary | Frozen spec and disclosed blind v1 set | `validation/results/round1/BI-4..BI-6.md`, `SUMMARY.md`, `formal/lean/Quintessence/Validation/BI4..BI6/` | Done (BI-4 Accommodated (informal); BI-5, BI-6 Not accommodated (inherent)). Round 1: 7 informal, 3 unacceptable cost, 1 construction failure, 4 inherent, 0 machine-checked |
| 73 | Validation (Stage D, round 2) | P-A1 commit DAG, P-A2 MVCC, P-A3 offset log against frozen C-4.12 | Frozen spec and disclosed v2 persistence set | `validation/results/round2/P-A1..P-A3.md`, `formal/lean/Quintessence/Validation/PA1..PA3/` | Done (P-A1, P-A3 Not accommodated (inherent); P-A2 Accommodated (informal)). PA1/Refs and PA3/Log not certified (memory floor) |
| 74 | Validation (Stage D, round 2) | P-A4 CoW block store, P-A5 Merkle verifiable log against frozen C-4.12 | Frozen spec and disclosed v2 persistence set | `validation/results/round2/P-A4.md`, `P-A5.md`, `formal/lean/Quintessence/Validation/PA4/`, `PA5/` | Done (P-A4 Accommodated (informal); P-A5 Not accommodated (inherent): no hash or concatenation in B0). Orchestrator spot-check: PA5/Log, PA4/Long 0 errors |
| 75 | Validation (Stage D, round 2) | P-B1 crash at every point (reordering, tearing), P-B2 corruption/stale/misdirected writes against frozen C-4.12 | Frozen spec and disclosed v2 persistence set | `validation/results/round2/P-B1.md`, `P-B2.md`, `formal/lean/Quintessence/Validation/PB1/`, `PB2/` | Done (both Accommodated (informal); failure obligations machine-checked; P-B2 relies on a new admissible backend, and FS-16 alone does not detect the faults). Re-checked: 0 errors, no sorryAx |
| 76 | Validation (Stage D, round 2) | P-B3 interrupted/nested recovery, P-B4 reclamation racing snapshots under space exhaustion against frozen C-4.12 | Frozen spec and disclosed v2 persistence set | `validation/results/round2/P-B3.md`, `P-B4.md`, `formal/lean/Quintessence/Validation/PB3/`, `PB4/` | Done (both Accommodated (informal): the safety half follows from FS-16, the resource/exhaustion half needs a chosen backend; PB4.Run #guard only). Spot-check: Nested, Life 0 errors, no sorryAx |
| 77 | Validation (Stage D, round 2) | Blind persistence PB2-1 lineage cells, PB2-2 escrowed branching, PB2-3 polynomial-sealed store against frozen C-4.12 | Frozen spec and disclosed blind v2 set | `validation/results/round2/PB2-1..PB2-3.md`, `formal/lean/Quintessence/Validation/PV1..PV3/` | Done (PB2-1, PB2-3 Not accommodated (inherent); PB2-2 Accommodated (informal), merges #guard only). Spot-check: Trace, Model, Seal 0 errors, no sorryAx |
| 78 | Validation (Stage D, round 2) | PB2-4 retention, PB2-5 joint custody, PB2-6 nested lineage cells against frozen C-4.12 | Frozen spec and disclosed blind v2 set | `validation/results/round2/PB2-4..PB2-6.md`, `formal/lean/Quintessence/Validation/PV4..PV6/` | Done (all three Not accommodated (inherent)). Spot-check: Retain, Glue, Nest 0 errors, no sorryAx |
| 79 | Orchestrator | Round-2 summary and Stage E failure analysis | All 30 result files | `validation/results/round2/SUMMARY.md`, `research/findings/F-027-stage-e-failure-analysis.md`, `validation/regression/README.md` | Done (30 challenges: 14 informal, 3 unacceptable cost, 1 construction failure, 12 inherent, 0 machine-checked) |
| 80 | Challenge selection (v3) | Independent withheld set v3 (12 items) | None from the repository; exclusion list of the 30 disclosed names | `quintessence-sealed/withheld/challenges-v3.md` (outside repo; hash only) | Sealed |
| 81 | Blind invention (v3) | Independent blind inventions v3 (8 items) | None from the repository; list of earlier inventions to avoid | `quintessence-sealed/blind-invention/inventions-v3.md` (outside repo; hash only) | Sealed |
| 82 | Design | C-5.0 draft 1: R-ARG (Rel argument sorts, Set/Seq/Map in FS-13, consistent M-in) and R-ALG (Int multiplication, Str ++ and ser, hash H as a parameter with external FA-H and [cf] qualifier) | F-027, round summaries, frozen C-4.12 | `foundations/candidates/C-5.0.md` | Draft (no Lean; RECHECK 26 items; regression expectations labelled Hypothesis) |
| 83 | Adversarial review R12 | C-5.0 draft 1 | Draft, frozen C-4.12, F-027 | `research/counterexamples/R12-adversarial-review-C50.md`, `formal/lean/Quintessence/R12/DomainPredThG.lean` | Done (3 core, 8 non-core, 6 editorial; verdict: draft 2 after the required fixes, then R13 before any Lean model) |
| 84 | Design | C-5.1 (draft 2): C-5.0 + fixes for every R12 finding (17 FIXED, U-4 residue PARTIAL and deferred to R-COST) | C-5.0, R12, frozen C-4.12 | `foundations/candidates/C-5.1.md`, `formal/lean/Quintessence/C51/DomainEquivariant.lean` | Draft (RECHECK 37; toy Lean errors=0; nothing checked on the C-5.1 machine) |
| 85 | Adversarial review R13 | C-5.1 draft 2 | C-5.1, R12, C-5.0, frozen C-4.12 | `research/counterexamples/R13-adversarial-review-C51.md`, `formal/lean/Quintessence/R13/CfVacuity.lean` | Done (1 core Z-1: [cf] vacuous; 6 non-core, 4 editorial; 15/17 R12 fixes verified. Verdict: machine model may start after four small edits; [cf] not to be encoded until Z-1 is fixed; draft 3 + R14) |
| 86 | Design | C-5.2 (draft 3): [cf] removed (Z-1) and replaced by CX statements outside FS-14; four pre-model edits; N-7, N-8, N-10 fixes; D2 domains dropped (L-112) | C-5.1, R13, R12 | `foundations/candidates/C-5.2.md`, `formal/lean/Quintessence/C52/CfRemoved.lean` | Draft (all 11 R13 ids FIXED/moot; RECHECK 37; machine-model prerequisites on paper) |
| 87 | Adversarial review R14 (narrow, paper) | C-5.2 draft 3 | C-5.2, R13, R12, frozen C-4.12 | `research/counterexamples/R14-adversarial-review-C52.md` | Done (1 core W-1: CX statements vacuous via a cycle-finding walk within 2^262 steps; 4 non-core, 6 editorial; 13/15 R13 rows verified. Machine model need not stop; small draft 4 needed before any freeze) |
| 88 | Design | C-5.3 (draft 4): CX and FA-H removed (H a plain computable function; only FA-H-impl kept), one T_R definition (W-4), PB2-1 third guard (W-3), domain/shape guards stand alone (E-13a) | C-5.2, R14 | `foundations/candidates/C-5.3.md` | Draft (all 18 R14 rows FIXED/moot; RECHECK 37; L5, B5, E5, FS-7, M-in, WF_T unchanged) |
| 89 | Lean (C-5 phase 1) | Machine model of C-5.2/C-5.3: Values (B5, Fix 61 order), L5 evaluator, conservativity over L0E (eval level), Ident-genericity (exact form), M-in injectivity, Core with Rel args, concrete Seq/++ run | C-5.2, C-5.3, L0E | `formal/lean/Quintessence/C5/*.lean`, `C5/RECHECK.md` | Done (8 modules, 0 errors, peaks <= 355 MB, no sorryAx; RECHECK done 1, partial 2, open 34; 9 spec issues recorded) |
| 90 | Adversarial review R15 (narrow, paper) | C-5.3 draft 4 | C-5.3, R14, F-027 | `research/counterexamples/R15-adversarial-review-C53.md` | Done (0 core, 4 non-core X-1..X-4, 5 editorial; 15/18 R14 rows verified, 2 with residue, 1 partial. Verdict: no further adversarial round; local edits + a verification-only pass, then C-5.3 is fit as paper basis for a freeze once the Lean RECHECK items are discharged) |
