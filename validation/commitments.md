# Sealed-material commitments

This file contains SHA-256 hash commitments to challenge material that is held
**outside** this repository and has not been read by the orchestrator or by
discovery agents. Each commitment is committed to Git before any foundation is
frozen. Git history therefore shows that the challenges were fixed before the
freeze. On disclosure the hashes are recomputed and checked.

See `PROTOCOL.md` for what this isolation does and does not guarantee.

| Set | Produced by | Items | SHA-256 | Recorded | Status |
|---|---|---|---|---|---|
| Withheld established structures v1 (`quintessence-sealed/withheld/challenges-v1.md`) | Independent challenge-selection agent (did not read the repository) | 9 | `49F9AAF44668C119EB8C94CCD5A2AE4BF32B411AF01E84F755659237031C5F03` | 2026-12-10 | Sealed |
| Blind inventions v1 (`quintessence-sealed/blind-invention/inventions-v1.md`) | Independent blind-invention agent (did not read the repository) | 6 | `2D625B92C6BAFDF427E915C48838CE0FFBD812427EA7844850ED0B266A4A6279` | 2026-12-10 | Sealed |
| Withheld persistence challenges v2 (`quintessence-sealed/withheld/challenges-v2-persistence.md`): established persistent structures and failure scenarios | Independent challenge-selection agent (did not read the repository) | 9 | `F23F5FAD989A0ECCE4AAECDE34DCE08AECEB162F4373916EA586790DB59C9569` | 2026-12-10 | Sealed |
| Blind persistence inventions v2 (`quintessence-sealed/blind-invention/inventions-v2-persistence.md`) | Independent blind-invention agent (did not read the repository) | 6 | `2E517EFBEE1EB899F24EC47D5D680A41E006BCADA766ED4539F8DDC3444B6371` | 2026-12-10 | Sealed |
| Withheld challenges v3 (`quintessence-sealed/withheld/challenges-v3.md`): general, storage-engine, concurrency/replication, failure | Independent challenge-selection agent (did not read the repository; given only the names of the 30 already-disclosed structures to exclude) | 12 | `AAF741443C7B16A91819E48B6EE4CA3268ED23A00DD8B7D4C683A4FC474BFB2F` | 2026-12-14 | Sealed |
| Blind inventions v3 (`quintessence-sealed/blind-invention/inventions-v3.md`) | Independent blind-invention agent (did not read the repository; given only the list of earlier inventions to avoid) | 8 | `DDCCD714DF0D2B4C5227DA7177D2BC5653A2AF5BF37A38474A4F729F13275AE6` | 2026-12-14 | Sealed |
| Withheld challenges v4 (`quintessence-sealed/withheld/challenges-v4.md`): real engine structures, composition, algorithmic cost, failure/durability | Independent challenge-selection agent (did not read the repository; given only the names of the 50 disclosed cases, 4 real-structure tests and earlier inventions to exclude) | 12 | `549DDA44DA606BA8D3E2BD9B7127B4F202717FE86BC8F65CAFBA9E8466E91AA9` | 2026-12-19 | Sealed |
| Blind inventions v4 (`quintessence-sealed/blind-invention/inventions-v4.md`) | Independent blind-invention agent (did not read the repository; given only the same exclusion list) | 8 | `E8D3F2044CA37D0936D3FFF100875AC00BDDABCDE870CDCEA592685556E6AA40` | 2026-12-19 | Sealed |
| Withheld challenges v5 (`quintessence-sealed/withheld/challenges-v5.md`): real engine/storage mechanisms, algorithmic cost, composition, failure/durability | Independent challenge-selection agent (did not read the repository; given only the names of the 70 disclosed cases, 4 real-structure tests and earlier inventions to exclude) | 12 | `68793D7DBEB8BA92845D6571F14E4FDB60C1AF7EF166699960498ABE609D0EBE` | 2026-12-19 | Sealed |
| Self-check model for withheld v5 (`quintessence-sealed/withheld/challenges-v5-model.py`), PROTOCOL Stage A item 6(a) | same agent | — | `EAEECA2E5F8D036AF408E13EEA51E3DAB3B19CA380E588D7A8442335F2E105DD` | 2026-12-19 | Sealed |
| Blind inventions v5 (`quintessence-sealed/blind-invention/inventions-v5.md`) | Independent blind-invention agent (did not read the repository; given only the same exclusion list) | 8 | `A97DD2617D04E9FBC3311929E2B0448E90FFF2531D7639F3F4C6013964F1E90D` | 2026-12-19 | Sealed |
| Self-check model for inventions v5 (`quintessence-sealed/blind-invention/inventions-v5-model.py`), PROTOCOL Stage A item 6(a) | same agent | — | `6DFA2D90FD98C830779E00DFD23198B54A99A342EA5DFA9BF7C47050749BCCE1` | 2026-12-19 | Sealed |

Visible set given to discovery agents for round 1: finite key-value map; finite
relation/table with schema; rooted ordered labelled tree (document); directed
labelled graph.

## Freezes

| Candidate | Freeze commit | Tag | SHA-256 of frozen spec | Date | Gate |
|---|---|---|---|---|---|
| C-4.12 v1 (`foundations/frozen/C-4.12-v1/`) | `3b97afc17ca7284ece465a72b5623ca7936be6f0` | `freeze/C-4.12-v1` (annotated; pushed to origin 2026-12-11) | `41f8f085e1d68535cfabb55ffce9928ce5f23dcf6c87c6134b5e3b2d82ff743f` | 2026-12-11 | R11 + V-12; `check_table.py --strict` |
| C-5.6 v1 (`foundations/frozen/C-5.6-v1/`) | `045c877d23ce82efc9d4bcc182ae54b81bbb2d07` | `freeze/C-5.6-v1` (annotated; pushed to origin 2026-12-18) | `31b3bc1dbf31c5469e6988971f206816d9eb39201569376019a20e3351cad72a` (of the committed blob, LF endings) | 2026-12-18 | R15 + V16 + V17 + V18; freeze conditions C1-C3 (C-5.6 section 3.7) |

All four sealed sets were re-hashed immediately before this freeze and matched
the commitments above. Their contents had not been read.

The v3 sets were sealed on 2026-12-14, **before** any design work on a revision of C-4.12 (see F-027). They are intended as the independent validation sets for the next frozen candidate. The orchestrator verified each hash from the file without reading its contents. The v1 and v2 sets are disclosed: see `validation/disclosed/` and `validation/regression/`.

Both v3 sets were re-hashed immediately before the C-5.6 freeze (2026-12-18) and matched the commitments above. Their contents had not been read.

The v4 sets were sealed on 2026-12-19, after F-029 (C-6 requirements) and **before** any C-6 candidate text. Each set was required to include a consistency self-check performed by its author before sealing; the v4 withheld set was required to include real database-engine structures and at least two composition cases. The orchestrator hashed each file without reading it. **Disclosure of names:** the sealing agents reported the item names (not contents) to the orchestrator, which therefore knows the 20 names. To limit that leak, C-6 drafting and review agents are not to be given the names, and the orchestrator records here that it has seen them.

The v5 sets were sealed on 2026-12-19, after amendment P2 (`2057b6c`) and F-031, and **before** any C-7 candidate text. They are the round-5 validation sets and, by the orchestrator's plan, the last round. They were written under P2's Stage A items 5 and 6: challenge-text requirements and a sealing-agent self-check with a bounded executable Python model, sealed with each set and hashed above. Both agents reported that every self-check passed [Emp: their report; not verified, since the files are not read]. The orchestrator hashed all four files without reading them. **Disclosure of names:** as for v4, the sealing agents reported the 20 item names to the orchestrator; C-7 drafting and review agents are not to be given them.

## Freeze of C-6 v1 (2026-12-19)

`foundations/frozen/C-6-v1/C-6.md` (copy of `foundations/candidates/C-6-final.md` at `7454f39`): SHA-256 of the committed blob `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278`. Pre-registration `validation/regression/C-6/PREDICTION.md` at `1369940` names the same hash. The v4 sealed files were re-hashed by the orchestrator (not read) immediately before the freeze; both match the values above.

## Freeze of C-7 v1 (2026-12-19)

`foundations/frozen/C-7-v1/C-7.md` (copy of `foundations/candidates/C-7-final.md` at the commit named in its `FREEZE.md`): SHA-256 of the committed blob `4b2d3185f5412592fdea41970371e97a36960a4f695860345d6b89773953853c`. Pre-registration `validation/regression/C-7/PREDICTION.md` was committed at `d2ee098`, before this freeze; its blob-SHA header is a placeholder by design and the value is the one above. The four v5 sealed files were re-hashed by the orchestrator (not read) immediately before the freeze; all match the values above.

The freeze proceeds under amendment P3 (`validation/amendments/P3.md`), which covers C-7-final (C-7.1 with Δ7-1 withdrawn). As P3-3 requires: **no case of round 5 may be graded "Accommodated (machine-checked)"**; shortfall (P3-2, items 1–9): the bounded A0–A6 checker does not check A1(i)/(iii)/(iv), A3(c), T1, T2, A0 for all allocators, A2/A3/A5 for all commits, witnesses and mint choices, unbounded runs, A6 against a challenge reference (μ = am, χ = nc unwired), the V4-C11 data path; arguments are enumerated; A5 is vacuous on both templates; encodings were written by the checker's author.

