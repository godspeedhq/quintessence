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

## Freeze of C-6 v1 (2026-12-19)

`foundations/frozen/C-6-v1/C-6.md` (copy of `foundations/candidates/C-6-final.md` at `7454f39`): SHA-256 of the committed blob `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278`. Pre-registration `validation/regression/C-6/PREDICTION.md` at `1369940` names the same hash. The v4 sealed files were re-hashed by the orchestrator (not read) immediately before the freeze; both match the values above.
