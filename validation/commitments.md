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

Visible set given to discovery agents for round 1: finite key-value map; finite
relation/table with schema; rooted ordered labelled tree (document); directed
labelled graph.

## Freezes

| Candidate | Freeze commit | Tag | SHA-256 of frozen spec | Date | Gate |
|---|---|---|---|---|---|
| C-4.12 v1 (`foundations/frozen/C-4.12-v1/`) | `3b97afc17ca7284ece465a72b5623ca7936be6f0` | `freeze/C-4.12-v1` (annotated; pushed to origin 2026-12-11) | `41f8f085e1d68535cfabb55ffce9928ce5f23dcf6c87c6134b5e3b2d82ff743f` | 2026-12-11 | R11 + V-12; `check_table.py --strict` |

All four sealed sets were re-hashed immediately before this freeze and matched
the commitments above. Their contents had not been read.
