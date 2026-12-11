# Freeze record: C-4.12, version 1

**Engineering decision.** This directory holds the first frozen candidate
foundation. Under `validation/PROTOCOL.md` Stage C, the files here are never
modified. Any revision is a new candidate with a new version, and it needs
fresh validation.

| Item | Value |
|---|---|
| Frozen specification | `C-4.12.md` (a byte-for-byte copy of `foundations/candidates/C-4.12.md` at commit `7707f4cc2a0f8d756d9c47724cdd9af92f88b087`) |
| SHA-256 of `C-4.12.md` | `41f8f085e1d68535cfabb55ffce9928ce5f23dcf6c87c6134b5e3b2d82ff743f` |
| Source commit | `7707f4cc2a0f8d756d9c47724cdd9af92f88b087` |
| Faithful Lean model | `C412.L0E` machine (`formal/lean`, Lean 4.36.0, core only); `lake build Quintessence` succeeds, with no `sorry` and only the axioms propext, Classical.choice and Quot.sound |
| Table gate | `python scripts/check_table.py foundations/frozen/C-4.12-v1/C-4.12.md --strict` exits 0 (SHA-256 of `check_table.py`: `a688354a8b1e8506439c4c9034163a7151784fb7dbfab8c509e2c86431cf6854`) |
| Freeze gate review | R11 (`research/counterexamples/R11-freeze-gate-C411.md`): FREEZE AFTER E-1 to E-9, all applied |
| Verification of post-R11 changes | V-12 (`research/counterexamples/V12-verification-C412.md`): VERIFIED AFTER V-1 to V-8, all applied |
| Open items | Carried as numbered limitations: L-94 (narrowed) and L-96 to L-103 in the specification, §5 |
| Sealed sets at freeze | All four hashes re-verified (contents not read) before this freeze |

**What this freeze is not.** It is not a validated foundation. No withheld
structure has yet been tried against it. §0.1 of the specification states, in
plain language, what the freeze claims and what it does not.
