# R2-P-A3: offset log with retention truncation and key compaction, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §A3 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-A3.md` (against C-4.12 v1): **Not accommodated (inherent)** |
| Lean | `Quintessence.Validation.RegC5.R2.PA3.Append` (`formal/lean/Quintessence/Validation/RegC5/R2/PA3/Append.lean`): **checked**: errors 0, peak 920 MB, 13 s, not killed; axioms `propext` only (10 theorems) |
| **Outcome on C-5.6** | **Accommodated (informal)** |

## 1. What changed

Round 2's only reason was L-70. `append(batch)` takes a batch of any length, and the batch must be atomic, so it cannot be split. Everything else was built on a fixed-batch fragment, whose Lean run was **never certified** (killed for low free RAM at 14.6 GB).

On C-5.6, `append(batch : Seq(Bool, Str, Bool, Str), τ : Int)` is one invocation. The `Seq` holds the null-key flag, the key, the tombstone flag and the value per record. One invocation means one commit, so the batch is atomic by FS-2.8 and FS-16 D1.
- Offsets are `next + p − 1`.
- The new `next` is `next + m`, with `m` a LET-Σ count.
- A `¬∃` shape guard `WF_Seq` rejects malformed sequences (A2, Δ5).

The other operations are round 2's, and they are atom-only. Round 2's interpretation choices 1–7 are kept, including choice 4, which closes A3's truncation gap.

## 2. Machine-checked (kernel evaluation of L₅ queries)

`Append.lean` evaluates the shape guard and the three effect queries on a log with `next = 5`. The batch is simplified to `Seq(Str, Str)`; the two flags add columns, not structure. Nothing is installed or invoked, and A0–A5 are not checked. Theorems:
- `shape_ok`, `shape_empty`: well-formed batches pass the guard.
- `shape_gap`, `shape_zero`, `shape_dup`: malformed batches fail it.
- `ins_b3`: three records go to offsets 5, 6 and 7.
- `nxt_b3`: `next` becomes 8.
- `out_b3`: the returned offsets are paired with their positions.
- `ins_empty`, `nxt_empty`: the empty batch changes nothing.

## 3. Obligations

| Obligation | Round-2 status | C-5.6 status |
|---|---|---|
| `append(batch)`, any length, atomic | **not expressible** (L-70) | expressible; queries machine-checked on an instance (§2); atomicity from FS-2.8/D1 [IA] |
| L1–L4, offset stability, `read` at a removed offset, consumer positions | IA; fragment run written, **uncertified** | IA, unchanged. The fragment run is still uncertified, and it was not re-run |
| `read(o, max)`: "the first `max`" | Σ compared with a ground term (R-DOM workaround) | LET-Σ binds the rank directly. Cost is unchanged: Θ(\|L\|²) as written [IA] |
| compaction work O(compacted range) | **fails as encoded**. A segment design was argued but not encoded, and needed amortising | **IA, not encoded**. A design needing no amortisation: <br>(i) `append` marks the previous latest record of each key in the batch as `Sup` (one probe of `Latest(k, ·)` per record, O(batch));<br>(ii) surviving records are chained by `Next(o, o′)`, and compaction walks the chain from `cp` by a TC with a ground start whose step stops at `cp′`;<br>(iii) it deletes `Sup`, null-key and expired-tombstone records in the range and relinks.<br>Work is O(range) under E₅'s TC row on a ground start [IA]. FS-12.7 still has hash indexes only (R-COST) |
| append writes amortised O(batch) + O(1) blocks | not expressible in FS-12; Θ(\|σ\|) with the proved backends | **unchanged** (as P-A2) |
| crash: prefix by offset, no partial batch, acked kept; `start′`, `cp′` | IA from MC-T26 and `crash_event` | unchanged [IA]; FS-16 unchanged (C-5.6 §3.1(j)) |
| D_T | open | open |

**Cost [IA].** `append` costs O(batch) E₅:
- the shape guard is linear in `¬∃` form (Δ5);
- the insert and `next` queries are linear;
- the `Sup` probes are O(1) each, because `Latest(k, ·)` has a ground key.

The input allowance covers this. The reference also writes every record, so the grade is O(1) for χ = coop.

**Grading note.** The compaction bound rests on an unencoded design, and the block bound rests on an unproved incremental backend. P-A2 in round 2 had the same pattern and was graded informal, and this grader applies it consistently here. With only the whole-state backends, the outcome would be **Accommodated at unacceptable cost**. C-5.6 §4 anticipated "possibly unacceptable" [Hyp, weak]; the `Sup`-mark design avoids that for compaction, informally.

## 4. Regression?

None.

**Limits that still bite:**
- No range indexes (R-COST).
- The device-block cost and incremental-backend gap (R-INT).
- D_T.
- Round 2's fragment run is still uncertified. Its facts remain unverified on any machine.
