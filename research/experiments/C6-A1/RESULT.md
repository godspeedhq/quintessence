# C6-A1: a lazy-`delete_range` RocksDB construction on candidate C-6, graded against W1, W2, W4

- **Date:** 2026-12-19.
- **Defined by:** freeze condition **C6-A1** of `foundations/candidates/C-6.3.md` (§Δ-A1 "Status", §0.3 F1–F3, freeze table). `C-6.4.md` does not change it: its Δ table keeps Δ-A1 "provisional (F2; C6-A1)" and its freeze list keeps C6-A1 "open" [Text].
- **Wording graded (C-6.3, Δ-A1):** "a validator [grades], under G-2, a program-level RocksDB construction with **lazy** `delete_range` on C-6. The grade must find W2 met, and W1 and W4 (current and snapshot `get`) not made worse. If C6-A1 is not met by freeze, Δ-A1 is withdrawn."
- **Foundation:** C-6 = frozen `foundations/frozen/C-5.6-v1/C-5.6.md` + C-6.2/C-6.3 Δ-A1 (`div`, `mod`, floor semantics, cost row `1 + tc + tc + cells·cells`), as modelled by `formal/lean/Quintessence/C6/` (`L6.lean`, `Cost6.lean` = E₆, `EvalIx6.lean`). **No foundation file, result file or existing Lean file was changed.**
- **Specification graded against:** `validation/real-structures/rocksdb/SPEC.md` §7 tier T-W, rows W1, W2, W4, worst case (μ = wc), as the original result reads them (RK RESULT §1 item 2). Original grades from `validation/real-structures/rocksdb/RESULT.md` §4.1.
- **Who built it.** I am a validator, not C-6's designer. The construction below is mine. It is **regression-like evidence**: RocksDB, the SPEC, the original RESULT, X-ORD and C-6's own sketch of the lazy design (C-6.3 Δ-A1, "What the lazy construction must show") were all read before building.
- **Isolation.** The sealed repository was not read, listed or hashed. `validation/commitments.md` and `research/agent-log.md` were not opened. Nothing was committed or pushed.

**Labels** (`research/methodology.md` §1, as in RK RESULT): [Def] definition · [Prog] written at program level here (heads, guards, witness shape, programs, cost rows), not encoded · [Eval] computed by Lean's `#eval` on the C-6 model (`evalQIx6`, `costQU6`) or the C-5 model (`evalQIx`, `costQU5`), **not a proof** · [MC] kernel-checked Lean, in general · [MC-bounded] kernel-checked on a stated finite instance · [IA] informal argument · [Text] read from a cited file.

---

## 0. Answer

| SPEC bound | Original grade (C-5.6, eager template, RK RESULT §4.1) | Grade of the lazy template on C-6 (this file) | Evidence |
|---|---|---|---|
| **W1** `put`/`delete`/`single_delete`/`merge`: O(log M + cells) | **Met** [IA] (hash probes on `Cur`, O(1) witness guards, `KSucc` link, memtable path witness) | **Met** [Prog/IA]. `merge` appends its operand with its own byte witness and reads no other entry; no `Cur`, no `KSucc` | §2.2 |
| **W2** `delete_range`: O(log T_m + cells(b, e)) | **Missed** (worst case): eager, Θ(1 + live keys in `[b, e)`) | **Met** [Prog/IA]: one WAL record, one tombstone fact, one splice at the head of the memtable's tombstone chain: **O(1 + cells(b, e))**, no read, no witness | §2.2 |
| **W4** `get`, current state | **Met**: `Cur` probe, O(1); [Eval] E₅ 5, 5, 5 | **Met** [Prog; components Eval]: O(T_m + Σ_probed (log n_run + log F_run) + ops(k)), the W4 bound | §2.3, §3 |
| **W4** `get`, at a snapshot | **Met at program level** [IA, row (TC)(ii)]; [Eval] one run 183, 183, 183 | **Met** [Prog; components Eval; whole query encoded, answers Eval] | §2.3, §3 |

**C6-A1 verdict: met.** W2 moves from missed to met; W1 and W4 keep their grade ("met"). The template is written at program level (§2). The `get` observer is **encoded in L₆** as one query (`Get.getQ`); its answers are computed on two two-run scenarios (ten `get` calls, current and snapshot) for `getQ` minus its encode step (`getNumQ`; the full query did not evaluate in the 10-minute limit, §6), and the encode step separately (`Encode.lean`); all ten match SPEC §3.1 by hand. Its components are costed by E₆ on growing tiny instances. The lazy fold is proved equal to SPEC §3.1's read function **in general** ([MC] `Fold.walk_eq_lazy`, `Fold.walk_runs`), and the byte-head digits equal `PutFixed64` ([MC] `Fold.digits_eq_enc`, `Fold.term_digit`).

**What W4 costs now, not only its grade.** The current-state `get` was O(1) and is now the full W4 bound. That is "not worse" in grade (C6-A1 asks for grades), but it is a real constant-and-shape change, recorded here so that nobody reads "not worse" as "unchanged".

**A finding that bears on Δ-A1's forcing argument (not on C6-A1's wording).** RK RESULT §2.2 and C-6.2 Δ-A1 say that without `mod` the 8-byte encode needs "an `∃` over eight table bytes whose E₅ enumeration is 256⁸". That is wrong as stated: on the frozen C-5 machine, with no C-6 symbol, **nested, guarded** existentials over the 256-row byte head (one digit per level, from the top, each level satisfied by exactly one row) give each byte of `N mod 2⁶⁴` at an E₅ cost that does **not** depend on `N` ([Eval] `EncodeC5.lean`: 162 266 / 163 618 for the deepest byte, 14 641 / 14 686 for the shallowest, at two `N`; answers correct, §4). But a fixed formula has a fixed depth, so this handles only `N < 256^d · 2⁶⁴` for a template constant `d`, that is, at most about `256^d` summands. SPEC §2 takes `last_seq ∈ ℕ`, so `ops(k)` is unbounded, and so is the carry `⌊N / 2⁶⁴⌋`. With an unbounded carry I found no construction without `div`/`mod`. So **F1(iii) is not refuted**. But the reason Δ-A1 is needed is the unbounded carry, not the 256⁸ enumeration. If the template may assume RocksDB's real 56-bit sequence numbers (`d = 7`), `mod` is not needed at all. This is evidence for the designer (C-6.3 U-19/U-22), labelled, and not tuned either way.

---

## 1. Reading of C6-A1 and method

1. **What is graded.** W1, W2 and W4 only (C6-A1's text). W3 is the sum of W1/W2. W5–W10, T-D, T-IO and T-H are not re-graded; §5 records how the lazy design touches them.
2. **Strict reading, as the original.** Worst case (μ = wc). χ = coop (as every C-5.6 and RK grade; χ = nc untested, L-96). Grades against `R_rocks` within a constant factor (FS-12.9), as SPEC §7 states ("the template must be within a constant factor, grade O(1)").
3. **G-2.** The template counts as built: heads, guards, witness shapes, programs and the cost rows are written in §2 [Prog]; the observers are encoded in L₆ (`Get.lean`, `RunFold.lean`, `MemTomb.lean`, `Encode.lean`) and run [Eval]. The write programs are at program level only, as in the original (RK RESULT §7 note (b)).
4. **"Not made worse"** is read at the level of the original verdict (C-6.3 F1(ii)): the original grades are met / missed / met, so the lazy template must have met / met / met. Absolute costs are compared as well (§3), but they do not decide the verdict.
5. **E₆ figures** are `#eval` of `costQU6` (E₆ = E₅ plus the `div`/`mod` row) on tiny instances. They show **shape** (what grows and what does not), not asymptotics; the asymptotic claim is the row reading [IA], as in X-ORD §1. Because `costQU6` decides satisfaction with the unguarded `evalD6` over the whole local domain, the whole `get` (five nested closures, 256 byte keys in the domain) could not be costed in the 10-minute limit; its cost is composed from the components by FS-12.7's conjunction and LET rows (§3) [IA].

---

## 2. The template `K_lazy` (program level)

Everything the original template `K_rocks` (RK RESULT §2) has for the F layer (WAL records, SSTs with fragmented range tombstones, blocks, MANIFEST, CURRENT, device queue), crash and recovery, snapshots, iterators and column families is kept unchanged unless stated. One column family is shown; every head carries the family id in the template (RK RESULT §1 item 4).

### 2.1 Heads (logical index; the physical layer is RocksDB's, as in `K_rocks`)

**Dropped from `K_rocks`:** `Cur(c, k, s, v, n)` (the materialised current value), `KSucc` (the live-key chain), `LDel` (the eager logical point deletions), and the materialised `mval` column of every entry. These are what made `delete_range` eager and `merge` read-modify-write.

**Kept / added** [Def]:
- **Runs:** `Run(r)`, `RunTop(r)` (newest run), `RunSucc(r, r′)` (newest first: mutable memtable, immutable memtables, L0 files by age, levels), `IsMem(r)`, `IsSst(r)`.
- **Point entries, per run** (`Get.lean`/`RunFold.lean` heads 80–89, 79): the run's internal entries in the order `(k asc, seq desc)`; a balanced search tree (fanout ≤ 3 in the encodings; a template constant in general) whose leaf `i` holds exactly entry `i` and owns the half-open code interval from just above entry `i − 1` to just above entry `i` (`Root(r, x)`, `Child`, `NLo`, `NHi`, `LeafE`); `ENext(c, c′)` (consecutive entries); `EKey`, `ESeq`; **`EOp(c, n)`** for a `Merge` operand with its decoded integer `n = dec(d)`; **`EPut(c, n)`** and `EVal(c, v)` for a `Put` with `n = dec(v)` and the stored bytes `v`. (`Del`/`SDel` entries carry neither.) For an SST run the tree is built once at flush or compaction; for the memtable it is maintained by the path witness of `K_rocks` (SQLite's split-cascade pattern).
- **Memtable range tombstones** (heads 100–103): `MTop(m, t)`, `MNext(t, t′)`, `MB(t, b)`, `ME(t, e)`, tombstone id = its seq; the chain is sorted by seq **descending** and ends in a sentinel tombstone of seq 0 covering every key (no entry has seq 0).
- **SST range tombstones** (heads 110–116): the run's fragments (non-overlapping, partitioning the key line, SPEC §2.2) as one tree: the fragments are key-interval nodes (`KLo`, `KHi`); under each fragment, its seqs, newest first, are leaves with seq intervals `[s_j, s_{j−1})` (`SLo`, `SHi`, `TLeaf`), plus a last leaf `[0, s_last)` for seq 0 = none. Built by flush and compaction (already witnessed steps in `K_rocks`: the sweep witness of RK RESULT §2.2 "Flush").
- **Constant tables:** `Byte(j, s)`, 256 rows, `s` the one-byte string `j`.

### 2.2 Write programs

- **`merge(c, k, d, wo)`** [Prog]. One WAL record (`Pend` append, or `WalBuf` under `mwf`), as `K_rocks`. Witness: the operand's eight bytes `(j₀ … j₇)` if `|d| = 8`. Guards, all O(1): `byteGuard(d, n_d)` (`d = s₀ ++ … ++ s₇` with `Byte(jᵢ, sᵢ)` and `n_d = Σ jᵢ·256ⁱ`; [MC] RK `Merge.byteGuard_iff`), or `len(d) ≠ 8 ∧ n_d = 0`. Updates: `LastSeq := s`; a memtable entry `(code(k, s), Merge)` with `EOp(code, n_d)`, `ESeq`, `EKey`; the memtable tree insert by path witness and the `ENext` splice with the predecessor named by that witness, O(log M). **No `Cur`, no read of any other entry of `k`, no carry guard.** Cost O(log M + cells(k, d)): **W1 met** [IA].
- **`put(c, k, v, wo)`** [Prog]: as `merge`, with `EPut(code, n_v)` (`n_v = dec(v)` under the same byte guard, or 0 for `|v| ≠ 8`) and `EVal(code, v)`. **`delete`, `single_delete`**: as `put` without the decode; `single_delete`'s undefined use keeps `K_rocks`'s per-key counter head `PutsSince` and demonic presentation (O(1)). **W1 met** [IA].
- **`delete_range(c, b, e, wo)`, lazy** [Prog]. Guard `b < e` (else `InvalidArgument`, state unchanged, SPEC §4.2). One WAL record, as `K_rocks`. Then, with `s := LastSeq + 1` and `t₀` the current head (`MTop(m, t₀)`, one probe): delete `MTop(m, t₀)`; insert `MTop(m, s)`, `MNext(s, t₀)`, `MB(s, b)`, `ME(s, e)`; `LastSeq := s`. No witness. Because sequence numbers are issued in increasing order, the new tombstone is the newest and the chain stays seq-sorted **without any search**. Cost **O(1 + cells(b, e))** ≤ O(log T_m + cells(b, e)): **W2 met** [IA]. A6-w: no witness. `wbits_H`: O(1 + cells) facts against `R_rocks`'s one skiplist insert.
- **`write` (batch)**: the sum (W3).
- **Flush and compaction** [Prog]: as `K_rocks`, except (i) they carry `EOp`/`EPut`/`EVal` instead of `mval`; (ii) collapsing a stripe's operands (SPEC §4.9) now needs arithmetic: the output entry is a single operand (or `Put`, if the stripe reaches a base) whose bytes are given by a witness and checked by `byteGuard` plus `K_rocks`'s carry guard generalised to a carry `q ≤ #operands` (`n + q·2⁶⁴ = Σ`), O(1) per collapsed group; (iii) the memtable's tombstone chain is turned into fragments with per-fragment seq leaves by the existing sweep witness. These rows are not graded here (§5).

### 2.3 The observer `get(c, k, x)`

The program text is `Get.getQ` (encoded in L₆) [Def]; in words:

```
[SUM := Σ_{r,c,n}[n : Run(r) ∧ EOp(c,n) ∧ probed(r) ∧ inRun(r,c)]]
[CNT := Σ_{r,c,n}[1 : …same…]]
[NB  := Σ_{r,c,n}[n : Run(r) ∧ EPut(c,n) ∧ probed(r) ∧ inRun(r,c)]]
[PB  := Σ_{r,c,n}[1 : …same…]]
[Y := CAT_{i,s; key i}[s : (0 < CNT ∧ ⋁_{j<8} (i = j ∧ Byte(((NB + SUM) mod 2⁶⁴ div 256ʲ) mod 256, s)))
                         ∨ (CNT = 0 ∧ i = 0 ∧ ∃r c n. Run(r) ∧ EVal(c,s) ∧ EPut(c,n) ∧ probed(r) ∧ inRun(r,c))]]
0 < CNT + PB.        output (Y)
```

with `p` = `last_seq` for the current state or the snapshot's seq, `tgt = code(k, p)`, and:
- `tomb(r, ts)`: the newest tombstone of run `r` covering `k` with seq ≤ `p` (0 if none). **Memtable:** walk the chain from `MTop` while the current tombstone does **not** cover `(k, p)`; the stop is in the edge (row (TC)(ii)); the answer is the first that does (the sentinel at worst). **SST:** descend the fragment tree to the fragment holding `k`, then to the seq leaf whose interval holds `p`.
- `start(r, ts, c₀)`: descend run `r`'s tree from its root to the leaf whose interval holds `tgt` (row (TC)(ii), ground start); its entry `c₀` is the least code ≥ `tgt`, i.e. the newest entry with seq ≤ `p`; require `EKey(c₀, k)` and `ESeq(c₀) > ts`.
- `inRun(r, c)`: `∃ts. tomb(r, ts) ∧ ∃c₀. start(r, ts, c₀) ∧ (c = c₀ ∨ TC[ENext(x,y) ∧ EOp(x,·) ∧ EKey(y,k) ∧ ESeq(y) > ts](c₀, c))`: from the start, continue while the current entry is an operand and the next is of key `k` above the tombstone (stop in the edge).
- `hasBase(r)`: `∃ts. tomb(r, ts) ∧ (0 < ts ∨ ∃c. inRun_ts(r, c) ∧ ¬EOp(c, ·))`.
- `probed(r)`: `r` is `RunTop`, or reached from it by `TC[RunSucc(x, y) ∧ ¬hasBase(x)]`. This is SPEC §4.8's stopping rule: the probe stops at the first run that yields a base or a covering tombstone.

The output is `enc((NB + SUM) mod 2⁶⁴)` if at least one operand lies above the base, the stored `Put` value if none does, and nothing (⊥) if there is neither. That this equals SPEC §3.1's read function is [MC] in general: `Fold.walk_eq_lazy` (read = "base as stored, or `enc(dec base + Σ dec operands)`"), `Fold.walk_runs` (over runs, the operands and base are those of the probed prefix), `Fold.digits_eq_enc` and `Fold.term_digit` (the eight `div`/`mod` digit terms read through `Byte` give `PutFixed64`'s little-endian bytes). Two links are [IA]: that each run's walk from `start` above `ts` lists exactly that run's operands above its base (by the code order and the leaf intervals), and that the decoded integers stored at write time are `dec` of the stored bytes (by `byteGuard_iff`).

**No witness, no state:** `get` is an observer (L-105 respected); every value quantified is a stored value (codes, seqs, decoded integers, byte keys, byte strings) and every computed value (`tgt`, the sum, the digits) appears only inside terms and comparisons (Δ9). The let variables are distinct from every binder (𝓛0) and no TC starts at a let variable (C-5.6 issue 34).

---

## 3. Grades

### 3.1 W1 and W2

As §2.2. **W1 met** (unchanged grade; the eager template's `Cur` read and `KSucc` maintenance are gone, the byte witness and the memtable path witness remain). **W2 met** (was missed): O(1 + cells(b, e)) per `delete_range`, worst case, uniform in `T_m` and in the number of live keys covered. Both [Prog/IA]; the write programs are not encoded, as in the original.

Note on X-ORD: its memtable design re-fragmented at each `delete_range` (Θ(j) writes for `j` covered fragments) and was met only pointwise in the memtable budget `MB` (X-ORD §2.3, [Unres]). The seq-sorted chain avoids that: the memtable is never fragmented by a write, only read by a walk, so W2 here is **uniform** in `T_m` (G-5).

### 3.2 W4

Cost of `get`, by FS-12.7's rows [IA], with the component figures [Eval]:

| Component | Row | Cost | [Eval] figures (E₆) |
|---|---|---|---|
| memtable `tomb` | (TC)(ii), ground start, stop in the edge | O(1 + tombstones passed) ≤ O(T_m) | `MemTomb.lean`: 54 / 120 / 186 with 0 / 2 / 4 non-covering newer tombstones before the covering one (+33 per tombstone passed, linear); 54 / 54 / 54 when 1 / 3 / 5 tombstones all cover `k` (stops at the head). Naive `¬∃`-newest: 158 / 236 / 287 and **158 / 452 / 863** (super-linear when many cover `k`) |
| SST `tomb` | (TC)(ii) descent | O(log F_run + log seqs) | X-ORD `C5Get.lean` [Eval, as reported]: 72 / 83 / 109, and 109 again with more tombstones at fixed depth (that file walks the seq chain; here the seqs are leaves of the same tree, the `startQ` pattern) |
| `start` per run | (TC)(ii) descent | O(depth · fanout) = O(log n_run) | `RunFold.lean`: **204 / 329 / 343** on runs with 5 / 9 / 12 entries (0 / 4 / 7 versions of `k` newer than `p`), trees of 2 / 3 / 3 inner levels: the jump is the added level; +14 at fixed depth, not analysed [Unres] (fanout ≤ 3 varies per node). (An earlier build with unbounded root fanout grew 204 / 230 / 284, an artifact of the instance, fixed by the balanced builder.) Answers `56, 54, 54, 56` = the expected start codes |
| operand walk + sums per run | (TC)(ii) walk; LET-Σ | O(1 + operands of `k` above the base in this run) | `RunFoldB`/`RunFold.lean`: **115 / 181 / 313** for 1 / 2 / 4 operands (+66 per operand, linear: the `ops(k)` term); **181 / 181 / 181** with 0 / 4 / 7 newer versions (flat: newer versions are not walked). Answers `(SUM, CNT, NB)` = `(3,2,10)`, `(10,4,10)`, `(7,2,0)` as expected |
| encode | `div`/`mod` row; LET-CAT row (Fix 55) | O(1): eight digit terms, eight `Byte` probes, an 8-piece CAT | `Encode.lean`: **246 / 249 / 255** for 1 / 2 / 4 operands (constant encode, +3 per summand); answers `enc 6` (7 + 2⁶⁴ − 1), `enc 10`, `enc 1`, `0x0102030405060708` → `[8,7,6,5,4,3,2,1]` |
| run chain | (TC)(ii) over `RunSucc`; edge = `hasBase` | Σ over probed runs of `tomb + start + walk` | composed [IA] |

**Composition** [IA]. Each LET-Σ body costs `E(probed(r)) + Σ_{probed r} E(inRun(r, c))` (conjunction row; the cost order puts `probed ∧ inRun` first, the evaluation order in `Get.lean` puts the guards first, equivalent by commutativity). `E(probed)` = Σ over probed runs of `E(hasBase)` = Σ (`tomb` + `start` + walk). So each let costs O(T_m + Σ_probed (log n_run + log F_run) + ops(k)); four lets, the CAT's second disjunct (charged only when `CNT = 0`, by the conjunction row) and the output add a constant factor. Total: **O(T_m + Σ_{probed runs} (log n_run + log F_run) + ops(k))**, inside SPEC W4's `O(T_m log T_m + Σ_probed (log n_run + log F_run) + ops(k))`, current state and every snapshot alike. Versions of `k` newer than the snapshot are skipped by the descent and never walked ([Eval]: `foldQ` flat at 181 with 0 / 4 / 7 newer versions; `startQ` grows only with tree depth), as W4's "in particular" requires.

Two readings, stated so that they can be checked:
- **SST seq search.** The SST tombstone descent is O(log F_run + log(seqs in the fragment)). SPEC W4 writes only `log F_run`; `R_rocks` (SPEC §7: fragments "searched by binary search") also searches the fragment's seq list. Graded against `R_rocks` within a constant factor (FS-12.9), as SPEC §7 says, this is met. On a literal reading of the W4 formula with a fragment holding many seqs, `R_rocks` itself would exceed it.
- **L0 files not containing `k`.** The run chain visits every L0 file and tests its key range (O(1) each) before descending; SPEC §4.8 does not count such files as probed. `R_rocks` also checks each L0 file's range. The original template had the same pattern (RK RESULT §2.2) and was graded met; I grade the same way.

**W4 grade: met**, current and snapshot. Not worse than the original's "met" (current) and "met at program level" (snapshot). The snapshot path is now part of one encoded L₆ query. Its answers are checked over two runs, with tombstones in both the memtable and the SST (`Get.lean`; for `getNumQ`, §6). That is more than the original's one-run [Eval].

### 3.3 Absolute costs compared with the original

| | Original (eager, C-5.6) | Lazy (C-6) |
|---|---|---|
| `merge` | O(log M) incl. a `Cur` read and a carry guard | O(log M), no read |
| `delete_range` | Θ(1 + live keys in range) | O(1 + cells) |
| `get`, current | O(1) (`Cur` probe) | O(T_m + Σ_probed (log n_run + log F_run) + ops(k)) |
| `get`, snapshot | O(Σ_probed log n_run) (values materialised in `mval`) | same + O(T_m + Σ log F_run + ops(k)) |

The current-state `get` is the one row that gets more expensive in absolute terms; it stays inside W4.

---

## 4. Side finding: the encode on frozen C-5.6 (no `div`/`mod`)

**Construction** (`EncodeC5.lean`, frozen L₅/E₅, no C-6 symbol) [Def]. Head `ByteK(x)` (the 256 keys) and `Byte(x, s)`. Write `N = q·2⁶⁴ + Σ_{i<8} b_i·256ⁱ`. Byte `j` is the bottom of a chain of nested existentials: `∃q. ByteK(q) ∧ q·2⁶⁴ ≤ N < (q+1)·2⁶⁴ ∧ ∃b₇. ByteK(b₇) ∧ acc + b₇·256⁷ ≤ N < acc + (b₇+1)·256⁷ ∧ … ∃b_j. … ∧ Byte(b_j, s)`, where `acc` is the term built from the levels above. Each level is guarded by `ByteK` (256 rows), and its comparison holds for exactly one row. So the conjunction row charges the inner levels only once [IA, from FS-12.7]. The full encode is the 8-way disjunction under one LET-CAT, as `Encode.lean`.

**Figures** [Eval] (`costU5` of the chain as a sentence; answers by `evalQIx`):

| | `N₁ = 7 + (2⁶⁴ − 1)` | `N₂ = 3·2⁶⁴ + 0x0102030405060708` |
|---|---|---|
| byte 0 (9 levels) | 162 266 | 163 618 |
| byte 7 (2 levels) | 14 641 | 14 686 |
| answers | byte 0 `[6]`, byte 7 `[0]` | bytes 0…7 = `[8]`, `[7]`, …, `[1]` (all eight) |

Diagnostic runs at `N = 5`, not kept in the file: 12 578 / 22 329 / 34 645 / 49 526 for 2 / 3 / 4 / 5 levels. Each level costs about 256 × (the cost of its comparison terms), and the terms grow with depth. The cost is fixed by the depth and essentially independent of `N`: the small differences are the `cells` of larger integers. The whole encode is the sum over the eight bytes, about 6·10⁵ E₅ [IA, from the figures], a constant against C-6's 246 to 255 (`Encode.lean`). Under FS-12.9 both are O(1).

**What this does and does not show.**
1. The "256⁸" reason given for Δ-A1 (RK RESULT §2.2; C-6.2 Δ-A1, weaker-alternative column) is wrong for nested, guarded existentials. [Eval on two `N`; IA for the row reading.]
2. A fixed formula has fixed depth, so the chain covers `N < 256^{d}·2⁶⁴` with `d` carry levels. One carry level, as encoded, means at most 255 summands; `d = 7` covers RocksDB's real 56-bit sequence space [IA; SPEC does not fix a width]. SPEC §2 says `last_seq ∈ ℕ`, so `ops(k)` and the carry are unbounded. For an unbounded carry I found no `mod`-free construction. Storing digits or ordinals at write time does not help: `merge` may not read, and the carry depends on all operands. **F1(iii) is therefore not refuted.** What `mod` buys is reducing an *unbounded* sum mod 2⁶⁴, not the byte split.
3. This bears on the provisional/ledger status of Δ-A1 (C-6.3 §0.3), not on C6-A1's wording. I report it; the decision is the designer's.

---

## 5. What is not shown, and side effects outside C6-A1

1. **Write programs are not encoded** (program level, as in the original). W1 and W2 are [Prog/IA].
2. **The whole `get` is not costed by E₆**: it is composed from component figures by the rows [IA] (§1 item 5). The full `getQ` (with `Byte`) was not evaluated either. Its answers are `getNumQ`'s plus `Encode.lean`'s step [IA] (§6).
3. **Not re-graded: W3, W5–W10, T-D, T-IO, T-H.** Expected side effects [IA, not graded]. **W5** (iterators) now pays for the operand fold at each step, as `get` does. **W6/W7** (flush/compaction) must collapse operand stripes with an arithmetic carry witness. W7's per-fragment seq lists can be quadratic in size, unchanged from the original. **Crash/recovery** replays the lazy `delete_range` as one splice. The original's note that "a lazy design moves the miss to W1" (RK RESULT §2.2) does not hold for this template: `merge` no longer reads, so nothing moves to W1. What moves is the fold, into `get`, which W4 allows.
4. **χ = nc untested** (L-96). **μ = wc** only.
5. **Two readings** stated in §3.2: the SST seq search against `log F_run`, and the L0 files not containing `k`. Both are graded as the original grades them.
6. **Regression-like evidence.** The design follows C-6.3's own sketch of the lazy construction. A grade by a validator who had not read that sketch would be stronger evidence.
7. **The X-ORD memtable [Unres] point** (met only pointwise in `MB`) does not arise: the seq-sorted chain needs no re-fragmentation on write.

---

## 6. Lean files

All files are under `formal/lean/Quintessence/Experiments/C6A1/`. Each was checked standalone with `scripts/leancheck.ps1`'s watchdog (a copy that prints more lines), one file per run, under the lock. Every run had errors = 0, and none was killed by the 20 GB cap. There is no `sorry`, `admit`, added axiom or `native_decide`. Times are wall-clock for the whole file.

| File | Imports | What | Status | Peak / time |
|---|---|---|---|---|
| `Fold.lean` | `C6.Values6` | read function = lazy fold (`walk_eq_lazy`), over runs = probed prefix (`walk_runs`), digits = `PutFixed64` (`digits_eq_enc`, `term_digit`) | **[MC] general**; axioms `propext, Classical.choice, Quot.sound` (`term_digit`: `propext, Quot.sound`) | 281 MB / 17 s |
| `Encode.lean` | `C6.Cost6`, `C6.EvalIx6` | `div`/`mod` encode under LET-CAT over the 256-row `Byte` head | [Eval]: answers incl. wrap; E₆ 246 / 249 / 255 | 359 MB / 47 s |
| `MemTomb.lean` | same | memtable tombstone chain walk vs naive `¬∃`-newest | [Eval]: 54 / 120 / 186; 54 / 54 / 54; naive 158 / 236 / 287, 158 / 452 / 863 | 259 MB / 2 s |
| `MemTombK.lean` | same | kernel checks of `MemTomb` on `Wn 0`, `Wn 1` (answers) and `Wn 0`, `Wn 2`, `Cn 2` (costs 54, 120, 54) | **[MC-bounded]** (`decide +kernel`); axioms `propext, Classical.choice, Quot.sound` | 735 MB / 10 s |
| `RunFold.lean` | same | one run: start descent, operand fold; answers; `startQ` on `Newer 0, 4, 7`; `foldQ` on `Ops 1, 2, 4` | [Eval] | 307 MB / 555 s |
| `RunFoldB.lean` | same | same definitions; `foldQ` on `Newer 0, 4, 7` (split from `RunFold` for time) | [Eval]: 181 / 181 / 181 | 306 MB / 255 s |
| `Get.lean` | same | the whole `get` over two runs (`getQ`); answers of `getNumQ` on 10 calls | [Eval]: all 10 match | 313 MB / 601 s |
| `EncodeC5.lean` | `C5.Cost5`, `C5.EvalIx` | §4: `mod`-free encode on frozen C-5 | [Eval] | 290 MB / 503 s |

**Stopped by me (time, not memory; none killed by the cap):**
- `Encode.lean` v1 (an 8-row `Pow` head under `∃w`): 650 s, peak 358 MB. Replaced by the unrolled positions.
- `RunFold.lean` with both `foldQ` instance sets: 616 s, peak 310 MB, no output. Split into `RunFold` and `RunFoldB`.
- `EncodeC5.lean` with `costQU5` of the queries and `encQ` answers: 611 s and 610 s, peaks 294 and 295 MB, no output. Replaced by `costU5` of the sentence form and per-byte answers. `encQ` is defined but not evaluated.
- `Get.lean` evaluating `getQ` itself: 647 s (nine `#eval`s) and 621 s (one `#eval`), peaks 313 and 312 MB, no output. The cause is `evalQIx6`: it scans the whole sort domain at each guarded quantifier and closure memo table, and the `Byte` head puts 256 extra integers in that domain. The answers are therefore for `getNumQ`. `Get.lean`'s ten answers [Eval]: `(7,1,0,0,"")`, none, `(3,2,10,1,"")`, `(1,1,10,1,"")`, `(0,0,10,1,enc 10)`, `(1,1,0,1,"")`, `(0,0,0,1,"zz")`, `(2⁶⁴−1,1,7,1,"")`, `(4,1,0,0,"")`, `(0,0,9,1,enc 9)`. Each matches the expected value, so `get` gives enc 7, none, enc 13, enc 11, enc 10, enc 1, "zz", enc 6, enc 4, enc 9.
