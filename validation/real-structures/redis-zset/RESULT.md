# Real-structure test R-3 (Redis sorted sets, expiry, persistence): result on frozen C-5.6 v1

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1`. SHA-256 of the committed blob is `31b3bc1d…cad72a`, equal to `validation/commitments.md` (re-hashed for this result). FS-12, FS-13, FS-14 and FS-16 are taken from frozen C-4.12 FS¹¹, unchanged by C-5.6 |
| Specification graded against | `validation/real-structures/redis-zset/SPEC.md`, committed in `d53a14d`, SHA-256 of the committed blob `965f2246…ccf1`. Predictions: `PREDICTION.md`, same commit, SHA-256 `2856fa0c…3167`. Neither file was edited after the commit. Errors found in them are recorded in §10 |
| Template | `K_redis(pm, δ)`, one per parameter tuple (G-5). τ = frozen, κ = opaque, ν = strict, χ = coop, μ = wc. Redis's memory, files, OS buffers and clock are **S-level state**. `crash(app)`, `crash(power, sel)`, `restart`, `tick`, `reclaim` and the AOF/RDB steps are S-level environment operations with flat arguments. Each Redis command is one invocation. Written at program level in §2. Five observers are also encoded in L₅ and run on the C-5 machine (`Run.lean`, `RunRange.lean`) |
| Lean | Four new files under `formal/lean/Quintessence/Validation/Real/Redis/`, each checked alone under the `.leanlock` lock with a copy of `scripts/leancheck.ps1` that prints full error text (same watchdog, same `lake env lean -j2` call). **`Cmd.lean`** (S-level command model): errors 0, peak 1 661 MB, 26 s; axioms at most `propext`, `Classical.choice`, `Quot.sound`. **`Persist.lean`** (S-level persistence and crash model): errors 0, peak 5 940 MB, 258 s; axioms at most `propext`, `Classical.choice`, `Quot.sound`. An earlier version with smaller bounds passed at 1 569 MB, 58 s. **`Run.lean`** (`zrank`, `ttl`, `zscore` in L₅ on the C-5 machine): errors 0, peak 307 MB, 176 s; one kernel theorem `zscore_kernel`, axioms `[propext, Classical.choice, Quot.sound]`; the rest `#eval`. **`RunRange.lean`** (`zrange` by index in L₅): errors 0, peak 298 MB, 496 s, `#eval` only. **Stopped by me (time, not memory):** two earlier versions of the single `Run.lean` (all queries in one file) after about 10 and 12 minutes with peaks under 400 MB; their summands had four binders and the TC edges put `∃` before the guarding atom, which the C-5 evaluator runs as nested domain scans. The binders were moved into `∃`s, the edges reordered, and the file split; the queries are logically the same [IA]. A first version failed to elaborate (Nat/Int coercions) and was fixed **Nothing was killed by the watchdog.** No `sorry`, `admit`, added axiom or `native_decide`; no `lake build` |
| **Outcome** | **Accommodated (informal)**, with one stated exception. Every obligation of SPEC §8 is met or marked. The S-level crash obligations are **machine-checked on bounded instances**, exhaustively over every crash point, both crash kinds and every fate of every pending operation, for `NONE`, `RDB`, AOF `always`/`everysec`/`no` and RDB + AOF, with rewrites and snapshots inside the enumeration; the counterexamples 7(a)–(d) and 9(a)–(d) are machine-checked traces (7(d) for every delay). The ZADD option table (900 cases), the order lemmas (63 sets) and every reply of SPEC §11 part A are machine-checked; `reclaim` invisibility and the `ttl` split identity are proved in general. **The predicted positional cost question came out as predicted**: with template-maintained subtree counts, sibling offsets and a per-key position head, `zrank` is one LET-Σ along the ancestor path and `zrange` by index is a rank descent plus a successor walk, both **observers without witnesses**. On the C-5 machine [Eval], `zrank`'s E₅ cost is **48, 48, 60** on trees of 4, 6 (both depth 2) and 8 (depth 3) elements, while the naive count grows **68, 90, 112**; `zrange(1, 2)` costs **127, 127, 182** on the same trees and 212 for 4 results on the 8-element tree; `ttl` costs **110** with 0 or 6 other keys. Without a position head the rank walk stops early (2 of 6 answers), because computed ranks are not in `D` (Δ9). **Exception:** SPEC's own strengthening of BYLEX on mixed-score sets (§10.3(3)), combined with LIMIT, asks for an order statistic over a two-dimensional range that no built structure answers (Θ(N)); this is recorded as a SPEC defect (§10 item 1). A grader who holds that row against the foundation would grade the case **Accommodated at unacceptable cost** (G-7). **Why not machine-checked:** (i) A0–A6 of `K_redis` are informal, as in every C-5.6 case so far; (ii) the write programs (B-tree maintenance with counts, offsets, separators and `Pos`; garbage freeing; file heads) are at program level only; (iii) the S-level models are separate from the template; (iv) E₅ figures are `#eval` on tiny trees; (v) the crash checks are bounded |

**Isolation and status.** The sealed repository was not read, listed or hashed. The only files created are this file and the four Lean files. Nothing was committed or pushed, and no existing file was changed. `rocksdb/` and the RocksDB Lean folder were not touched. Redis is public and in the model's prior knowledge, and the SPEC's author knew C-5.6's weak spots before writing it (PREDICTION header). PREDICTION §4 also named the constructions this result builds, so the cost predictions are partly self-fulfilling. This result is **regression-like evidence only**, not independent validation (F-028 §8 item 4; PROTOCOL Stage E).

**Labels.** [MC] kernel-checked Lean (`decide +kernel` or a proof), in general where so stated; [MC-bounded] kernel-checked exhaustively on a stated finite instance; [Eval] computed by Lean's `#eval`, not a proof; [Prog] written at program level in this file, not encoded or run; [IA] informal argument; [Doc] Redis documentation, re-checked live on 2026-12-18 (§11); [Known, UNVERIFIED] from memory of Redis's source, not checked.

---

## 1. Subject and interpretation choices

The subject is SPEC.md as committed: layers M/T/F/V, the views `view`, `ttl_view`, `durable_view`, `app_view`, the §4 commands, the §5 failure model, the §6 invariants, the §7 costs, the §8 obligations and the §11 example run.

1. **Redis's crash is S-level**, as PREDICTION §2 item 2 expected. FS-16 D2/D3 never lose an acknowledged C-5.6 commit, so they cannot state `NONE`, `RDB`, `everysec` or `no`. FS-16's crash is not used (§9).
2. **Persistence work is environment-driven** (G-4; SPEC's denotation is state-based). `aof_write`, `aof_fsync`, each BGSAVE step and each rewrite step is one environment invocation, so a crash can fall between any two.
3. **Keys and members are `Str`; scores are `(tag, z)`** with `tag ∈ {−1, 0, 1}` for `−∞`, finite, `+∞` (SPEC §10.1 integers). Β₅'s `<` on `Str` is bytewise with a proper prefix smaller (C-5.6 Δ8), which is SPEC's `<_b`. No entities (`ents = ∅`).
4. **Order and positions are template-maintained** (§2.1): a per-key B-tree of fixed fanout `c` over `≺`, with **subtree counts**, **sibling offsets** and a per-key **position head** `Pos(k, i)`. PREDICTION §4 named the counts and `Pos`. The offsets `Off`, which turn the rank sum into one LET-Σ over the ancestor path, were not predicted.
5. **Split time** (PREDICTION P2) was built: `Now(t, t₁, t₀)` and `Exp(k, e, e₁, e₀)`, with `t = 1000·t₁ + t₀`.
6. **(Not predicted) Key instances.** All per-key structure heads are keyed by a key-instance id `ι` (`KI(k, ι)`), so that `set` over a sorted set and lazy expiry inside a write can drop the old instance in O(1) logical work (§2.2, §4 item 7).

## 2. Template `K_redis` (program level) and Lean

### 2.1 Heads [Prog]

Hash-indexed on every listed key prefix (R-COST). `ι` is a minted key-instance id (an `Int` from a counter `NextI(n)`).

| Head | Meaning |
|---|---|
| `Up(b)`, `Mode(pm)`, `Now(t, t₁, t₀)` | process state; clock in split form, `0 ≤ t₀ < 1000` |
| `KI(k, ι)`, `Ty(k, ty)`, `SV(k, v)` | key → current instance; type `"zset"`/`"string"`; string value |
| `Exp(k, e, e₁, e₀)` | absolute expiry, split; absent for a persistent key |
| `Card(ι, n)` | cardinality |
| `Z(ι, m, tag, z)` | member → score |
| `Root(ι, x)`, `Child(ι, p, c)`, `Off(ι, p, c, o)`, `Cnt(ι, x, n)` | B-tree over `≺`, fanout between `c/2` and `c`; `Off` = elements under the earlier siblings of `c`; `Cnt` = elements under `x` |
| `In(ι, m, x)`, `LOff(ι, m, o)` | leaf of `m`; elements before `m` in its leaf |
| `Sep(ι, x, tag, z, m)` | the `≺`-largest element under `x` (score/lex descent, as SQLite's `LeafB`) |
| `Succ(ι, m, m′)`, `First(ι, m)`, `Last(ι, m)` | `≺`-successor chain and its ends |
| `Pos(ι, i)` for `0 ≤ i < card` | puts every rank into the local domain `D` (Δ9) |
| `LSep`, `LSucc`, `LChild`, `LIn` (lex tree) | a second B-tree over member bytes alone, for BYLEX on mixed-score sets (§4 item 6) |
| `Buf(i, r)`, `Ack(i, t)`, `Rec(i, r)` | records not yet written; acknowledgement times; record contents (flat tuples, §2.5 of SPEC) |
| `AF(f, j, r)`, `AFP(f, j, r)`, `ManB(b)`, `ManI(pos, f)`, `ManT…`, `Base(b, …)`, `Rdb(…)`, `RdbTmp(…)`, `Snap(…)`, `RwSnap(…)` | durable and OS-pending contents of incremental files (record-per-fact), manifest, base, RDB and temporaries as relations of keys/members/scores, never one serialised blob (criterion 7) |

### 2.2 Programs and observers (L₅; guards in `¬∃` form) [Prog]

- **Command frame.** Every write: guard `Up(true)` else tag `Down`; lazy expiry for each named key `k` with `KI(k, ι) ∧ Exp(k, e, …) ∧ Now(t, …) ∧ e < t`: delete `KI(k, ι)`, `Ty`, `Exp`, `SV`, append `DEL k` to `Buf`, push `ι` on a garbage list `Garb(ι)`; then the command's guards in SPEC order (`Syntax`, `WrongType`, `NaN`), each failure a distinct error with no effect. Each invocation also frees up to `g₀` facts of one garbage instance (constant work). Records are appended to `Buf` with the next index and acknowledged (`Ack(i, t)`) unless `Mode(always)`, where the command's last step writes and fsyncs (one write, one fsync, SPEC §4.4).
- **`zadd` / `zincrby` (per pair).** Probe `Z(ι, m, …)` (hash). The option logic is the Lean table `Cmd.zadd_table` (§3), as guards over `(tag, z)` with `⊕` by cases on tags (opposite infinities: `NaN`). **Insert** of `(s, m)`: the witness names the target leaf `x` and the new layout of the `O(d)` nodes touched (splits), each checked by guards: the leaf is reached from `Root` by a key-constrained TC descent over `Sep` (row (TC)(ii)); `Sep(x′) ⪰ (s, m)` and the previous sibling's `Sep ≺ (s, m)`. Updates: `Cnt(y) := n + 1` for every ancestor `y` (a TC with ground start lists them; `n + 1` is a computed term written into a new fact, never quantified: Δ9), `Off(p, c′) := o + 1` for the later siblings `c′` of each ancestor (≤ `c` per level), `LOff` of the later members of the leaf (≤ `c`), `Succ`/`First`/`Last` splice, `Sep` of the ancestors whose maximum changes, `Pos(ι, card)` added, `Card` incremented. Same for the lex tree. **Update** of a score = remove + insert. **Remove** symmetric, with merges named by the witness, `Pos(ι, card − 1)` removed.
- **`zrem`, `zpopmin/max`, `zremrangebyscore/rank`.** Per element as remove. `zpop` starts at `First`/`Last`; `zremrangebyscore` descends to the first element (SQLite pattern) and follows `Succ`; `zremrangebyrank` takes the start element as a **witness** (it is an operation) and checks its rank by the `zrank` LET-Σ below. Emptying a set deletes `KI`, `Ty`, `Exp`, `Card`.
- **Expiry.** `tick(t)` takes `t₁` as a witness, guard `1000·t₁ ≤ t < 1000·t₁ + 1000` (`Cmd.quot_guard`), `t₀ := t − 1000·t₁`; under `everysec` the guard `¬∃ i, t′. Ack(i, t′) ∧ t′ ≤ t − δ ∧ ¬durable(i)` (A-ES, `FsyncDue`). `expire(k, s)`: `e₁ := t₁ + s`, `e₀ := t₀`, no witness (`Cmd.expire_split`). `pexpire`, `pexpireat`: `e₁` witnessed as in `tick`. The NX/XX/GT/LT table is `Cmd.expire_table`. Non-positive timeouts and past `at` delete the key. The record holds the absolute `e`.
- **`del`**: per live key, physical deletion of the instance's facts, O(M) (Redis: DEL O(M) for a sorted set, §11). **`set`**: `KI` dropped (old instance to `Garb`), `Ty := "string"`, `SV`, `Exp` deleted. **`persist`**: delete `Exp`.
- **Persistence steps.** `aof_write`: move `Buf` facts to `AFP(cur, …)`; `aof_fsync`: `AFP → AF`; `bgsave_*`, `rw_*` as SPEC §5.1, each one invocation, the image copied fact by fact (no bound is required for them, SPEC §7). `rw_start` first writes `Buf` to the old file and fsyncs it (A-MAN, §10 item 3). `crash(power, sel)`: `sel` a flat set of (file, landed-prefix, torn?) choices (R-ARG). `restart`: rebuild from base + records (witnessed tree layout, O(state)); no bound required.
- **Observers** (all with `Up` and `WRONGTYPE` tags as output values; liveness `Now(t) ∧ (¬∃ Exp ∨ t ≤ e)` conjoined):
  - `zscore`, `zcard`, `exists`, `type`, `pttl` (output `e − t`): hash probes.
  - **`ttl`**: `ttlQ` in `Run.lean`: output term `e₁ − t₁ + δ`, `δ ∈ {−1, 0, 1}` chosen by comparing `e₀ − t₀ + 500` with 0 and 1000; `−1`/`−2` cases as constants. `Cmd.ttl_split` proves `e₁ − t₁ + δ = ⌊(e − t + 500)/1000⌋` [MC, general].
  - **`zrank`**: `zrankTree` in `Run.lean`: `let y₁ := Σ_{x,c,p,o}[o : In(ι,m,x) ∧ (c = x ∨ TC_up(x, c)) ∧ Off(ι,p,c,o)]` (the ancestor path by a TC with ground start, row (TC)(ii)), `let y₂ := Σ_o[o : LOff(ι,m,o)]`, output `y₁ + y₂`. `zrevrank` = `card − 1 − zrank`.
  - **`zcount(lo, hi)`**: `rank(first element ≥ lo) − rank(first element > hi)` by two score descents (Sep) and two `zrank` sums, output term a difference of let values.
  - **`zrange` INDEX** (`zrangeIdx` in `RunRange.lean`): `norm` is integer arithmetic on the arguments and `Card` (`Cmd.norm_ok`); then a TC **descent by rank** over pairs `(node, base)` from `(root, 0)`, edge `Child(x, y) ∧ Off(x, y, o) ∧ b_y = b_x + o ∧ b_y ≤ a′ < b_y + Cnt(y)`, to the leaf holding rank `a′`, the member at leaf offset `a′ − b`, then a TC along `Succ` over pairs `(member, rank)` up to `b′`. REV: the same with `a′ := card − 1 − b′`, `b′ := card − 1 − a′`, the output rank reversed by an output term.
  - **`zrange` SCORE/LEX** (no LIMIT): descent over `Sep` to the first match, TC along `Succ` with the upper bound in the edge (SQLite pattern), REV along a predecessor reading of `Succ` (row (iii)). **With `LIMIT o c`**: rank `r₀` of the first match (LET-Σ), then descent by rank to `r₀ + o` and walk to `min(r₀ + o + c − 1, last match)`; every rank is in `D` because of `Pos`. Outputs carry the rank (or `(tag, z, m)`) so the client reads the order.
  - **BYLEX on a mixed-score set** (SPEC §10.3(3)): descent and walk on the lex tree, output `(tag, z, m)` per element so that the order `≺` is readable from the values. **With `LIMIT`**: not built in O(log N + o + M) (§4 item 6).
  - `durable_view`, `app_view`: model observers over the file heads, by replay; not cost-bounded.

### 2.3 Lean files

| File | What it checks | Status |
|---|---|---|
| `Cmd.lean` | Standalone S-level model of SPEC §2–§4 (memory, clock, records). `partA_writes`, `partA_observers`, `partA_expiry`: every reply of SPEC §11 part A; `partA_replay`: replaying part A's records from `∅` gives the database after step 10, failed commands write none; `zadd_table`: 900 cases (cond × cmp × ch × incr × 5 member states × 5 operands incl. `±∞`/`NaN`), against a hand-written table, including kept expiry and records; `order_lemmas`: all 63 sets over members `a`, `ab`, `b` (a proper-prefix pair) and scores `{−∞, 0, +∞}`: I9 order, `zrank + zrevrank = card − 1`, `zrange(r, r)` = rank `r`, `zcount = |BYSCORE|`, REV is reversal, LIMIT ∘ REV; `norm_ok`: `norm` against an independent filter for `a, b ∈ [−6, 6]`, `n ∈ [0, 4]`; `lifecycle`; `expire_table` (5 options × 4 timeouts × 3 values); `view_reclaimK`, `lv_reclaimK`, `view_reclaim1`, `reclaimK_now_up` (I4 in general); `ttl_split`, `quot_guard`, `expire_split` (in general); `partB_absolute`; `cex_relative_expiry` (9(c)); `cex_clock_regression` (9(d)) | [MC-bounded] / [MC] as stated; errors 0, 1 661 MB, 26 s |
| `Persist.lean` | Standalone S-level model of SPEC §2.4–§2.6, §5. Records abstracted to indices (`M_j = [1..j]`). `explore` checks, at every state of every schedule up to length `k` from the empty state, `crash(app)` and `crash(power, sel)` for **every** fate vector (each AOF file's pending appends land as any prefix, optionally followed by one torn record; each pending whole-file write lost / lands / torn), then `restart`, against SPEC §5.4's row for the mode; and, during a rewrite whose temporary manifest is persisted, `replay(man_tmp) = replay(man)` for durable and app contents. `none_all` (k = 4), `rdb_all` (7), `always_all` (7, rewrites included), `everysec_all` (5, with rewrites), `everysec_norw` (6), `no_all` (6), `both_all` (RDB + AOF everysec, 5); `explore_teeth`: the same checker **fails** without A-MAN (`aof everysec`, schedule length 6) and without A-RDB (`rdb`, length 7). Traces: `cex_everysec` (7a), `cex_rdb` (7b, both crash kinds), `cex_none` (7c), `cex_no` (7d, **for every** `B`: record 1 acknowledged at time 0 is lost after `B` ticks; uses `tickN_no` by induction), `cex_no_ardb` (9a), `cex_no_aman` (9b), `torn_tail` (10), `partB_rewrite`, `partC_torn_tmp`; `always_counts` (one write and one fsync per command, in general) | [MC-bounded] / [MC] as stated; errors 0, 5 940 MB, 258 s |
| `Run.lean`, `RunRange.lean` | L₅ queries on the C-5 machine (`evalQ`, `costQU5 64`), tiny trees: I4 (depth 2, 4 elements), I6 (depth 2, 6), I8 (depth 3, 8). `Run.lean`: `zrankTree`, `zrankNaive`, `ttlQ`, `zscoreQ`, kernel theorem `zscore_kernel`. `RunRange.lean`: `zrangeIdx` (cost order) / `zrangeIdxE` (evaluator order: the same conjuncts permuted plus three conjuncts the walk implies), `zrangeIdxNoPos`; its cost is computed as `1 + costE5(body) + |answers|`, which is `costQU5`'s definition for bare-variable outputs [IA, not checked], because `costQU5`'s own output enumeration was too slow | `#eval` (one kernel theorem); `Run.lean` 307 MB, 176 s; `RunRange.lean` 298 MB, 496 s |

The S-level models are **separate from the template**: they check the semantics SPEC asks for, not that `K_redis`'s heads implement it. A0–A6 of `K_redis` are informal (§7).

## 3. Obligations (SPEC §8)

| # | Obligation | Status | Evidence |
|---|---|---|---|
| 1 | Logical semantics, errors exact | **Met** at S level on SPEC §11 part A and the ZADD table [MC-bounded]; template [Prog, IA] | `partA_*`, `zadd_table`, `expire_table`. Errors leave the state unchanged and write no record (checked in `zadd_table` and part A). Observer tags `WRONGTYPE`, `SYNTAX`, `DOWN` are output values. L-70 (collection arguments `pairs`, `ms`, `ks`, `sel` unencoded) is an evidence gap, as predicted |
| 2 | Order, ranges, lemmas | **Met** [MC-bounded] on 63 sets; `norm` [MC-bounded] on a 13 × 13 × 5 grid | `order_lemmas`, `norm_ok`. BYLEX with mixed scores rests on SPEC §10.3(3) |
| 3 | ZADD option table | **Met** [MC-bounded], 900 cases incl. `±∞` and `NaN` | `zadd_table`; the table is written by hand from SPEC §4.1 and compared with the model, not derived from it |
| 4 | Lifecycle and TTL rules | **Met** [MC] on traces and the option table | `lifecycle`, `expire_table`, part A steps 10–12 |
| 5 | Expiry, `ttl` rounding, reclaim invisible | **Met.** I4 [MC, general]; rounding [MC, general] via the split; the [PEXP] example [MC]; `ttlQ` in L₅ gives 2, 0, −2 on the three test states [Eval] | `view_reclaimK`, `ttl_split`, `partA_expiry`; P2 built |
| 6 | Replay determinism; time flows while down | **Met** [MC] on part A and part B step 4; `apply` is a function (determinism by definition); record correctness I5 in general [IA] | `partA_replay`, `partB_absolute`, `cex_relative_expiry` |
| 7 | Crash semantics per mode; (a)–(d) | **Met** [MC-bounded] for every mode, every crash point, both crash kinds, every fate, within the schedule bounds of §2.3; (a)–(c) [MC] traces; (d) [MC] for every `B` | `*_all`, `cex_*` |
| 8 | Rewrite and snapshot safety | **Met** [MC-bounded]: crashes at every rewrite and snapshot step; `replay(new) = replay(old)` at the persisted temporary manifest in every explored schedule (better than predicted: "informal or one instance"); snapshot = fork-point image (RDB row of the check) | `always_all`, `everysec_all`, `both_all`, `partB_rewrite`, `partC_torn_tmp` |
| 9 | Necessity counterexamples | **Met** [MC]: (a), (b), (c) traces; (d) a trace exists (an expired, unreclaimed key becomes live again when the clock moves back, a reclaimed one does not), as predicted | `cex_no_ardb`, `cex_no_aman`, `cex_relative_expiry`, `cex_clock_regression`; `explore_teeth` |
| 10 | Torn tail | **Met** [MC-bounded] (torn fates in every check) and [MC] trace | `torn_tail` |
| 11 | Costs expressed | **All expressed** (G-1): command bounds as FS-12.9 grades against a stated reference; persistence counts as G-1(b) counts. **Met** at program level except the row of §4 item 6, which rests on SPEC's strengthening | §4 |
| 12 | Assumption ledger | **Met** | §5 |

**Acceptance criteria** (challenges-v3): 1 identity: met (values only). 2 operations and failures: met (G-8 not needed; `Nil` is a success). 3 invariants: I1–I3, I9 MC-bounded; I4 MC in general; I5–I8 MC-bounded in `Persist.lean`; template-level informal. 4 obligations: met or marked. 5 costs expressed: met. 6 crash modelled: met (S-level, two crash kinds, torn tail). 7 no mere serialisation: met — the tree, records and file contents are heads, one fact per element, node or record. 8 example run: met at S level [MC] (§6). 9 internal consistency: met with SPEC's readings, and the defects of §10.

## 4. Cost (FS-12 grades, χ = coop; G-1, G-5)

**Reference.** `R_skip`: Redis's documented structure, a skip list with spans plus a hash table ([SS], §11), with the documented bounds of SPEC §7 as its charges; `wlive` O(log N) expected per inserted or removed element (span updates) [Known, UNVERIFIED (medium)]. Claims are against `R_skip`. FS-12.10 quantifies `∀R ∃K_R`; other references are **not analysed** (item 8).

| Command | `K_redis` (program level) | E₅ / work | Bound | Verdict |
|---|---|---|---|---|
| `zscore`, `zcard`, `exists`, `type`, `pttl`, `persist`, `expire` | hash probes | O(1) | O(1) | **met** [Prog]; `zscoreQ` 6 on I4 and I8 [Eval]; value kernel-checked on I4 |
| `ttl` | split time (P2) | O(1) | O(1) | **met**; `ttlQ` 110 with 0 and 6 other keys [Eval] |
| `zadd`, `zincrby`, `zrem`, `zpop`, `zremrangebyscore` | descent + witnessed layout of O(d) nodes + count/offset/`Sep` updates along the path (≤ `c` per level) + splice + `Pos` | O(d·c) = O(log N) per element | O(log N) per element; O(log N + M) | **met** [Prog, IA] |
| `zremrangebyrank` | witnessed start element checked by its rank | O(log N + M) | O(log N + M) | **met** [Prog] |
| `zrank`, `zrevrank` | LET-Σ of `Off` along the ancestor path + `LOff` | O(d·c) | O(log N) | **met** [Prog]; [Eval] answers 1, 1, 5 (correct); E₅ 48 (I4), 48 (I6), 60 (I8) vs naive 68, 90, 112 |
| `zcount` | two descents, two rank sums | O(d·c) | O(log N), not proportional to the range | **met** [Prog] (built from the evaluated `zrank` pattern; `zcount` itself not encoded) |
| `zrange` INDEX | rank descent + `Succ` walk, ranks in `D` by `Pos` | O(d·c + M) | O(log N + M) | **met** [Prog]; [Eval] answers correct on I4 and I8; E₅ (with `|answers|`) 127 (I4), 127 (I6), 182 (I8) for 2 results; 212 for 4 results on I8 |
| `zrange` SCORE/LEX, REV; LIMIT on a single-score or score range | SQLite pattern; LIMIT by rank descent from `r₀ + o` | O(d·c + M) (LIMIT: no `o` term) | O(log N + M); LIMIT O(log N + o + M) | **met** [Prog] |
| `zrange` BYLEX on a **mixed-score** set, no LIMIT | lex tree, output `(tag, z, m)` | O(d·c + M) | O(log N + M) | **met** [Prog] |
| `zrange` BYLEX on a **mixed-score** set **with LIMIT** | Succ walk over all elements, lex filter | Θ(N) | O(log N + o + M) under SPEC §10.3(3) | **not met** by what was built (item 6) |
| `del` | physical deletion | O(M) | O(M) [Doc, DEL] | **met** |
| Lazy expiry inside a write; `set` over a sorted set | instance dropped (O(1)), garbage freed `g₀` facts per later invocation | O(1) extra | (inside the command's bound) | **met** for time [Prog]; space see item 7 |
| Persistence counts | S-level steps | `always`: 1 write + 1 fsync per command [MC, general: `always_counts`]; `everysec`: no record stays non-durable past δ (the `FsyncDue` guard, MC-bounded); "at most one fsync per δ" is an **environment schedule**, not a property the template enforces [IA] | SPEC §7 | **met** (`always`); `everysec` window met, fsync-rate expressed as a schedule assumption |
| `restart`, `bgsave_*`, `rw_*`, `reclaim` | copies, replays | O(state) | none | no obligation |
| Space | O(1) facts per element, node, record; `Pos` O(card) per key; lex tree O(card) | O(N) | O(N) | **met** except item 7 |

**Notes and findings.**
1. **Positional access is met by template-maintained counts plus `Pos`**, as PREDICTION §4 said it would be, and as SQLite's ordered access was met by template-maintained links. On the C-5 machine the E₅ cost of `zrank` does not change from 4 to 6 elements at fixed depth and grows by 12 for one more level; the naive LET-Σ count grows by 11 per element [Eval]. `zrange` INDEX behaves the same way (127, 127, 182), and grows by 15 per extra result (182 → 212 for 2 → 4 results). These are tiny instances: they show the shape (depth- and output-proportional), not an asymptotic proof; the asymptotic argument is the row-(TC)(ii) and LET-Σ row reading [IA].
2. **`Pos` is necessary for the rank descent, not decoration** [Eval]. The pair components `base` and `rank` of the two TCs are computed values; a TC path ranges over `D` only (C-5.6 Δ9: "Computed values never enter the local domain"), and `D` holds only the values of the heads the query mentions, its constants and its arguments (`dom` in `C5/L5.lean`). On the 8-element tree, `zrange(1, 6)` returns ranks 1–6 when the query mentions `Pos`, and only ranks 1–2 when it does not (`zrangeIdxNoPos`, same state): without `Pos`, 3 is not a value of `D` (the other integers are node ids ≥ 50, offsets 0, 2, 4, leaf offsets 0, 1, counts 2, 4, 8, and the arguments 1, 6), so the walk cannot reach `(d, 3)`. Mentioning `Pos` in the query (one ground probe `Pos(ι, a′)`) puts every rank `< card` into `D`.
3. **The let prefix must bind its own variables** [Text: Δ10 LET-Σ row; Cost5 `letSum`]. The LET-Σ row enumerates `Enum(U)`, the unbound free variables of the summand other than the binders. A rank sum written with the member as an **output** variable `m` instead of an argument `$1` is charged `|D_str|` sums. `zrank` therefore takes `m` as an argument; listings that need a per-element rank (e.g. LIMIT) obtain it from the walk counter, not from a per-output let. Not a new limit (it is the documented row) but a design constraint the SQLite and TPC-C results did not meet.
4. **Conjunct order** matters for E₅ (the conj row charges `E(φ) + Σ_{bindings of φ} E(ψ)`) and for the reference evaluator's running time differently. `zrangeIdx` (cost order: root, descent, leaf member, walk) and `zrangeIdxE` (evaluator order) are the same formula up to commutativity of `∧` over distinct bound variables [IA]; costs are reported for the former, answers for the latter. `Cost5.costQU5` in the repository charges output terms under the let-prefix extension (`letEnv`), i.e. the model has M-16's change; C-5.6 §1.0F still lists F-31 as DEV.
5. **Write witnesses and A6-w.** The insert witness is O(d) words (the target leaf and the new layout of the nodes split). A6-w requires `wit_H ≤ c·(cells(ā) + wlive_R + 1)`; against `R_skip` (`wlive` O(log N) expected per element) this holds with a constant [IA]. The `Cnt`/`Off` updates are O(d·c) new facts per element, which `wbits_H ≤ c·g(n)·(wlive_R + 1)` also allows against `R_skip` at `g ≡ 1` [IA].
6. **BYLEX + LIMIT on mixed scores.** SPEC §10.3(3) fixes Redis's **unspecified** reply as "the lex filter of the `≺`-ordered elements". Under that reading, `LIMIT o c` asks for the `o`-th to `(o + c)`-th element in `≺` order among the members in a lex interval: a two-dimensional order-statistic query. Neither tree answers it; the built template walks the whole chain (Θ(N)). Redis's O(log N + o + M) is for its own reply, which is a contiguous run of the skip list, not this filter. This is recorded as a **SPEC defect** (§10 item 1): SPEC §10.3(3) said obligations depending on this reply "rest on the strengthening", but §7 did not exempt the cost row. A structure meeting it may exist (sorted range reporting); none was built (G-2).
7. **Space after a lazy drop** [IA]. Dropping a key instance in O(1) leaves O(M) garbage facts that are freed `g₀` per invocation. `space_H ≤ c·g(n)·(space_R + n + 1)`, with `n` the S-state size: if the dropped instance stays in the S-state until reclaimed (it does: SPEC §2.2 keeps expired keys in `DB` until `reclaim`, and `set` replaces the value), `n` still counts it at the drop, but not after. A long run of tiny steps after dropping a large set can make the garbage exceed `c·(space_R + n + 1)` for a fixed `c`, **unless** the reference also frees lazily. Against `R_skip`, Redis's own lazy freeing of large values (`lazyfree`) [Known, UNVERIFIED (medium)] would make the reference's space match; with eager freeing, the template must free eagerly too and then pays O(M) in the write, as Redis does in that configuration. Either way one `K_R` exists per `R` (FS-12.10 is `∀R ∃K_R`) [IA]. Recorded as argued, not checked.
8. **Other references** (PREDICTION §4 risk 1). If some `R ∈ 𝓡(S)` supports O(log N) rank with O(1) changed words per insert, A6-w and `wbits` at `g ≡ 1` fail against it for this template. Not analysed; the same open point as in PREDICTION.
9. **The C-5 machine's TC is a domain IFP**: `tcReach` iterates over all `D`-tuples, so the reference evaluator's time grows with `|D|²` per TC even where E₅ charges only the reachable set. This is why the `#eval`s use trees of at most 8 elements and why no kernel check of a TC or LET-Σ query was attempted, only of the hash probe `zscore` (G9; SQLite's were killed at ~12.4 GB).

## 5. Failure semantics and assumption ledger

| Assumption | Used by | Status |
|---|---|---|
| **A-clock** (`tick` never decreases `now`) | I4, reclaim invisibility | Supported by [EXP] "the computer time must be taken stable" [Doc]. Necessity: `cex_clock_regression` [MC] |
| **A-ES** (everysec window, `FsyncDue` guard) | §5.4 `everysec` row | Assumption; [P] says the main thread "will try hard" and "you can only lose one second worth of writes" [Doc]. The guard makes `tick` fail; the template enforces the window, Redis promises it |
| **A-AOF** (pending appends land as a prefix, at most one torn record) | crash model | Supported by [P]'s truncated-AOF text [Doc] |
| **A-RDB** (temporary RDB durable before rename) | RDB row | **Still an assumption**: the live persistence page says the file is "renamed into its final destination atomically using rename(2) only when the new snapshot is complete" but says nothing about fsync before the rename. Necessity: `cex_no_ardb` [MC], `explore_teeth` |
| **A-MAN** (old incremental file durable, manifest persisted, before records go to the new file) | rewrite | Assumption. [P] states the consequence ("the old base and increment files … plus this newly opened increment file represent the complete updated dataset") and that the temp manifest is persisted. Necessity: `cex_no_aman` [MC], `explore_teeth`. **U-R1 stays open** |
| **U-R2** (record handed to the OS before the reply under everysec/no) | app-crash rows | Open; the model gives both crash kinds the same everysec window, as SPEC said |
| One crash per run | `explore` | Repeated crashes (including during restart) are **not** explored; SPEC allowed them. A gap in the bounded check, not in the semantics |
| Schedule bounds | `*_all` | Lengths 4–7; rewrites need 5 steps, so `everysec_all`/`both_all` (length 5) reach a completed rewrite only with no command during it. `always_all` (7) reaches a rewrite with commands interleaved |

## 6. Example run (SPEC §11)

Part A: every reply of steps 1–12 [MC] (`partA_writes`, `partA_observers`, `partA_expiry`), including `Nil` at step 5, `NaN` at step 8, `ttl = 2`/`pttl = 1500` at step 10, the boundary at 1 001 000 / 1 001 001 and invisibility of `reclaim` at step 11; replay of part A's records [MC] (`partA_replay`). Part B: step 3 is an instance of `cex_everysec` (record acknowledged at the crash time lost) [MC]; step 4 `partB_absolute` [MC]; step 5 `partB_rewrite` [MC]. Part C: step 1 `cex_rdb` [MC] (shape of the run, with abstract records); step 2 `partC_torn_tmp` [MC]. In L₅ [Eval]: part A step 10's `ttl = 2` by `ttlQ`. No L₅ run of the write programs.

## 7. Outcome justification

- **Semantics (obligations 1–10)**: met; the S-level evidence is [MC-bounded] and in places [MC] in general (§3). No semantic failure was found; `ttl` (the predicted semantic risk) is met by split time, proved in general and evaluated in L₅.
- **Cost (obligation 11)**: every bound of SPEC §7 is expressed (G-1). At program level against `R_skip`, every row is met except BYLEX + LIMIT on mixed-score sets under SPEC §10.3(3) (§4 item 6). The positional rows (rank, count, index range, LIMIT) are met **only because** the template maintains counts, offsets and `Pos` (G-2: they are written at program level and the observers are encoded and evaluated). The `everysec` fsync-rate row is expressed as an environment schedule.
- **Why not "unacceptable cost"**: the one unmet row bounds a reply that Redis declares unspecified, so Redis's documented bound does not cover it (SPEC defect, §10 item 1). On a strict reading that grades SPEC as committed, the outcome is **Accommodated at unacceptable cost**; I report the informal grade as primary because SPEC §10.3(3) itself declares that obligations depending on this reply rest on the strengthening, and record both.
- **Why not machine-checked**: see the header. A0–A6, the write programs and the link between the S-level models and the template are informal.
- **Caveats on the cost evidence**: E₅ figures are `#eval` on trees of at most 8 elements; `RunRange.lean`'s figure uses `costQU5`'s definition unfolded by hand; only one reference (`R_skip`) is considered, and A6-w / `wbits` against other references and the space of lazy drops are argued, not checked (§4 items 5, 7, 8).

## 8. Predictions compared with the outcome

| Prediction | Predicted | Outcome | Hit? |
|---|---|---|---|
| §2 shape: S-level crash, one invocation per command, `(tag, z)` scores, hash heads | as built | as built, plus key instances and offsets | **hit** (two unpredicted heads) |
| §2 item 6: counts and `Pos` "the uncertain part" | built | built; `Off` added | **hit** |
| Obl. 1 met informal, MC at S level; L-70 gap | | same | **hit** |
| Obl. 2 MC-bounded, `norm` possibly general | | MC-bounded (`norm` on a grid, not general) | **hit** (weaker branch) |
| Obl. 3 "MC in general (finite case table over sign patterns)" | general | 900 concrete cases, MC-bounded; the operand values are a finite sample, not a sign-pattern proof | **partial miss** (weaker than predicted) |
| Obl. 4 MC at S level | | MC | **hit** |
| Obl. 5 met with P2 [Hyp 0.8] | | met; P2 built, rounding MC in general, `ttlQ` evaluated | **hit** |
| Obl. 6 "MC in general for apply/replay as a fold" | general | replay checked on part A and part B traces; general record correctness I5 informal | **partial miss** |
| Obl. 7 MC-bounded; (a)–(d) MC traces | | same; (d) for every `B` | **hit** |
| Obl. 8 "partly MC-bounded; replay(new) = replay(old) informal or one instance" | | MC-bounded in every explored schedule | **better than predicted** |
| Obl. 9 (d) a trace exists [medium-high] | | trace exists [MC] | **hit** |
| Obl. 10 MC-bounded | | same | **hit** |
| Obl. 11 all expressed; met per §4 | | expressed; met except one SPEC-strengthening row | **hit**, with the exception |
| P1 integer scores not challenged | | not challenged | **hit** |
| §4 positional rows "met only if `Pos` and `Cnt` built" | | built and met [Prog]; `Pos` shown necessary [Eval] | **hit** |
| §4 `zremrangebyrank` by witness | | as predicted | **hit** |
| §4 persistence counts: `everysec` "≤ 1 fsync per δ" met | | expressed only as an environment schedule; the window (not the rate) is what the template enforces | **partial miss** |
| §4 risk 1 (A6-w, ∀R) unanalysed | | still unanalysed | — |
| §5 FS-16 findings | | §9 | mostly **hit** |
| §6 primary grade Accommodated (informal) [0.45] | | Accommodated (informal), one exception (strict reading: at unacceptable cost) | **hit** on the primary; the exception is a SPEC defect the prediction did not foresee |
| Not predicted | | the BYLEX + LIMIT mixed-score row; the space question of lazy drops; the Pos-in-`D` demonstration; let-prefix binding constraint | **misses of foresight** |

## 9. FS-16 comparison findings

| FS-16 item | Finding |
|---|---|
| D2/D3 (every acknowledged commit durable) | **G5 confirmed again** with four MC counterexamples (`cex_none`, `cex_rdb`, `cex_everysec`, `cex_no`). `everysec` is **durable after δ** (MC-bounded under A-ES); a volatile head class "dropped on crash" cannot state it; the window needs modelled time in the failure model, as predicted |
| FA-2 (no torn blocks) | stronger than Redis needs: Redis tolerates a torn AOF tail (`torn_tail`) |
| FA-4 (one crash kind) | the model distinguishes app and power crashes; for `everysec`/`no` Redis's documentation does not establish the difference (U-R2), as predicted |
| FS-16.4 (no file-system namespace) | confirmed: atomic `rename(2)` and manifest exchange are S-level; A-RDB and A-MAN have MC necessity traces |
| FA-6 (corruption) | agreement in kind ("will abort" [Doc]) |
| Time across restarts | outside FS-16; S-level clock (`partB_absolute`, `cex_relative_expiry`) |

## 10. Errors in SPEC and PREDICTION, and new limits found

**SPEC.**
1. **§7 + §10.3(3).** The cost row "`zrange` (all forms) O(log N + M), LIMIT O(log N + o + M)" applied to the strengthened BYLEX reply on mixed-score sets demands a two-dimensional order statistic that Redis's bound does not cover (§4 item 6). The row should have been limited to single-score sets or exempted.
2. **§4.1 ZADD error priority.** SPEC lists `NaN` with the errors, before the option checks; the model follows SPEC. The live [ZADD] page does not order them; my recollection of Redis's source is that an `incr` pair skipped by NX/XX is skipped before the NaN check [Known, UNVERIFIED (medium)]. A SPEC reading, possibly divergent from Redis.
3. **§5.1 `rw_start` is silent on `buf`.** Records in `buf` when a rewrite starts must go to the **old** incremental file (and be synced under A-MAN) before the new file is opened; otherwise they are in neither. The model does this; SPEC should state it.
4. **§0 / §4.1 documentation status upgrades** (from pages not fetched in phase 1, fetched now): [PEXPIREAT] "A timestamp in the past deletes the key immediately" and its example returning 1 make the return value 1 for a past time [Doc] (SPEC: [Read]); [DEL] gives the per-key O(M) complexity for a sorted set [Doc] (SPEC: [Known, UNVERIFIED (high)]); [ZCARD] "0 if the key doesn't exist" [Doc] (SPEC: [Read]); [ZPOPMAX] "the one with the highest score will be the first" [Doc] (SPEC: [Read, by symmetry]); [KS] "Commands that overwrite a key, such as SET and DEL, also clear its expiration" [Doc].
5. **§7 `everysec` row.** "At most one fsync per δ" is a property of Redis's scheduler, not of the semantics; the template cannot enforce an upper bound on environment steps. It is expressed as an environment assumption (G-1(b) over the schedule), not a template bound.
6. §0's gaps that remain after the live re-check: NX with GT/LT (not stated), NaN (not stated), TTL rounding (not stated), ZPOPMIN negative count (not stated), fsync before RDB rename (not stated), old incremental file sync at rewrite start (not stated).

**PREDICTION.**
1. Obligation 3 "MC in general … by `decide`/`omega`": the check is over 900 concrete cases, so "in general" overstated what a table check gives.
2. Obligation 6 "MC in general for apply/replay as a fold": not done; traces only.
3. §4 `everysec` "≤ 1 fsync per δ, met": see SPEC item 5.
4. §4 did not foresee the mixed-score BYLEX + LIMIT row.

**New limits (candidates for the limits list)** [IA unless marked]:
- **N-R3-1 (positional TCs need ranks in `D`)** [Eval]: a TC whose tuple carries a rank or base offset reaches only values already in `D`; without a head enumerating `0..card−1` the walk stops early (§4 item 2). A per-key position head fixes it at O(card) space and O(1) maintenance. A consequence of Δ9, now demonstrated on the C-5 machine.
- **N-R3-2 (let prefix and output variables)** [Text]: a LET-Σ at query top whose summand mentions an output variable is charged over `Enum(U)`, so per-output aggregates (a rank per listed element) cost `|D|` each; the walk counter is the workaround.
- **N-R3-3 (environment-rate bounds)**: G-1 has no form for "the environment performs at most one X per δ" as a template property; it can only be a schedule assumption.
- **N-R3-4 (lazy drop and `space_H`)**: an O(1) logical delete leaves garbage that the per-step space inequality may not allow against an eagerly freeing reference; whether a single template serves both is open (§4 item 7).
- No new limit was found in the semantic part (obligations 1–10).

## 11. Quotations re-checked against the live pages (2026-12-18)

Fetched again in phase 2 with a web-fetch tool (same caveat as SPEC §0: the tool passes pages through a summarising model; for every page below it returned the page's markdown with its JSON metadata):
- **[ZADD]**: "`NX` and `XX` are mutually exclusive, as are `GT` and `LT`" (NX with GT/LT still unstated); GT/LT "Does not prevent adding new members"; the `Nil` reply sentence; the 2^53 sentence; "compares strings as array of bytes"; complexity "O(log(N)) for each item added…". Confirmed.
- **[ZRANGE]**: complexity "O(log(N)+M)…"; "If `<start>` is greater than either the end index of the sorted set or `<stop>`, an empty list is returned."; "If `<stop>` is greater than the end index of the sorted set, Redis will use the last element of the sorted set."; LIMIT "Requires `BYSCORE` or `BYLEX`" and "A negative `<count>` returns all elements from the `<offset>`", with the O(N) remark; "The reply is unspecified when the elements have different scores."; REV ties "resolved by reverse lexicographical ordering". No statement on WITHSCORES with BYLEX. Confirmed.
- **[ZRANK]** (re-fetched): complexity "O(log(N))"; "The rank (or index) is 0-based, which means that the member with the lowest score has rank `0`."; nil "if the key does not exist or the member does not exist in the sorted set". Confirmed.
- **[ZREVRANK]** (new): O(log(N)), nil cases. **[ZCARD]** (new): O(1), "0 if the key doesn't exist". **[ZCOUNT]**: "O(log(N)) … because it uses elements ranks … no need to do a work proportional to the size of the range". Confirmed.
- **[ZSCORE]** (re-fetched): "O(1)"; "If `member` does not exist in the sorted set, or `key` does not exist, `nil` is returned." **[ZINCRBY]** (re-fetched): "O(log(N))…"; "as if its previous score was `0.0`"; "An error is returned when `key` exists but does not hold a sorted set." No NaN statement. **[ZREM]** (re-fetched): "O(M*log(N))…"; "Non existing members are ignored."; "not including non-existing members". **[ZPOPMIN]** (re-fetched): "O(log(N)*M)…"; "the one with the lowest score will be the first"; default count 1; negative count unstated. **[ZPOPMAX]** (new): "the one with the highest score will be the first", O(log(N)*M). **[ZRRS]** (re-fetched): "O(log(N)+M)…", "with a score between `min` and `max` (inclusive)". **[ZRRR]** (re-fetched): "O(log(N)+M)…", 0-based and negative indexes. Confirmed.
- **[EXP]**: non-positive timeout "will result in the key being deleted rather than expired"; GT/LT "A non-volatile key is treated as an infinite TTL"; "Since Redis 2.6 the expire error is from 0 to 1 milliseconds."; absolute timestamps and "time is flowing even when the Redis instance is not active"; "the computer time must be taken stable"; DEL synthesized in the AOF; return 0 when "the key doesn't exist, or the operation was skipped". Confirmed.
- **[PEXP]**: example `PEXPIRE mykey 1500` → `TTL` 2, `PTTL` 1500. **[PEXPIREAT]** (new): "A timestamp in the past deletes the key immediately.", example returning 1 then `TTL` −2. **[TTL]**: −2/−1; no rounding statement. **[PTTL]** (new): −2/−1. **[PERS]** (re-fetched): "O(1)"; "`0` if _key_ does not exist or does not have an associated timeout", "`1` if the timeout has been removed". **[DEL]** (new): per-key complexity O(M) for a sorted set. Confirmed.
- **[KS]**: WRONGTYPE; "SET is the exception…"; deletion on the last element; 1 ms resolution; passive/active expiry; "you never read it"; "Redis stores the expiration as an absolute Unix timestamp and saves it in RDB and AOF files". Confirmed.
- **[P]**: `always` "a single write and a single fsync (before sending the replies)"; `everysec` "you may lose 1 second of data if there is a disaster" and "you can only lose one second worth of writes"; truncated AOF "consistent data representing a given point-in-time version…" and "discarding the last non well formed command"; Redis ≥ 7.0 rewrite steps including "If the rewriting fails, the old base and increment files (if there are any) plus this newly opened increment file represent the complete updated dataset", "build a temp manifest, and persist it", "atomic exchange of the manifest files"; RDB "renamed into its final destination atomically using rename(2) only when the new snapshot is complete"; no concurrent rewrite and BGSAVE; AOF preferred at restart; mid-file corruption "will abort". **Not found on the live page**: SPEC §5.1's quotation "Normally Linux will flush data every 30 seconds with this configuration, but it's up to the kernel's exact tuning" for `appendfsync no` — the result does not rely on it (the `no` row has no time bound either way), but SPEC's quote could not be confirmed.
- **[SS]**: returned as a model summary with quotations ("dual-ported data structure containing both a skip list and a hash table", memcmp comparison, ZCARD O(1), ZRANK O(log(N))); treated as [Doc] only where the command pages above confirm.
- **Not fetched**: ZRANGEBYSCORE, ZRANGEBYLEX, ZLEXCOUNT, EXPIREAT, SET, BGSAVE, BGREWRITEAOF, `redis.conf`. The result relies on none of them.

## 12. What this result does not claim

- A0–A6 of `K_redis` are not machine-checked; the write programs (B-tree insert/delete with counts, offsets, separators and `Pos`; garbage freeing; file heads) exist only at program level (§2.2). The S-level models check SPEC's semantics, not that the template implements it.
- The E₅ figures are `#eval` results on trees of at most 8 elements; no kernel check of an L₅ TC or LET-Σ query was attempted (§4 item 9).
- The crash checks are bounded (schedule lengths 4–7, one crash per run).
- Costs are graded against one reference (`R_skip`); FS-12.10's `∀R` is not analysed (§4 item 8). χ = nc and Hyp-E are untested.
- Nothing about concurrency, MULTI/EXEC, replication, eviction, float scores, clock regression beyond 9(d), or AOF corruption (SPEC §9).
- Regression-like evidence only (header).
