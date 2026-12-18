# Real-structure test R-3 (Redis sorted sets, expiry, persistence): pre-registered predictions on frozen C-5.6 v1

- **Date:** 2026-12-18. **Status:** phase 1. Written **after** `SPEC.md` and **before** any construction, template, Lean file or L₅ run for this test. Nothing in this file has been checked against a construction.
- **Subject:** frozen C-5.6 v1 (`foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1`), with frozen C-4.12 FS¹¹ (`foundations/frozen/C-4.12-v1/C-4.12.md`) for every clause C-5.6 does not change: FS-12, FS-13, FS-14, FS-16. Not modified.
- **Specification graded against:** `validation/real-structures/redis-zset/SPEC.md` (obligations 1–12, invariants 1–9, §5.4 crash table, §7 costs, §11 example run), with the general acceptance criteria 1–9 of `validation/disclosed/withheld/challenges-v3.md` and the grading rules **G-1..G-8** of `validation/PROTOCOL.md`.
- **Pre-registration.** For the predictions to count as pre-registered, this file must be committed before phase 2 starts. This phase does not commit it (the brief forbids it); the commit that adds it is the timestamp. It is not to be edited after phase 2 starts; errors go in RESULT.
- **Inputs read, in this order:** `validation/real-structures/README.md`; `sqlite/` and `relational-tpcc/` (SPEC, PREDICTION, RESULT); F-028 (all); `validation/PROTOCOL.md` (all); C-5.6 §0, Δ8–Δ10, §7, §8; C-4.12 FS-12 to FS-16. **C-5.6 was read before SPEC.md was written.** The isolation caveat of PROTOCOL Stage A applies.
- **This test cannot count as independent validation** (F-028 §8 item 4; PROTOCOL Stage E). Redis is public and in the model's prior knowledge, and the specification's author knew the foundation, including its weak spots (G1, L-12, L-105, G5), before writing it; SPEC §10 lists the choices this could have influenced, notably integer scores (§10.1). The result will be **regression-like** evidence about H-F1″ (F-028 §6.4), useful for prioritising C-6, and nothing more.
- **Contamination note.** §4 below names constructions (subtree counts, a per-key position head) that would meet bounds a naive template misses. A phase-2 builder who reads this file is likely to build them. That makes the cost predictions partly self-fulfilling. The SQLite test had the same feature (its PREDICTION §4 proposed `scanWit`) and still missed, because the builder found a different route.
- **Isolation.** The sealed repository was not read, listed or hashed. No Lean was run.

**Labels** (F-028's): [Hyp] Hypothesis · [IA] Informal argument · [Text] argument from the frozen text, clause cited · [Emp] observation from a cited result file · [Unres] Unresolved question. Every prediction is a [Hyp]; the reason given for it is [IA] unless labelled.

---

## 1. Lessons taken from the two finished tests [Emp]

1. **SQLite's central miss.** PREDICTION predicted `scan` as an observer would be Θ(n) for lack of an ordered-index row (G1). RESULT showed that a **template-maintained order structure** (leaf intervals `LeafB`, successor links `ISucc`) read by **TC observers with a ground start** costs only the reachable set under FS-12.7 row (TC)(ii), giving O(d + output) with no witness (sqlite/RESULT §8, §10 item 1). The G1 gap is narrower than F-028 ranks it, **provided the order is on values and the template pays to maintain the links**.
2. **TPC-C's miss, which it predicted.** `range` with `LIMIT` was Θ(group) with a Θ(r²) rank-based LIMIT, because observers have no witness (L-105) and no positional structure was built (relational-tpcc/RESULT §3.5, N-R3). Its order-head fix (doubly linked chains) was "argued, not built" (G-2).
3. **Hence the open question this test decides:** whether **positional** access (rank, by-index range, LIMIT offset, count in a range) can also be met by template-maintained structures with TC and LET-Σ observers, as **ordered** access was in SQLite. The predictions below are built around it.
4. **Other carry-overs.** S-level device and crash models were machine-checked on bounded instances in both tests; A0–A6 stayed informal in both; kernel evaluation of L₅ TC queries was killed at ~12.4 GB on tiny domains (G9), so cost evidence was `#eval` at best.

## 2. Expected shape of the construction [Hyp]

If phase 2 builds something materially different, the predictions are compared against what was built (G-2), and the difference recorded.

1. **One template per parameter tuple** `(pm, δ)` (G-5): `K_redis`, τ = frozen, κ = opaque, ν = strict, χ = coop, μ = wc.
2. **Redis's memory, files, buffers and clock are S-level state.** `crash(app)`, `crash(power, sel)`, `restart`, `tick`, `reclaim`, the AOF and RDB steps are environment operations, with the adversary's choices in flat `Set` arguments (R-ARG, C-5.6 Δ1). C-5.6's own crash (FS-16) is **not** used for Redis's crash: FS-16 D2/D3 never lose an acknowledged C-5.6 commit, so they cannot express `NONE`, `RDB`, `everysec` or `no` (G5).
3. **Each Redis command is one invocation**, so command atomicity is FS-2.8's commit atomicity. Persistence and restart are client- or environment-driven step sequences (G-4: the denotation is state-based).
4. **Keys and members are `Str` values; scores are `(tag, z)` pairs of `Int`** with `tag ∈ {−1, 0, 1}` for `−∞`, finite, `+∞`. No entity sort. Β₅'s `<` on `Str` is "bytewise lexicographic, with a proper prefix smaller" (C-5.6 Δ8, FS-1.3), which is exactly SPEC §2.1's `<_b`.
5. **Hash-indexed heads** for the map part: `Z(k, m, tag, z)`, `Ty(k, type)`, `Exp(k, t)`, `Card(k, n)`, `Now(t)`.
6. **Template-maintained order structure per key** (expected, after the SQLite lesson): a balanced search tree of fixed fanout `c` over `(score, member)` with child intervals `Child(k, x, y, lo, hi)`, element-to-leaf links, successor links `Succ(k, e, e′)`, and — this is the uncertain part — **subtree counts** `Cnt(k, x, n)` and a per-key **position head** `Pos(k, i)` for `0 ≤ i < card(k)` (§4). Writes use a witness naming the new layout of the O(d) nodes touched, as in SQLite's `K_sqlite`.
7. **Expiry:** liveness `now ≤ exp` in every observer and guard. `ttl` needs a division by 1000 (L-12); the expected workaround (§3, P2) keeps `now` and every `exp` also in split form `(seconds, remainder)`, set by `tick` and the expire programs with witnessed quotients.
8. **Lean:** standalone S-level models of (i) the command semantics, (ii) the record log and replay, (iii) the persistence modes with both crash kinds, checked over every crash point and fate on bounded instances; no C5-machine run beyond tiny `#eval`s (G9, and F-028 §8 item 5: one Lean job at a time).

## 3. Predictions per obligation

| # | Obligation (SPEC §8) | Expected status | Limits expected to bite | Why [IA] |
|---|---|---|---|---|
| 1 | Logical semantics, errors exact | **Met, informal**; S-level **MC** on bounded instances and on SPEC §11 part A | **L-70 (as amended: collection-typed specification arguments unencoded, NO-15)** as an evidence gap for `pairs`, `ms`, `ks`, `K`, `sel` (as in TPC-C, where it was predicted not to bite and did); FS-13 observer totality forces the `WRONGTYPE`/`SYNTAX`/`DOWN` tags as output values | Every command is a fixed L₅ program over hash-indexed heads. Error priority is guard order (FS-7 step 5). `NaN` is a guard on opposite infinite tags. Integer scores keep `+` exact (SPEC §10.1) |
| 2 | Order and ranges, consistency lemmas | **Met semantically**; S-level **MC** (lemmas on bounded instances, possibly in general for `norm`) | none semantically; cost see §4 | `≺` is a three-column lexicographic Β₅ formula. `norm` is integer arithmetic with `+`, `−`, `<` |
| 3 | ZADD option table | **Met; MC in general** (a finite case table over sign patterns, by `decide`/`omega`) | none | 3 × 3 × 2 × 2 option combinations × 4 member states |
| 4 | Key lifecycle and TTL rules | **Met; MC** at S level | none | `Card` reaching 0 deletes `Ty`, `Exp`, the tree; `set`/`del` delete `Exp` |
| 5 | Expiry, `ttl` rounding, invisibility of `reclaim` | **Met, informal**, with the split-time representation (P2). S-level **MC** for invisibility under A-clock | **L-12** (no division) **in an observer**, where **L-105** forbids a witness; **L-13/G8** (no clock: `now` is S-level data, V3-C12 precedent) | P2 below. Without the split representation, `ttl` would be the only **semantic** risk of the test: the quotient `q` is generally not in the local domain `D`, so `⌊(exp − now + 500)/1000⌋` is not L₅-definable as an observer output (C-5.6 Δ9: "Computed values never enter the local domain") |
| 6 | Replay determinism, time flowing while down | **Met; MC in general** for `apply`/replay as a fold (an induction), **MC-bounded** for the expiry part | none | Records are a list; `apply` is deterministic; absolute expiry makes replay time-independent |
| 7 | Crash semantics per mode; counterexamples (a)–(d) | **Met; MC-bounded** at S level for every mode, every crash point, every fate (lost / landed / torn tail); the four counterexamples **MC** as concrete traces | none of C-5.6's (the device is S-level); **FS-16 not exercised** (§5) | Same shape as the SQLite models, simpler (append-only file, atomic rename). The `everysec` window is a theorem over modelled time with the `FsyncDue` guard (G-1(b)) |
| 8 | Rewrite and snapshot safety | **Partly MC-bounded**: crashes at every rewrite and snapshot step inside the crash enumeration; "replay(new) = replay(old)" **informal or MC on one instance** | none | SQLite's obligation 8 was a partial miss for the same reason (equivalence after completion is a second theorem) |
| 9 | Necessity counterexamples | (a), (b), (c) **MC traces**. (d) **a trace exists** [Hyp, medium-high]: with a clock that moves back, an expired but unreclaimed key becomes live again while a reclaimed one does not, so `reclaim` becomes observable | none | The SQLite test's hedge on 9(c) leaned the wrong way ("a trace may not exist"); here the abstraction plainly allows it |
| 10 | Torn tail | **Met; MC-bounded** | none of C-5.6's. **FA-2** excludes torn blocks for C-5.6's own backends; the S-level device supplies them | |
| 11 | Costs expressed | **All expressed** (G-1): command costs as FS-12.9 grades against a reference with Redis's bounds; persistence counts as G-1(b) counts of S-level steps (`always`: 1 write + 1 fsync, **MC in general**). **Met or missed per §4** | **G1/R-COST** (hash indexes only), **L-105**, **Δ9 (computed values not in D)**, L-96 (χ = nc unvalidated), L-8 (Hyp-E untested), G9 | §4 |
| 12 | Assumption ledger | **Met** | — | SPEC §10.2 lists A-clock, A-ES, A-AOF, A-RDB, A-MAN, U-R1, U-R2 |

**Acceptance criteria** (challenges-v3), expected:

| Criterion | Expected | Note |
|---|---|---|
| 1 Identity | met | values only; `ents = ∅` |
| 2 Operations and failures | met | tagged observer errors; G-8 not needed (`Nil` is a success) |
| 3 Invariants | met, informal in general, MC on instances | |
| 4 Obligations | met or marked | 8 partial |
| 5 Costs expressed | met (G-1) | the positional bounds are expressible; whether they are **met** is §4 |
| 6 Crash modelled | met | S-level, two crash kinds, torn tail |
| 7 No mere serialisation | met **only if** the order structure, records and files are heads; a template keeping one serialised blob per key would fail it | |
| 8 Example run | met at S level (MC); no L₅ run | |
| 9 Internal consistency | met, with the declared readings of SPEC §10.3 | a reading found false in phase 2 is recorded as a SPEC defect, not "ill-posed", unless it makes the SPEC contradictory |

### P1. Integer scores (SPEC §10.1)

Expected **not** to be challenged by the grader, because SPEC declares it and grading is against SPEC. If a grader insisted on IEEE-754 semantics, the case would turn on F-028 G3(b) (no reals or floats; "graded on a declared fixed-point reading"), and the most likely outcome would be **not accommodated (inherent)** for float semantics, since rounding needs division or shifts (L-12) [Hyp, low probability of being applied].

### P2. `ttl` without division in an observer (L-12 × L-105)

Store `Now(t, t₁, t₀)` and `Exp(k, e, e₁, e₀)` with `t = 1000·t₁ + t₀`, `0 ≤ t₀ < 1000` (same for `e`). `tick(t)` takes `t₁` as a witness and checks it with the guard `1000·t₁ ≤ t < 1000·(t₁ + 1)` (Β₅ `·`; the pattern of F-028 §5 item 4 and TPC-C's rounding). `expire(k, s)` sets `e₁ := t₁ + s`, `e₀ := t₀` with no division; `pexpire`/`pexpireat` take `e₁` as a witness. Then `⌊(e − t + 500)/1000⌋ = e₁ − t₁ + δ`, where `δ ∈ {−1, 0, 1}` is fixed by comparing `e₀ − t₀ + 500` with 0 and 1000; the observer outputs the term `e₁ − t₁ + δ` under a three-way disjunction whose constants are in `D`. Output terms may be computed (C-5.6 Δ9, query let prefix and output terms); only quantifiers range over `D`. **Expected: met, O(1)** [Hyp, 0.8]. The remaining risk is that phase 2 does not find it; then `ttl` is graded on what is built (G-2).

## 4. Cost: ordered and positional access [Hyp]

Bounds from SPEC §7. "Met" means an FS-12.9 grade O(1) against a reference with Redis's documented cost, χ = coop, argued at program level (G-2 accepts program level, as in the SQLite result).

| Command | Expected construction | E₅ cost | Redis | Expected verdict |
|---|---|---|---|---|
| `zscore`, `zcard`, `exists`, `type`, `pttl`, `persist`, `expire` | hash probes (`Z`, `Card`, `Ty`, `Exp`) | O(1) | O(1) | **met** |
| `ttl` | P2 | O(1) | O(1) | **met** if P2 is built |
| `zadd`, `zincrby`, `zrem`, `zpopmin/max`, `del`, `zremrangebyscore` | descent TC from the root (row (TC)(ii), ground start, edge restricted by the key) + witnessed new layout of the O(d) nodes touched + `Cnt` updates along the path (computed terms `n ± 1` written into new facts, never quantified: Δ9) + `Succ` splice + `Pos(k, card)` add/remove | O(d·c) per element at fixed fanout `c`, O(log N) | O(log N) per element; O(log N + M) for range removal | **met** at program level |
| `zremrangebyrank` | an **operation**, so the element at the start rank can be a **witness**, checked by its rank (LET-Σ along its ancestor path) | O(log N + M) | O(log N + M) | **met** |
| `zrank`, `zrevrank` | LET-Σ over `(x, y)` with `x` on the ancestor path of the member's leaf (TC with ground start, row (ii)) and `y` a left sibling, summand `Cnt(y)`, plus the elements before `m` in its leaf | O(d·c) | O(log N) | **met if `Cnt` is built**; Θ(rank) along `Succ` otherwise (**missed**) |
| `zcount` | two rank sums at the score cuts (`rank` of the first element above the upper cut minus that of the lower) | O(d·c) | O(log N), "no need to do a work proportional to the size of the range" | **met if `Cnt` is built**; Θ(M) by walking the chain otherwise (**missed**) |
| `zrange` SCORE / LEX, no LIMIT; REV | SQLite pattern: descent TC to the first match, then TC along `Succ` (or backwards, row (iii)) with the upper bound in the edge | O(d·c + M) | O(log N + M) | **met** (SQLite precedent) |
| `zrange` INDEX; `zrange` with `LIMIT o c` | **descent by rank**: TC over tuples `(node, base)` with edge `Child(x, y) ∧ Off(x, y, o′) ∧ base_y = base_x + o′ ∧ base_y ≤ $a′ < base_y + Cnt(y)`; then TC over `(e, i)` along `Succ` with `i_e′ = i_e + 1 ≤ $b′`. The tuple components `base_y`, `i` are **computed** values; a TC path ranges over `D` only (Δ9), so they must already be values of the state. The per-key `Pos(k, i)` head (0 ≤ i < card) puts every rank in `D`; maintenance O(1) per element | O(d·c + M), LIMIT: O(d·c + o + M) at worst | O(log N + M); LIMIT O(log N + o + M) | **met only if `Pos` (or an equivalent) and `Cnt` are built**. Without `Pos`: computing each node's base by its own LET-Σ gives O(d²c) = O(log² N) (**missed by a log factor**), and a rank-count LIMIT as in TPC-C gives Θ(r²) (**missed**) |
| `restart`, `bgsave_fork`, `rw_start`, `reclaim` | copies and replays, O(state) or O(records) | — | no documented bound | no obligation |
| Persistence counts | S-level counts | `always`: 1 write + 1 fsync per command; `everysec`: ≤ 1 fsync per δ | [P] | **met**, MC in general for `always`, MC-bounded or informal for `everysec` |
| Space | heads above: O(1) facts per element and per node; `Pos` O(card) per key | O(N) | O(N) | **met** |

**Risks to "met"** [Unres]:
1. **A6-w for writes.** The write witness is O(d) = O(log N) words per inserted element. A6-w requires `wit_H ≤ c·(cells(ā) + wlive_R + 1)` per step (C-4.12 FS-12.9). Redis's skip list updates the span of one node per level, O(log N) expected words [Known, UNVERIFIED (medium)], so A6-w plausibly holds against that reference. But FS-12.10 quantifies over **every** `R ∈ 𝓡(S)`; if some reference supports O(log N) rank with O(1) changed words per insert, A6-w fails against it at no constant. Not analysed. Witness-free writes (the layout decided by an L₅ rule) would avoid the question at the price of a deterministic balancing rule in L₅.
2. **The `Pos` head** may be judged a legitimate template head (it is O(N) space and O(1) maintenance per element, and it is per key so that, unlike a global number line, deleting the largest set needs no "next largest", the TPC-C N-R1 trap). I see no frozen-core rule it breaks [IA]; the risk is a grader reading it as "hiding functionality in opaque encodings" [Hyp, low].
3. **The cost evidence** will at best be `#eval` on tiny domains (G9; the SQLite kernel runs were killed at ~12.4 GB), plus row-(TC)(ii) and LET-Σ row arguments.

## 5. Expected findings about C-5.6's failure model (FS-16) [Hyp]

Redis's crash is S-level (§2 item 2), so FS-16 is probed **by comparison**, as in the SQLite test.

| FS-16 item | Redis | Expected finding |
|---|---|---|
| D2/D3: every acknowledged commit durable | `NONE`, `RDB`, `everysec`, `no` all lose acknowledged writes ([P]) | **G5 volatile tier confirmed again**, with four MC counterexamples. **New refinement:** `everysec` is not "volatile" but **durable after a delay δ**; a C-6 volatile head class that is simply "dropped on crash" (F-028 G5(a)) cannot state it. FS-16 has no time, so a bounded-loss window needs modelled time (G8) in the failure model, or stays S-level |
| FA-2: no torn blocks | the AOF may end with "a half-written command" ([P]) | **FA-2 stronger than a real engine needs** (as in SQLite) |
| FA-4: one crash kind | `kill -9` and power loss both named in [P]; their difference for `everysec`/`no` is undocumented (U-R2) | FS-16 has no notion of OS buffers surviving a process crash (as in SQLite); here the difference is **not** established by Redis's documentation, so the expected finding is weaker |
| FS-16.4 device model (blocks, flushes) | `rename(2)` of the RDB file; "atomic exchange of the manifest files" | **No file-system namespace in FS-16**, confirmed a second time (SQLite: unlink, directory sync). A-RDB and A-MAN are the analogues of SQLite's A-create, with MC necessity traces expected |
| FA-6: corruption | middle-of-file AOF corruption: Redis "will abort" ([P]) | agreement in kind (detected corruption is a fault) |
| FA-7: no rollback of the medium | [P] recommends archiving RDB files "to easily restore different versions of the data set" | **analogous, with a twist:** what FS-16 must exclude (an older image replacing the durable one), Redis offers as a deliberate operation. Not an obligation here |
| Time across restarts | expiries are absolute; time flows while down ([EXP], [KS]) | **outside FS-16 entirely**; S-level clock, no foundation issue for semantics |

## 6. Expected overall grade

**Primary prediction [Hyp]: Accommodated (informal).**
- All semantic obligations met, the crash and command models machine-checked on bounded instances at S level (some in general), A0–A6 informal (never "machine-checked": 0 of 52 C-5.6 cases so far, F-028 §2 plus the two real-structure tests [Emp]).
- Every §7 bound met at program level, **conditional on phase 2 building** subtree counts and a positional head (§4) and the split-time representation (P2).

**Alternative [Hyp]: Accommodated at unacceptable cost**, if phase 2 builds the SQLite pattern (successor links) but not counts and positions: then `zrank`, `zcount`, `zrange` INDEX and `LIMIT` miss their bounds, exactly where TPC-C missed `range` with LIMIT (G1 in its **positional** form, together with L-105 and Δ9).

**Secondary prediction** (as TPC-C reported its core): **without** `zrank`, `zcount`, `zrange` INDEX and `LIMIT`, i.e. map operations, score/lex ranges, expiry and persistence alone: **Accommodated (informal)** [Hyp, 0.75].

**Subjective probabilities** (the author's, for calibration only): Accommodated (informal) **0.45**; Accommodated at unacceptable cost **0.37**; Not accommodated (inherent) **0.07** (most likely route: `ttl` with no division-free representation found and judged not L₅-definable as an observer, P2; or integer scores rejected, P1); Not accommodated (construction failure) **0.04**; Challenge ill-posed **0.07** (SPEC has many [Read] and [Known, UNVERIFIED] points, SPEC §0, §10.3; a contradiction among them, or between A-MAN and Redis's documented behaviour, found in phase 2). Sum 1.00.

**Relation to H-F1″** (F-028 §6.4): consistent. The denotation is a state-based atomic machine with an environment clock; arguments are flat; observers need only polynomially bounded L₅-definable values (given P2); failure semantics fit FS-13, and the crash fits only at S level (as F-028 says, "FS-16's durable-only crash model" does not fit non-durable modes). Cost is acceptable "where the result built the witness-maintained structure it needs": here the structure is template-maintained without witnesses in observers.

### What would count against these predictions

- **`zrange` INDEX or `zrank` meeting O(log N + M) / O(log N) without any count or position structure**: evidence that FS-12.7 charges positional access more cheaply than §4 reads it.
- **The rank-descent TC failing for a reason other than `D`** (e.g. a well-formedness rule on TC tuples with arithmetic in the edge): evidence of a limit not listed here.
- **`ttl` failing semantically** despite P2: evidence that L-12 × L-105 is a semantic, not only a cost, gap.
- **A semantic failure** on obligations 1–10: evidence against H-F1″'s semantic clause for single-writer in-memory stores.
- **A need to use FS-16's own crash for Redis's crash**: evidence about G5 beyond §5.

## 7. What this phase does not claim

- No construction exists; every outcome above is a prediction.
- The Redis citations come from web-fetch extracts (SPEC §0) and must be re-checked against the live pages before a result relies on their wording.
- The predictions do not cover concurrency, MULTI/EXEC, replication, eviction, float scores, clock regression or AOF corruption, which SPEC §9 scopes out.
- A favourable result would show that C-5.6 can carry Redis's single-client sorted-set, expiry and persistence semantics as an S-level model with template-maintained order and position structures. It would not show that C-5.6 is cost-faithful for Redis in RAM time (χ = nc and Hyp-E are untested), that it accommodates Redis's multi-client behaviour, or that it generalises to unseen structures.
