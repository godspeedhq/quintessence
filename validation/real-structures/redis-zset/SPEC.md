# Real-structure test R-3: Redis sorted sets, key expiry and persistence modes (single client)

- **Date:** 2026-12-18.
- **Status:** phase 1 (specification). Written **before** any construction. No Lean was run. Nothing was committed.
- **Purpose:** a scoped **semantic** test of frozen C-5.6 v1 against a real in-memory structure with optional persistence, as recommended by `research/findings/F-028-stage-e-failure-analysis-C56.md` §8 item 4(3): "Redis sorted sets with TTL expiry and AOF or no-persistence modes. It tests rank and range indexes (G1), time as environment data (G8) and a volatile tier (G5)." The predictions are in `PREDICTION.md` (same folder), written after this file and before construction.
- **Not independent validation.** Redis is public and in the model's prior knowledge. The author of this specification read, **before** writing it, `validation/real-structures/README.md`, the two finished real-structure tests (`sqlite/`, `relational-tpcc/`: SPEC, PREDICTION, RESULT), F-028 (all), `validation/PROTOCOL.md` (all, including G-1..G-8), frozen C-5.6 (§0, Δ8–Δ10, §7, §8) and frozen C-4.12 FS-12 to FS-16. Every abstraction choice below that touches a known C-5.6 limit says so (§10), so a reader can judge whether the specification was tailored. The result of this test is regression-like evidence only (F-028 §8 item 4; PROTOCOL Stage E).
- **Isolation.** The sealed repository was not read, listed or hashed. No file outside `validation/real-structures/redis-zset/` was created or modified.
- **Format.** As `validation/real-structures/sqlite/SPEC.md`: sources, parameters, carrier, denotation and identity, operations and observers, failure and crash model, invariants, costs, obligations, scope, declared abstractions, example run. The general acceptance criteria 1–9 of `validation/disclosed/withheld/challenges-v3.md` and the grading rules G-1..G-8 of `validation/PROTOCOL.md` apply unchanged.

**Labels** (as in F-028 and the SQLite test): [Doc] behaviour stated by a fetched redis.io page, cited by key · [Def] definition of this specification · [Read] a reading of a Redis page where the page does not say it verbatim · [Assum] modelling assumption that no fetched Redis page states · [Known, UNVERIFIED (confidence)] behaviour known from memory (typically Redis source code), not on a fetched page · [IA] informal argument · [Unres] open question.

---

## 0. Sources

All pages were fetched on 2026-12-18 with a web-fetch tool. **Caveat:** the tool passes the page through a summarising model. For most pages below it returned what looks like the page's own markdown (including JSON metadata and code examples), so the quotations are near-verbatim; for [SS] it returned a summary with quotations. **Every quotation must be re-checked against the live page before a result relies on its exact wording** (the SQLite test missed two sentences in failure-mode sections; RESULT §10 item 1 there). No requested page failed to fetch.

| Key | Page | Used for |
|---|---|---|
| [ZADD] | https://redis.io/docs/latest/commands/zadd/ | options NX/XX/GT/LT/CH/INCR; return values; ±inf; 2^53 precision; same-score lexicographic order; complexity |
| [ZRANGE] | https://redis.io/docs/latest/commands/zrange/ | index, score, lex ranges; REV; LIMIT (and its O(N) note); WITHSCORES; complexity |
| [ZINCRBY] | https://redis.io/docs/latest/commands/zincrby/ | increment semantics; missing member as 0.0; wrong type; complexity |
| [ZREM] | https://redis.io/docs/latest/commands/zrem/ | removal; non-existing members ignored; complexity |
| [ZSCORE] | https://redis.io/docs/latest/commands/zscore/ | nil cases; O(1) |
| [ZRANK] | https://redis.io/docs/latest/commands/zrank/ | 0-based rank; WITHSCORE; nil cases; O(log(N)); pointer to ZREVRANK |
| [ZCOUNT] | https://redis.io/docs/latest/commands/zcount/ | count by score; O(log(N)) "because it uses elements ranks" |
| [ZPOPMIN] | https://redis.io/docs/latest/commands/zpopmin/ | count semantics, reply order, O(log(N)*M) |
| [ZRRS] | https://redis.io/docs/latest/commands/zremrangebyscore/ | removal by score; O(log(N)+M) |
| [ZRRR] | https://redis.io/docs/latest/commands/zremrangebyrank/ | removal by rank, negative indexes; O(log(N)+M) |
| [EXP] | https://redis.io/docs/latest/commands/expire/ | EXPIRE options; what clears and keeps a timeout; non-positive timeout deletes; expire accuracy; absolute timestamps; passive and active expiry; DEL synthesized in AOF |
| [PEXP] | https://redis.io/docs/latest/commands/pexpire/ | millisecond form; its example (`PEXPIRE mykey 1500` then `TTL` → 2, `PTTL` → 1500) |
| [TTL] | https://redis.io/docs/latest/commands/ttl/ | −2 / −1 / seconds |
| [PERS] | https://redis.io/docs/latest/commands/persist/ | PERSIST semantics and returns |
| [P] | https://redis.io/docs/latest/operate/oss_and_stack/management/persistence/ | RDB, AOF, no persistence, RDB+AOF; snapshotting; appendfsync always/everysec/no; truncated and corrupted AOF; log rewriting (Redis ≥ 7.0 multi-part AOF, and < 7.0); which file is loaded at restart; atomic rename of RDB |
| [SS] | https://redis.io/docs/latest/develop/data-types/sorted-sets/ | ordering rules; skip list + hash table; ZCARD O(1) (command table); memcmp lexicographic comparison |
| [KS] | https://redis.io/docs/latest/develop/using-commands/keyspace/ | WRONGTYPE; SET overwrites any type; key created on first element and deleted on last; expiration resolution 1 ms; expiry stored absolutely in RDB and AOF; passive and active expiry; "you never read it" |

**Pages not fetched** (their commands are specified by the reading named in each place): ZREVRANK, ZPOPMAX, ZRANGEBYSCORE, ZRANGEBYLEX, ZLEXCOUNT, ZCARD, PTTL, EXPIREAT, PEXPIREAT, DEL, SET, BGSAVE, BGREWRITEAOF, MULTI/EXEC, and `redis.conf`. Where a behaviour comes only from memory of Redis's source code it is labelled [Known, UNVERIFIED].

**Discrepancies and gaps found in the fetched pages (recorded, not resolved):**
- [ZADD] says "`NX` and `XX` are mutually exclusive, as are `GT` and `LT`". It does not say whether `NX` may be combined with `GT` or `LT`. §4.1 treats that combination as a syntax error [Known, UNVERIFIED (high): Redis replies "GT, LT, and/or NX options at the same time are not compatible"].
- No fetched page says what `ZADD … INCR` or `ZINCRBY` does when the result is not a number (`+inf` plus `-inf`). §4.1 gives it an error with no state change [Known, UNVERIFIED (high): "resulting score is not a number (NaN)"].
- [TTL] does not state how milliseconds are rounded to seconds. [PEXP]'s example (`PEXPIRE mykey 1500`, then `TTL mykey` → `2`, then `PTTL mykey` → `1500`) excludes rounding down. §4.2 uses round-half-up (§10.3).
- [ZRANGE] says of BYLEX: "The reply is unspecified when the elements have different scores." §4.2 fixes one deterministic reply (§10.3).
- [ZPOPMIN] does not say what a negative `count` does; it is outside the argument domain here (§4.1).
- The code-example metadata of [ZADD] and [ZRANGE] truncates complexities to "O(log(N)"; the command metadata gives the full strings, which are used.

---

## 1. Parameters

Fixed for the life of an instance (G-5 applies):

| Parameter | Values in scope | Source |
|---|---|---|
| Persistence mode `pm` | `NONE`; `RDB`; `AOF(f)`; `RDB+AOF(f)`, with `f ∈ {always, everysec, no}` | [P] ("RDB", "AOF", "No persistence", "RDB + AOF"); [P] "How durable is the append only file?" |
| AOF layout | Redis ≥ 7.0 multi-part AOF (base file, incremental files, manifest) | [P] "Since Redis 7.0.0, Redis uses a multi part AOF mechanism" |
| `aof-load-truncated` | enabled | [P]: "the default configuration is to continue regardless of the fact the last command in the file is not well-formed" |
| everysec window `δ` | 1000 ms | [P]: "you may lose 1 second of data if there is a disaster" |
| Time unit | milliseconds, integer | [KS]: "the expire time resolution is always 1 millisecond" |

Save points (`save 60 1000`, [P]) are **not** a parameter: when a snapshot starts is an environment choice (§5.1), so every save-point configuration is covered.

Out of scope (recorded, no obligation): Redis < 7.0 AOF rewrite (single file plus in-memory rewrite buffer, [P] "Redis < 7.0"); the BACKUP command family ([P], Redis 8.10); `preload-file`; replication; cluster.

---

## 2. Carrier / concrete state

### 2.1 Values [Def]

- `Key`, `Member`: byte strings (`Str`). [KS]: "Redis actually implements *binary-safe* keys … The empty string is also a valid key."
- `Score := {−∞} ∪ ℤ ∪ {+∞}` (**extended integers**, §10.1). Order `<` on `Score`: `−∞ < z < +∞` for every integer `z`, integers by value. Addition `⊕`: integer addition on integers; `±∞ ⊕ z = ±∞`; `+∞ ⊕ +∞ = +∞`; `−∞ ⊕ −∞ = −∞`; `+∞ ⊕ −∞` and `−∞ ⊕ +∞` are **undefined** (NaN).
- `Time := ℤ` (milliseconds since the Unix epoch).
- **Element order** `≺` on `Score × Member` [Doc, [SS], [ZADD]]: `(s, m) ≺ (s′, m′)` iff `s < s′`, or `s = s′` and `m <_b m′`, where `<_b` compares "as array of bytes" ([ZADD]; [SS]: "compared with the C `memcmp` function"); a proper prefix is smaller [Read: memcmp on the common length, then length]. Within one set members are distinct, so `≺` is a strict total order on a set's elements.

### 2.2 Layer M: memory (volatile) [Def]

- `DB : Key ⇀ Entry`, a finite map. `Entry := (val, exp)`, with
  - `val ∈ ZSet ⊎ Str`: `ZSet` is a **non-empty** finite map `Member ⇀ Score`; `Str` is an opaque string value, present only so that WRONGTYPE behaviour is specified ([KS]);
  - `exp ∈ Time ∪ {none}`: the absolute expiry time, `none` for a persistent key ([EXP]: "Keys expiring information is stored as absolute Unix timestamps (in milliseconds …)").
- `DB` may contain keys whose `exp` has passed and that have not yet been removed ([KS]: "An expired key can therefore stay in memory for a short time after its timeout, but you never read it").
- `card(z)`, the number of members of `z`.

### 2.3 Layer T: the clock (environment) [Def]

`now : Time`, set only by the environment action `tick` (§5.1). The clock survives a crash ([EXP]: "the time is flowing even when the Redis instance is not active").

### 2.4 Layer F: files (durable) and OS buffers [Def]

Each file has a **durable** content, a queue of **OS-pending** appends or writes (survive a process crash, not a power loss), and its existence. Redis-side buffers are in layer V.

- **RDB:** `rdb`: absent, or a **snapshot**, i.e. a `DB` image (§2.2). `rdb_tmp`: the temporary file a snapshot is being written to. [P]: "The child starts to write the dataset to a temporary RDB file … When the child is done writing the new RDB file, it replaces the old one"; "it uses a temporary name and is renamed into its final destination atomically using rename(2) only when the new snapshot is complete".
- **AOF (multi-part):** a **manifest** `man = (base, [incr₁, …, incr_k])` naming one base file (at most one, [P]) and a list of incremental files. A base file holds a `DB` image (its format, RDB or AOF, is abstracted: [P] "an initial (RDB or AOF format) snapshot"). An incremental file holds a sequence of **records** (§2.5). `man_tmp`: a temporary manifest. [P]: "Redis will use a temporary manifest file to track the newly generated base file and incremental file. When they are ready, Redis will perform an atomic replacement operation to make this temporary manifest file take effect."

### 2.5 Records [Def; Doc where marked]

A record is the replayable form of one executed write command. `apply(r, DB) = DB′` is a total deterministic function; `rec(cmd, σ)` is the record the command `cmd` produces at state `σ`, chosen so that `apply(rec(cmd, σ), DB_σ) = DB_{σ′}` for the command's post-state `σ′`.
- Relative expiries are recorded as **absolute** times [Doc, [KS]: "Redis stores the expiration as an absolute Unix timestamp and saves it in RDB and AOF files"]. So `EXPIRE k s` at time `t` is recorded as "set `exp(k) := t + 1000·s`".
- A key removed because it expired is recorded as `DEL k` [Doc, [EXP]: "when a key expires, a `DEL` operation is synthesized in both the AOF file and … replicas"].
- The byte format of records ("the same format as the Redis protocol itself", [P]) is abstracted.
- A command that fails, or a successful command that changes nothing (e.g. `ZREM` of absent members, `ZADD` aborted by its options), produces **no** record [Read of [P]: "every time Redis receives a command that changes the dataset … it will append it to the AOF"].

### 2.6 Layer V: volatile process state [Def]

`DB` (layer M); `buf`: records not yet handed to the OS; `ack : list of (record index, Time)` (when each record's command was acknowledged); the state of an in-progress snapshot (`snap`, the image captured at fork) and of an in-progress AOF rewrite (`rw`); `up : Bool` (the process is running).

---

## 3. Abstract denotation and identity semantics

**Logical view** [Def]: a key is **live** at time `now` iff `exp = none` or `now ≤ exp` (§10.3 for the boundary).

`view(σ) := { k ↦ val : DB(k) = (val, exp), k live at now }`, together with `ttl_view(σ) := { k ↦ exp : k live }`.

Every client-visible reply is a function of `(view, ttl_view, now)` only. In particular, whether an expired key is still physically in `DB` is **not** observable through any client command ([KS]: "you never read it").

**Three model views** (as in the SQLite test):
- `view(σ)`, as above;
- `durable_view(σ)`: the logical view, at the current `now`, of the state that `restart` (§5.4) would build from the **durable** file contents alone (a power loss in which no pending write lands);
- `app_view(σ)`: the same after a process crash (every OS-pending write lands, `buf` is lost).

**Identity semantics** [Def]:
- Two states are the same iff `view`, `ttl_view`, `now`, `durable_view` and `app_view` are equal.
- A key's identity is its name (a `Str`); a member's identity within a set is its byte string. There are **no** entities (`ents(s) = ∅`, FS-13).
- **Not observable:** the skip list and hash table ([SS] "dual-ported data structure containing both a skip list and a hash table") and any small-set encoding; which expired keys are still in memory; `buf`, the files and the manifest (only through `durable_view`, `app_view` and cost); the order of keys.

---

## 4. Operations

The interface is Redis's command interface for the commands in scope, with arguments already parsed into the values of §2.1. Parse errors of argument **strings** (e.g. a score that is not a number) are out of scope: an argument either is a well-typed value or is not sent. Option combinations that Redis rejects are kept, as the error `Syntax`.

Notation: `Result = Ok(ret) | Err(label)`; an `Err` leaves the state unchanged and writes no record. Where several errors apply, the first in the listed order wins. `Nil` is a **success** return value, distinct from every other return (G-8 is not needed).

**Lazy expiry inside writes** [Doc, [KS]: "Passively: when a command accesses a key that has expired, Redis deletes it and treats it as missing"]. Every write command below first applies `reclaim({k})` (§5.1) to each key it names that is physically present and not live; the synthesized `DEL k` record precedes the command's own record. The command then sees the key as absent.

### 4.1 Write commands (operations)

Every write command requires `up`; otherwise it fails `Down` (priority 0).

| Operation | Returns | Errors (priority order) | Effect |
|---|---|---|---|
| `zadd(k, cond ∈ {−, NX, XX}, cmp ∈ {−, GT, LT}, ch : Bool, incr : Bool, pairs : Seq(Score × Member))`, `pairs` non-empty, members pairwise distinct (domain, §10.3) | `Int` (no `incr`), or `Score \| Nil` (`incr`) | `Syntax` if `cond = NX ∧ cmp ≠ −` [Known, UNVERIFIED (high)] or `incr ∧ |pairs| ≠ 1` [Doc, [ZADD]: "Only one score-member pair may be given"]; `WrongType` if `k` holds a `Str` [Doc, [ZADD]: "If the key exists but does not hold a sorted set, an error is returned"]; `NaN` if `incr` and `old ⊕ s` is undefined [Known, UNVERIFIED (high)] | Per pair `(s, m)`, with `old` the current score of `m` (absent if not a member) and `new := old ⊕ s` if `incr` (`0 ⊕ s` if absent: [ZINCRBY] "as if its previous score was 0.0"), else `new := s`: if `m` absent: skip if `cond = XX`, else **add** `m ↦ new` ([ZADD]: GT/LT "Does not prevent adding new members"). If `m` present: skip if `cond = NX`, or `cmp = GT ∧ ¬(new > old)`, or `cmp = LT ∧ ¬(new < old)`; else set `m ↦ new`, counted **updated** iff `new ≠ old` [Read of [ZADD] "added plus updated"]. Return: with `incr`, `new`, or `Nil` if the pair was skipped ([ZADD]: "Nil reply: if the operation was aborted because of a conflict with one of the XX/NX/LT/GT options"); without `incr`, the number added, or added + updated if `ch`. A key is created only if a member is added ([KS]); `exp` is unchanged ([EXP]: operations that "alter the value … will leave the timeout untouched") |
| `zincrby(k, d : Score, m)` | `Score` | `WrongType`; `NaN` | `= zadd(k, −, −, false, true, [(d, m)])`, whose return is never `Nil` [Doc, [ZINCRBY]] |
| `zrem(k, ms : Set(Member))`, `ms ≠ ∅` | `Int` | `WrongType` [Doc, [ZREM]] | Removes the members present; returns their number ("not including non-existing members"). If the set becomes empty, the key is deleted ([KS]: "deletes the key when you remove the last element"), and with it its `exp` |
| `zpopmin(k, c : Int)`, `zpopmax(k, c)`, domain `c ≥ 0` (default 1) | `Seq(Member × Score)` | `WrongType` [Read] | Removes the `min(c, card)` least (resp. greatest) elements under `≺` and returns them, least first for `zpopmin` ([ZPOPMIN]: "the one with the lowest score will be the first"); greatest first for `zpopmax` [Read, by symmetry; ZPOPMAX page not fetched]. Key deleted if emptied. Absent key: `[]` |
| `zremrangebyscore(k, lo, hi : Bound)` | `Int` | `WrongType` [Read] | Removes every element whose score lies in the score range `[lo, hi]` (§4.3); returns the number removed. Key deleted if emptied [Doc, [ZRRS]] |
| `zremrangebyrank(k, i, j : Int)` | `Int` | `WrongType` [Read] | Removes the elements with ranks in `norm(i, j, card)` (§4.3); returns the number removed [Doc, [ZRRR]; out-of-range rules read from [ZRANGE]] |
| `expire(k, s, opt)`, `pexpire(k, ms, opt)`, `pexpireat(k, at, opt)`, `opt ∈ {−, NX, XX, GT, LT}` | `0 \| 1` | — | If `k` is not live: `0` ([EXP]: "the key doesn't exist"). Let `new := now + 1000·s`, `now + ms`, or `at`, and `cur := exp(k)` with `none` read as `+∞` for GT/LT ([EXP]: "A non-volatile key is treated as an infinite TTL"). Return `0`, no change, if `opt = NX ∧ cur ≠ none`, `opt = XX ∧ cur = none`, `opt = GT ∧ ¬(new > cur)`, or `opt = LT ∧ ¬(new < cur)` [Doc, [EXP]; options checked first: Known, UNVERIFIED (medium)]. Else, if the timeout is non-positive (`s ≤ 0`, `ms ≤ 0`) or `at < now`, **delete** `k` and return `1` ([EXP]: "will result in the key being deleted rather than expired"; the return value 1 and "`at < now`" for "in the past" are [Read]). Else `exp(k) := new`, return `1`. The record holds the absolute `new` (§2.5) |
| `persist(k)` | `0 \| 1` | — | `1` and `exp(k) := none` if `k` is live with `exp ≠ none`; else `0` [Doc, [PERS]] |
| `del(ks : Set(Key))`, `ks ≠ ∅` | `Int` | — | Deletes the live keys among `ks`; returns their number [Doc, [KS]]. (Its effect on non-live keys is a `reclaim`, not counted) |
| `set(k, v : Str)` | `OK` | — | `DB(k) := (v, none)`, whatever `k` held ([KS]: "SET is the exception: it overwrites the key whatever type it held before"; [EXP]: SET clears the timeout). No other SET option is in scope |

### 4.2 Read commands (observers; total; read `view`, `ttl_view`, `now`)

Every observer returns the tag `WRONGTYPE` (an output value distinct from every success value) where the key holds a `Str` and the command is a sorted-set command ([KS]); the tag `DOWN` if `¬up`.

| Observer | Output |
|---|---|
| `zscore(k, m)` | the score, or `∅` if `k` or `m` is absent [Doc, [ZSCORE]] |
| `zcard(k)` | `card`, or `0` if absent [Read; ZCARD page not fetched] |
| `zrank(k, m, ws : Bool)`, `zrevrank(k, m, ws)` | the 0-based position of `m` in `≺` order (resp. reversed), with its score if `ws`; `∅` if absent [Doc, [ZRANK]; ZREVRANK by [ZRANK]'s pointer, Read] |
| `zcount(k, lo, hi)` | the number of elements with score in `[lo, hi]` [Doc, [ZCOUNT]] |
| `zrange(k, a, b, by ∈ {INDEX, SCORE, LEX}, rev : Bool, lim : (Int × Int) \| −, ws : Bool)` | §4.3. `SYNTAX` tag if `lim ≠ −` and `by = INDEX` ([ZRANGE]: LIMIT "Requires `BYSCORE` or `BYLEX`"), or if `ws` and `by = LEX` [Known, UNVERIFIED (medium)] |
| `ttl(k)`, `pttl(k)` | `−2` if `k` is not live; `−1` if live with `exp = none`; else `pttl = exp − now` and `ttl = ⌊(exp − now + 500)/1000⌋` [Doc, [TTL] for −2/−1; rounding §10.3] |
| `exists(k)`, `type(k)` | `1`/`0`; `"zset"`, `"string"` or `"none"` [Doc, [KS]] |
| `durable_view()`, `app_view()` (model observers) | as §3 |

### 4.3 Ranges [Doc, [ZRANGE] unless marked]

- **Score bounds.** `Bound := (s : Score, excl : Bool)`. `s` satisfies the lower bound `(l, e)` iff `l < s ∨ (¬e ∧ l = s)`, and the upper bound `(h, e)` iff `s < h ∨ (¬e ∧ s = h)` ("prefixing the score with the character `(`" makes it exclusive; `-inf`, `+inf` allowed).
- **Lex bounds.** `LBound := −` | `+` | `(m, excl)`, with `−` below and `+` above every string ([ZRANGE]: "positive and negative infinite strings").
- **Index normalisation** `norm(a, b, n)` [Doc + Read]: `a′ := a + n` if `a < 0`, else `a`; `b′` likewise; `a′ := max(a′, 0)` [Read: not stated]; if `a′ > b′` or `a′ ≥ n`, the range is empty ("If `<start>` is greater than either the end index of the sorted set or `<stop>`, an empty list is returned"); else `b′ := min(b′, n − 1)` ("Redis will use the last element").
- **`zrange` result.** Let `E` be the elements of `k` in `≺` order (reversed if `rev`).
  - `INDEX`: `E[norm(a, b, |E|)]`.
  - `SCORE`: the elements of `E` whose score satisfies lower bound `a` and upper bound `b`; with `rev`, `a` is the **upper** and `b` the **lower** bound ("`<start>` is the highest score to consider").
  - `LEX`: the elements of `E` whose member lies between `a` and `b` under `<_b` (`rev`: `a` upper). When the scores differ, Redis's reply "is unspecified"; this specification fixes this filter as the reply (§10.3).
  - `lim = (o, c)`, domain `o ≥ 0`: skip `o` matching elements and return up to `c`, all if `c < 0` ("A negative `<count>` returns all elements from the `<offset>`").
  - `ws`: each element with its score.
- Absent key: `[]` or `0`.

### 4.4 Atomicity of steps

Each client command is one atomic step, as in Redis's single-threaded execution [Read of [P]: "every time Redis receives a command that changes the dataset … it will append it to the AOF"; single client, §9]. Under `appendfsync always`, the command's step **ends** with the write and fsync of its record, before the reply ([P]: "a single write and a single fsync (before sending the replies)"); a crash between the dataset change and the fsync is a crash before the reply. Persistence work (§5.1) consists of separate environment steps, and a crash may occur between any two steps.

---

## 5. Failure and crash model

### 5.1 Environment actions

| Action | Effect |
|---|---|
| `tick(t)` | `now := t`. Domain: `t ≥ now` (A-clock, §10.2). Under `everysec`, fails `FsyncDue` if some record acknowledged at a time `≤ t − δ` is not durable (A-ES, §10.2) |
| `reclaim(K : Set(Key))` | For each `k ∈ K` physically present and not live: remove it from `DB`, append `DEL k` to `buf` (if AOF is on). Models both passive and active expiry ([EXP] "How Redis expires keys"); `view` is unchanged (§6, I4) |
| `aof_write()` | moves `buf` into the current incremental file's OS-pending queue (`write(2)`) |
| `aof_fsync()` | makes the current incremental file's pending appends durable. Under `everysec` this is the background fsync ([P]: "fsync is performed using a background thread"); under `no` it models the OS's own flush ([P]: "Normally Linux will flush data every 30 seconds with this configuration, but it's up to the kernel's exact tuning") |
| `bgsave_fork()` | `snap := DB` (point-in-time image; [P] "point-in-time snapshots"; "Redis forks") |
| `bgsave_write()`, `bgsave_fsync()` | write `snap` to `rdb_tmp`; make it durable (§10.2, A-RDB) |
| `bgsave_rename()` | `rdb := rdb_tmp`, atomically ([P]: "renamed into its final destination atomically using rename(2)") |
| `rw_start()` | AOF rewrite, Redis ≥ 7.0 ([P] "How it works"): `rw.snap := DB`; **open a new incremental file**; subsequent records go to it. "If the rewriting fails, the old base and increment files (if there are any) plus this newly opened increment file represent the complete updated dataset" — so the live manifest is extended by the new incremental file (A-MAN, §10.2) |
| `rw_write()`, `rw_fsync()` | write `rw.snap` as a new base file; make it durable |
| `rw_tmpman()` | write and persist `man_tmp = (new base, [new incr])` ([P]: "build a temp manifest, and persist it") |
| `rw_swap()` | `man := man_tmp`, atomically ([P]: "atomic exchange of the manifest files"); old files are garbage (cleanup is not observable) |
| `crash(app)` | the process dies; every OS-pending operation lands; `buf`, `snap`, `rw` and `DB` are lost; `up := false` |
| `crash(power, sel)` | every OS-pending operation lands or not as `sel` says. An AOF file's pending appends land as a **prefix**, whose last record may be **torn** (A-AOF, §10.2). `rdb_tmp`, `man_tmp` and an unsynced base file may be lost or torn. Layer V is lost; `up := false` |
| `restart()` | §5.4; `up := true` |

`BGSAVE` and `BGREWRITEAOF` as client commands, the save-point trigger and the auto-rewrite trigger are all modelled by the environment choosing when to start these steps. A snapshot and a rewrite never run at the same time ([P]: "Redis >= 2.4 makes sure to avoid triggering an AOF rewrite when an RDB snapshotting operation is already in progress"): `bgsave_fork` fails `Busy` while `rw` is active, and `rw_start` fails `Busy` while `snap` is active [Def; the scheduling of a deferred BGREWRITEAOF is not modelled].

### 5.2 What the model excludes (Redis documents them, or they are outside a single-client semantic test)

| Excluded event | Redis's statement or reason |
|---|---|
| An AOF corrupted "with invalid byte sequences in the middle" | Redis "will complain at startup and will abort" ([P]); recovery needs `redis-check-aof` and "may" discard data. Excluded as FA-6-like corruption |
| A clock that moves backwards, or files moved between machines with different clocks | [EXP]: "For expires to work well, the computer time must be taken stable … funny things may happen". Excluded by A-clock |
| `fsync` that lies, lost writes | not discussed on the fetched pages; excluded as in the SQLite test |
| Disk full, failed fork, failed rewrite with retries | [P] mentions "repeated failures and retries of an AOF rewrite"; a failed rewrite equals a crash of the child, which §8 obligation 8 covers; the retry limiter is not modelled |
| Eviction (`maxmemory`) | [KS] "Expiration and eviction": a different mechanism; out of scope |

### 5.3 Restart (`restart()`) [Doc + Read]

1. If AOF is enabled (`AOF(f)` or `RDB+AOF(f)`): "the AOF file will be used to reconstruct the original dataset since it is guaranteed to be the most complete" ([P]). `DB :=` the base image, then `apply` each record of `incr₁ … incr_k` in order. A torn last record is discarded ([P]: "just discarding the last non well formed command in the file").
2. Else, if `pm = RDB` and `rdb` exists: `DB := rdb`.
3. Else `DB := ∅`.

Keys whose `exp < now` may be loaded; they are not live (§3), so whether restart drops them is unobservable [Read].

### 5.4 Crash semantics (required abstract guarantees)

Let `M₀ = ∅, M₁, …, M_n` be the successive physical `DB` states produced by the write commands and `reclaim` steps of an execution (one per record); `a` the index of the last write command acknowledged before the crash; `t_c` the time of the crash; for `everysec`, `a_δ` the index of the last write command acknowledged at a time `≤ t_c − δ`. After the crash and a completed `restart` at any time `t ≥ t_c`, the following must hold, with `L(M, t)` the logical view of `M` at time `t`:

| Mode | Guarantee | Source |
|---|---|---|
| every mode | `view = L(M_j, t)` for some `j` (**whole-command atomicity, prefix consistency**). No command is partly applied, and no later command survives without every earlier one | [P] truncated AOF: "consistent data representing a given point-in-time version of the dataset" [Read: extended to every mode] |
| `NONE` | `j = 0` (empty) | [P] "No persistence" |
| `RDB` | `j` = the fork point of the last snapshot whose `bgsave_rename` landed (`0` if none). Every write after it is lost, acknowledged or not | [P]: "you should be prepared to lose the latest minutes of data"; "kill -9 … the latest data written to Redis will be lost" |
| `AOF(always)` | `j ≥ a`, for both crash kinds | [P]: fsync "before sending the replies" |
| `AOF(everysec)` | `j ≥ a_δ`, for both crash kinds (under A-ES) | [P]: "you can only lose one second worth of writes"; "may be old up to one second with the default AOF fsync policy" |
| `AOF(no)` | `j ≥ b`, where `b` is the last record made durable by an `aof_fsync` or a rewrite. No bound in time | [P]: "it's up to the kernel's exact tuning" |
| `RDB+AOF(f)` | as `AOF(f)` | [P]: AOF used at restart |

The time bound for `everysec` is a statement over **modelled** time (`tick`), not wall-clock time.

---

## 6. Invariants

Each must hold in every reachable state, between any two steps.

1. **Non-empty sets.** No key holds an empty `ZSet` ([KS]: "deletes the key when you remove the last element").
2. **One value per key.** `DB` is a map; a key holds a `ZSet` or a `Str`, never both ([KS]: "Each key holds one value of one type").
3. **Unique members.** A `ZSet` is a map, so each member occurs once ([SS]: "B and A strings can't be equal since sorted sets only have unique elements").
4. **Reclaim is invisible.** `reclaim` changes neither `view` nor `ttl_view` (it removes only non-live keys), under A-clock.
5. **Record correctness.** For every record `r_i`, `apply(r_i, M_{i−1}) = M_i`, with absolute expiry times; replaying the whole record history from `∅` gives the current `DB` (when AOF has been on from the start).
6. **Manifest.** The live manifest names a durable base file (or none) and incremental files whose concatenated durable records, replayed on the base, give some `M_j` (I5); `man` changes only by `rw_start`'s extension and `rw_swap` (A-MAN).
7. **Snapshot.** A durable `rdb` equals `snap` of some completed `bgsave_fork`, i.e. some `M_j`; `rdb` changes only by `bgsave_rename`.
8. **Clock.** `now` never decreases (A-clock). Under `everysec`, no record acknowledged at a time `≤ now − δ` is non-durable (A-ES).
9. **Ordering.** Every reply that lists elements lists them in `≺` order (reversed for `rev`, `zpopmax`, `zrevrank`).

---

## 7. Cost guarantees

All bounds are those Redis documents, `N` the set's cardinality and `M` as each page defines it. They are stated uniformly in `N` (no fixed parameter). Redis's bounds count element operations; string comparison and copying cost in the length of members are not part of them.

| Command | Bound | Source |
|---|---|---|
| `zadd` | O(log N) per pair | [ZADD] "O(log(N)) for each item added" |
| `zincrby` | O(log N) | [ZINCRBY] |
| `zrem` | O(M · log N), M the members to remove | [ZREM] |
| `zscore`, `zcard` | O(1) | [ZSCORE]; [SS] command table |
| `zrank`, `zrevrank` | O(log N) | [ZRANK] |
| `zcount` | O(log N); explicitly **not** proportional to the range | [ZCOUNT]: "there is no need to do a work proportional to the size of the range" |
| `zrange` (all forms) | O(log N + M), M the elements returned; with `LIMIT o c`, O(log N + o + M) | [ZRANGE]: complexity line; "if `<offset>` is large, the sorted set needs to be traversed for `<offset>` elements … which can add up to O(N)" [Read: as O(log N + o + M)] |
| `zpopmin`, `zpopmax` | O(log N · M), M popped | [ZPOPMIN]; ZPOPMAX by symmetry [Read] |
| `zremrangebyscore`, `zremrangebyrank` | O(log N + M), M removed | [ZRRS], [ZRRR] |
| `expire`, `pexpire`, `ttl`, `persist` | O(1) | [EXP], [PEXP], [TTL], [PERS] |
| `del` of a sorted set | O(M), M its elements | DEL's complexity "O(N)" appears in [ZRANGE]'s example metadata; the per-element reading is [Known, UNVERIFIED (high)] |
| `exists`, `type`, `pexpireat`, `set` | O(1) [Known, UNVERIFIED (high)] | pages not fetched |
| AOF `always` | exactly 1 write and 1 fsync per write command (single client) | [P] |
| AOF `everysec` | at most one fsync per δ of modelled time on the steady path, plus those of rewrites | [P] "fsync every second" [Read] |
| Space | O(Σ_k (1 + card(k))) element entries in memory | [IA]; no fetched page states a space bound |

**Not bounded by Redis's documentation** (no obligation): `bgsave_fork` and `rw_start` ([P]: "fork() can be time consuming if the dataset is big"); `restart` (replay is linear in the files' records [IA]); active expiry's work per cycle (the algorithm's constants are not on the fetched pages).

---

## 8. Proof obligations

1. **Logical semantics.** Every operation of §4.1 moves `view`/`ttl_view` exactly as specified, every observer of §4.2 equals its definition, every error arises under exactly its condition and priority, and every failure leaves the state unchanged and writes no record.
2. **Order and ranges.** Every listing is in `≺` order (I9). Consistency lemmas: `zrange(k, r, r)` is the member of rank `r`; `zcount(k, lo, hi) = |zrange(k, lo, hi, SCORE)|`; `zrank(k, m) + zrevrank(k, m) = card − 1`; `norm` matches the three [ZRANGE] sentences; `LIMIT` composes with `rev`.
3. **ZADD option table.** For every combination of `cond`, `cmp`, `ch`, `incr` and every (absent, present-lower, present-equal, present-higher) state of a member, the outcome and return match §4.1, including `Nil` exactly when an `incr` pair is skipped.
4. **Key lifecycle and TTL rules.** Empty sets never persist (I1); `zadd`, `zincrby`, `zrem` (non-emptying) and the range removals keep `exp`; `del`, `set`, emptying and expiry remove it; `persist`; non-positive timeouts delete; NX/XX/GT/LT for `expire` with `none` read as `+∞`.
5. **Expiry.** A key is visible iff live; `reclaim` is invisible (I4); after `tick`, every key with `exp < now` is absent from every reply; the `ttl` rounding and the `pexpire` example of [PEXP] hold.
6. **Replay determinism.** I5; replay at a later time `t` gives `L(M_n, t)`, so time flows while the server is down ([EXP]). Replaying the records of an expired key's `DEL` and of absolute `exp` gives the same view as never having reclaimed it.
7. **Crash semantics** (§5.4), for every crash point and every `sel`, for every mode. **Counterexample obligations:** (a) `everysec`: an acknowledged write lost after a power crash; (b) `RDB`: an acknowledged write lost after a crash of either kind; (c) `NONE`: everything lost; (d) `no`: an acknowledged write older than any fixed bound lost.
8. **Rewrite and snapshot safety.** A crash at any step of a snapshot or a rewrite leaves the §5.4 guarantee intact; a completed rewrite does not change `durable_view` (`replay(new base + new incr) = replay(old files)` at the same time); a completed snapshot's `rdb` is the fork-point image.
9. **Necessity counterexamples.** (a) Without A-RDB (rename before the temporary file is durable), some power crash leaves no valid `rdb` although one existed before. (b) Without A-MAN (records of an older incremental file not durable when a newer one receives durable records), some power crash produces a state that is no `M_j` (a hole in the prefix). (c) If relative expiries were recorded as relative times, some restart after a delay would make an expired key live again, contradicting [EXP]/[KS]. (d) Without A-clock, state whether some execution makes `reclaim` observable (an expired, unreclaimed key becoming live again), and give it if so.
10. **Torn tail.** Under §5.1's torn fate, restart discards exactly the torn last record, and the result is whole (§5.4 first row).
11. **Costs expressed** (§7), proved or marked unproved; the `everysec` window as an S-level statement over modelled time (G-1(b)).
12. **Assumption ledger.** Every assumption the proofs use is listed against §5.1–§5.2 and §10.2.

---

## 9. Scope: what is abstracted away, and what Redis does there (recorded)

| Abstracted or excluded | What Redis does (cited where fetched) | Why excluded |
|---|---|---|
| Many clients, pipelining, group commit | [P]: "if there are multiple parallel writes Redis will try to perform a single fsync operation" | F-028 G2: single client, commands one at a time |
| MULTI/EXEC | not fetched | optional in the brief; omitted to keep the test semantic and small |
| IEEE-754 doubles, NaN handling, scores outside ±2^53 | [ZADD]: "Redis represents larger integers and fractions in exponential form internally, so you may get only an approximation" | §10.1 |
| Duplicate members within one `ZADD` | undocumented on the fetched pages | domain restriction (§10.3) |
| Other data types, SET options, RENAME, COPY, `*STORE` commands, ZUNION/ZINTER, blocking pops, ZRANDMEMBER, ZSCAN, KEYS, SCAN, DBSIZE, RANDOMKEY | [KS], [EXP] mention RENAME transferring the TTL and `*STORE` clearing it | narrower test; the TTL rules they exercise are covered by `set` and `del` |
| Small-set encodings (listpack) | not on the fetched pages | unobservable (§3) |
| Replication, keyspace notifications, eviction | [EXP] replication paragraph; [KS] | outside single-instance semantics |
| Redis < 7.0 AOF rewrite; RDB preamble in AOF; BACKUP family | [P] | §1 |
| Record and file byte formats | [P]: "the same format as the Redis protocol itself" | abstracted (§2.5) |
| Exact active-expiry algorithm | [EXP]: "periodically, Redis tests a few keys at random amongst the set of keys with an expiration" | demonic `reclaim` covers it |

## 10. Declared abstractions and assumptions (with their relation to C-5.6)

### 10.1 Scores: extended integers (flagged)

Redis scores are IEEE-754 doubles ([ZADD]: "a double 64-bit floating-point number"). This specification uses `{−∞} ∪ ℤ ∪ {+∞}` instead.
- **Agreement range** [Doc]: "This format precisely represents integers between `-(2^53)` and `+(2^53)`, inclusive" ([ZADD]). On executions in which every score argument and every sum computed by `incr`/`zincrby` is an integer of absolute value at most 2^53, or ±∞, every reply of this specification equals Redis's [IA: ordering, equality and addition of such doubles are exact]. Outside that range, and for any fractional score, the specification is exact where Redis rounds; that difference is declared, not modelled.
- **Why not rationals as pairs `(p, q)`, `q > 0`** [IA]. Order is expressible without division (`p/q < p′/q′` iff `p·q′ < p′·q`, and Β₅ has `·`). But a pair is not a canonical value: equal scores with different representations break value equality, which `zadd`'s "updated iff `new ≠ old`" (CH), GT/LT ties, the same-score lexicographic order and any hash lookup by score need. Normalising needs `gcd`, i.e. division, which Β₅ lacks (C-5.6 L-12). Doubles are dyadic rationals `m·2^e`, whose exact sum also needs normalisation, and IEEE rounding needs division or shifts.
- **Disclosure.** The author knew C-5.6's Β₅ (L-12 amended: no division, remainder, floats) when choosing integers. Integers are chosen because they are the documented exact subset of doubles, and because rationals would make equality non-canonical; the choice also avoids L-12, and a reader should weigh it as tailored in that respect. A float-faithful variant would be graded on a declared fixed-point reading (F-028 G3(b)).
- `±∞` are values of the domain; `+∞ ⊕ −∞` is the error `NaN` (§4.1).

### 10.2 Environment and device assumptions

- **A-clock** [Assum, supported by [EXP]'s "the computer time must be taken stable"]: `tick` never decreases `now`.
- **A-ES** [Assum]: under `everysec`, the background fsync is scheduled so that no acknowledged record stays non-durable for more than `δ` of modelled time; encoded as `tick`'s `FsyncDue` guard (§5.1). [P] promises the window but also says the main thread "will try hard"; the strict window is this specification's reading, declared.
- **A-AOF** [Assum, supported by [P]: "The AOF log is an append-only log, so there are no seeks, nor corruption problems if there is a power outage. Even if the log ends with a half-written command …"]: pending appends to an AOF file land as a prefix, possibly with a torn last record. Garbage beyond the end of a file is excluded.
- **A-RDB** [Assum]: `bgsave_rename` follows `bgsave_fsync`, and a rename is durable once it lands. No fetched page says whether Redis fsyncs the temporary RDB file before `rename(2)`. Its necessity is obligation 9(a). (The SQLite test found that an assumption of this kind, A-create, was in fact documented on a failure-mode page the phase-1 fetch missed; the same may hold here.)
- **A-MAN** [Assum]: when `rw_start` opens a new incremental file, the previous incremental files are durable and the extended manifest is persisted before any record is written to the new file. [P] states the consequence ("the old base and increment files … plus this newly opened increment file represent the complete updated dataset") but not the sync points. Necessity is obligation 9(b) [Unres U-R1: whether Redis fsyncs the previous incremental file when it opens a new one].
- **One crash kind per event**, app or power; repeated crashes, including during restart, are allowed.
- **U-R2** [Unres]: whether, under `everysec` and `no`, a command's record is handed to the OS (`write(2)`) before its reply. [P] states this only for `always`. The specification therefore gives `everysec` the same window for both crash kinds and does not require `app` crashes to lose nothing.

### 10.3 Readings that make the format total and deterministic

1. **Boundary of expiry.** Live iff `now ≤ exp`. [EXP] gives "the expire error is from 0 to 1 milliseconds", which allows either boundary; FS-13 observers are functions, so one is fixed [Read; Known, UNVERIFIED (medium): Redis tests "now > when" for expiry].
2. **`ttl` rounding.** `⌊(exp − now + 500)/1000⌋`, round half up. Consistent with [PEXP]'s example (1500 ms → 2) and [KS]'s (`set key 100 ex 10` then `ttl key` → 9, after some delay); rounding down is excluded by [PEXP]; rounding up would also fit both examples [Read].
3. **BYLEX with mixed scores.** The reply is "unspecified" ([ZRANGE]); this specification returns the lex filter of the `≺`-ordered elements. Any obligation that depends on this reply is marked as resting on the strengthening.
4. **ZADD duplicates.** The members of `pairs` are pairwise distinct (a D1 argument-domain sentence). Redis's behaviour with duplicates is not on the fetched pages.
5. **Option combinations.** NX with GT or LT, and LIMIT/WITHSCORES combinations, are `Syntax` errors as listed (§4.1, §4.2), with their labels.
6. **Negative `count` (ZPOPMIN) and negative LIMIT offset** are outside the argument domain.

---

## 11. Example run

Times are in milliseconds. `z`, `s`, `q`, `r`, `w` are keys; `a`…`h`, `x`, `y`, `u`, `v` members. Scores are written as integers.

**Part A (logic and expiry; `pm = NONE`).** `now = 1 000 000`, `DB = ∅`.
1. `zadd(z, −, −, F, F, [(1,a),(2,b),(3,c)])` → **3**.
2. `zadd(z, NX, −, F, F, [(10,a),(4,d)])` → **1** (`a` present, skipped; `d` added). `z = {a:1, b:2, c:3, d:4}`.
3. `zadd(z, XX, −, T, F, [(5,a),(7,e)])` → **1** (`a` updated 1→5; `e` absent, skipped). `z = {b:2, c:3, d:4, a:5}`.
4. `zadd(z, −, GT, T, F, [(1,b),(6,c),(0,f)])` → **2** (`b`: 1 > 2 is false, skipped; `c` updated 3→6; `f` added). `z = {f:0, b:2, d:4, a:5, c:6}`.
5. `zadd(z, −, LT, F, T, [(3,d)])` → **Nil** (`new = 7`, and 7 < 4 is false). No change, no record.
6. `zincrby(z, −10, a)` → **−5**. Order: `a(−5) ≺ f(0) ≺ b(2) ≺ d(4) ≺ c(6)`.
7. Observers: `zrange(z, 0, −1, INDEX, F, −, T)` = `[(a,−5),(f,0),(b,2),(d,4),(c,6)]`; `zrank(z, d)` = **3**; `zrevrank(z, d)` = **1**; `zcount(z, (0,excl), (4,incl))` = **2** (`b`, `d`); `zrange(z, (0,excl), (+∞,incl), SCORE, F, (1,2), F)` = `[d, c]` (matches `b, d, c`; skip 1, take 2); `zrange(z, (10,incl), (0,incl), SCORE, T, −, F)` = `[c, d, b, f]`; `zrange(z, 1, 3, INDEX, T, −, F)` = `[d, b, f]` (reversed order `c, d, b, f, a`); `zrange(z, 0, 1, INDEX, F, (0,1), F)` = `SYNTAX`.
8. `zadd(z, −, −, F, F, [(+∞, g)])` → **1**; `zincrby(z, −∞, g)` → `Err(NaN)`; `zscore(z, g)` = `+∞`.
9. `set(s, "x")` → OK; `zadd(s, −, −, F, F, [(1,m)])` → `Err(WrongType)`; `zscore(s, m)` = `WRONGTYPE`; `type(s)` = `"string"`.
10. `pexpire(z, 1500, −)` → **1** (`exp(z) = 1 001 500`); `ttl(z)` = **2**; `pttl(z)` = **1500** (as in [PEXP]'s example). `zadd(z, −, −, F, F, [(1,h)])` → **1**; `pttl(z)` = **1500** (timeout kept). `expire(z, 100, NX)` → **0**. `expire(z, 1, LT)` → **1** (`1 001 000 < 1 001 500`; `exp(z) = 1 001 000`). `persist(s)` → **0**.
11. `tick(1 001 000)`: `z` live (`now ≤ exp`); `zcard(z)` = **7** (`a, f, b, d, c, g, h`). `tick(1 001 001)`: `z` not live; `zcard(z)` = **0**, `ttl(z)` = **−2**, `exists(z)` = **0**, `zscore(z, a)` = `∅`, while `z` is still physically in `DB`. `reclaim({z})`: removed; every reply unchanged.
12. `pexpire(s, 0, −)` → **1** and `s` is deleted (non-positive timeout); `exists(s)` = **0**.

**Part B (`pm = AOF(everysec)`, δ = 1000).** `now = 2 000 000`, empty files, manifest `(∅, [I1])`.
1. `zadd(q, …, [(1,x)])` → 1, acknowledged at 2 000 000 (record `r1` in `buf`). `tick(2 000 400)`; `zadd(q, …, [(2,y)])` → 1 (`r2`). `aof_write(); aof_fsync()`: `r1, r2` durable.
2. `tick(2 000 900)`; `zadd(q, …, [(3,z)])` → 1 (`r3`, acknowledged at 2 000 900, in `buf`). `crash(power, ∅)` at `t_c = 2 000 900`.
3. `tick(2 000 950)`; `restart()`: replay `r1, r2`; `zscore(q, z)` = `∅`. **An acknowledged write is lost** (obligation 7(a)), allowed because it was acknowledged after `t_c − δ = 1 999 900`; `zscore(q, y)` = 2 (acknowledged at 2 000 400 > 1 999 900, so not required, but durable).
4. `pexpire(q, 5000, −)` → 1; record `r4` = "set `exp(q) := 2 005 950`" (absolute). `aof_write(); aof_fsync(); crash(app)`. `tick(2 010 000)`; `restart()`: replay gives `exp(q) = 2 005 950 < now`; `zcard(q)` = 0, `ttl(q)` = −2 (time flowed while down; obligation 6).
5. `zadd(r, …, [(1,u)])` → 1 (`r5`); `aof_write(); aof_fsync()`. `rw_start()`: `rw.snap` = current `DB`; new incremental file `I2`; manifest `(∅, [I1, I2])` persisted (A-MAN). `zadd(r, …, [(2,v)])` → 1 (`r6`, into `I2`); `aof_write(); aof_fsync()`. `rw_write(); rw_fsync()`. `crash(power, ∅)` before `rw_tmpman`. `restart()`: old manifest: replay `I1, I2`; `zrange(r, 0, −1, INDEX, F, −, T)` = `[(u,1),(v,2)]`. Had the rewrite completed (`rw_tmpman(); rw_swap()`), replay of `(new base, [I2])` would give the same view (obligation 8).

**Part C (`pm = RDB`).** `now = 3 000 000`, no `rdb`.
1. `zadd(w, …, [(1,a)])` → 1. `bgsave_fork()` (`snap = {w: {a:1}}`). `zadd(w, …, [(2,b)])` → 1. `bgsave_write(); bgsave_fsync(); bgsave_rename()`. `crash(power, ∅)`. `restart()`: `zrange(w, 0, −1, INDEX, F, −, F)` = `[a]`: `b`, acknowledged before the crash, is lost (obligation 7(b)); the snapshot is the fork-point image.
2. `zadd(w, …, [(3,c)])` → 1. `bgsave_fork(); bgsave_write()`; `crash(power, sel)` with `rdb_tmp` torn. `restart()`: `rdb` unchanged; `zrange(w, 0, −1, INDEX, F, −, F)` = `[a]`.

**Consistency self-check** (done by the author, not independently, as F-028 §8 item 3 asks).
- Part A: each step's outcome follows §4.1/§4.2. Step 4's count is CH = added (f) + updated (c) = 2; `b` is skipped because GT needs `new > old`. Step 5: `incr` with LT computes `new = old ⊕ s = 7` before the comparison. Step 7's orders follow `≺`: ranks `a0 f1 b2 d3 c4`, so `zrank(d) = 3`, `zrevrank(d) = 4 − 3 = 1` (obligation 2's lemma), and `zcount` (2) equals the length of the SCORE range `(0, 4]` = `[b, d]`. Step 10: `ttl = ⌊(1500 + 500)/1000⌋ = 2`. Step 11: the boundary rule `now ≤ exp` makes `z` live at 1 001 000 and not live at 1 001 001; `zcard` = 7 counts `a, f, b, d, c, g, h` (`g` stayed at `+∞` because step 8's `zincrby` failed). Step 12 uses [EXP]'s non-positive rule.
- Part B: step 3 needs `j ≥ a_δ`; the last write acknowledged at or before 1 999 900 is none, so any prefix would be allowed; the run's `sel` makes `j = 2`. Step 4 uses §2.5's absolute recording. Step 5 relies on A-MAN.
- Part C: step 1 follows §5.4's RDB row; step 2 relies on A-RDB and the atomic rename.
- No invariant of §6 is contradicted by the run. The run exercises every error label of §4.1 except `Down` and `Busy`, and every `SYNTAX` path of §4.2 except WITHSCORES with LEX.
