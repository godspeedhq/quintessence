# RS-redis: real-structure test (Redis sorted sets, expiry, RDB/AOF persistence), regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression-like re-run** (PROTOCOL Stage E). Redis is public: **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940), §4.9.1 **rows 7 and 8**. Not modified |
| Baseline | `validation/real-structures/redis-zset/RESULT.md` with `validation/real-structures/README.md`: **Accommodated at unacceptable cost** on the committed SPEC (strict headline: the BYLEX + LIMIT row on mixed-score sets, a SPEC over-specification). Informal if that row is set aside |
| **C-6 verdict** | **Accommodated at unacceptable cost (strict), unchanged**. Informal with the row set aside, unchanged |
| Prediction | row 7: **hit**. Row 8: **hit** |
| Lean | none run |

**Labels.** [Text] · [IA] · [as reported], as in `RS-rocksdb.md`.

## 1. Which C-6 changes touch the test

| C-6 change | Bears on |
|---|---|
| Δ-A1 (`div`/`mod`) | **ledger, not in C-6** (A3, A8). So `ttl`'s split-time construction is still needed (row 7) |
| Δ-P1, Δ-P3, Δ-P4 (FA-1′, Fix 105), L-130 | the fsync policies and the persistence findings (row 8) |
| Δ-K6 (position-head guidance; L-114, L-115 record RZ's N-R3-1, N-R3-2) | guidance and limitations only. The built template already has `Pos` [Text, A22, A105] |
| Δ-K8, Fix 96, Δ-K3 | none. RZ states no device-I/O bound. Its observers have no witness. Grades are χ = coop against `R_skip` [IA] |

## 2. Row 7: `ttl`

`ttl` is met by split time (`e₁, e₀`) with a witnessed quotient guard in `tick` and `pexpire*`: `Cmd.ttl_split` and `quot_guard` [MC, general, as reported], and `ttlQ` [Eval, as reported]. C-6 adds no `div`/`mod` (L-12 reverts to C-5.6, A103), so the construction and its grade are as in C-5.6. The witness is O(1), so Fix 96 does not bite. **Unchanged. Hit.**

## 3. Row 8: fsync policies

Statable on C-6 for a **single-process idealisation** [IA from the cited text]:
- **`appendfsync always`**: one write and one fsync before the reply (`always_counts` [MC, as reported]). Class `(durable, durable)`.
- **`everysec`**: a record is acknowledged before it is synced, and it is durable within δ under A-ES. Class `(c^proc, delayed(δ))` with `δ ≥ λ +` the longest commit's duration (A42, A45). `c^proc` is `durable` if the record reaches the OS before the reply. That is U-R2, open in RZ §5, so `c^proc` is declared conservatively as `delayed(δ)`.
- **`appendfsync no`**: `(…, delayed(∞))`. There is no bound (`cex_no`, for every delay [MC, as reported]).
- **No persistence**: every class `delayed(∞)`.
- RZ's FS-16 finding "everysec is durable after δ; a volatile class cannot state it" becomes **stated** as grace and binding (A46–A48).

Three qualifications:
- **Forked writers.** BGSAVE (`temp-<pid>.rdb`, fsync, rename) and AOF rewrite run in forked children. FA-EX and FA-4w ("one fail-stop process at a time") exclude them: "RZ's FS-16 statement covers a single-process idealisation" (L-130, A121) [Text].
- **The AOF prefix model.** RZ's A-AOF ("pending appends land as a prefix, at most one torn record") is an **ordered** crash model. Fix 105 (A34, L-131) says such a model "does not carry over under FA-1′": a failed writeback can drop a middle write while later writes land. RZ's `Persist.lean` results [MC-bounded, as reported] therefore hold for a deployment that declares **FA-1**. Under FA-1′ they need a re-proof under FA-2 or FA-2T, which is not done.
- **Namespace.** Atomic `rename(2)` and the manifest exchange are statable with FA-NS (A35–A40), with A-RDB and A-MAN as the `dsync` obligations. FA-NS has no backend instance (L-127).

It is not stated for forked writers, and it is not carried over under FA-1′ without a re-proof, as row 8 requires. **Hit.**

## 4. Regression?

None. The strict headline is decided by the BYLEX + LIMIT row (SPEC §10.3(3) with §7), which no C-6 change touches: K4 and K5 are ledger.
