# Real-structure test R-1 (SQLite): pre-registered predictions on frozen C-5.6 v1

- **Date:** 2026-12-18. **Status:** phase 1. Written **after** `SPEC.md` and **before** any construction, template, Lean file or L₅ run for this test. Nothing in this file has been checked against a construction.
- **Subject:** frozen C-5.6 v1 (`foundations/frozen/C-5.6-v1/C-5.6.md`, with frozen C-4.12 FS¹¹ for every clause C-5.6 does not change: FS-12, FS-13, FS-14, FS-16). Not modified.
- **Specification graded against:** `validation/real-structures/sqlite/SPEC.md` (obligations 1–12, invariants 1–11, §5.6 crash table, §7 costs, §11 example run), with the general acceptance criteria 1–9 of `validation/disclosed/withheld/challenges-v3.md` and the grading rules **G-1..G-8** of `validation/PROTOCOL.md`.
- **Pre-registration.** For the predictions to count as pre-registered, this file should be committed before phase 2 starts. It is not committed by this phase (the brief forbids it); the commit that adds it is the timestamp.
- **This test cannot count as independent validation** (F-028 §8 item 4; PROTOCOL Stage E). SQLite is public and in the model's prior knowledge. The author of SPEC.md read C-5.6, C-4.12 FS-12–FS-16, F-028 and V3-C7/V3-C11 first, so the specification is not blind to the foundation (SPEC.md §10 lists the choices this could have influenced). The result will be **regression-like** evidence about H-F1″, useful for prioritising C-6, and nothing more.
- **Isolation.** The sealed repository was not read, listed or hashed. No Lean was run.

**Labels** (F-028's): [Hyp] Hypothesis · [IA] Informal argument · [Eng] Engineering decision · [Emp] Empirical observation from a cited result file · [Unres] Unresolved question. Every prediction is a [Hyp] unless labelled otherwise; the reason given for it is [IA].

---

## 1. Expected shape of the construction [Hyp]

What the predictions assume phase 2 will build. If phase 2 builds something materially different, the predictions are to be compared against what was built (G-2), and the difference recorded.

1. **One template per instance parameter tuple** `(U, jm, sy, A)` (G-5), τ = frozen, κ = opaque, ν = strict, χ = coop, as in V3-C7 and V3-C11.
2. **SQLite's device and crash are S-level** (V3-C7 choice 1, V3-C11 choice 3). The files `db`, `jrnl`, `wal`, their pending queues and the volatile connection state are heads of the template. `crash(app)` and `crash(power, sel)` are environment operations, with the adversary's choices in a flat `Set` argument (R-ARG, C-5.6 Δ1). C-5.6's own crash (FS-16) is **not** used to model SQLite's crash: it never loses an acknowledged C-5.6 commit, so it cannot express SQLite's non-durable configurations (V3-C7 §1 choice 1; G5 of F-028).
3. **Multi-step operations are client-driven step sequences**: `commit`, recovery and checkpoint are one invocation per device action (J1…X, R1…R4, W0…W2, K1…K4), so a crash can fall between any two. This is a step presentation of a protocol whose denotation is state-based, accepted by **G-4**.
4. **Page numbers, rowids and keys are `Int`/`Str` values, not Idents.** There is no entity sort in S, except possibly none at all. No order on Ident is needed.
5. **B-tree writes use a witness**: the honest witness is the new layout of the O(d) pages an insert or delete touches (SQLite's chosen layout), and `¬∃` guards check it locally (order, separators, capacity via `len` and LET-Σ, single use of the pages it names). `K = M + ((P − M) mod (U − 4))` is checked with a witnessed quotient `q` and the Β₅ guard `q·(U − 4) ≤ P − M < (q + 1)·(U − 4)` (F-028 §5 item 4: integer division is guard-checkable with `·`). X and M are template constants per `U`.
6. **Overflow fragments**: for table rows the template stores fragments and checks `local ++ frag₁ ++ … = rec` with a LET-CAT over the chain positions (C-5.6 Δ9). For index keys the template may store the key once with fragment **lengths** only; the fragment bytes of `enc(key)` exist only in α, which is a proof-side map (FS-14) and need not be L₅-computable. No observer outputs them (SPEC §3).
7. **Observers**: `get`, `count`, `schema`, `committed_db`, `durable_db` as L₅ queries over hash-indexed heads (a denormalised `Cell(root, key, …)` or a descent with a key-constrained TC edge, as in V3-C7). `scan`, `index_scan` and `index_seek` are the uncertain part (§4).
8. **Lean**: an S-level model of the device, the two protocols and recovery, with the crash obligations proved over every crash point and every `sel` on bounded instances, and in general where the proof is tractable (as V3-C7's `restart_correct`). A0–A6 of the template stay informal. No large L₅ runs (memory, F-028 §8 item 5; G9).

---

## 2. Predictions per obligation

Columns: the SPEC obligation; the expected Stage D status of that obligation; the C-5.6 limits (L-, R-, U- items, F-028 gap codes) expected to bite; the reason.

| # | Obligation (SPEC §8) | Expected status | Limits expected to bite | Why [IA] |
|---|---|---|---|---|
| 1 | Decoding refines the logical operations; I1–I7 preserved | **Met, informal.** Machine-checked at S level on bounded instances; general refinement informal | **L-107** (no); **Δ9** "computed values never enter D" bites mildly: new page numbers `N + i` and the `max + 1` rowid are computed values, so they must be emitted from a stored `DbSize`/max head plus a witnessed position set, not quantified | The invariants are first-order over pages and cells; single use (I1) is a `¬∃` uniqueness guard per page named by the witness. Depth equality (I3) is a TC/IFP sentence; maintaining it locally needs the witness to carry levels |
| 2 | Logical semantics, rowid allocation, every error exact | **Met, informal**, with one declared reading already in SPEC §4.5(1) | **FS-13 deterministic failure** (C-4.12 FS-13 "Deterministic failure") forces SPEC's reading of SQLITE_FULL; this is a SPEC-level adjustment, not a construction failure. **L-12**: none for Int keys and Str records. Index key order `<_rec` across NULL/Int/Text/Blob needs a type-tag column and a disjunctive comparison, because Β₅'s `<` is false on mixed sorts (C-4.12 FS-1.3) | Map and set semantics are hash-indexed heads. `<_rec` is a fixed-arity lexicographic L₅ formula per `m` (G-5) |
| 3 | Overflow round trip | **Met, informal** for table rows; for index keys met **through α only** | **L-12** (no `mod`, no substring, no `Int → Str`) bites and is worked around: witnessed quotient for `K`; fragments checked by `++`/LET-CAT rather than cut by substring; `enc(key)` bytes kept out of L₅ (§1 item 6) | Every quantity an observer needs is a length or a concatenation, both in Β₅. If a grader requires the template's heads to hold `enc(key)` bytes, the index-key part becomes **not accommodated** for lack of `Int → Str` (G3(a)) [Hyp, low probability: SPEC §3 makes the bytes unobservable] |
| 4 | Freelist conservation, reuse before growth | **Met, informal** | none | Trunk/leaf lists are flat relations; reuse-before-growth is a guard "`freeCount = 0` or no new page above N". The demonic choice of which free page is reused fits FS-13's demonic outcomes |
| 5 | Rollback-journal atomicity, every crash point and `sel`, restartable recovery | **Met; machine-checked at S level** on bounded instances (all crash points × all `sel` up to a small page count), and plausibly in general | none of C-5.6's (the device is S-level). **FS-16** is not exercised (§5) | The obligation is about SQLite's protocol, not about C-5.6's durability. V3-C7 proved the analogous ARIES theorem in general; the journal protocol is simpler (physical undo, no logical undo) |
| 6 | Durability; counterexample for DELETE/FULL (dropped unlink) | **Met; machine-checked** (EXTRA theorem; concrete counterexample trace) | none | The counterexample needs only `fsync_dir` as a separate device action, which SPEC models |
| 7 | WAL atomicity, prefix recovery, `j ≥ b`; counterexample for NORMAL | **Met; machine-checked** at S level (bounded), with the prefix property in general [Hyp, medium] | **L-105** does not bite (recovery is an operation). Recovery's "stop at the first invalid frame" costs O(F²) as a naive `¬∃` formula; a witnessed first-invalid index makes it O(F) | Frame validity is an abstract flag (SPEC §10.2), so recovery is a prefix computation over Int frame indices |
| 8 | Checkpoint and reset safety | **Met; machine-checked** at S level (bounded) | none | Same device model; K1 before K2 and `nBackfill := 0` at recovery are explicit steps |
| 9 | Necessity counterexamples (a), (b); (c) open | (a), (b) **met, machine-checked traces**. (c) **[Unres]**: under perfect checksums, a trace may not exist; then it is recorded as "not exhibited", not as a failure (criterion 4 allows marking) | none | (a) and (b) are V3-C7's `cex_wal` pattern |
| 10 | Torn pages never recovered | **Met, machine-checked** (bounded) | none of C-5.6's. Note: FS-16.5 **FA-2** excludes torn blocks for C-5.6's own backends; SQLite's model needs them, and the S-level device supplies them (§5) | |
| 11 | Costs expressed | **Partly met.** Device costs (fsyncs, page writes, frames, recovery steps) **expressed** under G-1(b) as counts of S-level actions. Point access **expressed** as an FS-12 grade, O(1)–O(d) E₅ work at fixed U. `scan`/`index_scan`/`index_seek` **expressed but missed** as observers (§4) | **G1 / R-COST** (no ordered or range index row in E₅), **L-105** (observers have no witness), **L-96** (χ = nc unvalidated: grades are coop only), **L-8/Hyp-E** untested | See §4 |
| 12 | Assumption ledger | **Met** | — | SPEC §5.2 and §10.2 list them; §5 below maps them to FA-1..FA-7 |

**Acceptance criteria** (challenges-v3 "General acceptance criteria"), expected:

| Criterion | Expected | Note |
|---|---|---|
| 1 Identity | met | identity is (view, committed, durable) plus rootpage numbers; all are values |
| 2 Operations and failures | met | with SPEC §4.5's declared readings; client-driven steps (G-4) |
| 3 Invariants | met (informal in general, MC on instances) | |
| 4 Obligations | met (9(c) marked) | |
| 5 Costs expressed | met for every stated bound (G-1) | the range bounds are expressible but missed, which is a cost grade, not a criterion-5 failure |
| 6 Crash modelled | met | S-level device, both crash kinds, torn writes |
| 7 No mere serialisation | met **only if** the template carries pages, journal and WAL as structures (§1); a template that kept only the logical maps would fail it and could not state I1–I11 | |
| 8 Example run | met; SPEC §11 checked at S level | the demonic layout makes page counts conditional, as SPEC states |
| 9 Internal consistency | met; the idealised checksum and A-create are declared | |

---

## 3. Which C-5.6 limits are expected **not** to bite, and why [Hyp]

| Limit | Expected effect | Why [IA] |
|---|---|---|
| L-1, L-18, G2 (serial stream, no concurrent histories) | does not bite | single writer, one connection; locks, readers and BUSY are scoped out (SPEC §9), as F-028 §8 item 4 recommends |
| L-70, L-104 (flat arguments) | does not bite | all arguments are atoms or flat sets (`sel`) |
| R-ORD, L-11, G1b′, L-111 | does not bite | rowids, page numbers and keys are `Int`/`Str` values with Β₅'s `<`; no Ident order is used. F-028 §8 item 4(1) expected this test to probe "identity of rowids against Idents (R-ORD)"; the prediction is that it **will not**, because SQLite's identities are integers, not opaque references |
| L-13 (no clock) | does not bite | no time in the spec |
| L-106, U-8, G-3 (hash) | does not bite as stated; the **idealised checksum** (SPEC §10.2) is the analogue and is recorded as an external, undischarged property | a collision-explicit checksum (G-3 style) would need 32-bit wrap-around arithmetic, i.e. `mod 2^32` (L-12), which Β₅ lacks; so the idealisation is kept [Hyp] |
| L-107 | does not bite | no value growth beyond inputs |
| U-1, U-3, U-4 | do not bite | no nested arguments, no entity sets |
| G6 (template-level device I/O) | does **not** bite for the stated bounds | the device is S-level, so its actions are countable (G-1(b)), as V3-C7's log forces were (F-028 D-1). It would bite if the bounds were demanded of C-5.6's own backend instead |
| G-6 (backends) | not invoked | the bounds are about SQLite's S-level device. Recorded observation [IA]: every S-level device action is a C-5.6 commit, which FS-16 must make durable on C-5.6's own backend; the physical cost of running this template is therefore a second layer of I/O that FS-12 does not grade |

---

## 4. The expected cost failure: ordered range access [Hyp]

- **Point access is fine.** With a hash-indexed cell head keyed by `(root, key)`, `get` is O(1) E₅ steps, better than SQLite's O(d) page reads; with V3-C7's key-constrained TC descent it is O(d·c). Either meets an FS-12 grade against an annotated reference with SQLite's costs [IA].
- **`scan(root, lo, hi)` as an observer is Θ(n) E₅.** The selection `lo ≤ k ∧ k < hi` over a cell head has no ground position for `k`, so row (A1) enumerates every cell of the tree, and `<` atoms enumerate their unbound variables (C-4.12 FS-12.7, L-7). There is no ordered-index row (F-028 G1, R-COST). Observers have no witness to name the leaves in the range (L-105, U-1). SPEC §7 demands O(d + pages of output). The grade is therefore `O(n / (d + k))`: **unacceptable cost** for `scan`, `index_scan` and `index_seek` as observers. This is exactly F-028's H-F1″ cost clause: "acceptable only where hash-indexed access suffices, or where the result built the witness-maintained structure it needs".
- **Fix argued (to be built or not in phase 2; G-2 decides).** Present `scan` as a read-only **operation** with a witness listing the leaves that cover `[lo, hi)` in key order, with stored per-leaf bounds `LeafB(pg, lo_pg, hi_pg)` maintained by the write templates. Guards: the first leaf contains `lo`; consecutive witness leaves are adjacent (`hi_i = lo_{i+1}`, a hash probe); the last reaches `hi`. Since the leaves of one tree partition the key space (I2, I3), these local checks imply completeness, so the output query is `{(k, v) : WIT(pg) ∧ Cell(pg, k, v) ∧ lo ≤ k ∧ k < hi}` with `pg` bound, O(c) per leaf. Cost O(k/c + c) E₅ steps, within the bound. `index_seek` is the same with a two-leaf witness. Precedent: V3-C2's witnessed `lookup`, graded informal (F-028 §5 item 3). Risks: (i) a grader may object that an SQLite read becomes an operation (criterion 2's signatures; D-4/G-4 cover protocol steps, not this) [Unres]; (ii) **A6-w** for a read-only operation, `wit_H ≤ c·(cells(ā) + wlive_R + 1)`, depends on whether R's canonical output block counts in `wlive_R` (C-4.12 FS-12.5, FS-12.1); with a witness of O(k/c) leaf numbers and an output of k rows it plausibly holds, but this has not been checked [Unres].
- **No other bound is expected to miss**, provided the write templates are built with the witnessed layout (§1 item 5). If phase 2 builds writes as one invocation per tree level instead (V3-C7's choice 3), the costs are the same order.

---

## 5. Expected findings about C-5.6's failure model (FS-16) [Hyp]

F-028 §8 item 4(1) expected this test to probe FS-16/FA-1 (G5). Because SQLite's crash must be S-level (§1 item 2), the test probes FS-16 **by comparison**, not by use. Expected comparison of SQLite's documented assumptions (SPEC §5.1–§5.2, [AC] §2) with FS-16.5:

| FS-16.5 | SQLite | Expected finding |
|---|---|---|
| FA-1 HonestFlush | the same assumption: "the flush or fsync will not return until all pending write operations … have completed" ([AC] §2); its failure is acknowledged ([AC] §9.2) | **Agreement.** No new defect beyond V3-C11's (a flush that *reports* an error has no place in either model; SQLite's documents do not discuss fsync error reporting on the fetched pages) |
| FA-2 CrashSubset, "no torn blocks and no invented values" | **weaker**: sector writes are not assumed atomic; garbage may appear in file extensions ([AC] §2, §6.2) | **FA-2 is stronger than a real engine needs.** SQLite's journal and frame checks tolerate torn pages. A C-6 backend class could assume less |
| FA-4 one fail-stop process, one crash kind | **two crash kinds**: application crash (OS buffers survive) and power loss ([PR] synchronous OFF) | FS-16 has no notion of OS-level buffering surviving a process crash; harmless for safety, but it cannot state SQLite's "OFF is safe on application crash" |
| FA-5 seriality | single writer | agreement |
| FA-6 corruption detected or absent | "nothing SQLite can do" ([AC] §9.4) | agreement in kind |
| FA-7 no rollback of the medium | deleting a hot journal or separating the WAL loses or corrupts data ([AC] §9.5; [WAL] §4) | **analogous**: both treat loss of part of the durable image as outside the model |
| D2/D3 (every acknowledged commit durable) | **not** guaranteed under DELETE/FULL or WAL/NORMAL ([PR] matrix) | **G5 volatile tier confirmed.** C-5.6 cannot give its *own* commits SQLite's "maybe not durable" semantics; the test must model durability at S level. Same gap as V3-I8 |
| (none) | directory-entry durability (`fsync_dir`, EXTRA; journal creation, A-create) | **New gap [Hyp]:** FS-16's device model has blocks and flushes but no file creation, unlinking or directory sync. A backend built on a real filesystem must handle these, and FS-16.5 has no hypothesis about them |

---

## 6. Expected overall grade

**Primary prediction [Hyp]: Accommodated at unacceptable cost.**
- Identity, operations, invariants, failure and crash semantics (obligations 1–10, 12): accommodated, informal, with the S-level crash obligations machine-checked on bounded instances (and some in general).
- Cost (obligation 11): every stated bound is expressible (G-1), so **not** G-7's "bound not expressible"; the ordered range bounds are missed by `scan`/`index_scan`/`index_seek` as observers (§4).
- Never "Accommodated (machine-checked)": A0–A6 of the template will be informal, as in all 50 C-5.6 cases so far, 20 in round 3 and 30 in regression (F-028 §1 item 2, §2, G9) [Emp].

**Alternative [Hyp]: Accommodated (informal)**, if and only if phase 2 **builds** (G-2) the witnessed leaf-chain scan of §4, A6-w holds for it, and the operation presentation of a read is accepted (V3-C2 precedent).

**Subjective probabilities** (the author's, for calibration only): unacceptable cost 0.50; informal 0.38; not accommodated (inherent) 0.07 (most likely route: a grader requiring `enc(key)` bytes in L₅, §2 row 3, or a step presentation of commit refused); construction failure 0.03; challenge ill-posed 0.02 (a defect in SPEC.md found during construction; the self-check of SPEC §11 is not independent).

**Expected relation to H-F1″** (F-028 §6.4): consistent. The denotation is state-based and atomic per step; arguments are flat; observers need only L₅-definable, polynomially bounded values; failure semantics fit FS-13 with S-level crash modelling; cost is acceptable exactly where hash access suffices (point operations) and fails where ordered access is needed (G1).

### What would count against these predictions

- A **semantic** failure (criteria 1–4, 6–9) on any of obligations 1–10: evidence against H-F1″'s semantic clause for single-writer storage structures.
- `scan` meeting its bound **as an observer** with no witness: evidence that G1 is less binding than F-028 ranks it (and a sign the E₅ reading in §4 is wrong).
- Any need to model SQLite's crash through FS-16 rather than at S level, or any obligation that the S-level device cannot state: evidence about G5/G6 beyond §5's comparison.
- The A6-w question of §4 resolving against witnessed read operations: it would also weaken V3-C2's informal grade.

---

## 7. What this phase does not claim

- No construction exists; every outcome above is a prediction.
- The SQLite citations come from web-fetch extracts (SPEC §0) and must be re-checked against the live pages before a result relies on their wording.
- The predictions do not cover concurrency, locking, multi-reader WAL, TRUNCATE/PERSIST modes, rollback-mode NORMAL, REAL values or SQL-level constraints, which SPEC §9 scopes out.
- A favourable result would show that C-5.6 can carry SQLite's single-writer storage semantics as an S-level model. It would not show that C-5.6 is cost-faithful for SQLite, that it accommodates SQLite's concurrency, or that it generalises to unseen structures.
