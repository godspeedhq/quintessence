# F-029: Requirements for candidate C-6

- **Date:** 2026-12-19.
- **Subject:** what the next candidate, C-6, must meet, must declare out of scope, or must leave to a layer above. **This document does not write C-6.** It changes no other file. No Lean was run for it.
- **Inputs:**
  - `research/findings/F-028-stage-e-failure-analysis-C56.md` (gaps G1–G9, §7; recommended scope, §8);
  - the four real-structure tests in `validation/real-structures/` (README; each `SPEC.md`, `PREDICTION.md`, `RESULT.md`: `sqlite/`, `relational-tpcc/`, `redis-zset/`, `rocksdb/`);
  - frozen C-5.6 (`foundations/frozen/C-5.6-v1/C-5.6.md`: §0.2, §0.3 minimality ledger, §2 necessity and alternatives, §3.1 risks, §5 deferred requirements, §7 limits, §8 open questions; `FREEZE.md`);
  - frozen C-4.12 FS-12.7–12.10 and FS-16 (`foundations/frozen/C-4.12-v1/C-4.12.md`), which C-5.6 carries unchanged;
  - `validation/PROTOCOL.md` (Stage C freeze conditions; grading rules G-1..G-8); `research/methodology.md`;
  - `validation/results/round3/` (`SUMMARY.md`, `V3-C11.md`, `V3-I8.md`);
  - Lean names read directly in `formal/lean/Quintessence/C5/` (`Cost5.lean`, `InvokeUp.lean`, `MetaUpR.lean`, `L5.lean`, `RECHECK.md`).
- **Isolation.** The sealed repository was not read, listed or hashed.
- **Evidence status.** The real-structure tests are **regression-like**: the structures are public, and their authors knew C-5.6 (README). Theorem names from result files are cited as those files report them. They were not re-checked here.

**Labels** (`research/methodology.md` §1): [Def] Definition · [Assum] Assumption · [Hyp] Hypothesis · [Conj] Conjecture · [MC] Machine-checked (as reported by the cited file) · [IA] Informal argument · [Emp] Empirical observation · [Eng] Engineering decision · [Unres] Unresolved question. "Proposed" marks a Lean name or clause that does not exist yet.

**Scope codes** (F-028 §7): **(a)** in C-6 scope · **(b)** declared boundary of the foundation · **(c)** left to a layer above.

---

## 0. Summary of decisions

| Id | Requirement (short) | Scope |
|---|---|---|
| K0 | Split the cost used for **fuel** from the cost used for **grades** | (a), enabling |
| K1 | Semi-naive IFP row | (a) |
| K2 | Absolute and family-uniform bound forms in FS-12.9 | (a) |
| K3 | χ = nc encoded and validated | (a), freeze obligation |
| K4 | Ordered/range index row in FS-12.7 and Hyp-E | (a), **gated** by experiment X-ORD (§3.2) |
| K5 | `MIN`/`MAX` aggregate let | (a) |
| K6 | Ranks and positions in the local domain | (a), text only (limit + pattern); no core change |
| K7 | Merging several ordered runs in an observer (NL-R2) | (c) pattern; residual (b) |
| K8 | Probe counts over designated heads (read I/O as a construction quantity) | (a), definitional |
| K9 | A6-w for read-only witnessed operations | (a), text clarification |
| A1 | Integer `div` and `mod` | (a) |
| A2 | Injective `iser : Int → Str` (new symbol; `ser` unchanged) | (a) |
| A3 | Substring, containment, `Str → Int`, decimal formatting | (b), with an unresolved question |
| A4 | Reals, `ln`, lcm/Π, super-polynomial outputs | (b) |
| P1 | Two crash kinds: process and power | (a) |
| P2 | File namespace (create, unlink, rename, directory sync) as backend hypotheses | (a), backend layer only |
| P3 | Durability classes: durable; delayed-durable (bound δ), per commit; volatile, per head | (a) |
| P4 | FA-1′: a flush that may report an error (replaces FA-1) | (a) |
| P5 | R-INT integrity clause | (a) |
| P6 | Torn-write failure model FA-2T, added beside FA-2 (FA-2 not weakened) | (a) |
| P7 | Erasure and no-residue | (c) |
| B1 | Concurrency (G2) | (b) + (c) |
| B2 | Function-valued arguments (G4); observer witness channel U-1 | (b); U-1 unresolved |
| B3 | Device I/O of the real backend at template level (G6) | (b) in the core text, (c) physical-design layer |
| B4 | Clock (G8); environment-rate bounds (Redis N-R3-3) | (b); (c) |
| B5 | Data-carrying failures (G7) | (c), PROTOCOL D-8 / G-8 |
| E1 | Evidence apparatus (G9): indexed evaluator, A0–A6 checker, NO-15 | tooling; freeze precondition (§6.3) |

---

## 1. Requirements table

For each row, "Forced by" lists the cases that force it:
- round-3 ids (`V3-…`);
- regression ids from C-5.6 §0.3 and §4 and F-028 §7;
- real-structure obligations: **SQ** = `sqlite/RESULT.md`, **TP** = `relational-tpcc/RESULT.md`, **RZ** = `redis-zset/RESULT.md`, **RK** = `rocksdb/RESULT.md`.

The conservativity results named in the brief are:
- `invoke_up_L0E5` (`C5/Cost5.lean`): C-5's `invoke` over L₅ embeds C-4.12's L0E machine;
- `costE5_up` (`C5/Cost5.lean`): E₅ = E₀ on embedded formulas;
- `metaCommitR_up_L0E5` (`C5/MetaUpR.lean`).

[MC] `invoke_up_L0E5` is the instance of `invoke_up_L0E` (`C5/InvokeUp.lean`), which takes as a **hypothesis** that the L₅ cost agrees with C-4.12's cost on embedded formulas (`hcost`). The cost reaches `invoke` through fuel: a granted guard whose cost exceeds its fuel is vetoed (`fuel_exhaustion5`, `C5/RECHECK.md`).
- [IA] **Consequence:** without K0, every cost row change (K1, K4, K5) falsifies `hcost`, so `invoke_up_L0E5` and `costE5_up` would no longer hold as stated.

### 1.1 Cost model (G1, G6 residue)

| Id | Precise statement | Forced by | Scope | Minimality (alternatives considered) | Risks |
|---|---|---|---|---|---|
| **K0** | [Def, proposed] C-6 has two cost functions on L₆ formulas: (i) **E_fuel**, which is E₅ extended only by rows for constructs that are new in C-6 (A1, A2, K5); (ii) **E_grade**, which is E_fuel with the revised rows K1, K4 and K5. FS-7 fuel, MC-T14′ and every admission decision read E_fuel. FS-12.6 host charges, FS-12.9 grades and Hyp-E read E_grade | Needed so that K1/K4/K5 do not change invocation outcomes (the `hcost` hypothesis above) | (a) | (1) **One cost function:** every cost improvement changes veto outcomes, so the embedding theorems must be replaced by a "same outcome unless fuel-vetoed" simulation. That is a weaker statement and a larger proof. (2) **Fuel as a separate syntactic budget:** larger change. K0 is a definition and adds no mechanism [Eng] | Fuel becomes pessimistic relative to grades. A guard cheap under E_grade may still be vetoed under E_fuel; this is acceptable, because fuel protects sovereignty, not speed [IA]. **Two cost functions are a new place for FS-12 defects**: C-4.12 L-96 records a defect at every cost encoding so far |
| **K1** | [Def, proposed] **Semi-naive IFP row.** In `[IFP_{X,x̄} φ](t̄)`, when X occurs **only positively** in φ, with occurrences 1..k: E_grade = (enumeration as now) `1 + E(φ, b; X := ∅) + Σ_{i≥1} Σ_{j=1}^{k} E(φ^{(j)}_i, b) + 2^{|x̄|}·|X_∞|` + the final (A1) atom. Here `φ^{(j)}_i` reads occurrence j as `ΔX_i := X_i \ X_{i−1}` (indexed like X) and every other occurrence as `X_i`. When X occurs negatively (inflationary use), the naive row applies unchanged. Semantics unchanged | R-COST(1) (C-5.6 §5); regression C6, C8, C4 `betti`; V3-I7 (free reduction is a high-degree IFP); V3-C3 contributes | (a) | (1) **Rewrite IFPs as TC:** only for linear recursion; I7's reduction is not linear. (2) **A cost row that recognises Datalog strata:** larger, and not forced. (3) **Leave it:** IFP-based templates stay a stage factor above every real evaluator, which makes Hyp-E (L-8) look pessimistic rather than false. The semi-naive restriction to positive occurrences is the textbook condition under which delta evaluation is exact [IA] | With K0, `costE5_up` still holds for E_fuel. For E_grade, [Conj, proposed `costE6_le`]: `E_grade ≤ k·E_fuel + O(stages)`. It is **not** pointwise ≤, because k delta evaluations can exceed one naive stage on tiny stages. So positive grade claims hold up to the constant k of φ [IA]. Negative claims (MC-T22(c) on `K_slowfail`, MC-T16 on `K_blob`) must be re-checked if their witnessing templates use IFP [Unres]. Hyp-E gains a row, with the standard semi-naive argument [IA] |
| **K2** | [Def, proposed] FS-12.9 gains an **absolute form**, alongside the relative one: `work_H(t) ≤ c·B(n_t, ‖ā_t‖, |out_t|)` (and `obs_H`, `space_H`), for a stated function B, in modes μ = wc or am, at χ = coop or nc. A **family-uniform** claim (PROTOCOL G-5) requires one `c` for every parameter value | R-COST(2); V3-C5 (F-028 §5 item 1: absolute bounds absent); V3-C2 (D-5's non-uniform `2^f` constant); RZ §4 item 8 and PREDICTION risk 1 (only `R_skip` analysed; FS-12.10's `∀R ∃K_R` left open) | (a) | **Expressibility does not force it.** All four real-structure tests expressed every bound as a grade against a stated reference (TP §4, RZ §4, RK §4.1). What it buys is checkability: an absolute claim does not quantify over 𝓡(S), so the unanalysed `∀R` gap in RZ §4 item 8 does not arise [IA]. It is one definition, with no mechanism [Eng] | Low. Absolute claims transfer to RAM time only under Hyp-E (L-8), as relative ones do. Two forms of claim must not be mixed in one grade |
| **K3** | [Eng] **Freeze obligation.** χ = nc (FS-12.9, the default) is encoded in the C-6 model, and at least one positive grade (`K_map`) and one negative grade (`K_slowfail`) are re-proved under it. Every C-6 result states its χ | L-96, R-COST(3); every round-3 and real-structure grade is χ = coop only (F-028 §1 item 3; SQ §4; RK §4.1; RZ §4; TP §4) | (a) | No alternative: an unvalidated default regime makes every grade conditional. Proving `gradeCoop5`-style results (`C5/Coop5.lean`) for nc is the smallest step | nc may refute a coop grade, because foreign commits can enlarge `D` and the matching sets M [Hyp]. That would be a finding, not a defect of K3 |
| **K4** | [Def, proposed] An **ordered index**: a head may be registered with a column order. Hyp-E and FS-12.7 gain a row for `R(ḡ, y, z̄) ∧ lo ≤ y ∧ y < hi`, with ḡ a ground prefix and y the next column in the order: `O(log|R| + |output|·(1 + cells))` E_grade. Seek and min/max over the order cost `O(log|R|)`. Semantics unchanged (`<` is already in Β₅) | V3-I1 (`sum_bounds`), V3-I6, V3-C5 (`get` scanning range tombstones); TP B9 `range`, B10 paths (a) and (b); regression P-A2/P-A3 range predicates, C6/C8 (R-ORD-adjacent) | (a), **gated** (§3.2) | **Disputed by the real-structure tests** (§2 D1). SQ shows a template that maintains its own order links meets O(d + output) ranges as an **observer**, through FS-12.7 row (TC)(ii) (SQ §2.2, §10 new limit 1; [Eval] `scanTC` 109 = 109 = 109). RZ shows the same for rank access, with template-maintained counts and offsets (RZ §4 item 1). TP's misses come with a built-in fix argued (witnessed doubly linked chains, TP §4). So for single-owner, frozen templates, K4 is a **convenience** that removes write-side maintenance, not a necessity [IA]. The remaining argument for it is **composition across owners** [Hyp]: under shared or open heads, foreign programs write a head without maintaining another template's order links, and enforcing the links by MO5 constraints costs a full constraint evaluation (FS-7 step 9; TP §3.1). Alternatives: (1) template-maintained links (the status quo); (2) K4 | Semantic risk nil. It strengthens the trusted Hyp-E (L-8, untested). With K0 it touches neither `invoke_up_L0E5` nor `costE5_up`. **Minimality risk is high if it is added without forcing**, since C-5.6 §3.2 already records two R-ALG additions justified by regression cases alone (U-2) |
| **K5** | [Def, proposed] Aggregate lets `[y := MIN_{x̄}[t : φ]] ψ` and `MAX`, extending Δ9. The value is ⊥ on an empty set, and Fix 56 applies. Its E-row is as LET-Σ (Δ10), and O(log n) under K4 when φ is a ground-prefix atom of an ordered head. **The result is one of the values `t` takes**, so when `t` is a variable it lies in `D`, and Δ9's "computed values never enter `D`" is not strained | RK W5 (`iter_seek`: a `¬∃`-minimum over R candidates costs O(R²·log n), RK §2.2); TP B10 (a), (b) (the next maximum after deleting the maximum); SQ `index_seek` (an O(c²) in-leaf minimum); TP N-R3 (top-k) contributes | (a) | **Expressively redundant**: a `¬∃`-minimum defines it. The gain is cost only: Θ(g²) → Θ(g) under hash indexes, and O(log n) under K4 [IA]. Alternatives: (1) a cost row that recognises the `¬∃`-minimum pattern (brittle, and syntax-dependent); (2) nothing (the R² factor stays, and is not uniform in R). One constructor, the same marginal cost as CAT (C-5.6 §3.2) [Eng] | Syntactic predicates (TC-free, safe, `letOK`, Δ15's MO5 test) must recurse into it. `costE5_up` is unaffected (new construct); `metaCommitR_up_L0E5` is unaffected (embedded constraints have no MIN) [IA] |
| **K6** | [Def + limit text] Record as a limit, and as a construction pattern: **a TC or IFP path ranges over `D`, so ranks and offsets that are computed are unreachable unless a head enumerates them.** A per-structure position head `Pos(ι, i)`, `0 ≤ i < card`, costs O(card) space and O(1) maintenance per insert or delete. Also record Δ10's LET-Σ rule: a let at query top whose summand mentions an **output** variable is charged over `Enum(U)` | RZ N-R3-1 ([Eval] `zrangeIdxNoPos`: ranks 1–2 instead of 1–6 without `Pos`); RZ N-R3-2; TP §3.3 (per-group sums must be witnessed); V3-I6 (quantiles) | (a), text only | Core alternative: let `D_Int` contain `0..|F|`. Rejected: it breaks FS-4.4 locality (`D` would depend on the state's size, not on mentioned heads), it enlarges every `∃x:Int` enumeration, and RECHECK RC-3 would reopen [IA]. The template head costs nothing in the core [Eng] | None to the core. It needs a guidance note so that constructions do not repeat RZ's discovery |
| **K7** | Observers that must **merge R independently ordered runs under a visibility predicate** (LSM iterators) are presented as **operations on iterator entities** with per-run cursor heads and a witness-maintained heap of run heads (G-4 step presentation). Declared: observers keep no state across calls | RK NL-R2, W5 (missed under any built design) | (c) pattern; (b) residual | (1) **U-1 observer witness:** a certificate that no visible key lies between two positions is still per run, so it gives O(R·log n), not log R [IA]. (2) **K5 alone** removes the R² factor, not the cross-call heap [IA]. (3) **A core "cursor" construct:** state in observers would break FS-14 A4's observer semantics. The step form is faithful because RocksDB iterators **are** stateful objects; SPEC §10.3 item 3 chose argument positions as a presentation (RK §2.2) | A presentation question for graders, under G-4 ("denotation state-based"). Not built: until it is, W5 stays a miss (G-2) |
| **K8** | [Def, proposed; amends G-1(b)] For a set 𝔅 of heads a template designates as **device heads** (S-level models of blocks or pages), `probe_𝔅(φ, b)` is the E-recursion of FS-12.7 with every (A1) row for a head outside 𝔅 charged 0 and every (A1) row for a head in 𝔅 charged `|M|`. A bound on `probe_𝔅` of an observer is a G-1(b) quantity: a quantity the construction itself defines | RK T-IO (§4.3: "not expressible", because observers have no S-level steps, NL-R3); V3-C5 per-`get` and Bloom I/O (F-028 D-1); V3-C7 page accesses (by proxy) | (a), definitional | (1) **Step-present every read** (one operation per block read; RK §4.3): turns observers into operations, which changes S. (2) **Bound SPEC's own reference path:** "holds by definition" (RK §4.3), so it says nothing. (3) **I/O in FS-12 over FS-16's backend layout:** breaks FS-16.6 (B3). K8 counts only S/template heads, so G6's boundary stands [IA] | `probe_𝔅` measures E-recursion, not a real device. It transfers to real I/O only if the template's device heads are faithful (an [Assum] per construction). Graders must accept it under G-1 (PROTOCOL amendment needed) |
| **K9** | [Def, proposed] FS-12.5: the words of an operation's **output** count in `wlive_R` as newly live words, for operations and for read-only operations presented as operations | SQ §10 new limit 2 (the witnessed `scanWit` may break A6-w for long ranges); V3-C2's witnessed `lookup` (O(1), unaffected) | (a), text | Alternative: forbid read-only witnessed operations. That contradicts V3-C2's and round-1 C5's accepted presentations. A clarification is the smallest change [Eng] | It enlarges A6-w's right-hand side, so positive claims only become easier. **MC-T16 / G1c** (blob excluded by A6-w) must be re-read: an operation that outputs its blob gains allowance [Unres]. C-5.6 §3.1(m) already narrowed G1c |

### 1.2 Value algebra (G3)

| Id | Precise statement | Forced by | Scope | Minimality | Risks |
|---|---|---|---|---|---|
| **A1** | [Def, proposed] Β₆ gains `div` and `mod` on `Int` (floor division, `mod` ≥ 0 for a positive divisor; ⊥ on divisor 0; ⊥ propagates as Fix 56). E-row: `1 + tc + cells_u(a)·cells_u(b)` (schoolbook, like Fix 53). Not unit-cost (Fix 62 unchanged) | **Observers** (operations already witness quotients with `·`, F-028 §5 item 4): RZ `ttl` (split time `Now(t, t₁, t₀)` is a workaround heads pattern, RZ §1 item 5); RK NL-R1 (the encode direction forces read-modify-write `merge` and eager `delete_range`: W2 missed, RK §2.2); TP rounding and stock (witnessed); SQ overflow `K` (`Btree.quotient_guard`); V3-I1, V3-I8 floors; regression C3 hash family, C4 GF(p), BI-3, PB2-3 | (a) | The witness route exists **only** for operations (L-105). For observers, the alternatives are template tables (V3-C2's `Gm`, Θ(2^f)) or split-representation heads (RZ). Each costs space or design effort per case. Two total, deterministic, polynomial operations [IA] | `Term` gains constructors. Conservativity over C-4.12 (`invoke_up_L0E5`, `costE5_up`) is unaffected, because embedded formulas do not use them [IA, by the shape of the `costE5_up` induction]. Ident genericity is unaffected (`Int` only). 𝓛2: `div` and `mod` do not raise output size [IA] |
| **A2** | [Def, proposed] A **new** operation `iser : Int → Str`: canonical and injective (for example, a sign byte followed by minimal LEB128 of `|n|`). `ser` stays as Fix 49 (on `Str` only) | V3-I7 (no `Int → Str` for key hashing); TP Payment `dec(n)` (witnessed, O(cells)) contributes; F-028 G3(a) | (a) | (1) **Extend `ser` to `Int`:** C-5.6 §2.3 anticipated "tagged codes", but a tag that keeps Int and Str codes disjoint must change `ser` on `Str`. That changes every content address built with it (P-A1 ids), so C-5.6 regression constructions would mean something different. Rejected [Eng]. (2) **A fixed-width little-endian encoder** (RK NL-R1's suggestion): derivable from A1 with a 256-entry `Byte(i, s)` head (RK already uses one) by eight ground probes on `n mod 256`, `(n div 256) mod 256`, …, so it is not needed as a primitive [IA; not built]. (3) **Decimal `dec`:** forced only by TP's presentation, and witnessable in operations; not adopted. **Forcing is weak**: one independent round-3 case (I7), whose template is design-only (F-028 §3). **Reverses** C-5.6 §2.3 "recommended not to meet `Int → Str`", which was justified by "forced by no regression case"; I7 is that case | Low for conservativity (new symbol). Identity design: `iser` acts on `Int` only, never on `Ident`/`Prin` (C-5.6 §2.3's exclusion stands). Mixing `iser` and `ser` codes under one `H` needs a template-chosen constant prefix via `++` for cross-sort injectivity [IA]. **U-2 risk grows**: another R-ALG item forced by a single case |
| **A3** | [Def, boundary] Β₆ has **no** substring, containment, `Str → Int` or decimal formatting | TP N-R2 (non-containment needs an O(len²) witnessed certificate; constant only because TPC-C caps strings at 50 bytes); V3-C2 (bucket index `H(x) mod m` needs `Str → Int`; A1 does not relieve it) | (b) | Decoding reopens BI-6 §4 string genericity (C-5.6 §2.3). Only one real-structure case presses, and it is non-decisive. [Unres, new U-11 proposed] Would a single **predicate** `contains(s, p)` (no extraction) avoid the genericity problem? A sealed v4 case with unbounded text and a `LIKE '%…%'` predicate would decide | A SQL-like structure with unbounded text and negative containment fails A6-w. This must be listed as a limit (L-12 amended) |
| **A4** | [Def, boundary] Reals, `ln` and transcendental functions; lcm/Π; super-polynomial outputs | V3-C6, V3-I2 | (b) | As F-028 G3(b). Challenges that need reals are graded on a declared fixed-point reading | None new |

### 1.3 Failure and persistence model (G5): FS-16

Details in §4.

| Id | Precise statement | Forced by | Scope | Minimality | Risks |
|---|---|---|---|---|---|
| **P1** | [Def, proposed] FA-4 distinguishes `crash(proc)` from `crash(power)`. Under `crash(proc)`, writes already handed to the OS (pending at the device) land in issue order; the process's volatile state is lost. Under `crash(power)`, FA-2 (or FA-2T) applies. A backend may claim D-clauses per crash kind | SQ (`app_full_1`, `wal_app` vs `cex_normal_not_durable`; NORMAL is durable against process crashes only); RK rows A, B vs D (`traces1`); RZ U-R2; V3-C11 | (a) | A process-crash outcome is **one** of FA-2's outcomes (every pending write lands, in order). So every existing theorem proved under FA-2 still holds for `crash(proc)`; P1 only lets a backend claim **more** under it [IA]. Alternative: one crash kind (the status quo) cannot state SQLite's or RocksDB's documented guarantees (SQ §9 FA-4) | Low. MC-T26's statements are unchanged for power crashes |
| **P2** | [Def, proposed; FS-16.4/16.5 only] A backend's device actions may include `create(f)`, `unlink(f)`, `rename(f, g)` and `dsync(dir)`. An FA-NS hypothesis: a namespace action is durable only after a completed `dsync` of its directory; `rename` is atomic with respect to crashes. **No formula sees the namespace** (FS-16.6 unchanged) | SQ `cex_no_acreate` (A-create necessary), `cex_full_not_durable` (DELETE mode's commit point is an unlink); RK `rollover_safe` (CURRENT by temporary file and `rename`), F2 directory sync; RZ `cex_no_ardb`, `cex_no_aman` (rename and manifest exchange) | (a), backend layer | Alternative: encode files in blocks inside each backend. Then FS-16.5 says nothing about real file systems, and a real backend's admissibility cannot even be stated (SQ §9 last row). P2 adds hypotheses, not core vocabulary [Eng] | The persistence model's `Mechanism` gains action kinds. `cowSt_correct_of` and `redoSt_correct_of` must be re-proved, or shown to be instances in which namespace actions are absent [IA] |
| **P3** | [Def, proposed] **Durability classes.** (i) **Commit class** `durable` (D2/D3 as now) or `delayed(δ)`: D1 is unchanged, and D2 is replaced by `j ≥ a_δ(t_c)`, the largest index acknowledged at least δ (meta-level real time) before the crash at `t_c`. Acknowledgement may precede durability. (ii) **Head class** `volatile`, fixed at registration: after every crash the resumed state is `σ_j` minus all facts of volatile heads, entered as a **system commit** in the committed sequence. Constraints may not mention a volatile head unless they hold after deletion of every volatile fact (a syntactic check: volatile heads occur only negatively, or only in constraints over volatile heads alone). **`Alloc` is never volatile or delayed**: a response that reveals a minted Ident is released only after the `Alloc` growth it reveals is durable | V3-I8 (`Volatile` not expressible); SQ FULL/DELETE and WAL NORMAL (`cex_full_not_durable`, `cex_normal_not_durable`); RZ `everysec` (durable after δ, `cex_everysec`), NONE and RDB (`cex_none`, `cex_rdb`), `no` (`cex_no`, lost after any delay); RK `disableWAL` (`rowC`), `manual_wal_flush` | (a) | **"Durable after a delay" differs from "dropped on crash"** (RZ §9). A volatile head class alone cannot state `everysec`, and a delay class alone cannot state I8's hot tier. Both are needed; neither subsumes the other [IA]. The **commit-level** delay keeps D1 whole-state, because recovery is a prefix (SQ WAL `j ≥ b`). A **head-level** delay would allow mixed states and break D1 [IA]. Alternative: keep every device S-level (as all four tests did). That works for **modelling** an engine, but C-6's **own** commits can then never be cheaper than fully durable, so G6/D-6's whole-state cost stands [Emp] | **Highest identity risk** (§7 risk 1). (1) External no-ABA, MC-T26(c) and FS-16.7(3): Idents minted by a lost acknowledged commit could be minted again, unless `Alloc`'s growth is made durable before release (the clause above). (2) D4 must be relaxed for delayed commits. (3) MC-T26(d) completeness: the reachable set must include the reset states. (4) FS-16.6: the class is static, so no formula reads durability status; a client can still infer that a crash happened from a volatile reset (by design) |
| **P4** | [Assum, proposed; replaces FA-1] **FA-1′ ReportedFlush.** A flush of file f completes with `ok` or `err`. `ok` ⇒ every write to f issued before the flush, and after the previous `ok` this process observed on f, is durable. After `err`, the durable content of f's written ranges is unspecified (old, new or lost). [Def] An **admissible backend** (new SC-8) releases no acknowledgement that depends on writes pending at an `err`. It treats `err` as a store-wide D7 fault followed by recovery from durable state. FA-1 is FA-1′ in which `err` never occurs | V3-C11 (`naive_retry_loses`, `proto_sound`; FS-16.5's FA-1 is exactly what fsyncgate breaks); SQ [AC] §9.2 (flush "does not work as advertised"); RK (an I/O error during PIT replay fails open, RK §10 item 2(c)) | (a) | Alternatives: (1) **keep FA-1, with a deployment note:** the guarantee then holds on no stock buffered-I/O kernel (F-028 §8 item 4). (2) **model errseq per descriptor in FS-16:** too specific; V3-C11's single long-lived descriptor rule belongs in the backend's proof [Eng]. FA-1′ is the weakest hypothesis under which V3-C11's protocol is sound [Hyp] | MC-T26 rests on `HonestFlush`. Re-proof is needed under FA-1′ + SC-8. It is plausibly easy for CoW and redo backends, which never rewrite acknowledged blocks in place (V3-C11 condition (iii)) [Hyp]. `lostFlush_no_durability` remains true and explains why SC-8 must fault |
| **P5** | [Def, proposed] **R-INT** (C-5.6 §5). Under a **declared corruption model** (garbled or torn records, checksum-detectable), an admissible backend either resumes at `σ_j` with `j ≥ a` (or `a_δ`) or faults (D7). It never resumes at a state outside the committed sequence, and never at `j < a` silently. Integrity digests stay in the representation layer; Β₆'s `H` is not used for them (FS-2.6) | P-B2 (`cow_admissible_but_lies`), P-B3, P-B4; V3-C5 obligation 5; RK row G (RocksDB's default PIT resumes at `j < b` after corruption of a synced record, RK §9); SQ 9(b) (`cex_deleted_hot_journal`) | (a) | FA-6 today assumes corruption away or detected "by a layer below"; nothing obliges a backend to detect it. The clause is an obligation on backends, not core vocabulary. `corrupt_no_atomicity` shows unbounded corruption cannot be handled, so the model **must** be bounded and declared [IA] | Perfect detection is an external assumption (the G-3 analogue; SQ §2.3, RK §5). The **hash/identity boundary** must hold: no formula sees a checksum (FS-16.6). The resource clauses (bounded recovery, P-B3) are not yet precise [Unres] |
| **P6** | [Assum, proposed] **FA-2T TornCrash**, beside FA-2: a crash may leave each pending block untouched, landed, or **torn** (a linear prefix written, the rest old or garbage), and a file extension may expose garbage. A backend states whether it is proved under FA-2 or FA-2T. **FA-2 is not weakened** | SQ [AC] §2 (sector writes not atomic, but linear; size updated before content), torn fates in every check; RK truncated vs garbled records (RK §10 item 1); RZ `torn_tail` | (a) | **Weakening FA-2 in place** would invalidate `cowSt_correct_of` and `redoSt_correct_of`, which are proved under FA-2; a torn root pointer breaks the two-slot CoW unless the root carries a checksum. **Parameterising** keeps every existing theorem and adds a stronger adversary for backends that also meet P5 [IA] | FA-2T backends need P5's detection assumption, so torn-write durability is conditional on an external checksum property |
| **P7** | Erasure and no-residue as an optional backend class | V3-I1 PO6 | (c) | F-028 G5 | — |

### 1.4 Declared boundaries

| Id | Statement | Forced by | Scope | Note |
|---|---|---|---|---|
| **B1** | Core commit stream stays serial (L-1); no concurrent-history specifications (L-18); no progress vocabulary (L-50). A refinement layer (implementation subject ⊑ atomic specification) is named as future work | V3-C8, V3-C10; R1-C2; all four real-structure tests marked concurrency out of scope | (b) + (c) | MC-T26 and FS-16 D1–D7 rest on FS-2.8's atomic commits (F-028 G2) |
| **B2** | No function-valued arguments (Δ6); U-1 (observer witness) left **unresolved** | V3-C1; L-105 bit in TP `range` LIMIT and RK W5/NL-R1, each with a non-U-1 route (RZ counts; K7; A1) | (b); U-1 open | Pressure on U-1 is rising: three of four tests cite L-105. None forces it yet [IA] |
| **B3** | The core text states that the real backend's device I/O and layout are not template quantities (FS-16.6). I/O bounds of an engine **modelled at S level** are expressed by G-1(b) counts (operations) or by K8 (observers) | V3-C5, V3-C7; P-A2–P-A5; RK T-H | (b) in the core; (c) physical-design layer | RK §4.2 settles F-028's V3-C5 dispute in part: write and space amplification **are** S-level counts |
| **B4** | No clock (L-13). FS-16 may quantify over meta-level real time (P3's δ), which no formula reads. Upper bounds on **environment** step rates ("at most one fsync per δ") are schedule assumptions, not template properties | V3-C12; RZ A-ES and N-R3-3 | (b); rates (c) | |
| **B5** | FS-13 failures carry no data; success-shaped tagged returns (G-8) | V3-I6 | (c) | |

---

## 2. Disagreement check: the real-structure tests against F-028

| # | F-028 said | The tests show | Updated recommendation |
|---|---|---|---|
| **D1** | G1 is rank 1. Add ordered, range and rank index rows in C-6 (§7, §8 item 2) | **Narrower for single ordered structures.** SQ meets range bounds with observer TCs over template-maintained order links ([Eval] `scanTC`; SQ §10 new limit 1: "G1 is narrower than F-028 ranks it"). RZ meets rank, count, index-range and LIMIT bounds with template-maintained counts, offsets and `Pos` (RZ §4 items 1–2). TP's misses have an argued fix with chains (TP §4). [IA] So most of F-028's G1 cost cases (V3-I1, V3-I6, V3-C5's `get`, TP B9/B10) are better classed **CG** (construction gap) under D-2 than FL | K4 becomes **gated** (§3.2). Build the order-link constructions for those cases on C-5.6 first. Add K4 only if one fails for a structural reason, or to support composition across owners [Hyp]. The semi-naive row (K1), the bound forms (K2) and χ = nc (K3) are unaffected and stay in scope |
| **D2** | G1 covers access paths generally | **Wider for merged runs.** RK NL-R2: an LSM iterator merges R runs under a visibility predicate. No built design meets W5; SQ's pattern does not transfer (RK §8 calibration note) | Add K5 (MIN/MAX) and the K7 step presentation; declare the residual (observers keep no cross-call state) |
| **D3** | L-12 is a value-algebra gap (G3) | It is also a **cost** cause. RK NL-R1: the missing encode direction forces materialisation, read-modify-write `merge`, and eager range deletion (W2 missed) | A1 (`div`, `mod`) is raised in priority. Contrary to RK's own suggestion, a fixed-width encoder is **not** needed as a primitive if A1 is present [IA; to be checked by rebuilding RK W2]. `iser` (A2) is kept for I7's injective keys only |
| **D4** | (not covered) | Computed ranks are not in `D` (RZ N-R3-1); per-output aggregates are charged over `Enum(U)` (RZ N-R3-2, TP §3.3) | K6: limit text and pattern, no core change |
| **D5** | G5 is rank 5, recommendation (a) for FA-1, R-INT and the volatile class | **Every** test had to put the engine's device and crash at S level, because FS-16 cannot state the engine's durability (SQ §1 item 1; RK, RZ headers; TP obligation 8 is conditional on FA-1). Two new needs appear: a **file namespace** (SQ, RK, RZ) and **crash kinds** (SQ, RK). The volatile class splits into **volatile** vs **delayed-durable** (RZ §9). FA-2 is **stronger** than every engine needs (SQ, RK, RZ) | G5 becomes C-6's **first** priority for the real-database goal, on fundamentality (failure model, safety-relevant) rather than on round-3 counts. P1–P6 replace F-028's three items. FA-2 is parameterised (P6), not weakened |
| **D6** | G6 is (c); device I/O cannot be stated at template level | Write-side device counts **are** expressible as S-level counts (RK D1/D2 [MC] in general; SQ `commit_counts`). **Read-side** I/O is not, because observers have no steps (RK NL-R3) | Add K8 (a projection of E over designated heads). G6's core boundary (B3) is unchanged |
| **D7** | Allow absolute bounds (G1, R-COST(2)) | Not needed for expressibility: every bound in the four tests was expressed against a reference. The **unanalysed `∀R`** quantification (RZ §4 item 8) is the real gap | K2 kept, and justified by checkability, not expressibility |
| **D8** | G3(a): `div`, `mod`, `Int → Str` | TP N-R2 shows a new string pressure: negative containment is quadratic. F-028 does not list substring | A3: declared boundary, with proposed U-11. No change to G3(a) beyond A2's form |
| **D9** | G9 is tooling | Confirmed and sharpened: kernel L₅ evaluation was killed at about 12.4 GB on 4 rows (SQ §10 new limit 3); `#eval` of TC is impractical at about 25 domain values; TP had no L₅ run at all. NO-15 (collection specification arguments) is an extra evidence gap (TP E-1) | E1 becomes a **freeze precondition** for C-6, not optional (§6.3) |
| **D10** | (not covered) | A6-w is ambiguous for read-only witnessed operations (SQ §10 new limit 2) | K9 |
| **D11** | v4 inventions need a self-consistency check | The real-structure SPECs also had errors: SQ A-create (SQ §10 item 1); RK TolerateTail, PIT resume, the `delete_range` failure mode (RK §10 items 1–3); RZ BYLEX + LIMIT, which **decided** a strict grade (RZ §10 SPEC item 1); TP E-2, E-3 | The SPEC check applies to real-structure SPECs too: verify against primary source, and exempt cost rows that rest on a SPEC strengthening (§6.2) |

[IA] **Net effect on F-028 §8 item 2.** The scope keeps F-028's three blocks, re-weighted: G5 first; G3(a) with A1 before A2; G1 split into K0–K3 (unconditional), K4 (gated) and K5–K9 (new).

---

## 3. Cost-model revision outline

### 3.1 Changes (in the order they should be made)

1. **K0 split.** Define E_fuel := E₅ (plus rows for A1, A2 and K5 only) and E_grade. State as [Def] that FS-7 and FS-10 read E_fuel only. [Conj, proposed `invoke_up_L0E6`] `invoke_up_L0E5` holds verbatim with `cost := E_fuel`.
2. **Semi-naive IFP (K1)**, for positive occurrences only (§1.1).
3. **MIN/MAX (K5)**, with an E-row like LET-Σ.
4. **Rank and position (K6):** limit text; no row.
5. **Multi-run merge (NL-R2, K7):** no row. Seek with K5 costs O(R·log n) per seek over per-run trees (RK's built trees). Next stays out of reach for observers; the step-presented iterator meets `(1 + skip)·log R` with a witness-maintained heap [IA; not built].
6. **Ordered/range index (K4), if the gate opens:** the row in §1.1, with seek and min/max at O(log|R|), and a range-count companion for LET-Σ over a range (V3-I1's `sum_bounds`). A range **sum** needs augmented indexes (per-node sums); state it as a separate row only if a case forces it [Unres].
7. **Bound forms (K2):** absolute and family-uniform; also state that μ = am exists (correcting V3-C5's statement; F-028 §5 item 1).
8. **Read I/O (K8):** `probe_𝔅`. **Why this does not break G6's boundary** [IA]: 𝔅 is a set of heads of the template's own S-level model of a device. FS-16's backend representation stays unreadable (FS-16.6), and K8 says nothing about it. It yields "reads touch at most B modelled blocks", never "the C-6 store does at most B disk reads".
9. **A6-w (K9).**

### 3.2 Gate X-ORD for K4 [Eng]

Before C-6 is frozen, run an experiment on **frozen C-5.6** (no foundation change):
- build at program level, and encode where G9's evaluator allows, the template-maintained order-link or chain constructions for V3-I1 `sum_bounds`, V3-I6, V3-C5 `get`, and TP B9 and B10 (a)–(c);
- for each, record whether the bound is met, and the write-side cost (A6-w, `wbits`).

**Decision rule:**
- Add K4 if some case misses its bound **because** the order structure cannot be maintained within the operation's grade.
- Otherwise do not add K4. Record it in the minimality ledger as "considered; not forced", with composition across owners named as the open forcing case for v4 [Hyp].
- Either way, the rebuilt cases become C-6 regression constructions.

### 3.3 Hyp-E

Each new row (K1, K4, K5) adds a row to FS-12.8's [Hyp]. None has experimental support yet (L-8; F-005 covers C-3 plans only). [Eng] K3's nc work and E1's evaluator should report real running times next to E_grade on the regression instances. That is weak evidence, but the first of its kind for Hyp-E.

---

## 4. FS-16 revision outline

The structure of FS-16 is kept: the committed sequence (16.1), responses (16.2), contract D1–D7 (16.3), admissible backends (16.4), assumptions (16.5) and non-observability (16.6).

1. **Crash kinds (P1).** FA-4 is split into FA-4p (process: volatile process state lost; device-pending writes land in issue order) and FA-4w (power: FA-2 or FA-2T). D-clauses may be claimed per kind. [IA] Every FA-2 theorem covers FA-4p, because "all pending writes land, in order" is an FA-2 outcome.
2. **File namespace (P2).** FS-16.4's action set gains `create`, `unlink`, `rename` and `dsync`. FA-NS gives directory-sync durability and atomic rename. FS-16.6 is unchanged: no formula, decoder or guard sees a file name. The necessity of the directory sync is already machine-checked at S level in SQ (`cex_no_acreate`) [MC as reported].
3. **Durability classes (P3).**
   - Commit class `durable` | `delayed(δ)`; head class `volatile`.
   - D1: unchanged for durable and delayed commits. For volatile heads, recovery adds the system commit "delete all volatile facts".
   - D2: `j ≥ a` for durable; `j ≥ a_δ(t_c)` for delayed.
   - D3/D4: relaxed for delayed commits (acknowledgement before durability).
   - **New D8 (proposed):** a response that reveals minted Idents is released only once the `Alloc` growth it reveals is durable. This protects MC-T26(c) and FS-16.7(3).
   - Constraint condition for volatile heads (§1.3).
   - δ is meta-level real time (B4: the core stays clockless).
   - [Unres] Is a delayed class expressed in commits (k later commits) needed besides time? SQ's WAL NORMAL has no time bound at all; it is closer to "until the next sync". RZ `no` has no bound either (`cex_no` for every `B`). Such modes are `delayed(∞)`, which is legitimate as a declared class with D2 vacuous.
4. **FA-1′ (P4)** replaces FA-1. SC-8: an `err` forces a store-wide fault, and no acknowledgement depends on pending writes. V3-C11's `proto_sound` is the S-level model of the protocol, and its conditions (i)–(iii) become backend proof obligations [MC as reported for the model].
5. **Integrity clause (P5)** replaces FA-6's "or detected by a layer below" with an obligation under a declared corruption model. It must exclude `cow_admissible_but_lies`, and must cover RocksDB's PIT row G behaviour, which an R-INT backend must not reproduce (it must fault instead) [IA]. Resource clauses for bounded recovery (P-B3) and completion under exhaustion (P-B4) stay [Unres].
6. **FA-2 (P6).** Do **not** weaken FA-2. Add FA-2T (torn/linear sector writes; garbage extension). A backend declares its model. Torn-write admissibility depends on P5's detection assumption. [IA] This keeps `cowSt_correct_of` and `redoSt_correct_of` valid as stated.
7. **Unchanged:** FA-3, FA-5, FA-7 (with its necessity proof `rollback_loses_ack`), and FS-16.6.

**Theorems to re-establish** (persistence model, Model-C4.5):
- `persist_safe`, `persist_crash_event`, `serial_D2_eq` and `backend_independent` under FA-1′ + SC-8, for both crash kinds;
- `cowSt_correct_of` and `redoSt_correct_of` as instances;
- new D1′/D2′ for the classes, with a `TraceE` extension that has delayed acknowledgements and volatile resets;
- at least one FA-2T backend proved admissible under P5's detection assumption.

---

## 5. Risks to the conservativity, embedding and identity results

| Result | Threat | Mitigation | Residual |
|---|---|---|---|
| `invoke_up_L0E5` | Any change to the cost read by fuel (K1, K4, K5) falsifies the `hcost` hypothesis of `invoke_up_L0E` | K0: fuel reads E_fuel = E₅ on embedded formulas | None [IA], if K0 is respected in the text **and** the model |
| `costE5_up` | It is proved by induction with an IFP case (`Cost5.lean`), so K1 changes that case | It stays a theorem about E_fuel. A new theorem relates E_grade to E_fuel (`costE6_le`, proposed; a constant factor k, not pointwise ≤) | Negative grade claims (MC-T22(c), MC-T16) must be re-examined against E_grade [Unres] |
| `metaCommitR_up_L0E5` | New Β operations (A1, A2), MIN/MAX (K5) and a head attribute (P3's class) change `cvocab`, `register` and Δ15's let test | Embedded constraints use none of them; the class of an embedded head is `durable` | [IA]; re-check as in RECHECK phase 14 |
| MC-T26 family | FA-1 replaced; crash kinds; namespace; classes | FA-1 and FA-2 are special cases of FA-1′ and FA-2T, so old proofs become instances | Real re-proof work (§4); risk that no FA-2T backend is provable without an external checksum assumption |
| External no-ABA (MC-T26(c), FS-16.7(3)) | Delayed commits can lose minted Idents that a client has seen | D8 (`Alloc` durable before release) | A cost: one durable `Alloc` mark per release, like D7's epoch counter |
| Ident genericity, FS-2.6 | `iser`, `div`, `mod` | Defined on `Int` only; `Ident`/`Prin` still read by `=` alone (C-5.6 Δ1, Δ8) | None [IA] |
| Hash design (L-106, Δ11) | P5 digests; A2 feeding `H` | Digests stay in the representation layer (FS-2.6; C-5.6 §5 R-INT); `H` unchanged; `ser` unchanged | Templates hashing mixed `iser`/`ser` codes need a prefix discipline (guidance, not FS text) |
| U-2 (minimality of R-ALG) | A2 forced by one case; K4 possibly by none | §3.2 gate; ledger entries naming forcing cases | If v4 has no injective-integer-key case, A2 will have been justified by I7 alone |

---

## 6. Validation plan for C-6

### 6.1 Regression set (not independent)

- **Cases:** the 50 disclosed cases (30 C-5 regression: rounds 1–2; 20 round 3: V3-C1..C12, V3-I1..I8) plus the 4 real-structure tests (SQ, TP, RZ, RK). That is 54 cases, all graded under PROTOCOL G-1..G-8.
- **Pre-registration:** before construction, write per-case predictions, as C-5.6 §4 and the real-structure PREDICTION files did, with probabilities and "what would count against".
- **Expected movement** [Hyp; to be pre-registered]:
  - **SQ, RK, RZ:** their durability semantics becomes expressible with C-6's own commits (P1–P3), replacing the S-level device models.
  - **TP:** obligation 8 is no longer conditional on FA-1 (P4).
  - **V3-I8:** `Volatile` becomes expressible. The grade stays ill-posed on the watermark contradiction (`ex_watermark_conflict`).
  - **V3-I7:** may remain unacceptable cost. K1 lowers the IFP factor, but the template is design-only.
  - **V3-I1, V3-I6, V3-C5, TP B9/B10:** decided by X-ORD and by what is built (G-2).
  - **RK W2:** expected to flip under A1 [Hyp]. **RK W5:** flips only if K7 is built.
  - **V3-C1, C6, C8, C10, I2:** unchanged (B1, B2, A4).
  - **V3-C2:** unchanged (`Str → Int` still absent, A3).
- **No case may get worse than on C-5.6** without a stated reason. That is the regression criterion.

### 6.2 Fresh sealed v4 sets (the only independent evidence)

Commission v4 through PROTOCOL Stage A. The hashes go into `validation/commitments.md` **before** C-6 is frozen. Required properties [Eng]:
1. **Inventor self-consistency check.** Each invention states one example run whose observable answers the inventor has checked against the invention's own definitions. Two of the eight v3 inventions were ill-posed (V3-I3, V3-I8). The same rule applies to any real-structure SPEC: quotations checked against the primary source, and no cost row resting on a SPEC strengthening (D11).
2. **Composition cases.** At least two compose structures **across owners** (shared heads, grants), and at least one composes a durable store with a volatile or delayed tier. Composition is untested (F-028 §6.1), and it is K4's only remaining forcing argument.
3. **Real engine structures**, chosen by the selection agent and not used so far. Real engines are in the model's prior knowledge, so sealing fixes only which engines and which aspects are chosen. This caveat must be repeated with every result (PROTOCOL §Isolation).
4. Optionally, one case each that stresses A2 (injective integer keys under `H`) and A3 (unbounded text with negative containment), so that U-2 and U-11 are decided out of sample. The selection agent must not be told why; give them as topics in the visible brief only if the protocol allows it [Unres].

### 6.3 Lean model work (E1, G9)

**Memory rule:** one `scripts/leancheck.ps1` job at a time, under the `.leanlock` lock, with at most two agents. Every item below is proposed.

1. **Indexed evaluator.** `C5.evalD` enumerates `tuples D N …` at every quantifier, and TC/IFP run through `tcReachC`/`ifpLoop` over all D-tuples (`C5/L5.lean`). This is why the SQ kernel checks were killed at about 12.4 GB, and why RZ capped trees at 8 elements (RZ §4 item 9). The work:
   - an evaluator `evalIx`, with hash indexes per head prefix, BFS for TC from a ground start, and semi-naive IFP;
   - a theorem `evalIx_eq_evalQ` (proposed);
   - compiled execution on regression instances, cross-checked by `decide +kernel` on tiny ones.

   [Assum] Compiled execution trusts the Lean compiler; it must be labelled apart from kernel checks.
2. **Template-level A0–A6 checker** on bounded run sets, so that some case can be "Accommodated (machine-checked)". No case has reached that grade in any round (F-028 §1 item 2).
3. **NO-15:** collection-typed specification arguments (TP E-1; RZ obligation 1).
4. **Cost:**
   - E_fuel/E_grade in the model;
   - `invoke_up_L0E6` and `costE6_le` (proposed);
   - χ = nc, extending `C5/Coop5.lean`'s `gradeCoop5` (K3);
   - a model row for K8's `probe_𝔅`.
5. **Persistence model:** the theorems listed at the end of §4.
6. **Faithfulness table and freeze conditions** as in PROTOCOL Stage C: `python scripts/check_table.py <C-6.md> --strict` exits 0.

---

## 7. Top risks

1. **Durability classes against identity** [IA]. Delayed-durable commits and volatile resets threaten external no-ABA (MC-T26(c)), D1 whole-state recovery and constraint safety. The proposed D8 and the constraint condition are new and unproved. A mistake here would weaken the best-evidenced part of the foundation (F-028 G5 "minimality risk: medium").
2. **Cost-row changes against the embedding theorems** [IA]. Without K0, K1/K4/K5 break `invoke_up_L0E5` and `costE5_up` through fuel. Even with K0, E_grade is a second cost function in a part of the text that has had a defect at every encoding (L-96), and negative grade claims must be re-shown.
3. **FS-16 re-proof burden and its assumptions** [Hyp]. FA-1′, FA-2T, the namespace and crash kinds reopen MC-T26, `serial_D2_eq` and `backend_independent`. The torn-write and integrity guarantees rest on an external perfect-detection assumption (the G-3 analogue). And unless E1 is done first, every C-6 outcome stays capped at "informal", as every case has been so far.

## 8. What this document does not claim

- It does not specify C-6, and does not show any requirement sufficient.
- Every expected regression movement (§6.1) is a hypothesis. None was constructed.
- It does not re-grade any result, and it did not re-run or re-check any Lean.
- The real-structure tests are regression-like and do not validate anything independently. Their refinements of F-028 carry the weight of four public structures examined by authors who knew C-5.6.
