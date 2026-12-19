# Round 5 audit: V5-C1..C12 and V5-I1..I8 against frozen C-7 v1

- **Date:** 2026-12-19.
- **Role:** independent auditor of validation round 5 (PROTOCOL Stage D, grading process step 4; amendment P2). I built and graded no round-5 case, and drafted no part of C-7 (or of C-6, C-5.6, C-4.12). I did not read `research/agent-log.md`.
- **Subject:** the 20 graded results `validation/results/round5/V5-*.md`; builder files `build/`; grader scripts `grader-scripts/`; the consistency pass `CONSISTENCY.md` (IC-1..IC-15).
- **Rules applied:** `validation/PROTOCOL.md` Stage D (outcome categories; grading process steps 1–6; checklist (a)–(j)), G-1..G-15 with C6-G1; `validation/amendments/P3.md`; precedent `research/findings/F-030-round4-grading-decisions.md` and `research/reviews/round4-audit-part1.md` / `part2.md`. Frozen text: `foundations/frozen/C-7-v1/C-7.md` and, through it, C-6 v1, C-5.6 v1, C-4.12 v1.
- **V5-C5** was audited last, on the file as it stands after its grader's "Re-check after consistency pass (2026-12-19)" (§9 of `V5-C5.md`, commit `c5a27e3`).
- **Files changed:** this file only. No commit, no push. No Lean was run.

**Labels.** [Def] definition · [IA] informal argument · [Exp] my own re-run of a script (Python, `python -I`) · [Emp] read or grepped in the files · [Eng-prop] proposed decision for the orchestrator.

**P3 (P3-3, repeated as required).** No round-5 case may be graded "Accommodated (machine-checked)". Shortfall (P3-2 items 1–9, one line): the bounded A0–A6 checker does not check A1(i)/(iii)/(iv), A3(c), T1 or T2; it checks A0 for the canonical allocator only, and A2/A3/A5 only for the template's own programs, by one principal, with one witness and one mint choice; it checks no unbounded run; it wires A6 to a toy reference only (μ = am, χ = nc unwired); it covers a fragment of V4-C11, enumerates argument domains, has A5 vacuous on both templates, and checks encodings written by the checker's author. Nothing in this audit describes any case as machine-checked, kernel-checked or MC at case level. No run below is "bounded-checked (P3)": no `Checker/` run was made in the round, and none by me.

---

## 0. Summary

| Case | As graded (header of the result file) | Audited (strict headline) | Direction | Decided by |
|---|---|---|---|---|
| V5-C1 | Not accommodated (construction failure) | **confirmed** | — | (Q-1 only if "fails (c)") |
| V5-C2 | Accommodated at unacceptable cost | **confirmed** | — | — |
| V5-C3 | Accommodated at unacceptable cost | **confirmed** (merge read bound missed, IC-1) | — | (Q-3 only if "G-2 omission") |
| V5-C4 | Not accommodated (construction failure) | **confirmed** (on the `multi` ground alone) | — | — |
| V5-C5 | Accommodated at unacceptable cost; re-graded by its grader to **Not accommodated (construction failure)** | **Not accommodated (construction failure)** (re-check confirmed) | was too lenient | IC-6; (Q-1 only if "fails (c)") |
| V5-C6 | Not accommodated (construction failure) | **confirmed** | — | — |
| V5-C7 | Accommodated at unacceptable cost (bound not expressible) | **Accommodated at unacceptable cost** (qualifier dropped) | qualifier too lenient | IC-2, Q-7 |
| V5-C8 | Accommodated at unacceptable cost | **confirmed** (headline also records the rebuild miss, IC-12) | — | (Q-1 only if "fails (c)") |
| V5-C9 | Not accommodated (construction failure) | **confirmed** | — | — |
| V5-C10 | Not accommodated (construction failure) | **confirmed** | — | Q-3, Q-10 |
| V5-C11 | Not accommodated (inherent) | **confirmed** | — | Q-9 |
| V5-C12 | Not accommodated (inherent) | **confirmed**; client-level sensitivity becomes unacceptable cost | sensitivity too lenient | Q-9, Q-4 |
| V5-I1 | Not accommodated (construction failure) | **confirmed** | — | — |
| V5-I2 | Not accommodated (construction failure) | **confirmed** | — | — |
| V5-I3 | Not accommodated (construction failure) | **confirmed** | — | — |
| V5-I4 | Accommodated at unacceptable cost | **confirmed** | — | — |
| V5-I5 | Not accommodated (inherent) | **confirmed** | — | Q-9 |
| V5-I6 | Not accommodated (inherent) | **confirmed** | — | Q-9 |
| V5-I7 | Accommodated (informal) | **confirmed, conditional on Q-2** | at risk of being too lenient | **Q-2** (strict literal reading: unacceptable cost) |
| V5-I8 | Accommodated (informal) | **confirmed** | — | — |

**Changes against the original 20 headers:** 2. C5 (unacceptable cost → construction failure; already made by its grader after the consistency pass, confirmed here) and C7 (qualifier "(bound not expressible)" dropped; category unchanged). One sensitivity changes (C12, client level: informal → unacceptable cost). No grade is found too harsh. One grade (I7) depends on a protocol question (Q-2).

**Totals** (machine-checked / informal / unacceptable cost / not accommodated (inherent) / not accommodated (construction failure) / ill-posed):

| | Withheld (12) | Inventions (8) | All (20) |
|---|---|---|---|
| As graded (original headers) | 0 / 0 / 5 / 2 / 5 / 0 | 0 / 2 / 1 / 2 / 3 / 0 | **0 / 2 / 6 / 4 / 8 / 0** |
| As graded, after C5's re-check | 0 / 0 / 4 / 2 / 6 / 0 | 0 / 2 / 1 / 2 / 3 / 0 | **0 / 2 / 5 / 4 / 9 / 0** |
| **Audited, strict headline, with the recommended answers to Q-1..Q-12** | 0 / 0 / 4 / 2 / 6 / 0 | 0 / 2 / 1 / 2 / 3 / 0 | **0 / 2 / 5 / 4 / 9 / 0** |
| Audited, if Q-2 is answered "literal" (B) | 0 / 0 / 4 / 2 / 6 / 0 | 0 / 1 / 2 / 2 / 3 / 0 | 0 / 1 / 6 / 4 / 9 / 0 |
| Audited, if Q-1 is answered "fails (c)" (B) | 0 / 0 / 3 / 2 / 4 / 3 | 0 / 2 / 1 / 2 / 3 / 0 | 0 / 2 / 4 / 4 / 7 / 3 |
| Audited, if Q-3 is answered "G-2 omission" (B) | 0 / 0 / 3 / 2 / 7 / 0 | 0 / 2 / 1 / 2 / 3 / 0 | 0 / 2 / 4 / 4 / 10 / 0 |
| Audited, if Q-9 is answered "client level accommodates" (B) | 0 / 1 / 4 / 1 / 6 / 0 | 0 / 2 / 1 / 2 / 3 / 0 | 0 / 3 / 5 / 3 / 9 / 0 |

Audited lists. Informal: I7, I8. Unacceptable cost: C2, C3, C7, C8, I4. Inherent: C11, C12, I5, I6. Construction failure: C1, C4, C5, C6, C9, C10, I1, I2, I3. Ill-posed: none.

For comparison, round 4 after F-030: 0 / 7 / 7 / 0 (not accommodated) / 6 (ill-posed). Round 5 has no ill-posed case. It has 9 construction failures, and 7 of them come from a defect a grader's executable counterexample exposed.

---

## 1. Rules and precedents this audit uses

1. **G-2.** A case is graded on the template as presented. A one-conjunct or one-constant repair is "fix argued" and does not change the grade (Q-10 asks whether that should stand).
2. **Strict headline (G-13).** A reading not supported by the challenge text is a sensitivity.
3. **G-9 outcome over construction grade.** If a required item is ill-posed, that outcome governs, as F-030 did for V4-C8. This matters only under Q-1 (B).
4. **Counterexamples.** I re-ran every grader script that the decisive points rest on, except `grader-V5-I4-facts.py` (its first version ran for more than 15 minutes; the case's grade does not rest on it). §5 lists the runs.

---

## 2. Per-case audit

### V5-C1 — ext4 JBD2 journal. As graded: construction failure. **Confirmed.**
- **Decisive point, re-derived.** Builder §2.5, line 120: `OK` constrains only an *unrevoked* copy ("A copy `(t, b, v)` that no `WR(b, t′, ·)` with `t ≤ t′` revokes has `WF(b, ·, s′)` …"). Line 119 asks only that `WF` be functional and point inside a node. A `WF(0, A, 1)` entry naming the revoked `copy(1, 0, A)` satisfies "a `WF` … entry pointing at `s` matches the record there". The effects write `Home(b) := v` for each `WF` entry. Under τ = frozen, A2 ranges over every admitted commit, so the forged witness breaks A2.
- **Re-run [Exp].** `grader-V5-C1-scan.py challenges-v5-model.py`: honest witness `home = {0: D, 1: B}`; forged witness `Φ_scan True`, `home = {0: A, 1: B}`. This is the G2/G5 violation that challenge line 142 names. CG stands.
- **Secondary causes.** C1's "no device reads" is missed by the delete-query probes (Δ-K8, C-4.12 line 1280). C2's `J + 1` is missed by `u`. G-11/G-6 apply to the write and flush bounds. Each alone gives unacceptable cost.
- **G-9 (m = 0).** The repair `max(1, ⌈m/t⌉)` is forced by line 61 ("with one descriptor this is `2 + m + [r>0]`"), line 65 and the example's T3 (3 writes). It is a defect (Q-1 (A)).
- **Checklist:** complete. Cap check (IC-5) absent: `WF`, `WR`, `WN` are functions of the `Jr` facts the guard reads, so `β = (0, 0, k)` fits [IA]. That is a presentation gap (Q-3).

### V5-C2 — md RAID-1 with write-intent bitmap. As graded: unacceptable cost. **Confirmed.**
- **No correctness failure found.** Re-run [Exp] `grader-V5-C2-model.py`: PASS, 175 485 states (100 742 crashes, 91 786 resyncs); example `A = B = [0, x, y, 0]`.
- **Costs.** Strict complete accounts (G-13) are missed: C1 by `p`, C2 by `C·D` (`DB` delete probes). C3 and the `A`-read count do not stand, because line 206 declares only the bitmap (L-136, G-15 (ii) excluded: the index spans `N/C` units and is consulted before any tuple is charged). The write bounds fall under G-11/G-6. No reading the text supports makes the case informal; the grader's sensitivity (ii) needs three unsupported readings.
- **R-DOM spot check** [IA]: no quantifier over a computed value in builder §2.

### V5-C3 — ClickHouse MergeTree. As graded: unacceptable cost. **Confirmed**, with IC-1 applied.
- C1 is missed by the per-distinct-key counting term (ratio grows with `G` and `P_a`). Under strict R3-6 and R3-8 it is also unexpressed (`Root`, `Kid`, `Cnt` undeclared; `Cnt` exceeds the declared size). C2 is missed. C3's writes fall under G-11/G-6.
- **IC-1, decided: strict.** Line 286 ("`merge` reads `Σ g_{p_i}` granules") has no `O(·)`, so the merge read bound is **missed** by `Σg + m`, with cause CG (a witness-built delete would remove `Σg`, as builder C does in C7/C10). The grader's "(a) yes, constant 2" entry should read "no". No grade change.
- **R-DOM** [IA]: `Cand`'s TC conjoins `∃f. First(P̄, u′, f)`, so `u′` ranges over stored values; `b + 1` occurs only inside an atom (a probe). Safe.
- **IC-5:** `WG` and `WM` are Θ(Σ rows), bounded by `k·‖F|Gr‖` with `Gr ∈ Rd`, so `β = (0, 0, k)` fits [IA]. Presentation gap under Q-3 (A); construction failure under Q-3 (B).

### V5-C4 — ZooKeeper. As graded: construction failure. **Confirmed**, on the second ground.
- **Ground 1** (the `y = cv(q)` witness check comes before `SESSIONEXPIRED`/`NONODE`, builder lines 90–96). It rests on reading `cv(q)` existentially when `q` is absent. The builder does not say how the atom reads; the existential reading is the one the template uses for every other node read. Plausible, but it is an interpretation of an under-specified atom.
- **Ground 2** settles the case without it. The challenge's `multi(ops)` (line 347) applies ops such as `create(s, path, …)` (line 325), which carry a session. The builder's `Op(j, kind, path, data, ver, eph, seq)` (build line 161) has no session column and `multi` takes no session. So `SESSIONEXPIRED` (first in the precedence, line 327) and `ephemeralOwner := s` (line 332) are undetermined for creates inside `multi`. The template is incomplete at program level (G-2). CG.
- **IC-13:** see Q-5 (no effect).

### V5-C5 — Roaring bitmap. As graded: unacceptable cost; re-check: construction failure. **Re-check confirmed.**
- **Decisive point, re-derived.** Builder line 77: `to_list` = `{k·P + l : El(b,k,l) ∨ ∃j s e. RS(…) ∧ RE(…) ∧ (l = s ∨ [TC_{u,u′} u′ = u + 1 ∧ u′ ≤ e](s, l))}`. `refs = {El, RS, RE}`; `Nat` is not referenced. By R-DOM (C-4.12 lines 848–858) `D` holds the values of referenced heads only, and C-5.6 line 1036 says "every TC path range[s] over `D` only". The builder's invariant NM ("puts every position … in `D`", build line 53) helps only formulas that mention `Nat`. The same holds for `select`'s container walk (line 76, "`p′ ∈ D` by NM") and for the universe walk (line 67, "values in `D` by NM"), which `rank`, bitmap `select`, conversions, `run_optimize` and normalisation use.
- **Re-run [Exp].** `grader-V5-C5-rdom.py`: `D(to_list)` Int part `[0, 1, 5, 9]`, `to_list = [0, 1, 65541]` against `[0..9, 65541]`; with `Nat` referenced, the full list; `select(6)` with `CC = {2, 3, 4}` stops at `(1, 2)`. A4 and acceptance criterion 8 fail on the challenge's own example. This is V5-I1's shape, graded alike. CG stands.
- **Original grade's points.** C5–C7 bitmap terms missed by Θ(w) (FL). That is now a sensitivity on the fixed template. The C3 and C1-run-term defects are as recorded (Q-1 (A)). Under Q-1 (B), C3's repair fails (c) and C5 becomes ill-posed.
- **C-7 text defect** that this case exposes: §4 item 1.

### V5-C6 — page-mapped FTL. As graded: construction failure. **Confirmed.**
- **CG 1, re-derived.** Builder line 66: "the old active block becomes full. Victim `x` := the `St(·, "full")` block with the least `valid`". Line 52: "the active block has no `St` tuple". FS-7 step 7 evaluates every query on `S_pre`, so the just-filled block is never a candidate. Challenge line 523 and its model include it.
- **Re-run [Exp].** `grader-V5-C6-victim.py`: at `(3, 3, 4)` the template picks block 0 with 3 copies, "C1 violated: 4 programs > 1 + V = 3"; at `(3, 2, 2)` erases `[0, 1, 2]` against the model's `[0, 1, 0]` at 7 writes.
- **CG 2.** Effects read `Rs`, which the same invocation inserts. Every FS-7 query reads `S_pre`, where `Rs` is empty, so `Map = ∅` after recovery. The witness check names `WIT` relations inside constraints, which FS-7 step 9 (`π̄_c = ([], ∅, ∅, p, o)`, C-4.12 line 1015) and MO5 (C-5.6 line 1231) exclude. Both CG causes are independent of each other.

### V5-C7 — extendible hashing. As graded: unacceptable cost (bound not expressible). **Audited: Accommodated at unacceptable cost.**
- The write bounds fail through G-11, which hands them to G-6. G-6 reads "a device-block bound they miss **is unacceptable cost** until an incremental backend is proved". So this is a cost failure, not "only criterion 5" (G-7). Graders A (C1, C2), B (C3) and D (I6) record it that way. **Independently**, R7-5 is not in checklist (i). On the strict reading of C3 (line 623, "Directory work: `O(2^d)` per halving"), a `delete` with no halving does `O(W²)` work on the directory heads (`Dep`'s max test, build line 104), which no stated term covers and which names `W`. That is a G-5 miss, and avoidable (per-depth counts), so it is CG for that row.
- The category is unchanged; only the qualifier goes. The read bounds stay unexpressed (L-136, G-15; `Hx` undeclared). Before the summary, grader C should add R7-5 to (i) (the checklist has an unlisted interpretation choice).
- Caps checked by the grader (finite key universe): fine.

### V5-C8 — wavelet tree. As graded: unacceptable cost. **Confirmed.**
- C4 space `n·lg σ + o(n·lg σ)` bits is missed for every `w_H`: at least 3 words per fact, leading constant 1 (FL: C-4.12 FS-12.6, L-25, L-26; C-5.6 L-12).
- **IC-12, decided.** On the grader's own strict R8-2 the build bound is also missed on rebuilds, and the headline should say so. No grade change.
- σ = 1 defect: a scope slip, so a defect (Q-1 (A)).
- Re-run [Exp]: `c8` PASS, max probe ratio 0.917.

### V5-C9 — persistent array by path copying. As graded: construction failure. **Confirmed.**
- `new(n)`'s witness has `8n − 4` cells, against the cap `β = (0, c, 0)`, i.e. `2c` (`‖args‖ = 2`). No cap shape rescues it: `β₂·‖F|Rd‖` is nothing on a fresh instance, and `β₀`, `β₁` are constants. Re-run [Exp] `cap_checks`: first failing `n` = 3, 17, 257 for `c` = 8, 64, 1024. A3(a) fails.
- **Not too harsh.** The challenge describes one array of size `n` (item 9, "An array of size `n`"), so one template per `n` (G-5) is admissible. A witness-free construction therefore exists (the grader's fix argued, as builder C's own C10 does with `Rg`). CG, not FL.

### V5-C10 — segment tree with lazy propagation. As graded: construction failure. **Confirmed.**
- The stated cap is `β = (c₀, 0, 0)` with `c₀ = 4·(4⌈lg n⌉ + 1)·c_cell` (build line 65). Node values are unbounded `Int`s (line 764, arbitrary `x`; sums accumulate). Re-run [Exp] `cap_checks`: after one large `add`, the next honest witness is 17 / 53 / 197 cells against `c₀` = 4 / 16 / 64. `tooLarge`, so A3(a) fails.
- **Too harsh?** The fix is one cap triple (`β = (0, 0, 1)`, since the witness is a subset of `F|Node`). Under G-2 a stated program component is graded as stated (C-4.12 line 921: β is part of `code`). The asymmetry with cases that stated no β is the subject of Q-3. The asymmetry with other one-change fixes is the subject of Q-10. Recommended: CG stands.

### V5-C11 — outbox, broker, idempotent consumer. As graded: inherent. **Confirmed.**
- Line 836 requires A and C "separately registered, as frozen extensions installed by different owners", and adds "A single construction that merely satisfies the properties above is not enough". G-14's first sentence governs. FS-14 A0(iii) relates one template owned by one principal, and FS-11.2 M-op forbids client-side control flow and multi-invocation operations. No construction meeting line 836 is in the relation. FL, inherent.
- **Independent FL**, under strict R11-3: no read confidentiality (C-4.12 L-2). I agree that "only by A's operations" restricts reads.
- Re-run [Exp]: none needed beyond the grader's `m11` runs (challenge semantics). The L-142 question is Q-9.

### V5-C12 — orchestrated saga. As graded: inherent. **Confirmed.** Sensitivity corrected.
- The headline is as for C11 (line 922). Under Q-9 (B) it would be informal, since the grader's bounded model passes.
- **IC-3, decided (Q-4):** C1's "orchestrator log writes" are durable writes ("Every transition is one durable log write", line 890). Under G-11, read strictly, they are synchronous writes. Only whole-state backends are proved (G-6), so the client-level sensitivity is **Accommodated at unacceptable cost**, not informal.
- Re-run [Exp] `V5-C12-grader-check.py`: all 5 configurations PASS; C1 fault-free worst 3 log writes.

### V5-I1 — gap-bounded coverage set. As graded: construction failure. **Confirmed.**
- `Cov₀` quantifies `p`, `q` over `D` with the disjuncts `p = −r`, `q = L + r`. These are Β₀ terms, not constants (`consts` collects constants only, C-4.12 line 851), and they are in `D` only by coincidence. Re-run [Exp] `grader-V5-I1-cov0.py`: strict R-DOM refuses 955 of 1 506 valid inputs and accepts no invalid one; the example `L = 10, r = 2, P0 = {1, 4, 6, 9}` is refused. A2 and A3(a) fail.
- The secondary miss (`members` under `sort`, L-141) would give unacceptable cost alone.

### V5-I2 — rollback-evident stamped map. As graded: construction failure. **Confirmed.**
- The recovery checks are post-state constraints that name `WM`, `N_w`, `E₀` (witness relations). Constraints get an empty witness (C-4.12 line 1015), and MO5 refuses `WIT_j` (C-5.6 line 1231). So A0 fails, or only "no `Rs("bad")`" survives.
- Re-run [Exp] `grader-V5-I2-model.py`: part 1 PASS (170 089 runs, honest witness); part 2: forged-value and extra-key witnesses pass and install a wrong map. A2 fails.
- **IC-7:** `O(log K)` at `K ≤ 1` is Q-2. It does not affect this grade.

### V5-I3 — burn-on-open envelope store. As graded: construction failure. **Confirmed.**
- **Re-run [Exp]** `grader-V5-I3-clock.py`: `[seal(x), destroy(2), open(1, r1)]` gives `info (3, r1)` in the item and `(2, r1)` in the template.
- **Is the item itself contradictory?** Yes, more than the grader records. Line 226 ("`t` … increments by one at the start of every `seal`, `open` and `destroy` call") conflicts with line 238 (refused `destroy` "changes nothing") and with line 7, not only with PO-3/PO-4. Three repairs are conceivable:
  - (R-A) "changes nothing except `t`";
  - (R-B) refused statuses leave `t` unchanged;
  - (R-C) `open` always ticks and refused `destroy` does not (the template's behaviour).
  Only R-A agrees with the self-check model (`Env.destroy`, `Env.open` do `t += 1` before any check) and with the example's `t = 5 → 6` on an `ALREADY_OPENED` call. G-9 (b) therefore selects R-A. The template fails R-A, and also R-B (`open` of an unknown id ticks).
- CG stands. The grader's (h) entry should also cite line 238 as part of the same defect. No grade effect.
- **IC-15:** see Q-6 (cause label only).

### V5-I4 — refit-continuity assemblies. As graded: unacceptable cost. **Confirmed.**
- `lineage(a)` is an observer (item V5-4, Observers) returning a sequence. `seq(pos)` charges Θ(ℓ log ℓ) against O(ℓ): FL (L-141). The set reading is not supported (G-13). Every other bound is met at grade 1, under the FS-12.9 form (Q-2: `O(c log S)` at `S = 1`; no effect here).
- Grader script not re-run (see §1 item 4).

### V5-I5 — coupled lending token buckets. As graded: inherent. **Confirmed.**
- Line 477 states separate registration. FL twice: A0(iii); and `tick` writes both owners' frozen heads, which MO3 + H2 forbid. This shows that L-142 understates the write shape (§4 item 2).

### V5-I6 — cross-owner pinned catalog references. As graded: inherent. **Confirmed.**
- Line 584 states separate registration. The presented separately registered pair fails I1 by an admitted direct `unpin` (A2 ranges over every admitted commit). No separately registered pair can close the hole under H2/MO3.
- **IC-4:** the grader's (d) entry "no quantity in the frozen text counts device writes" is wrong: an S-level action count is a G-1(b) quantity. **IC-11:** `add_ref`, `drop_ref` and `delete_doc` also miss strict read accounts. Neither changes a grade: the sensitivity is already unacceptable cost.

### V5-I7 — unit-marked co-owned register. As graded: informal. **Confirmed, conditional on Q-2.**
- **Programs and bounds.** Re-run [Exp] `grader-V5-I7-I8-facts.py`: `K_umr` equals `Joint` on 657 294 / 152 115 / 219 192 steps. Every observer, `Hc` exact. No R-DOM trap: `0` is an `Int` constant of the query (C-4.12 line 852).
- **The open point (IC-7, Q-2).** The invention header (line 5) defines "O(f)" as "at most `c * f` primitive steps". `approve`/`revoke` are bounded by O(u_h · log Q) (line 690). At `Q = 1`, `log Q = 0`, so the literal bound is 0 steps. `revoke` with `u_h = 0` gives the same. No implementation meets this, the item's own sketch included, and PO-2 ("`approve` marks exactly the units `h` holds") forces Ω(u_h) work.
- The grader met the bound through FS-12.9's additive term (`≤ c·(u_h log Q + 1)`) without saying so. On Q-2 (A) or (C) the grade stands. On Q-2 (B), the literal reading as strict headline, I7 becomes **Accommodated at unacceptable cost** ("bound unattainable as written").

### V5-I8 — lead-locked ascending bid book. As graded: informal. **Confirmed.**
- Every bound is O(1). Re-run [Exp]: `K_bid` equals `Book` on all 5 instances. The `R`/`δ`/`W` checks, the four delta cases and the `NIL` constant were re-read [IA]. No vanishing O-term, so Q-2 does not touch it.

---

## 3. Consistency-pass issues: decisions

| Id | Decision | Grade effect |
|---|---|---|
| IC-1 | Strict (A's reading). C3 merge reads missed, cause CG for `Σg` | none |
| IC-2 | Agree. C7 → "Accommodated at unacceptable cost"; R7-5 added to C7 (i) before the summary | qualifier only |
| IC-3 | Agree, G-11 applies to durable log writes (Q-4) | C12 sensitivity → unacceptable cost |
| IC-4 | Agree (A/B/C). I6 (d) entry corrected | none |
| IC-5 | Q-3 (recommended: an unstated β is a presentation gap when a fitting β is exhibited; a stated β is graded as stated) | none on (A); C3 → construction failure on (B) |
| IC-6 | Agree; C5 re-check confirmed (also the universe walk, build line 67) | C5 → construction failure |
| IC-7 | FS-12.9 form governs (Q-2) | none on (A); I7 → unacceptable cost on (B) |
| IC-8 | "Defect" for C1, C5, C8 (Q-1), with uniform ill-posed sensitivities | none on (A); C1, C5, C8 → ill-posed on (B) |
| IC-9 | One position: L-142 is a text defect (§4 item 2). Every composition case reports both rows (B adds a one-template row to C11, C12; D adds a client-level row to I6) | none |
| IC-10 | Adopt the reviewer's rule: CH only for state the challenge's own operations consult; construction helpers FL if forced, else CG. I3's `Cnt` is CG/FL, not CH | cause labels only |
| IC-11 | Strict (complete I/O account). I6 sensitivity misses recorded | none |
| IC-12 | Agree. C8 headline records the rebuild miss | none |
| IC-13 | Q-5 (recommended: the named reference suffices) | none |
| IC-15 | Q-6 (recommended: C6-G1 (c) as written constrains the answer; the I3 route stands under G-3) | cause label only |

**Checklist completeness (Stage D step 2).** All 20 files have entries for (a)–(j) [Emp; one row per item counted]. The following are incomplete or wrong as entered. Each can be closed by an appended note from the grader (as V5-C5 did) before the summary:
- C7 (i): R7-5 is missing.
- C3 (a): merge "yes, constant 2" should read "no" (IC-1).
- I6 (d): the writes entry is wrong (IC-4).
- C8: headline vs (i) R8-2 (IC-12).
- I3 (h): line 238 is not cited.

Two checks are outside the checklist but bear on correctness. Graders A, B and D did not check witness caps (IC-5), and graders A, B and C did not check R-DOM (IC-6). I spot-checked R-DOM for the cases still graded unacceptable cost or informal (C2, C3, C7, C8, I4, I7, I8): no quantifier, TC path or IFP stage ranges over an unreferenced computed value [IA]. I recommend adding both checks to the checklist for round 6 (Stage E).

---

## 4. C-7 text defects confirmed (with concrete cases)

1. **C-6 §"Guidance. Position head" (C-6 line 521) and L-114 (line 1240), carried unchanged into C-7.**
   - The guidance says a position head "puts `0..N−1` into `D`". By R-DOM it does so only for formulas that **reference** the head (`vals(S, refs(φ))`, C-4.12 line 850).
   - Concrete case: V5-C5. Builder line 53 cites this guidance ("It puts every position, count and prefix sum in `D` (C-6 L-114, guidance 'position head')"), and the template fails on the challenge's example (§2, C5). V5-I1 has a related slip, with computed sentinels in a quantifier.
   - A text defect: the frozen R-DOM governs, so no grade changes.
2. **L-142.**
   - (a) "Composition is accommodated … **or at client level**" names an accommodation route that FS-14 does not define. C-7 adds no mechanism (§0.2), so the words can only mean that the components are accommodated separately. Concrete cases: V5-C11, V5-C12, V5-I6 (an admitted direct `unpin` breaks the client protocol's I1).
   - (b) Its last sentence limits the non-accommodation to owners "that read each other". FS-14 A0(iii) excludes every separately registered composite. And V5-I5 needs one operation that **writes** both owners' heads (MO3 + H2), which the row does not mention.
   - Grader B calls this a defect; grader D calls it "not false, imprecise". I side with B on (a): read as a row of F₇, it asserts an accommodation that no clause gives. No grade changes under Q-9 (A).
3. **Missing limitation rows** (consequences of frozen clauses, not mechanism defects; no grade rests on them):
   - the Δ-K8 delete-query charge makes a blind overwrite cost modelled reads (V5-C1, C2, C6, I2);
   - no word-parallel operation, so bounds in reference words (`2^h/w`) are missed by Θ(w) (V5-C5, original grade and sensitivity);
   - whole-cell space cannot meet bit-level or succinct space bounds (V5-C8);
   - a multiset output pays ≥ 1 device probe per distinct key (V5-C3);
   - L-134's narrowed wording omits L-26's exponential write and space charge for block-wide tuples (V5-C3);
   - an atomic S-level crash-and-recover pays Θ(volatile state) to discard it (L-117 with FS-12.6 step 7; V5-I2).

   The V5-C7 "page-table" point follows from L-136 as written; no new row is needed.

---

## 5. Runs made for this audit (P3-3 item 4: every run reported)

All runs are `python -I`, Python only. None is a P3 bounded run, and no A-clause is checked on the C-7 machine. All are [Exp].

| Script (args) | Result |
|---|---|
| `grader-V5-C5-C7-C8-C9-C10.py` | C5 C3 counterexample `h = 4..12`; one comparison never decides `[2, 4]`; C7 7176 transitions PASS; C8 max ratio 0.917; C9 450 302 transitions PASS; C10 `|V| ≤ 4 lg n + 1` (slack 0); **C9 cap counterexamples n = 3/17/257; C10 cap counterexamples (17 > 4, 53 > 16, 197 > 64)** |
| `grader-V5-C5-rdom.py` | **`to_list = [0, 1, 65541]`**; with `Nat`: full list; `select(6)` terminal wrong |
| `grader-V5-C1-scan.py challenges-v5-model.py` | **forged witness: `Φ_scan` True, `home = {0: A, 1: B}`** |
| `grader-V5-C2-model.py` | PASS, 175 485 states |
| `grader-V5-C6-victim.py challenges-v5-model.py` | **C1 violated at (3, 3, 4); divergence at 7 writes at (3, 2, 2)**, 267 runs |
| `grader-V5-I1-cov0.py` | **955 valid inputs refused; example refused** |
| `grader-V5-I2-model.py inventions-v5-model.py` | part 1 PASS (170 089); **part 2 forged witnesses accepted** |
| `grader-V5-I3-clock.py inventions-v5-model.py` | **divergence `[seal(x), destroy(2), open(1, r1)]`**, 334 090 runs |
| `grader-V5-I7-I8-facts.py inventions-v5-model.py` | all 8 configurations OK |
| `V5-C12-grader-check.py` | all 5 configurations PASS; C1 worst 3 |
| `grader-V5-I4-facts.py` | **not re-run** (long; the case's grade rests on the L-141 charge, not on the run) |

Every counterexample the graders reported reproduces. Every PASS the graders reported reproduces. No new counterexample was found.

---

## 6. P3 compliance

| Check | Result [Emp] |
|---|---|
| P3 sentence present in every result file and builder file | 20/20 results; 20/20 builder files (`grep -L` over `build/*.md` is empty); `CONSISTENCY.md` yes |
| P3-2 shortfall (one-line summary referring to items 1–9) | 20/20 results |
| Case described as machine-checked, kernel-checked or MC at case level | none (every occurrence is the P3 sentence or a denial; the one other hit, V5-C1 line 29, is a denial) |
| "bounded-checked (P3)" label used | never (no `Checker/` run in the round) |
| Runs reported, counterexamples included (P3-3 item 4) | yes in all 20. Counterexamples against the builder's grade: C1, C5 (re-check), C6, C9, C10, I1, I2, I3. I4 reports its stopped first run. I6 states no run |
| Builder evidence counted toward grader independence (P3-3 item 5) | no (graders re-ran builder scripts as builder evidence and wrote their own where decisive) |
| Evidence label | B uses `[Emp]` and A, C, D use `[Exp]` for the same kind of run; cosmetic; the summary should use one label |

**P3 compliance: met.**

---

## 7. Q-list for the orchestrator (questions of protocol reading that decide grades)

| Q | Question | Options | Cases affected | Recommendation |
|---|---|---|---|---|
| **Q-1** | Does a G-9 repair that **raises a cost the challenge promised** fail (c)? (IC-8) | (A) No: a repair that corrects a formula, scope or counting unit, where the item's own text or example fixes the intended value, is a "scope, wording or representation slip". (B) Yes: any repair that weakens a stated promise, cost included, fails (c), so ill-posed, which overrides the construction grade (F-030 V4-C8) | C1 (m = 0: line 61, line 65, example T3), C5 (C3: "matched" → "present", line 443's canonical rule and line 477's normalising term), C8 (σ = 1 degenerate). On (B): C1, C5 → ill-posed (from construction failure), C8 → ill-posed (from unacceptable cost) | **(A)**. G-9's own words list "scope" and "wording" slips. F-030 accepted V4-I1's scope repair. C5's repair is the weakest of the three (no example fixes it) and should keep its ill-posed sensitivity. The other two should record theirs uniformly |
| **Q-2** | How is an O-bound read where **f vanishes at small parameter values** (`log Q` at `Q = 1`, `log K` at `K ≤ 1`, `u_h = 0`), when the invention header defines "O(f)" as "at most `c * f` steps"? (IC-7) | (A) G-1(a): the bound is expressed and graded as an FS-12.9 grade against the item's reference, with its additive `+1` (D's practice). (B) Literal, as strict headline (G-13): unattainable, so unacceptable cost ("bound unattainable as written"). (C) G-9: the bound contradicts the item's own obligation (V5-7 PO-2 forces Ω(u_h)), so it is a defect, repaired to `O(1 + u_h log Q)` | **I7** (informal → unacceptable cost on (B)); I1, I2, I4 (no headline change) | **(A)**, with (C) as the justification against G-13. A bound that the item's own sketch and its own obligations violate is a notation slip, not a reading of the challenge. Record the notation defect for Stage A (inventions set, line 5). If (B), I7 is the round's only informal case lost |
| **Q-3** | **Witness caps** (IC-5): β is part of program code (C-4.12 line 921). What if it is unstated, stated wrong, or no β fits? | (A) Stated β graded as stated (G-2). Unstated β: a presentation gap, recorded, if the grader or auditor exhibits a β that admits the honest witness in every reachable state; otherwise construction failure. (B) Unstated β is a G-2 omission: construction failure. (C) A stated wrong β that one other triple would fix is also a presentation gap | (A): C10 and C9 stay construction failure; C1, C3, C4, C5, C6, I1, I2, I3 recorded as gaps. (B): **C3 → construction failure**. (C): C10 → informal (its sensitivity) | **(A)**. It is G-2 applied to what was presented. A builder who states a β commits to it. A builder who states none presents an incomplete code tuple whose missing component the reviewer has shown can be filled ([IA], `CONSISTENCY.md` §8). Require β in builder briefs from round 6 |
| **Q-4** | Is a "**durable log write**" a synchronous write for G-11? (IC-3) | (A) Yes (strict). (B) No: a transition count | C12 client-level sensitivity (informal → unacceptable cost); C11's transaction and commit counts are not writes in either case | **(A)**. G-11 covers "synchronous writes, or other device I/O"; line 890 says "durable log write" |
| **Q-5** | Must a bound expressed as an FS-12.9-style grade (G-1(a), G-10) hold against **every** `R ∈ 𝓡(S)` (FS-12.10)? (IC-13) | (A) No: G-1(a) and G-10 name **a** reference; FS-12.10's `∀R` defines F₇'s accommodation grade, which no round-5 result claims. (B) Yes, at every event kind | C4, C11, C12 sensitivities only | **(A)**. No headline changes either way |
| **Q-6** | Does C6-G1 (c) constrain **write effects** built from a witness checked only by a RAM fingerprint? (IC-15) | (A) No: (c) constrains "the bounded operation's answer"; effects fall under A2, with collisions external under G-3. (B) Yes | I3 `destroy`-read cause (CG on (A), FL on (B)) | **(A)** as written. Record for Stage E that (c) should say whether it covers effects |
| **Q-7** | Is a write bound that fails through **G-11 → G-6** a criterion-5-only failure (G-7, "bound not expressible")? (IC-2) | (A) No: G-6 says "is unacceptable cost". (B) Yes | C7 qualifier | **(A)**. Graders A, B and D already apply it |
| **Q-8** | **Unqualified counts** ("reads `Σg`", "`C·D` reads", "exactly") and **complete I/O accounts** (a bound listing only writes means 0 reads): strict? (IC-1, IC-11) | (A) Strict, as headline (G-13). (B) Within a constant / reads unbounded | C2, C3, C6, I2, I3, I6 (sensitivity); no headline change in round 5 | **(A)**. State it as a G-rule (it decided several rows) |
| **Q-9** | Does C-7 L-142's "**or at client level**" make a client-level composite of separately registered owners an accommodation? | (A) No: a limitation row adds no relation (C-7 §0.2); FS-14 A0(iii) and FS-11.2 M-op govern; G-14's first sentence. (B) Yes, by L-142's words | Headlines of C11 (stays inherent on L-2), **C12 (inherent → informal on (B))**, I5 (stays inherent: `tick`), I6 (stays inherent: direct `unpin`) | **(A)**. Record L-142 as a text defect (§4 item 2) |
| **Q-10** | **One-change repairs.** Is a presented template whose failure a single conjunct, constant or guard-to-return change would fix a construction failure (G-2), or a presentation gap? | (A) Construction failure, with "fix argued" recorded (G-2 as written). (B) A presentation gap, graded on the fixed template | C1, C4, C5, C6, C10, I1, I2, I3 (on (B) most would become unacceptable cost, informal for C4 and C10) | **(A)**. G-2 says "A better design described only in prose does not change the grade", and the round-4 audit applied it without exception. The 9 construction failures are a Stage E finding about builder error, not about F₇ |
| **Q-11** | **Undeclared helper state**: cause attribution (IC-10) | (A) CH only for state the challenge's own operations consult; construction helpers FL if forced, else CG. (B) As graded (four different labels) | Cause labels of I2, I3, C3, C6, C7, I6 (no grade change) | **(A)** |
| **Q-12** | Does an **all-`delayed(∞)` commit class** escape G-11? (graders A; all four agree) | (A) No (C-7 §0.3 R7-6; FS-16.4 `prog^d` still issues writes; SC-1m (a); G-11's "not exploited"). (B) Yes | Secondary causes of C1, C6, I2, I3; C2's headline stays unacceptable cost on read misses either way | **(A)**, affirmed for the record. Moot for every headline |

---

## 8. What this audit does not claim

- No Lean was run, and no case is machine-checked at case level (P3-3).
- The R-DOM spot check and the cap-fit statements are [IA].
- I did not re-run `grader-V5-I4-facts.py` (long) or the challenge models' full self-checks. The graders' runs of these are reported as theirs.
- The result files stay as their graders wrote them. This audit proposes grades; the orchestrator decides the Q-list in a finding (Stage D step 5) before any round summary (step 6).
