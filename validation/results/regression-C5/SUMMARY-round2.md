# Regression of the round-2 (persistence) cases on C-5.6 v1: summary

- **Kind.** This is a regression re-run (`validation/regression/README.md`), not independent validation.
  - Every case was disclosed after the C-4.12 freeze.
  - C-5 was designed with these cases in view: C-5.6 §0.3 and §2 cite P-A1, P-A3, P-A5, PB2-1, PB2-4 and PB2-6 as forcing R-ARG and R-ALG, and §4 states the designer's expected outcomes.
  - Passing them shows only that C-5.6 does what it was built to do.
- **Frozen version.** C-5.6 v1 (`foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1`, commit 045c877, SHA-256 of the committed blob `31b3bc1d…cad72a`). Not modified.
- **Cases.**
  - Withheld v2 persistence A1–A5 and B1–B4, recorded as P-A1..P-B4 (`validation/disclosed/withheld/challenges-v2-persistence.md`, SHA-256 `f23f5fad…c9569`).
  - Blind invention v2 B2-1..B2-6, recorded as PB2-1..PB2-6 (`validation/disclosed/blind-invention/inventions-v2-persistence.md`, SHA-256 `2e517efb…4b6371`).
- **Prior results.** `validation/results/round2/*.md` against C-4.12 v1, and `research/findings/F-027-stage-e-failure-analysis.md`.
- **Method.** For each case, start from the round-2 result:
  - **Rebuilt.** The six cases that failed on L-70 or L-12 (P-A1, P-A3, P-A5, PB2-1, PB2-4, PB2-6) were rebuilt where C-5.6 bears on them. Four of them got a small kernel check of the new L₅ guards and queries on the C5 model's evaluator.
  - **Carried over.** Atom-only templates were carried over by the transfer argument (§2).
  - **Persistence cases.** The backend-level cases (P-B1..P-B4) were carried over because FS-16 is unchanged (§2).
  - **Not re-run.** Round 2's heavy Lean was not re-run.
- **Date.** 2026-12-18.
- **Provenance note.** The regression agent wrote the fifteen `R2-*.md` files; the harness refused its write of this summary file, so the orchestrator saved the agent's text here verbatim.

## 1. Outcomes

| Id | Round 2 (C-4.12) | C-5.6 | Change | What decides it |
|---|---|---|---|---|
| P-A1 | Not accommodated (inherent) | **Accommodated (informal)**, conditional on U-8 | **improved** | `Map`/`Seq` arguments. Ids are `H(tag ++ CAT[ser…])`, values, so they are stable across `gc` (machine-checked on an instance). Collision-explicit S. I3 holds in S without CR [IA]. `merge3` is a witnessed operation [IA, weak] |
| P-A2 | Accommodated (informal) | Accommodated (informal) | none | atom-only; the incremental backend for the block bound is still argued, not proved |
| P-A3 | Not accommodated (inherent) | **Accommodated (informal)** | **improved** | `append(batch : Seq)` in one invocation (queries machine-checked). Compaction O(range) by an unencoded `Sup`-mark design [IA]. Block bound as P-A2 |
| P-A4 | Accommodated (informal) | Accommodated (informal) | none | atom-only; the counting table is now unnecessary (LET-Σ) |
| P-A5 | Not accommodated (inherent) | **Accommodated (informal)**, conditional on U-8 | **improved** | the core computes `MTH` with a witnessed spine (machine-checked on an instance). T3's reduction to CR is an external lemma only (U-8). Corruption is detected by a backend (P-B2's route), not by the foundation |
| P-B1 | Accommodated (informal) | Accommodated (informal) | none | generic persistence MC; FS-16 unchanged |
| P-B2 | Accommodated (informal) | Accommodated (informal) | none | `cow_admissible_but_lies` still holds; R-INT is deferred |
| P-B3 | Accommodated (informal) | Accommodated (informal) | none | idempotence from FS-16 (MC); bounded recovery only by the `predo` backend |
| P-B4 | Accommodated (informal) | Accommodated (informal) | none | lifespan-model MC; exhaustion clauses are not guaranteed (R-INT) |
| PB2-1 | Not accommodated (inherent) | **Accommodated (informal)** | **improved** | `apply(c, u : Seq(Str))`. C-5.6 §4's three-guard witnessed template, and canonical storage (machine-checked on instances) |
| PB2-2 | Accommodated (informal) | Accommodated (informal) | none | atom-only; creation order still stored (R-ORD) |
| PB2-3 | Not accommodated (inherent) | Not accommodated (inherent) | narrower | `·` removes the arithmetic reason. Secrecy (L-2), randomness (FS-2.8) and untrusted storage remain |
| PB2-4 | Not accommodated (inherent) | **Accommodated (informal)** | **improved** | `commit(ps : Set(E), nodes, edges, refs)` with minting per label. U-3 is mild; grades are subject to U-4 |
| PB2-5 | Not accommodated (inherent) | Not accommodated (inherent) | narrower | `D` and `S` are now arguments, but there is still one principal per commit (R-AUTH(b), U-5) |
| PB2-6 | Not accommodated (inherent) | **Accommodated (informal)**, per fixed `n` | **improved** | flat labelled presentation, clique-cover canonical storage, witnessed letter names [IA]. One template per `n` |

Totals on C-5.6:

| Outcome | Count |
|---|---|
| Accommodated (machine-checked) | 0 |
| Accommodated (informal) | 13 |
| Accommodated at unacceptable cost | 0 |
| Not accommodated (construction failure) | 0 |
| Not accommodated (inherent) | 2 |
| Challenge ill-posed | 0 |

The round-2 totals were 0 / 7 / 0 / 0 / 8 / 0.

**Regressions (worse outcomes or lost obligations): none.**
- No case moved to a worse category.
- No round-2 obligation lost status:
  - the general pure-Lean theorems (PV1, PV4, PV6, PB1–PB4) are unaffected;
  - the atom-only fragment and template runs on L0E transfer by the embedding theorems [IA instantiation, not re-run].

**How much the six conversions rest on.** Every conversion is informal, and five of them depend on a judgement or a deferred requirement:
- **P-A1 and P-A5: U-8** (the collision-explicit presentation, and for P-A5 an external CR reduction). A grader who rejects U-8 would grade both **Not accommodated (inherent)**.
- **P-A5's corruption clause and the block bounds of P-A1, P-A3 and P-A5** rest on backends that FS-16 does not guarantee. This is the P-A2 pattern, which round 2 also graded informal. With only the proved whole-state backends, P-A2 to P-A5 would be **Accommodated at unacceptable cost** (P-A5 only once U-8 is accepted).
- **PB2-6** is per fixed `n`. A grader who requires one template for every `n` must rely on a sketched route, and without it the case would be **Not accommodated (construction failure)**.
- **PB2-4** depends on U-3 (mild).
- **Evidence for the new templates.** For the newly expressible operations it is weaker in kind than round 2's fragment runs: the new L₅ guards and queries are kernel-evaluated on hand-written states, but no new template was installed and run.

**Match with C-5.6 §4's expectations [Hyp].** Every outcome above equals the designer's stated expectation: P-A1, P-A3, P-A5, PB2-1, PB2-4 and PB2-6 (per fixed `n`) converted, and PB2-3 and PB2-5 unchanged. P-A3's "possibly unacceptable" did not occur, but only on an informal compaction design. Agreement was expected, because the cases forced the design.

## 2. Transfer arguments

**Atom-only templates** (P-A2, P-A4, PB2-2, the templates hosted in P-B1 and P-B4, and the unchanged parts of the rebuilt cases, such as P-A1's `update_ref`/`gc`/`merge_bases` and PB2-4's `reclaim`/`pin`). C-5.6 §3.1(d) gives the following, all [MC-C5] on the C5 model:
- `invoke_up_L0E5` (`Cost5.lean`): C-5's `invoke` over `L5 H E₅^{64}` on atom arguments is the embedding of C-4.12's `C43.invoke C412.L0E`, the machine round 2 used.
- `metaCommitR_up_L0E5`, `reachableR_up_L0E5` (`MetaUpR.lean`): meta-commits and reachable states embed.
- `costE5_up`, `costQU5_up` (`Cost5.lean`): per-formula cost is unchanged at every `u`.

Applying these to round 2's concrete runs is **[IA]**: the theorems are general, but the instantiations were not re-run. The composition into FS-12.6 and FS-12.9 is [IA] as well (FS-12.6/FS-12.9 are not modelled, §1.0F F-64). On that composition:
- **Positive grade claims survive**, because the additive input allowance only enlarges right-hand sides.
- **Negative grade claims** are not covered by this argument. Round 2's only negative findings here were backend observations (whole-state backends rewrite Θ(|σ|) per commit) and template-encoding costs (P-A3's compaction, PB2-3's `Mul` table). These are not FS-12.9 grade theorems. Each was re-argued in its file.

**Persistence (P-B1..P-B4, and the crash halves of every A-case).**
- C-5.6 changes FS-16 by one disclaimer sentence in FS-16.5 only (§3.1(j)). FA-1..FA-7 are C-4.12's, and C-5's `Persist5` is a transition system over the same generic layer (§1.0F F-61, EXACT).
- Round 2's persistence theorems (`PB1.Torn`, `PB2.Detect`, `PB3.Nested`, `PB3.Patch`, `PB4.Life`, `PB4.Vac`) import only the candidate-neutral `Quintessence.Persistence` layer [Src: import lines], so they stand as stated. Their transport to F₅ states is [IA], as it was to F₄.₉.

## 3. Lean (C5 model, kernel evaluation of L₅ guards and queries)

All files are new, under `formal/lean/Quintessence/Validation/RegC5/R2/`, and were checked one at a time with `scripts/leancheck.ps1` (a scratchpad copy that also prints the `#print axioms` lines) under the Lean lock. Each file evaluates the C5 model's `eval`/`evalQ` on hand-written `V_K` content by `decide +kernel`. None installs programs, none checks A0–A5, and none is a cost result. Hashing files use toy stand-ins (`Ht`, `Hm`), not `H_dep` (FA-H-impl, L-108).

| File | Checks | Status |
|---|---|---|
| `PA1/Id.lean` | Tree ids are `H(tag ++ CAT[ser…])`. They are independent of listing order and of state; `ser` is needed; the collision-explicit guard catches a real collision of the toy `H` | **checked**: errors 0, peak 387 MB, 6 s, not killed; axioms `propext` (7 theorems), none (`collide`) |
| `PA3/Append.lean` | `WF_Seq` shape guard; batch insert, `next` and returned offsets; empty batch | **checked**: errors 0, peak 920 MB, 13 s, not killed; axioms `propext` only (10 theorems) |
| `PA5/Spine.lean` | Witnessed right-spine guard (leaf and node hashes, RFC split by `Pow2`, root present, functional). `head()` equals an independent RFC 6962 `MTH` reference; four kinds of bad spine are rejected | **checked**: errors 0, peak 657 MB, 9 s, not killed; axioms `propext` only (7 theorems printed). The first run had 1 parse error (a surplus parenthesis), which was fixed; one retry waited for another agent's lock |
| `PB21/Apply.lean` | C-5.6 §4's G0–G2 witnessed legality guard and the LET-Σ guard on B2-1's small model; the new value; canonical `XS` inserts equal for equivalent words | **checked**: errors 0, peak 473 MB, 13 s, not killed; axioms `propext` only (17 theorems) |

Nothing was killed. No `sorry`, `admit`, added axiom or `native_decide`.

**Not re-run and still uncertified from round 2:**
- `PA1/Refs.lean` (stopped at the free-RAM floor);
- `PA3/Log.lean` (killed at 14.6 GB).

Their facts remain unverified on any machine.

## 4. Which limits still bite

- **L-70 (structured arguments): no longer bites** in any round-2 case. Every argument-blocked case (P-A1, P-A3, P-A5's verifiers, PB2-1, PB2-4, PB2-6) can now be stated. The residues come from presentation judgements (U-3 for PB2-4 and PB2-6's nesting; L-104), not from the argument format.
- **L-12 (hash, concatenation, multiplication): bites only in its amended form.**
  - `H`, `++`, `ser` and CAT make content addressing (P-A1) and RFC 6962 hashing (P-A5) definable.
  - `·` removes PB2-3's arithmetic reason.
  - What remains: no remainder (PB2-3's `mod p` in observers) and no randomness.
- **L-105 (no iteration within one evaluation; observers have no witness).** It forces witnesses in:
  - P-A1 `merge3` (result trees and conflict paths);
  - P-A5 (`append` spine, proofs, verifiers);
  - PB2-1 and PB2-6 (replay, ranks, letter names).

  Every such use is in an operation, which the cases permit.
- **U-8 (collision-explicit presentation, external CR reasoning; L-106).** It decides P-A1 and P-A5.
- **R-INT (integrity and resource clauses of FS-16): the main open gap for persistence.** It covers:
  - device-block cost bounds and the lack of a proved incremental backend (P-A1 to P-A5);
  - FS-16 admitting a backend that lies under corruption (P-B2, and P-A5's corruption clause);
  - bounded recovery (P-B3);
  - completion under exhaustion (P-B4).

  C-5.6 defers it (§5), so nothing changed here.
- **R-COST.** Range indexes (P-A2's `as_of`, P-A3's compaction and `read`), amortised and family-uniform bounds (PB2-6 over `n`), and χ = nc (L-96).
- **R-ORD:** PB2-2 still stores creation order.
- **R-AUTH:** PB2-3 (secrecy, randomness) and PB2-5 (multi-principal consent, U-5). Both are boundaries of the foundation by recommendation (§5).
- **D_T** (torn writes) is outside FA-2 for every A-template. Only P-B1's `cowT` covers it, and `predo` (P-B3) is open under it.

## 5. Errors in the case texts (carried from round 2, not corrected)

- **A2:** an unrestricted floor `F` conflicts with snapshot reads. Narrowed so that `set_floor` may not run ahead of the clock.
- **A3:** truncation can push `start` past `cp`. Narrowed so that truncation also raises `cp` (R2-P-A3 keeps this choice).
- **B2-3:** the "absorption" claim is false (`no_absorption`).
- **B2-5:** the multi-way compose flag is confirmed by a counterexample (`flag_closure`).
- **B2-6:** the "atomicity difference" claim is false (`batch_sem`).
