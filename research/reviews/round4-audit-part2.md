# Round 4 audit, part 2: V4-I5..I8 against frozen C-6 v1

- **Date:** 2026-12-19.
- **Role:** independent, adversarial auditor of the Stage D round-4 grades. I did not build any of these cases. This continues `research/reviews/round4-audit-part1.md` (committed as `fbf0082`) and uses its rules, labels and Q-numbering.
- **Subject:** `validation/results/round4/V4-I5.md` … `V4-I8.md` (4 results).
- **Challenge text:** `validation/disclosed/blind-invention/inventions-v4.md` §5–§8 (lines 339–666) and its self-check (lines 667–759). The withheld set's acceptance criteria (`validation/disclosed/withheld/challenges-v4.md` lines 1105–1121) are applied by analogy, as every result declares.
- **Rules applied:** as in part 1 §1. In addition:
  - FS-12.9 (C-4.12 lines 1340–1357): every worst-case grade includes `space_H(t) ≤ c·g(n)·(space_R + n + 1)`, with `n` the maximum abstract size (FS-12.4, lines 1253–1257);
  - FS-6 H2 and MO3 (C-4.12 lines 956, 976);
  - C-6 §0.F R-1 (C-6 lines 190–194), which replaces L-108.
- **Lean:** none run for this audit. I read as text `I5/Journal.lean`, `I6/Queries.lean`, `I8/Range.lean` (all three in full) and the `masking` part of `I7/Twin.lean` (lines 38–75 and 199–231). Every [MC] item is **as reported** by the cited result file.
- **Files changed:** this file only. No commit. `research/agent-log.md` was not read.

**Labels.** [Def] definition · [IA] informal argument · [MC-rep] machine-checked as reported (not re-run) · [Emp] observation from the files · [Hand] hand trace by me, not machine-checked · [Eng-prop] proposed engineering decision for the orchestrator · [Unres] unresolved.

---

## 0. Summary

| Result | Recorded | Proposed | Direction | Decidable now? |
|---|---|---|---|---|
| V4-I5 | Accommodated (informal) | **Challenge ill-posed** | too lenient | needs **Q-1** (as sharpened in §1). If Q-1 makes it gradable, the grade is informal under my proposals on **Q-7** and **Q-8**, and unacceptable cost if either is decided strictly |
| V4-I6 | Accommodated (informal) | confirmed | — | sensitive to new **Q-6** (separate owners) |
| V4-I7 | Accommodated (informal) | **Challenge ill-posed** (masking) | too lenient | needs a reading call (**Q-9**) and **Q-1**. If gradable, it is sensitive to **Q-6** |
| V4-I8 | Challenge ill-posed | **Accommodated (informal)**, with a challenge defect recorded | too harsh | needs **Q-1** (as sharpened in §1) |

**Counts** [Emp]: **1 confirmed** (I6), **2 too lenient** (I5, I7), **1 too harsh** (I8).

**Key consistency finding.** I5 and I8 have the same structure, but their graders gave opposite headlines. In each:
- an explicit definition, read literally, makes a required property false;
- other text in the same challenge points to a repair.

The I5 grader read past the falsity and graded informal. The I8 grader called it ill-posed. They must be graded under one rule. §1 sharpens Q-1 to decide both, and it leaves every part-1 proposal unchanged. Under that rule the two cases come out differently, for a reason that is in the texts:
- **I8's repair keeps every promise of the challenge.** The token gains `(l, r)`; B5 holds in full; the token stays O(1).
- **I5's repair drops part of its central honesty guarantee.** A `Stale(n)` value need no longer be an acknowledged value, and garbage can be accepted.

**Combined totals, all 20 round-4 items** (part 1's 16 plus these 4)

| Outcome | As recorded | **My proposals** | Q-3 lenient | Q-1 "always defect" | Q-1 "always ill-posed" | Q-6 strict | Q-9 lenient (I7 at-loss reading) |
|---|---|---|---|---|---|---|---|
| Accommodated (machine-checked) | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Accommodated (informal) | 14 | **7** | 9 | 11 | 5 | 6 | 8 |
| Accommodated at unacceptable cost | 1 | **7** | 5 | 9 | 7 | 8 | 7 |
| Not accommodated (either kind) | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Challenge ill-posed | 5 | **6** | 6 | 0 | 8 | 6 | 5 |

How the columns are computed. Each column changes only the decision it names, starting from "my proposals".
- **My proposals.**
  - Informal: C6, C9, C11, I1, I4, I6, I8.
  - Unacceptable cost: C1, C2, C3, C4, C5, C10, C12.
  - Ill-posed: C7, C8, I2, I3, I5, I7.
- **Q-3 lenient:** C1 and C5 become informal.
- **Q-1 "always defect":** every false-property case is graded on its repaired or conditional reading.
  - From part 1: C7 and C8 become informal; I2 and I3 become unacceptable cost.
  - Here: I5 and I7 become informal, under my Q-7, Q-8 and Q-6 proposals.
- **Q-1 "always ill-posed":** I1 and I8 become ill-posed.
- **Q-6 strict:** I6 becomes unacceptable cost. I7 is already ill-posed under my proposals.
- **Q-9 lenient:** I7 becomes informal.

Further sensitivities, not tabulated:
- Q-3 lenient and Q-1 "always defect" together give 13 / 7 / 0 / 0.
- Q-1 "always defect" with Q-6 strict gives 9 / 10 / **1 Not accommodated (inherent)** (I7) / 0.
- Q-7 strict or Q-8 strict matters only where I5 is gradable. Each moves I5 from informal to unacceptable cost, so in the Q-1 "always defect" column the result is 10 / 10 / 0 / 0.
- Q-4 or Q-5 decided leniently each moves one case (C10, C2) from unacceptable cost to informal in any column.

---

## 1. Rules used here, and Q-1 sharpened

Part 1's rules 1–7 apply unchanged. Rule 1 matters most here: the strict reading is the headline wherever a result's interpretation choice is not supported by the challenge text.

**Q-1 as proposed in part 1.**
- **Defect:** "a scope slip with an evident repair that agrees with the author's own definitions and examples".
- **Ill-posed:** "a central required guarantee or obligation is false on reachable runs of the protocol as written".

In I1, I5 and I8, **both prongs fire**. Part 1 already let the first prong win for I1 (obligation 4 is literally false for `x ∉ E`, and I proposed "defect"). Part 1's wording therefore does not decide I5 and I8 alone.

**Sharpened test** [Eng-prop]. A false required item is a **defect** if there is a repair that meets all three conditions:
- (a) it is evident from the challenge's own text;
- (b) it agrees with every example row and with the self-check;
- (c) it keeps every guarantee the challenge promises a client, in its stated sense. Only a scope, wording or representation slip is corrected.

Otherwise the case is **ill-posed**. That includes repairs that need a design change, and repairs that work only through an unlisted error, as in C8.

**Check against part 1** [IA]: the sharpened test leaves every part-1 proposal unchanged.

| Case | (a) | (b) | (c) | Result |
|---|---|---|---|---|
| I1 | yes | yes | yes: `remove` behaves as its operation defines | defect (as proposed) |
| C7 | — | — | no repair keeps G2 | ill-posed (as proposed) |
| C8 | — | — | the repair needs an unlisted error | ill-posed (as proposed) |
| I2 | — | — | merges are permanent by design | ill-posed (as proposed) |
| I3 | — | — | taint propagation is by design | ill-posed (as proposed) |

---

## 2. Per-result audit

### V4-I5 — Digest-Journaled Self-Auditing Map. Recorded: informal. Proposed: **Challenge ill-posed**. Too lenient; needs Q-1.

The result grades informal on two declared readings, (i) and (ii), and says each would make the case ill-posed if read strictly (V4-I5 line 9, §6 line 111). I checked the three repairs the result relies on. The third is one the result does not call a repair.

**(ii) "Keys with empty `H(k)` keep `dv(k)`" (inventions line 362) read as "keep the durable value". Supported; a defect.**
- Obligation 4 (line 399) requires "a crash during `recover` followed by a new `recover` yields the same `D`", and adds that "the per-key classification [must] depend only on durable inputs". So the author treats the survivor as durable.
- The literal text instead reverts it to the checkpoint value. `literal_crash_breaks_obl4` [MC-rep] encodes this faithfully: `crashLit`, `Journal.lean` lines 81–82 and 194–197.
- The repair constrains only the adversary and keeps every promise. It passes (a)–(c), so it is a defect.

**Choice 4 (`Recovering` between a crash and `recover`). The result's justification is inaccurate; still a defect.**
- The result says the challenge "says nothing about the window" (V4-I5 line 37). Obligation 1 (line 396) requires A1 "across **any interleaving** of puts, checkpoints, crashes … and recoveries".
- [Hand] Take checkpoint value 1. Run `put(a,3); put(a,4); crash` with `a → 3`, then `checkpoint()` with no `recover`.
  - Line 359 flushes the current value 3 into `dv` and clears `J`. `D(a)` stays empty and `Lg(a) = 4`.
  - So `get(a) = (3, Exact)`, which breaks A1's Exact clause and completeness.
- So the literal obligation is unsatisfiable for the challenge's own `checkpoint`.
- The repair is "a crash is followed by `recover` before any other operation". It is evident from the Intuition and the failure semantics, and it keeps every client promise. Under (a)–(c) it is a scope defect, like I1.
- The `Recovering` failure is the construction's way of enforcing that repair. It is not the C8 pattern: C8's unlisted error fires on a normal path that the challenge defines.

**(i) A1's Stale clause read as its positional sentence only. Not decisive textual support; fails (c).**
- Line 373 states the clause twice:
  1. "`v` is the value acknowledged by the n-th-from-last put to `k` that preceded the crash";
  2. "… `v` is the value at journal position `m−n`", counting the checkpoint value as position 0.
- The self-check (§5, rows a–c) re-ran only the example, where the two sentences agree. So the result's claim that the self-check calls the positional form "A1's definition" is literally true, but it is evidence of an oversight, not a choice between the two.
- The sentences disagree on reachable runs of the challenge's own algorithm, because recovery's checkpoint flushes a doubted survivor into `dv`. Position 0 then stops being an acknowledged value.
  - `a1_first_phrasing_false` [MC-rep]. I read the statement (`Journal.lean` lines 175–181). It is faithful. After the run, the reported `Stale(1)` value 3 is in fact two acknowledged writes behind (puts 3, 4, 5).
  - `garbage_surfaces` [MC-rep] (lines 185–189). A garbage survivor, flushed by recovery's checkpoint, is later reported `(9, Stale(1))`. It is a value **no put ever acknowledged**.
- **New finding** [IA, from the definitions in `Journal.lean` lines 69–73; not machine-checked]. Continue `garbage_surfaces` with `acknowledge(c)`.
  - Line 360 sets `Lg(c) :=` the garbage value. The key is then `(9, Exact)`.
  - The challenge says, in the same line, "garbage cannot be accepted, so only `put`/`delete` resolves it".
  - No reading of A1 repairs this. The positional reading makes it legitimate only by giving up the explicit rule.
- So repair (i) weakens the central honesty guarantee. The Intuition (line 341) promises "`Stale(n)` (n acknowledged writes behind)", and the Flags list "honesty as the invariant". Under the repair, a `Stale(n)` value may be several writes further behind than `n`, or garbage that can then be accepted. That fails (c).
- The defect is in the challenge's design, not in a wording slip; the result itself says so (line 111). Under the sharpened Q-1 the case is **ill-posed**.

**Costs, if Q-1 makes the case gradable.**

| Bound (lines 390–393, 400) | Result | Audit |
|---|---|---|
| `put` O(\|key\|+\|digest\|) bytes synchronously, independent of \|v\| | S-level count of the `J` entry (G-1(b)); F₆'s own write of Θ(\|v\|) reported separately | **Accepted on precedent, with a Q-item (Q-7).** G-1(b) lists "logs, pages" as quantities a run defines. F-028 D-1 accepted S-level device actions for V3-C7 (F-028 line 53). G-1 itself says the construction's own storage I/O "is not expressed" and is reported separately. Against this, the template's `put` commit persists `Cur($1, v)` and `Lg($1, v)` under the durable class (V4-I5 §2.2, §5), and the result admits this "is the cost the invention's design exists to avoid" (line 96). Criterion 13 (no abstraction may bypass a cost bound) and G-6 would then call it unacceptable cost |
| `recover` O(\|J\|) | per-event E₆ work theorem (G-1(b)) | met [IA]: O(1) probes per current-epoch key, through the `Last` head |
| `checkpoint` O(dirty+\|D\|) | per-event E₆ work theorem (G-1(b)) | **Met as a work theorem. Space is not bounded (Q-8).** Old-epoch facts are never deleted (line 61). So `space_H` grows with the total number of puts while the abstract size `n` stays constant (FS-12.4). Every FS-12.9 grade includes the `space_H` inequality (C-4.12 line 1344), so **no** FS-12.9 grade of this template stands, for any operation. The result avoids FS-12.9 by stating G-1(b) work theorems. G-1's "(a) **or** (b)" allows that, and the challenge states no space bound. The eager alternative misses the bound at μ = wc. The challenge does not say "amortised", so wc is the strict kind (criterion 6) |
| `get` O(1) expected | row says "per-event E₆ work bound … ; obs_H against a hash-map reference" | **Mixed vocabulary.** As an obs_H grade (FS-12.9) it fails `space_H`. As a G-1(b) work theorem it is met, and a deterministic O(1) does not weaken "expected". Same Q-8 |

**L-117.** The S-level crash is consistent with every other round-4 and round-3 case (part 1 §5). It is not a ground for a different grade.

**Verdict.**
- Headline under the sharpened Q-1: **ill-posed**.
- If Q-1 is decided "always defect": **informal** under my Q-7 and Q-8 proposals, or **unacceptable cost** if either is decided strictly.
- The result's statement that both readings are "supported" overstates (i).

### V4-I6 — Tethered Overlay Map. Recorded: informal. **Confirmed**; sensitive to Q-6.

**Is "ownership as access control" in one frozen template supported? Yes, on the text.**
- The only formal statement of ownership is T3 (line 454): "B's operations do not modify `ov`, and O's operations do not modify `bv` or `bval`". The Intuition says "Neither owner can write the other's part" (line 425).
- One frozen template meets both:
  - principal guards on every program;
  - Inv-FROZEN, so `p_K` has no write power beyond the programs.
- The challenge's own design needs an index that **B** inserts into (line 464) and that O's `retether` and `release` must clear, if `orphans()` is to stay output-sensitive. So the challenge itself has a structure written by both owners. T3 does not forbid that, because the index is not `ov`, `bv` or `bval`.

**Against it:**
- the Flags line "Composition with separate owners" (line 493);
- "The two parts fail independently" and "Restoring the base from an older backup" (line 460), which suggest separately persisted parts;
- criterion 10 by analogy: "each component is specified independently and used only through its interface". **Neither I6 nor I7 addresses criterion 10**, although both declare that the criteria apply by analogy.

So the reading is supported, and rule 1 does not make the strict reading the headline. Whether composition challenges must nonetheless be built from separately registered owners is a policy question: **Q-6**.

**The strict reading's consequences: checked and confirmed** [IA, from the FS-6 text].
- MO3 (C-4.12 line 976) seals a head `r` only if `owner(r) = p` and `mode(r) = owner ∨ r ∈ regc_ws`.
- H2 (line 956) requires every head named in code to be registered.
- So a program sealed into frozen `Bv` that names `Orph` (owned by O) forces `regc(Orph) ≤ regc(Bv)`. O's programs sealed into frozen `Orph` that name `Bv` force the reverse.
- Both seals then fall in one meta-commit, by one principal. That contradicts separate owners.
- The result's three-way analysis (V4-I6 §6) is right:
  - both owners frozen: no index can be installed, and `orphans()` misses its bound [IA; no lower bound for E₆];
  - one owner in owner mode: the bounds are met, but at τ = owner and outside FS-14 (A0(iii); FS-9.6 is one-way and [Conj]).
- **Strict outcome:** Accommodated at unacceptable cost. Its correctness argument lies outside FS-14, as I3's does (part 1 §5).
- "Not accommodated (inherent)" would need the frozen no-index composite to count as having no correctness relation at all. I do not propose that, for consistency with my I3 treatment.

**Other checks.**
- **Cost claims** [IA]:
  - `read` and every operation are O(1) hash probes;
  - `orphans()` costs `|Orph|` plus the `proj_1` charge `‖R‖ + 1`, which is linear in the output;
  - index upkeep is O(1).
  - The grade is against a reference that keeps the same index. That is the strongest reference needed (output size is a lower bound). Not checked against `costQU6`.
  - The `readQ` header (`Queries.lean` line 33) notes that the model's **evaluator** enumerates `read`'s five output variables over `D`. That is a statement about semantic evaluation, and it explains the memory kill. Whether E₆'s **cost** generator binds every output variable in every row is [IA], as the result says ("Not checked against `costQU6`").
- **Choice 4** (operations ignore availability) avoids adding unlisted outcomes (criterion 1). Supported.
- **Obligation 5** under rollback: F₆ excludes rollback (L-122 as restated by R-8). That meets "must be forbidden" by exclusion. Accepted.
- **Labels** correct (§4).

### V4-I7 — Counter-Signed Twin Journals. Recorded: informal. Proposed: **Challenge ill-posed** (masking). Too lenient; needs Q-9 and Q-1.

**The masking finding is right, and it is worse than the result says.**
- `masking` [MC-rep]. I read `Twin.lean` lines 38–75 and 219–230: `consistencyOk` is the challenge's length test (line 525), and `final` follows line 522. The encoding is faithful.
- The run: A loses its whole tail and appends two fresh claims. `consistency` then returns `ok`, and the formerly final, Settled `n1` becomes `PendingB`.
- **New finding** [Hand] (not machine-checked), continuing from `mLost` (`J_A = []`, `J_B = [Claim(n1, −50, seen 1)]`):
  1. A appends `Claim(n1, +50, seen 0)`. This is valid: `lastSeen_A = 0`, `0 ≤ |J_B|`, and no duplicate nonce in `J_A`.
  2. A appends `Void(n1, seen 0)`. This is valid: `J_B[0..0)` is empty, so `SeenCounterpart` does not fire.
  3. Now `status(n1) = Voided` and `final(n1) = true`, and `consistency()` is `ok` (B's largest `seen`, 1, is ≤ `|J_A|` = 2).
- So a transaction that was **final and Settled(50)** becomes **final and Voided** through a void that is not honest, because A had seen B's counterpart. The loss can no longer be detected, and `settled_balance_A` drops from 50 to 0.
- The W3 sketch (line 534) relies on `lastSeen_A > index_B(b)`, which a tail loss resets.

**Is the result's reading of obligation 5 supported?** The reading is "at the state right after the loss" (V4-I7 choice 6).
- Obligation 5 (line 554) has no time qualifier: "`consistency` detects exactly the tail losses that the peer had observed".
- The only temporal statement about `PeerRegressed` is line 541: it "is cleared once the restore reaches the peer's watermark". The natural reading is that it persists until that restore. In masking it clears with no restore, and a restore is now impossible.
- The result argues that "once" is not "only then" (V4-I7 line 9). That is a minimal logical reading, against the plain sense of the sentence and against the Flags' "detection of a peer's amnesia" (line 576).
- I judge the at-loss reading **not supported**, so by rule 1 the persistence reading is the headline. This is a reading call, recorded as **Q-9**.

**Under the persistence reading.**
- Obligation 5 is unsatisfiable for the challenge's own `consistency`, whose definition is explicit (line 525). The masking state is reachable.
- The only repairs are:
  - a design change: content-aware detection against the peer's mirror;
  - an unlisted error that blocks appends while a loss is unrestored. That is the C8 pattern.
- Both fail (c) of the sharpened Q-1, so the case is **ill-posed**.
- The result's "Finding (not a defect)" and "contradicts no sentence of the challenge" (line 9) do not stand under the headline reading.

**If gradable** (Q-9 lenient, or Q-1 "always defect"):
- **Costs** [IA]. These are confirmed:
  - append: O(1) guards, with `SeenCounterpart` a single probe on `(Y, 0, n)` thanks to W2;
  - `status` and `final`: probes plus `Len` and last-entry reads;
  - the balance: split by writer, so no head is written by both parties.
- **Ownership** reading. Obligation 3 (line 552) is a write-set statement, so the reading is supported, as in I6. It is subject to Q-6.
- **Q-6 strict.** Both journals frozen cannot be installed: `appendA` reads `E_B` and `appendB` reads `E_A`, so MO3/H2 force one registering commit. I checked this argument against the FS-6 text. With one party in owner mode, that party can re-program its own appends outside the τ = owner run class, and so void after seeing the counterpart. That breaks W3 for the other party, and the composite lies outside FS-14.
- So under Q-6 strict the gradable I7 is **Not accommodated (inherent)**. The cause is in the foundation (FS-6 MO3/H2 plus FS-14's single-owner relation), which has no limitation row (§6).

### V4-I8 — Budget-Certified Range Counter. Recorded: ill-posed. Proposed: **Accommodated (informal)** with a challenge defect recorded. Too harsh; needs Q-1.

**The counterexample is valid** [Hand + MC-rep]. I re-traced `token_ambiguous` by hand on leaves `[0,1,2,0,0,1,1,1]`.
- `count(1,6,2)` and `count(1,7,2)` both end with `F = [[0,2),[4,8)]` and `lo = 2`, at the same version.
- Two more expansions give `(4,4)` for `[1,6)`. For `[1,7)` they give `(4,6, F = [[6,8)])`, because `[6,8)` is partial when `r = 7`.
- `no_resume_function` (`Range.lean` lines 196–204) quantifies over **every** function of `(version, F, lo)` and `b`. The statement faithfully encodes the token of line 604 and `resume` of line 606. A node is `(d, i)`, the same information as an interval.
- So B5 (line 613) is unsatisfiable under the token as specified.

**Category, under the sharpened Q-1.**
- **(a) Evident from the text.** B5's sketch says "the token carries all the loop state" (line 619). The Identity semantics say a token "identifies a computation" (line 621), and answers are identified by `(version, l, r, b)`.
- **(b) Agrees with examples and self-check.** Example row 6 resumes `tok₂` from `count(1,6,2)`, and gives the same result under the repaired token (`example_rows_4_6` [MC-rep]).
- **(c) Keeps every promise.** With `(l, r)` added, B5 holds in full, the token stays O(1) words, version-binding is unchanged, and `StaleToken` is unchanged.
- Obligation 2's literal "function of `(trie counts, l, r, b)`" (line 634; `determinism_literal_false` [MC-rep]) is a wording slip. The Intuition's "a deterministic function of the state, the range and the budget" (line 582) repairs it.
- So both are **defects**. This is the same kind of slip as I1, and it is not like C7, I2 or I3.
- The result itself calls defect (2) "a wording issue" (line 22). It treats defect (1) as decisive only because B5 is required, but by that test I1 would also be ill-posed, which part 1 rejected on the F-028 line 50 precedent.

**Grading the repaired reading (G-2: the repaired template is presented at program level, §2).**
- B2, B3, B4, `|F| ≤ 2` and B5 are machine-checked at algorithm level on bounded instances [MC-rep]: `h ≤ 3`, budgets ≤ 5, and B5 for `b₁, b₂ ≤ 3`.
- **`insert`/`delete` O(h):** a ground-started path TC over `h + 1` nodes, with O(1) probes each [IA].
- **`count` O(min(b, 2h−1)):**
  - The walk TC is ground-started with edges gated by `k + 1 < b`, and `k` comes from `Pos`. So at most `min(b, |P|) + 1` tuples are reached.
  - LET-Σ ranges over the walk's tuples. Its summand mentions only walk variables, so this is not the I3 pattern (part 1: LET-Σ over `Log ∧ s_j < l` enumerates the log, because `<` has no index).
  - [IA, not checked against `costQU6`]; I accept the argument.
- **G-5:** every per-node constant is independent of `h`. Met.
- **Space** (not decisive). The template installs the complete trie, Θ(2^h) facts.
  - Against a reference with a sparse trie, the FS-12.9 `space_H` inequality cannot hold with a constant independent of `h` when `|M| ≪ 2^h`.
  - This is the FS-12.10 "∀R ∃K_R" question. No round-4 result addresses it; every result grades against one chosen reference (§5). The challenge states no space bound, and the bounds hold as G-1(b) work theorems.
  - I record it, but it does not change the grade (Q-8).
- **`BadToken`**, for tokens the structure never issues, handles inputs outside the challenge's domain. It does not avoid a false guarantee, so it is not the C8 pattern.

**Verdict.** Accommodated (informal). The challenge defect is recorded: B5's token omits `(l, r)`, and obligation 2 is mis-worded.

---

## 3. Ill-posed calls: validity and category

| Case | Counterexample valid against the challenge's own definitions? | Lean statement faithful? | Repair passes (a)–(c)? | Proposed category |
|---|---|---|---|---|
| I5 (ii), literal crash | yes | yes (`crashLit`, `literal_crash_breaks_obl4`) | yes | defect |
| I5, "any interleaving" | yes [Hand] | — (not in the Lean; the model admits only `crash`/`recover` while `rcv`) | yes (scope) | defect |
| I5 (i), A1's first sentence | yes | yes (`a1_first_phrasing_false`, `garbage_surfaces`) | **no**: drops "acknowledged"; garbage can be accepted (new [IA] finding) | **ill-posed** |
| I7, obligation 5 under the persistence reading | yes | yes (`masking`); the void extension is [Hand] | **no**: needs a design change or an unlisted error | **ill-posed** (subject to Q-9) |
| I8 (1), B5 token | yes [Hand + MC-rep] | yes (`no_resume_function` over every function) | yes | defect |
| I8 (2), obligation 2 | yes | yes (`determinism_literal_false`) | yes (wording) | defect |

---

## 4. Machine-checked vs informal labels

- **All four labels are correct** [Emp]. No result claims "Accommodated (machine-checked)".
- `I5/Journal.lean`, `I6/Overlay.lean`, `I7/Twin.lean` and `I8/Range.lean` are self-contained challenge-level models with no imports [Emp, grep]. None of them contains `sorry`, `admit`, `axiom` or `native_decide` [Emp, grep].
- `I6/Queries.lean` imports `Quintessence.C6.L6` and evaluates three of the template's L₆ queries with `evalQ6`/`eval6` on the example's states. It uses no `div`/`mod` [Emp, grep]; L6 is L₅ plus `div`/`mod` (FAITH6 row F-L6).
  - The result correctly limits the claim to "checked on these states", and states that `readQ` is not evaluated.
  - These are point evaluations on the C-6 model. They are not template-level proofs, and they do not make the case [MC].
- **Erratum to part 1 §4** [Emp]. Part 1 said "C-6 L-108 (amended) states that nothing in C-6 is machine-checked on a C-6 machine". That is wrong.
  - C-6 §0.F **R-1** (lines 190–194) withdrew that sentence. It replaced it with "The C6 Lean model (`formal/lean/Quintessence/C6/`) machine-checks the clauses marked MATCH in `FAITH6.md`."
  - No part-1 grade or label depended on the sentence: every part-1 Lean file is self-contained, so none of them could support a claim about C-6.

---

## 5. Consistency checks

| Topic | Finding |
|---|---|
| A required item made false by a literal definition, with a textual repair available | **Inconsistent as recorded.** I5 was graded informal and I8 ill-posed, on the same structure. Resolved by the sharpened Q-1: I8 is a defect (the repair keeps every promise); I5 is ill-posed (the repair weakens honesty) |
| Unlisted errors that avoid a false guarantee | C8 (part 1): ill-posed. I5's `Recovering` enforces an evident scope repair, so it is a defect. I7's would-be append block would be the C8 pattern, so ill-posed. Consistent under §1 |
| Ownership in composition challenges | I6 and I7 both use one template with principal guards. C7 and C8 (part 1) compose at client level. Both styles are consistent with their challenges' texts, but **criterion 10 is unaddressed in I6 and I7** (Q-6) |
| Cross-owner reads and FS-14 | I3 (part 1), I6 §6 and I7 §6 all fall outside FS-14's single-owner relation. Treatment is consistent: the strict I6 grade is unacceptable cost, by the I3 precedent |
| `space_H` and G-1(b) | I5 states its bounds as G-1(b) work theorems because an FS-12.9 grade fails `space_H`. I8's complete trie raises the same question against sparse references. Every round-4 result grades against one chosen reference and does not address FS-12.10's ∀R ∃K_R. Q-8 |
| S-level device counts | I5's `put` byte count matches V3-C7 (F-028 D-1) and the C6-G1 philosophy (physical I/O reported separately). Q-7 |
| S-level crash (L-117) | Consistent: I5, I6 (availability) and I7 (`lose`/`restore`) all use S-level environment operations, like every other round-4 case |

---

## 6. C-6 text gaps and observations confirmed

1. **No limitation row for mutually reading cross-owner compositions** (V4-I6 §6, V4-I7 §6). **Confirmed** [Emp: C-6 grep for "cross-owner", "across owners" and "mutual" finds only ledger item K4's forcing condition (1), lines 310 and 329, which concerns order links].
   - Under FS-6 MO3/H2 (C-4.12 lines 956, 976), two frozen extensions whose programs read each other's heads cannot be installed by separate owners [IA].
   - With FS-14's single-owner relation (part 1 gap 5), this is the root of the Q-6 sensitivity.
   - Recommend a limitation row.
2. **No head-level durability split** (V4-I5 §5): one commit is durable or delayed as a whole. **Confirmed** [Emp: C-6 §0.3 ledger, as the result quotes]. This is why F₆ writes the value synchronously on every `put` (Q-7).
3. **Challenge defects confirmed:**
   - I5: A1's two sentences disagree; "keep `dv(k)`" contradicts obligation 4; "any interleaving" contradicts the challenge's own `checkpoint`; acknowledging a garbage `Stale` value contradicts line 360.
   - I7: length-only amnesia detection (`masking`, plus the void extension).
   - I8: B5's token omits `(l, r)`; obligation 2 is mis-worded.
   - The self-checks of I5, I7 and I8 each re-ran only the example, so none of them could see these defects [Emp: self-check §5, §7, §8, lines 720–728 and 739–757].

---

## 7. Questions for the orchestrator

Part 1's Q-1 to Q-5 stand. **Q-1 is sharpened** as in §1. New items:

- **Q-1 (sharpened).** A false required item is a defect if a repair (a) is evident from the text, (b) agrees with every example and the self-check, and (c) keeps every client-facing guarantee in its stated sense. Otherwise it is ill-posed.
  - [Eng-prop] Adopt this. It leaves every part-1 proposal unchanged, and it decides I5 (ill-posed) and I8 (defect) consistently.
- **Q-6. Composition challenges with separate owners** (I6, I7; criterion 10 by analogy). Must a challenge flagged "composition with separate owners" be built from separately registered owners, with each component used only through its interface? Or is one template that meets the challenge's own written ownership property (write separation: T3, obligation 3) enough?
  - [Eng-prop] Accept one template where the challenge's only formal ownership requirement is write separation. Record the MO3/H2 impossibility as a C-6 limitation row (§6.1).
  - Strict alternative: I6 becomes unacceptable cost; a gradable I7 becomes Not accommodated (inherent).
- **Q-7. S-level counts for synchronous-write bounds** (I5 `put`). May a bound on a modelled device's synchronous bytes be met by an S-level count when the template's own commit persists more (Θ(|v|)) under the declared class?
  - [Eng-prop] Yes, by G-1(b) and F-028 D-1 (V3-C7), with the backend's I/O reported separately, as G-1 requires.
  - Strict alternative (criterion 13 or G-6): unacceptable cost (bound not expressible). It matters only if I5 is gradable.
- **Q-8. `space_H` and G-1(b) restatements** (I5's epoch garbage; I8's complete trie against sparse references). When the challenge states no space bound, may a time bound be expressed as a G-1(b) work theorem to avoid a failing FS-12.9 `space_H` inequality?
  - [Eng-prop] Yes, since G-1 says "(a) or (b)". But require the result to state the space price, as V4-I5 does. Also record that no round-4 result addresses FS-12.10's ∀R ∃K_R quantification.
  - Strict alternative: I5, if gradable, becomes unacceptable cost.
- **Q-9. I7 obligation 5: "detects" at the moment of loss, or until restore?**
  - [Eng-prop] Until restore. That is the plain sense of line 541's "cleared once the restore reaches the peer's watermark" and of the Flags' "detection of a peer's amnesia". The case is then ill-posed.
  - Lenient alternative: informal, still subject to Q-6.

---

## 8. What this audit does not claim

- It edits no result file and changes no grade. The proposals are for the orchestrator.
- It re-ran no Lean. Every [MC] item is as reported. I read the statements of `token_ambiguous`, `no_resume_function`, `determinism_literal_false`, `a1_first_phrasing_false`, `garbage_surfaces`, `literal_crash_breaks_obl4` and `masking` against the challenge text.
- These are hand traces or informal arguments only, not machine-checked:
  - the acknowledge-garbage continuation of `garbage_surfaces`;
  - the I7 void extension of `masking`;
  - the I5 "any interleaving" trace;
  - the I8 sparse-reference space remark.
- The cost arguments I accept (I6, I7, the repaired I8, and the I5 time bounds) are [IA], as in the results. None was checked against `costQU6`.
- The combined totals use part 1's proposals as committed in `fbf0082`. The erratum in §4 changes no grade.
