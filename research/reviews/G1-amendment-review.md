# Review of the proposed G-1 amendment (C6-G1)

- **Status:** independent review, written before the coordinator decides. It does not change `validation/PROTOCOL.md`.
- **Object:** the proposed text "G-1 amendment (proposed, C6-G1)" (C-6.6 §3.8), supplied to the reviewer as a scratch copy.
- **Read for this review:** `validation/PROTOCOL.md` (whole); `research/findings/F-028-stage-e-failure-analysis-C56.md` §§3–5, 7 (D-1 to D-8, G6); frozen C-5.6 Δ7 (FS-12) and frozen C-4.12 FS-12.6/FS-12.7 (the cost model C-5.6 inherits); `validation/real-structures/rocksdb/SPEC.md` §7 (tiers T-D, T-IO, T-H) and `RESULT.md` §§1, 4, 7; `research/experiments/X-ORD/RESULT.md` (searched for probe and I/O wording only).
- **Not read before the verdict:** `foundations/candidates/C-6*.md`. The check against C-6 FS-12.6 is in §7, which was written after §§1–6 were done.
- **Conflict of interest, as declared in the proposal:** the proposer designed C-6 and gains from the rule ("Under it, Δ-K8 is forced (RK T-IO: not expressible → expressible)").

## 0. Verdict

**ADOPT WITH CHANGES.** The idea is sound. A count of reads, defined in the candidate's own cost model, of tuples in heads that the template uses to model the challenge's device is a quantity of the construction's runs. It is not a meta-level quantity. It fits G-1(b) as F-028 D-1 meant it (§1). As written, though, the clause has three gaps:

1. **Coverage.** It checks that the reads it counts are the right *kind* of read. It does not check that the reads it leaves out are *allowed* to be left out. A template can keep device-resident content in an undeclared head and answer from there. The RocksDB template this rule is aimed at has this shape (§2.1).
2. **Granularity.** It does not tie one device-head tuple to at most one I/O unit, and it does not say how to count a probe that matches many tuples.
3. **Authority.** The definition of the count is not required to sit in the frozen text. The grader's check is optional ("may reject"), and the rule text names one candidate.

The replacement text is in §6.

## 1. Q1: a quantity the runs define, or a meta-level quantity?

**Text relied on.**
- G-1(b): "a theorem about the construction's own runs over quantities those runs define (invocation counts, moves, witness size, modelled time, logs, pages)".
- F-028 D-1, rationale: "The test is vocabulary, not where the proof lives", and "Accepting any meta-level statement would make the criterion vacuous, because anything can be said in the grader's mathematics."
- F-028 D-1, effect on V3-C7: "Page accesses are O(height) descents with O(c) work per page at fixed page capacity". D-1 lists "the log and pages in V3-C7" as environment data the construction models.
- C-4.12 FS-12.6: an honest event is an invocation **or** "an observer evaluation of `Q_q[θ]` on `in(ā)`", with `obs_H(q, t) := costQ^{w_H}(Q_q) + …`. FS-12.7: "Every registered head carries a hash index on every subset of its columns".
- RocksDB RESULT §4.3: "a read is an **observer**, and an observer evaluation has no S-level steps: the number of `Blk` facts an observer consults is not a quantity of any S-run, and FS-12 charges E₅ work, not block reads."

**Informal argument.** Three points.

- **(i) It is defined by the runs.** FS-12 already defines a per-event charge for each observer evaluation (`obs_H` through `costQ`), and that charge is a sum over the evaluator's steps, head probes included. A count that the frozen cost model defines by the same recursion, but restricted to probes into named heads, is a function of the run's events and the template's heads. It is defined in the foundation's own text, like `work_H` or `wit_H`. It is not something the grader invents. That is the line D-1 draws: "vocabulary, not where the proof lives".
- **(ii) It does not depend on S-steps.** RESULT §4.3 rejected T-IO on the reading "S-level count theorem over runs, which reads do not contribute to". That reading needs S-steps. A count over FS-12 honest events does not, because observer evaluations are honest events in FS-12.6. So the amendment widens what (b) is read to cover. It does not contradict D-1, which already accepted V3-C7's page accesses: a count of accesses to modelled pages, as a function of the construction's own descent.
- **(iii) It is not vacuous, unlike the option RESULT §4.3 rejected.** RESULT §4.3 rejected writing the reference path as an L₅ function and bounding its length, because that "bounds SPEC's own definition, not anything the construction does, and holds by definition". A probe count is different: it measures what the template's query actually does. A template that scans all `Blk` facts gets a large count, and one that descends gets a small one. So the bound can fail, and that is what keeps the rule from being vacuous.

**Conclusion [IA].** The count is a G-1(b) quantity **only if** it is defined in the candidate's frozen cost model, as a function of the charges at every honest event. If a case or a grader defines it, it is a meta-level quantity and criterion 5 excludes it. The proposal's "for a candidate whose cost model provides it" points the right way but does not say "frozen text". The replacement says so. Under frozen C-5.6 no such count exists (C-5.6 §1.0F F-64: "FS-12.6 … ABSENT" in the model, and the text defines no head-restricted count). So the amendment rightly changes nothing for C-5.6.

**Minor point [Eng].** The count is a projection of FS-12's evaluator charges, so it sits next to G-1(a) as much as (b). Putting it under (b) is acceptable, as long as the count is taken over FS-12 honest events (observers included), not over S-steps only.

## 2. Q2: loopholes from self-declared device heads

### 2.1 Coverage: expensive reads moved into undeclared heads (the main gap)

**Fact [Read], RocksDB RESULT §2.** The C-5.6 template keeps a logical index `Cur(c, k, s, v, n)`, "the current value `v` of `k`". `get` at the current state is "`{v : Cur($c, $k, s, v)}`, a hash probe, O(1)". The `Blk` facts are read only to decide the `("corruption")` tag. `LDel` is "indexed in the run's tree but … **not** part of the run's physical content".

**Informal argument.** Suppose this template declared `Blk` as its device head under the proposed text. Current-state `get` would then read at most one `Blk` tuple per probed file, and only for the corruption tag. The value itself comes from `Cur`, which holds a copy of every live key's value and is never counted. So IO1 would be "met", although the value came from an uncounted O(n) in-memory map. That is the same as assuming the whole database is cached, and SPEC IO1 allows only "index and filter blocks are assumed cached". Every read made through `Cur` is a read the clause would not count.

The proposed safeguard does not catch this: "A grader may reject a declaration under which the counted reads do not correspond to the challenge's I/O unit". That tests whether the reads that **are** counted match the I/O unit. It does not test whether the reads that are **not** counted are allowed. A declaration can pass the unit test and still leave out the expensive reads.

**Engineering decision proposed.** Add a coverage condition. Every piece of state the challenge places on its device must be held in device heads. Any other head that the bounded operation reads must hold only state the challenge declares memory-resident (memtables, cached index or filter structures), with a size bound in the challenge's parameters. The answer must not be taken from a non-device head that copies device-resident content. This can be checked against the template's heads and the challenge text, so the grader does not need any new mathematics.

### 2.2 Granularity: packing a whole file into one tuple

**Informal argument.** "Tuple reads of the template's own heads" are counted per tuple. Nothing stops a template from putting a whole SST file, or a whole level, in one tuple of a declared head. Each read would then count 1, while standing for many blocks. The unit clause in the proposal ("do not correspond to the challenge's I/O unit") covers this only by implication. The replacement makes it explicit: each tuple holds at most one I/O unit (for RocksDB, at most `B` entries of one block). Splitting a unit across several tuples only over-counts, which is safe for upper bounds, so it needs no rule.

### 2.3 Counting a probe that matches many tuples, and tuples supplied by the client

**Text relied on.** The proposal: "probe count … a bound on tuple reads". C-5.6 Δ5 table row: a probe "matches one tuple on functional input (`|M| = 1`)". X-ORD RESULT: "each atom is one hash probe with `|M|` as before".

**Informal argument.** "Probe count" and "tuple reads" are different measures when a probe matches `|M| > 1` tuples. If one probe counted 1 whatever `|M|` is, a query that pulls a whole range out of a device head through one index probe would count 1. The rule should say that a probe matching `m` tuples counts at least `m`. If invocations may carry device-resident content in arguments or witnesses, a template could also move a read to the client (C-5.6 observers take no witness, by L-105, but a candidate may differ). The replacement handles this as part of the case's no-bypass check: such content must be checked by counted reads of device heads. It does not make the count's definition charge argument or witness relations. (This placement was revised after the §7 check: see §7, item 1.)

### 2.4 Whether the grader check is enough

"A grader **may** reject" leaves the check to the grader's discretion, and the burden of proof is not stated. The proposal does require the case to state "which heads are declared device heads and why they model the challenge's device", which is good. The burden should be explicit: the case shows the declaration is faithful, the grader checks it, and if faithfulness is not shown the bound counts as unexpressed (G-7). That matches G-2's stance ("graded on what is built").

## 3. Q3: the boundary with backend I/O and media bytes

**Text relied on.**
- The proposal: "**not** a bound on an FS-16 backend's I/O, or on bytes or blocks on a medium, which remain unexpressed at template level as above."
- RocksDB SPEC T-H: "The bytes and device operations that a construction's own storage (for C-5.6, an FS-16 backend) issues … are a different quantity from T-D and T-IO, which are about RocksDB's modelled files."
- F-028 G6: "FS-16.6 hides layout … I/O bounds belong to a physical-design layer that pairs a template with a backend and counts FS-16 device actions."
- RESULT §4.4: on whole-state backends, persisting each commit is "Θ(|σ|) per commit".

**Informal argument.** The boundary the proposal draws is the same as SPEC's T-IO / T-H split, and it does not touch FS-16.6. The heads counted are template state, and their layout on any medium stays hidden. So the clause is consistent with the persistence limits, which never claim physical durability or byte-level I/O.

One textual tension needs fixing. G-1's existing list of unexpressed quantities includes "device I/O at template level". Read literally, that phrase covers what the amendment now admits. F-028 used it to mean the I/O of the construction's own storage ("no external-memory cost vocabulary; layout hidden by FS-16.6", G6). The replacement narrows the phrase, so the two sentences of G-1 no longer conflict.

A results file should also say plainly that a met modelled-read bound implies **nothing** about physical I/O. Every head, device heads included, lives in the abstract machine's memory. Every device action is itself a commit that the backend must persist. The replacement requires such a result to report the construction's own storage I/O separately (SPEC already does this through T-H).

## 4. Q4: fairness across candidates

**Informal argument.**
- *Generic in substance.* Any candidate may add such a count to its frozen cost model. Criterion 5 is about vocabulary, so a candidate that adds vocabulary may fairly get credit for it.
- *Not generic in wording.* The rule text says "(for C-6: `probe_𝔅(t)`, FS-12.6, with the heads `𝔅_K` declared …)". A protocol rule should not name a candidate or cite its section numbers. Those belong in a note or in the candidate's own text. The replacement removes them.
- *Other routes stay open.* Candidates without such a count are not shut out of T-IO-style bounds. RESULT §4.3 notes that "a step presentation of `get` (one operation per block read, G-4) would express it". The amendment adds a route. It takes none away.
- *Tailoring risk.* The rule was written while the proposer knew the RocksDB case it would move. That is a reason for the coverage and unit conditions (§2), which bind every candidate equally and which a template shaped like RocksDB RESULT §2 would have to meet honestly.

## 5. Q5: consistency with earlier grades (non-retroactivity)

**Text relied on.**
- PROTOCOL, F-028 block: the rules "apply to every Stage D round from round 4 onward, and to regression re-runs of earlier cases against any candidate after C-5.6. Rounds 1–3 stay as graded".
- The proposal, note 2: "applies to regression re-runs from its commit onward. Cases already graded keep their grades".
- PROTOCOL Stage E: "Only fresh sealed challenges count as independent validation of the revised candidate."

**Informal argument.** The proposal follows the F-028 pattern and is consistent with it. Three precisions are worth adding.

- (a) RocksDB's recorded C-5.6 grade stands. It would stand in any case: C-5.6 defines no such count, and RESULT §7 note (d) records that T-IO alone does not decide the category ("W2 and W5 remain").
- (b) Any change in T-IO for C-6 on RocksDB is **regression** evidence on a revealed structure. It is not independent validation (Stage E).
- (c) D-1's acceptance of V3-C7's page accesses already went in this direction. So the amendment extends existing practice rather than breaking it, which supports adopting it.

## 6. Replacement text

**(1)** Insert after G-1's sentence "…(b) a theorem about the construction's own runs over quantities those runs define (invocation counts, moves, witness size, modelled time, logs, pages).":

> **Modelled-device reads (C6-G1).** Under (b), the quantities a run defines include a **modelled-device read count**: the number of reads of tuples of the heads that the template declares as modelling the challenge's device (its *device heads*). Two conditions apply. (i) The count must be defined in the candidate's **frozen text**, as a function of the charges its cost model makes at every honest event, observer evaluations included, with the same quantification over presentations and demonic choices as its other charges. A count defined only in a result or by a grader does not qualify. (ii) Every device-head tuple that the evaluation reads must count: a probe that matches *m* tuples counts at least *m*. A bound on such a count is expressed. It bounds reads of the template's modelled device only. It is not a bound on the I/O of the construction's own storage (for example an FS-16 backend), or on bytes or blocks on a medium. Those stay unexpressed at template level, and a case that uses this clause reports them separately.
>
> A case that uses this clause must show the following, and the grader checks it: (a) **unit**: each device-head tuple holds at most one of the challenge's I/O units (for example at most `B` entries of one block); (b) **coverage**: all state that the challenge places on its device is held in device heads, and every other head that the bounded operation reads holds only state the challenge declares memory-resident (for example memtables, or index and filter blocks "assumed cached"), with a size bound in the challenge's parameters that is consistent with that declaration; (c) **no bypass**: the bounded operation's answer is not taken from a non-device head, an argument or a witness that carries device-resident content, unless that content is checked by reads of device heads that the count includes. If (a), (b) or (c) is not shown, the bound is graded as unexpressed (G-7).

**(2)** In G-1's next sentence, replace "(device I/O at template level, bytes on a medium, …)" with "(the I/O of the construction's own storage at template level, bytes on a medium, …)". This keeps G-1 self-consistent with (1) and with F-028 G6.

**(3)** Add to the F-028 block's scope paragraph, or as a sentence after (1):

> C6-G1 applies from the commit that adds it, with the same scope as G-1 to G-8. Grades already recorded stand. A case re-graded under it is regression evidence, not independent validation (Stage E).

The C-6 example (`probe_𝔅(t)`, FS-12.6, `𝔅_K`) belongs in C-6's own text or in a note, not in the rule.

## 7. Accuracy check against C-6 FS-12.6 (written after §§0–6)

**Read:** `foundations/candidates/C-6.md` Δ-K8 (lines 346–362). `C-6.2.md` Δ-K8 (Fix 73, which replaces Fix 69). `C-6.3.md` Δ-K8 (Fix 81, which replaces Fix 73's (TC)(i) clause). In `C-6.6.md`, a search for `probe_`, `𝔅` and `FS-12.6` finds only the C6-G1 status row (line 77), the proposal (line 200) and prediction row 2 (line 236). So C-6.4 to C-6.6 do not restate Δ-K8. C-6.4 line 90 records it as "conditional (C6-G1)".

| Amendment's description | C-6 text | Accurate? |
|---|---|---|
| "probe count over the template's declared device heads … `probe_𝔅(t)`, FS-12.6" | C-6 Δ-K8: "FS-12.6, new measure"; "For an honest event `t`, `probe_𝔅(t)` is the sum, over the formulas and queries that `work_H(t)` charges (FS-12.6) … For an observer event, it is `probe_𝔅(Q_q[θ])`" | **Yes.** It covers observer events, so it meets condition (i) of §6 on events |
| "heads `𝔅_K` declared as part of the template" | "A template K may declare a set `𝔅_K` of its own registered heads as device heads … `𝔅_K` is part of K and fixed for K's life" | **Yes** |
| "computed by the candidate's stated recursion over the evaluator's charges" | "defined by the recursion of E_grade … every constant summand … `tc` … `cmp` … `cells_u` … index charge is replaced by 0; row (A1) on a head `R ∈ 𝔅` charges `Σ_{a ∈ Enum(V₀)} \|M\|`" (C-6). (TC)(i) changed by Fix 73 ("the probe sums of both directions") and then Fix 81 (`P_F + P_B`, "maximised over level-consistent orders") | **Yes**, with one caveat. The recursion is a zeroed copy of the grade recursion. It does not total any actual evaluator's charges, and C-6.2 calls it an over-approximating plan (L-123) |
| "a bound on tuple reads of the template's own heads" | (A1) charges `\|M\|`, the number of matching tuples. "A probe that returns no tuple is charged 0" (U-14) | **Yes for "tuple reads".** The name "probe count" is slightly misleading: it counts matched tuples, not probes, and an empty probe counts 0. The count does meet §6 condition (ii) ("a probe that matches *m* tuples counts at least *m*") |
| "not a bound on an FS-16 backend's I/O" | FS-12.9 sentence: "It is **not** a bound on the I/O of an FS-16 backend, whose layout no template can read (FS-16.6)" | **Yes.** C-6 says nothing about "bytes or blocks on a medium"; that phrase comes from G-1 itself, which is consistent |
| The proposal's grader-rejection clause on faithfulness | C-6 remark: "[Assum, per construction] `probe_𝔅` transfers to real I/O only if K's device heads model the device faithfully" | **Consistent.** C-6 leaves faithfulness as a per-construction assumption. That is why the rule must check it, and why §6 makes the check mandatory and adds coverage |

**Points from the check that bear on §6 [Read; IA].**

1. **Argument and witness relations.** C-6's (A1) charges 0 on "a head outside `𝔅`, `WIT_j`, `ARG_i`, a relation variable, `ΔX`". My first draft of §6 (ii) required that "a device-head tuple supplied through arguments or a witness counts as read". C-6's definition does not do that. That would have put a definitional requirement into the rule that only a rewrite of C-6 could meet, and it is not needed: a witness or argument whose content is checked against device heads already incurs counted (A1) probes. So I moved the concern into the case-level no-bypass check (c). That fits both the risk and C-6's definition. The §6 text above is the revised version.
2. **Undeclared heads cost nothing.** "(A1) on any other relation … charges 0" confirms that §2.1's coverage gap is real under C-6's definition. Reads of a non-device copy such as RocksDB RESULT §2's `Cur` are free. I did not check whether C-6's RocksDB construction (`research/experiments/C6-A1*`, not read) answers `get` from device heads or from a `Cur`-like index [Unres]. Under the §6 text, the answer decides whether RK T-IO counts as expressed.
3. **Quantification over presentations.** §6 (i) asks for "the same quantification over presentations and demonic choices as its other charges". C-6 does not say this explicitly for `probe_𝔅`. It inherits the E_grade recursion and makes (TC)(i) set-extensional by "the maximum over orders". I judge this sufficient [IA], but C-6 should say it if the rule keeps the phrase [Eng].
4. **The empty-probe question (U-14).** C-6 itself flags that "for a real device a failed lookup may still read a block". It asks templates that need that charge to model the lookup structure (a fence-key head) inside `𝔅`. §6's unit and coverage conditions (a) and (b) are where a grader would check this for a given challenge. No rule change is needed.

**Net result of the check.** The amendment describes C-6 FS-12.6 accurately. The one imprecision is the name "probe count" for what is a count of matched tuples. The check changed one detail of my replacement text (item 1). It did not change the verdict.
