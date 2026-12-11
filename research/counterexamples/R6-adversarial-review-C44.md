# R6: Adversarial review of C-4.4

**Subject:** `foundations/candidates/C-4.4.md` (2026-12-10), including FS⁗, §3, §4 and the §4.0 faithfulness table.
**Role:** independent adversarial reviewer, and the designated signer of the §4.0 table. I have no stake in C-4.4 succeeding.
**Read:** C-4.4 in full; R5; F-009, F-010, F-011; stage-02, stage-03, stage-04; `research/prior-art/zfs.md`; `comparative-fdb-zfs.md`. Lean read-only: `Quintessence/Persistence/{Abstract,Contract}.lean`, `C43/Phase2/{Repair,Framework}.lean`, `C43/Core.lean` (result types). `Quintessence/C44/` did not exist when I read the tree. Sealed material was not read.
**Date:** 2026-12-10.

Claim labels follow `research/methodology.md`: **[CEx-hand]** is a counterexample checked by hand, **[IA]** is an informal argument, **[Def]** is a definitional observation. No new Lean was written. Every instance below is small enough to check by hand against the FS⁗ text.

---

## 0. Scoreboard

| Id | Finding | Where | Effect | Class | Severity |
|---|---|---|---|---|---|
| **S1** | A failed meta-commit's `install(C′)` releases Idents that were minted and then rolled back. They are not in `Alloc`, so a later commit may mint them again | FS-6 installation check; FS-16.2, D4; FS-16.7(3); FS-10.2(8) | FS-16.7(3) ("no Ident revealed by any released response is minted again") and FS-10.2(8) are **false**, even with no crash. D4's "every piece of information a client holds comes from durable states" is **false** | CEx-hand | **Blocking** (one-line edit) |
| **S2** | A meta-commit's response is `ok(σ′, M)` with `σ′ = (F_ws, Alloc_ws)`, so it hands `Alloc` to the client | FS-6 "Result"; FS-16.2; FS-2.6; FS-16.6 | FS-2.6 and FS-16.6 ("clients … never `Alloc`") contradict FS-6 | CEx-hand (inconsistency) | **Blocking** (one-line edit) |
| **S3** | D1's clause "never at a pair `(F_j, Alloc_k)` with `j ≠ k`", read literally, forbids resuming at any state whose commit left `F` or `Alloc` unchanged. D2 can then demand exactly that state | FS-16.3 D1 | D1 ∧ D2 cannot both be met on an ordinary execution | CEx-hand | **Blocking** (one-line edit) |
| **S4** | "A serial implementation over an admissible backend satisfies D1 to D7" is false as worded. FS-16.4's serial-implementation definition does not forbid device writes outside `M.prog` and `M.repair`, such as a background checkpoint, compaction or log truncation | FS-16.4; MC-T26; row C-16.4-SERIAL | A `Correct` redo backend plus an unsafe background truncation loses acknowledged commits | CEx-hand | **Blocking** (one-bullet edit) |
| **S5** | MC-T26(b) is value-level: "σ →* σ′". D2 is index-level: "`j ≥ a`". The value-level statement admits losing an acknowledged update when a state value repeats. MC-T26 also has no conjunct for an acknowledgement released between `ackAt` and the end of `prog` (redo log) | §4.1 MC-T26; rows C-16.3-D2, C-16.3-D3, C-16.1-DUR | MC-T26 as stated does not discharge D2 or D3, which FS-16.4 claims it does | CEx-hand (against the theorem's adequacy) | **Blocking** for table sign-off (add MC-T26(f)) |
| S6 | D7 allows per-request faults ("refuses a commit or a read"). §1.4 and L-56 say "D7 allows store-wide faults only". Per-request faults also allow (i) selective censorship, for example of every `revoke`, which makes FS-10.2(7) void at implementation level, and (ii) a fault decision taken on a non-durable state, which is a side channel against D4 | FS-16.3 D7; §1.4; L-56; FS-10.2(7) | Internal inconsistency; D4's purpose can be bypassed | CEx-hand | Important |
| S7 | `Correct` is instantiated on list states, but FS⁗ states are sets. A backend that canonicalises the fact order, which FS-1.1's new representation-layer clause explicitly permits, is not `Correct` for the list-level `T44`, and `correct_comap` needs a list-injective encoding | FS-16.4; FS-1.1; MC-T26(e); row C-16.4-BACKEND | FS-16.4's "admissible iff `Correct`" is stricter than the clause intends. The table row says "matches" and hides this | IA + CEx-hand | Important |
| S8 | Integrity placement: (i) §1.4 N5's "the integrity layer can count commits itself" does not give stage-03 P8 freshness, which needs a trusted monotone anchor; (ii) "physical repair from a verifying copy … does not change the committed state" is false for an older copy, as in ZFS's fallback to an older uberblock or rewind with `-F`; (iii) restoring the medium from a backup is not a crash, so FA-2 does not exclude it, yet it breaks D2 | §1.4 rows N5 and "physical repair"; FS-16.5 | D2 depends on an unstated no-rollback assumption; the stated argument is wrong | CEx-hand + IA | Important |
| S9 | The faithfulness table names `slotsOK` as the obligation "slot names disjoint from the code's literal Idents". The Lean `slotsOK` (Framework.lean:280) means "every script slot resolves". The disjointness obligation exists nowhere in Lean | row C-6-PH-CODE; §1.1 E-Slot | The E-Slot encoding is unfaithful when a code's literal equals a slot name (instance in §2.3) | CEx-hand (model) | Important |
| S10 | FS-0's allocator is a function of history. The Lean `Allocator` (Repair.lean) is a function of the current state. For ∀A targets (MC-T12′, T13, T20, T23, T24, T22) the Lean quantifier ranges over fewer allocators. Encoding E-Alloc is not a recorded accepted encoding and has no obligation | FS-0; rows C-0-ALLOC, C-14-ACC | Positive accommodation theorems proved in Lean would not imply FS-14's ∀A | IA | Important |
| S11 | `K_junk` is "`K_map` plus `Junk` registered in the same MO1", with "everything else as in `K_map`". The mint list then is `[Map, Junk, put, remove, T_KV]`, so `K_map`'s `put := ⟨1, 2⟩` denotes `Junk` | §3.6 `K_junk`; MC-T22(b) | The subject of a blocking target is ill-posed as written | CEx-hand (under-specification) | Important (one-line) |
| S12 | Q9.7 / P16.1 are **reintroduced a third time**: two status blocks. This time they disagree on the signer (R6 in line 1, R7 in line 3 and in §4.0) and on the conditions | header; §4.0 | The freeze precondition is ambiguous | CEx-hand | Minor |
| S13 | FS-16.8: "the denotation `read_at(j) := σ_j` is already fixed". D1 discards `σ_{j+1..n}` and re-uses those indices, and index-level durability is explicitly not claimed (L-55) | FS-16.8; §1.5 | Overclaim | IA | Minor |
| S14 | Allocator choices may encode representation data, for example `Ident = ⟨i, counter⟩` with `i` the commit index. FS-0 allows this ("any function of history"), and it defeats FS-16.6's "responses carry no commit index" | FS-0; FS-16.6 | FS-16.6 is not enforced against the allocator | CEx-hand | Minor |
| S15 | The ambiguity paragraph and L-52 cover only "crash before the response is released". A released acknowledgement lost in transit gives the same ambiguity. The `Done_K` remedy is unavailable to meta-commits, which cannot write user facts; an MO9 `NAME` key works but is not stated | FS-16.3; L-52 | Incomplete limitation | IA | Minor |
| S16 | D2 implies D3 and D4: every released state is durable *because* D2 forbids resuming below it. "Durable" is therefore not an independent notion, and D3/D4 are restatements | FS-16.1, D2–D4 | Editorial | IA | Minor |
| S17 | Owner-mode encoding loophole: `opExcluded` tests the *unresolved* operation, so `installGuardS` whose `sub` maps a slot to `PH.lit h` with `h ∈ V_K` is not excluded | row C-14-RUNS (E-Own) | Lean `Runs_owner` is larger than FS-14's. Harmless for positive results; unsound for owner-mode negative results | CEx-hand (model) | Minor |
| S18 | Batch-slot keys can coincide with script-slot names. `instS` then renames the `sub` key too, and `slotsOK` ignores `sub` keys because `litsR` drops them | row C-11.1-SCRIPT | A missing disjointness obligation | IA (model) | Minor |
| S19 | Stage-04 §6.2 says "poison inside the core does not exist as a crash". D7 makes resource exhaustion a fault that "is treated like a crash". An unmetered expensive public invocation (L-15, `K_slowfail`'s guard) is then a store-level poison request | D7; stage-04 §6.2; L-15 | Tension with a stated stage-04 finding | IA | Minor |
| S20 | Row C-0-OBJ still says "F₄.₃" | §4.0 | Stale label | — | Minor |

No finding requires a change of architecture. S1–S5 are one-line or one-conjunct edits. They are blocking because each makes a sentence of the frozen text false, or leaves a blocking theorem unable to discharge the clause that the table assigns to it.

---

## 1. Re-attempting earlier attacks (task 1)

### 1.1 R4 Q1–Q10

| Q | Re-attempt against FS⁗ | Status |
|---|---|---|
| Q1 (veto on frozen `V_K` after `regc`) | Placeholders inside codes add no new route. A batch placeholder denotes only a mint of the *same* batch, so a later batch by `p_K` cannot name `Map` except literally, and MO3, MO5 and MO7 on a frozen `Map` still need `Map ∈ regc_ws`. During `regc`, A0(v) (strict) forbids grants. MC-T8′(e)(4) is now satisfiable (`kmap_repaired_runs`) | **Closed** |
| Q2 | TC enumeration | Closed |
| Q3 | Failed honest steps charged | Closed |
| Q4 | `wbits` versus blob | Closed by restatement (G1c, L-47) |
| Q5 | Co-scope | Closed (removed; L-40) |
| Q6 | `∃K ∀A`; `∀R ∃K_R ∀A` | Closed. **But see S10**: the Lean `∀A` is over state-based allocators |
| Q7 | Observers total; priorities | Closed |
| Q8 | β₂; empty witness | Closed |
| Q9.1–9.6 | Driver, `|ρ|_bits`, `V_S`, paths | Closed |
| **Q9.7** | One status block | **Reintroduced (third time, S12)** |
| Q10 | Th-NV route | Closed (orbit form; MC-T11 narrowed to the reduction) |

### 1.2 R3 Z1–Z17

Z1–Z16: status as in R5 §1.2, unchanged by C-4.4. Every residue R5 listed (P8, P9, P12, P14) is closed in FS⁗, except the new P14-type residue S11. **Z17** (statement adequacy of §4) is **relocated**. Part B now has a statement column. The residue is in the FS-16 rows (S5) and in the non-closed status vocabulary (§5.1).

### 1.3 R5 P1–P16

| P | Status under C-4.4 |
|---|---|
| P1, P2 | Closed (G1c restated; `K_blob` fully specified, including `ser`, `W_K` and `α`) |
| P3, P4, P5, P6 | Closed (point `Dl`; `T_KV`; `T_root` as a transition constraint; the named run has distinct keys and values) |
| P7 | Closed. Admissibility avoids `live(F)`, so "every state" is true (`mintRenaming`). With placeholders inside codes the text is unaffected. The model needs `resolveR_slot_alpha` (N7), which is listed, and slot/literal disjointness, which is **not** (S9) |
| P8, P9 | Closed ([Fix] 29; [Fix] 26) |
| P10 | Closed (the graded relation includes correctness) |
| P11 | Closed (one guard per grant; `Cex.p11_second_guard`) |
| P12, P13 | Closed |
| P14 | Closed for §3.1–3.5. **Relocated** to §3.6 `K_junk` (S11) |
| P15 | **Relocated**: C-16.2-EV is "not modelled" although D2 and D4 rest on its definition of "reveals"; C-16.3-D4 is "enc" with no named theorem; status cells are prose (§5.1) |
| P16.1 | **Reintroduced** (S12) |
| P16.2–P16.7 | Closed |

### 1.4 F-006 to F-011

| Item | Status |
|---|---|
| F-006 `inv_id_false`, `minted_in_state`, `nores_false`, `nores_meta_false`, `inv_state_false`, `dep_false` | Closed. With placeholders inside codes I re-derived H1: a placeholder that resolves to an in-batch Ident removed earlier in the batch (MO6 or MO8) is not in `live(F_ws)`, so H1 fails. No resurrection path opens |
| F-007 tie and fuel pairs | Closed |
| F-008 N1 (literal collides with a mint) | Closed (`lits(κ)` excludes placeholders and includes every literal) |
| F-009 MC-T8′(g) refutation | Closed by narrowing plus (g)(iii). (g)(iii) is correct as stated: `E₀ > fuel ⇔ min(E₀, fuel+1) = fuel+1` |
| F-009 same-batch head reference | Closed by the FS-6 repair |
| F-009 B-T8e (`q1Setup` not a commit) | Recorded correctly as "No as evidence" in part B |
| F-010 `atomic_not_durable`, `cowEarly_not_durable` | Closed: D3 is separate from D1 (but see S16) |
| F-010 `lostFlush_no_durability`, `corrupt_no_atomicity` | Closed as explicit assumptions (FA-1, FA-2, FA-6). See S8 for the assumption that is missing |
| F-010 §4.1 (concurrency) | **Relocated** to MC-T27 (should). Pipelined implementations are "admissible iff they satisfy D1–D7 directly", with no model |
| F-010 §4.9 (index-level durability) | **Relocated** to L-55. **But D2 is index-level** (S5) |
| F-011 K1 | Closed (FS-6 repair; `metaCommitR_base`; `kmap_repaired_runs`) |
| F-011 E-T22 | Closed by the `Total` head ([IA]; I checked the state constraint on empty heads, after deleting every row, and with repeated `v`: correct, because the Σ ranges over whole `(r, k, v)` tuples) |
| F-011 E-Slot | **Relocated** with a misnamed obligation (S9) |
| F-011 C-11.2 side conditions, S-REGF, B-T11 ν | Open, as recorded |

---

## 2. The FS-6 placeholder repair (task 2)

### 2.1 What survives

I attacked each of the requested shapes against the FS⁗ text.

| Attack | Result | Class |
|---|---|---|
| **Self-reference** (`op_i`'s code names `op_i`'s own mint) | Excluded by text ("never denotes a mint of `op_i` itself"). Consequence: an MO2 code cannot name its own program, and an MO5 constraint cannot name its own guard. Neither is needed by any §3 subject: `T_KV` and `T_root` name heads, and `invoked = o` can name an *earlier* MO2 | Limitation (unrecorded; suggest a line in §5) |
| **Cycles** (`op_2` names `op_3`'s mint and `op_3` names `op_2`'s) | Impossible (strictly earlier operations only). Mutual program/constraint references are possible in one direction only: a constraint may name a program, never the reverse. Programs cannot use `invoked`, so nothing is lost | Closed |
| **Forward references** across batches | Script placeholders are `k′ < k`; batch placeholders are `i′ < i` | Closed |
| **Placeholder confusion between batches** | In `κ₂`, `#(1,1)` means `κ₂`'s first operation, never `κ₁`'s. §3.6 states the convention. The model encodes both kinds as slot names, so a confusion there is possible (S18) | Text closed; model Minor |
| **Sealing a head to code that names it** | Works: after resolution `Map ∈ W(code_put)`, `REL[Map]` is in `F_ws` (H2), `Map ∈ regc_ws` (MO3). `kmap_repaired_runs` runs it | Closed |
| **Frozen head sealed to someone else's program** | A frozen `r` can be sealed only in its own batch, so only to programs that the same principal installs in that batch: an earlier code cannot name `r`, by H2 | Closed (consistent with FS-10.2(2)) |
| **H1** with in-batch Idents | A placeholder to an earlier mint whose defining fact is still in `F_ws` is live, so H1 passes. If an earlier operation removed it, H1 fails with `unauthorized(i)` | Closed |
| **H2** with in-batch heads | `#(1,1)` resolves to a head registered by `op_1`, so H2 passes. A placeholder to a program or guard Ident used as a *head* fails H2 | Closed |
| **Inv-ENT** (a code constant naming a sibling program `o` is inserted as a value) | Step 8: `o ∉ live_Rd(F)` and `o` is not minted by the invocation, so the commit fails with `dead({o})` | Closed |
| **Determinism / equivariance** | A placeholder is not an Ident, so `ζ·κ = κ` when ζ fixes `lits(κ)`. Resolved codes are ζ-related | Text closed; model obligations N7 and S9 |
| **`unauthorized(i)` index** | Resolution precedes authorisation, so an ill-defined placeholder in `op_5` gives `unauthorized(5)` even if `op_2` would fail authorisation. The label does not separate placeholder errors from authorisation errors. This is consistent with [Fix] 15 and 37 | [Fix]; no change needed |
| **Failed batches reveal mints** | `install(C′)` reveals the batch's guard Idents. See S1 | **Blocking** |

### 2.2 Interaction with `install(C′)` (S1)

This interaction is not specific to the repair, but the repair widens it. A frozen K's single installation batch is now the normal way to install constraints, and any constraint false on empty heads, such as R5 P5's `∃x. Root(x)`, makes the whole batch fail with `install(C′)`.

### 2.3 Model faithfulness of the repair (S9, S17, S18)

**S9 instance [CEx-hand, model].** Let head `7 ∈ Alloc` be an existing head of `p`. Consider the FS⁗ batch:

`[register([[Str]], owner), installOp(code)]`

where `code` has `W = Rd = {7, #(1,1)}`. Encode it in the model as `installOpS code′ [(7, ph 0 0)]`, choosing slot name 7.

In the model:
- `litIdents` filters 7 out, so the mint list need not avoid 7, though it is in `Alloc` anyway;
- `substF` renames **both** occurrences of 7;
- the installed code has `W = {r}`, not `{7, r}`.

This is a different commit from the FS⁗ one. Disjointness of slot names from literal Idents is what C-4.4 calls `slotsOK`. But Lean `slotsOK` (Framework.lean:280) checks only that each *script* slot resolves under θ. **Required:** a new obligation `slots_disjoint`: the `sub` keys of each `installOpS` and `installGuardS` are disjoint from `Code.idents` of the intended literal code, and from the script-slot names (S18). Rename the table's reference.

**S17 instance [CEx-hand, model].** Let `p_K` (owner mode) write `installGuardS (¬∃x. s^ins(x)) [(s, PH.lit h)] self`, where `h ∈ V_K` and `s` is a slot. FS-14 excludes it: it is an MO5 whose new guard has `scope ∩ V_K ≠ ∅`. `opExcluded` (Framework.lean:360) tests `h ∈ scope ∧ h ∉ subKeys`. Here the scope as written is `{s}` and `s ∈ subKeys`, so the guard is not excluded. **Fix:** define `opExcluded` on `resolveR`'s output.

---

## 3. FS-16 persistence (task 3)

### 3.1 S1: `install(C′)` leaks rolled-back mints [CEx-hand]

Genesis `σ_g = (∅, Gen)`, with `Gen = {0, …, 6}`.

1. Principal `p` submits `κ₁ = [register([[Bool]], owner), installGuard(∃x:Bool. #(1,1)^post(x), self)]`. The allocator chooses `M = [7, 8]`, which is admissible.
   - `op₁` inserts `REL(7, p, owner, [Bool])`.
   - `op₂` passes the own branch (owner mode, `p` owns 7) and inserts `GUARD(8, p, self, …)`.
   - Installation check: `7^post = ∅`, so the guard is false and `C′ = {8}`.
   - Result `install({8})`. The state is unchanged: `Alloc = Gen`.
   - The response is released (D4 is satisfied: it reveals `σ_0`, which is durable).
2. Principal `q` submits `κ₂ = [register([[Int]], owner)]`. Choice `[8]` is admissible, since `8 ∉ Alloc ∪ live(F) ∪ lits(κ₂)`. Result `ok(σ₁, [8])`.

Ident 8 was revealed to `p` as "your guard" and now denotes `q`'s head. No crash occurred.

- **FS-16.7(3) is false.** It says that no Ident revealed by any released response is minted again.
- **FS-10.2(8) is false.** It says that no Ident K has seen is minted again.
- **D4's closing sentence is false**: `install({8})` carries an allocator choice made on a working copy that never became a state.
- MC-T26(c) is still true, because it speaks only of `Alloc_σ`. This shows that MC-T26(c) does not support FS-16.7(3).
- Every other label is safe in reachable states:
  - `veto(B, V)`, `sealed(H′)`: guard and head Idents in `F`;
  - `dead(I)`: Δ⁺ values come from `F|Rd`, code constants (live), arguments (step 4) or `Z` (excluded);
  - `unauthorized(i)`, `fail(λ)`: no Idents.

**Minimal edit (FS-6, [Fix] 7, row C-6-IC):** "`install(C′)` carries the set of operation indices `{i : op_i is an MO5 whose guard is in C′}`."
- The label then carries no Ident.
- It is allocator-independent, so MC-T2b(a) becomes simpler for this label.
- Lean: `MRes.install` takes indices.

The alternative, recording failed mints in `Alloc`, contradicts FS-2.8 and is not recommended. If S1 is not edited, FS-16.7(3) and FS-10.2(8) must be narrowed to "Idents in `Alloc` of a revealed state", and D4's last sentence deleted.

### 3.2 S2: meta-commit responses carry `Alloc` [CEx-hand]

FS-6: "On success the result is `ok(σ′, M)`, where `σ′ = (F_ws, Alloc_ws)`". FS-16.2: a released response is "the result of a commit: `ok(…)`". So every successful meta-commit releases `Alloc_ws` to its client. FS-2.6 ("Clients … never `Alloc`") and FS-16.6 contradict this.

Invocations do not have the problem: FS-7 step 10 sets `σ′` and returns `ok(Z, outs)`.

**Minimal edit:** "On success the post-state is `σ′ = (F_ws, Alloc_ws)` and the response is `ok(M)`." The Lean `MRes.ok σ′ M` may stay as the transition, with an audit that the released projection is `M`.

### 3.3 S3: D1's pair clause [CEx-hand]

1. `κ₁` = `p`'s `register([[Int]], owner)` gives `σ₁ = ({REL(7, …)}, Gen ∪ {7})`.
2. `κ₂` = `p`'s `name("a", 7)` gives `σ₂ = (F₁ ∪ {NAME(p, "a", 7)}, Alloc₁)`.
3. `ok` is released for `κ₂`, then a crash occurs.

D2 requires resuming at `σ₂`, the only state with index ≥ 2. As values, `σ₂ = (F₂, Alloc₁)`: a "pair `(F_j, Alloc_k)` with `j = 2 ≠ k = 1`", which D1 forbids. Symmetrically, an invocation that only mints, with `Δ = ∅`, gives `σ_k = (F_{k−1}, Alloc_k)`.

**Edit:** replace the clause by "and never at a pair `(F, Alloc)` that is not, as a whole, some `σ_j`."

### 3.4 S4: background writes break "serial over `Correct` ⇒ D1–D7" [CEx-hand]

FS-16.4 defines a serial implementation by four bullets. None forbids device actions outside `M.prog` (for admitted commits) and `M.repair` (after a crash). F-010's `SysReach` has no such actions: `idleCrash` uses `CrashAfter fm d [] k`, the empty program.

**Instance.** Take the redo mechanism `M`, which is `Correct`, and an implementation that, between commits, checkpoints and truncates the log in the background. It writes the new checkpoint block and then the "log empty" header, with no flush between. Under FM-R (`fmReorder`, which satisfies HA-FLUSH and HA-CRASH), a crash persists the header but not the checkpoint. Recovery replays an empty log over the **old** checkpoint and returns `σ_{n−m}`, after `σ_n` was acknowledged.

The four bullets of FS-16.4 hold, and `Correct fm M` holds, because `prog` and `repair` are untouched. D2 fails. This is `redoNB_not_atomic`'s barrier failure moved outside the contract's reach.

**Edit (FS-16.4, a fifth bullet):** "issues no device action other than `M.prog` of an admitted commit and `M.repair` during recovery. Background maintenance must be part of one of them, or covered by a further contract clause."

Row C-16.4-SERIAL should cite the bullet. The same gap exists for read-path writes, such as read-repair.

### 3.5 S5: MC-T26 does not state D2 or D3

**(a) Value-level is weaker than index-level [CEx-hand].** Take `K_map` with three admitted `put`s:

| Step | Commit | State |
|---|---|---|
| 1 | `put(k, v₁)` | `σ₁ = {Map(k, v₁)}` |
| 2 | `put(k, v₂)` | `σ₂ = {Map(k, v₂)}` |
| 3 | `put(k, v₁)` | `σ₃ = σ₁` as a value (no mints, so `Alloc` is equal too) |

`ok` is released for step 3. An implementation then crashes and resumes at `σ₂`.

- MC-T26(b)'s conclusion "`σ₃ →* σ₂`" holds: from the value `σ₃ = σ₁`, the commit `put(k, v₂)` reaches `σ₂`.
- MC-T26(c) holds: there are no mints.
- D2 is violated (`j = 2 < a = 3`). The client that was acknowledged `v₁` now reads `v₂`.

F-010's serial `SysReach` cannot produce this trace: its crash rule returns the pre- or post-state of the in-flight commit. So the **theorem is true** of the serial model but **does not state** D2. Rows C-16.3-D2 and C-16.1-DUR therefore certify D2 by a statement that also admits D2's violation. MC-T27 inherits the weakness: "the analogue of MC-T26(c)" is value-level.

**(b) Early acknowledgement.** For the redo log, `ackAt < |prog|` (`redo_ack_early`). `ok` is released at action `ackAt`. MC-T26(b) needs a `SysReach` configuration `(d, σ_{n+1})`, and that exists only after `prog` completes. So D3 at the moment of release is covered only by F-010's single-commit `crash_event`, and MC-T26 does not cite it.

**Edit: add MC-T26(f), `persist_crash_event`.** For every `SysReach T44 fm M d₀ σ_g d σ`, every `t` with `Admissible t σ`, every `k`, and every crash image followed by interrupted recoveries and a complete repair: the recovered state is `σ` or `apply t σ`, and it is `apply t σ` if `ackAt d (apply t σ) ≤ k`. This is `crash_event` lifted to the system. It is index-level for the serial model, and it covers early acknowledgement.

Restate D2's evidence as MC-T26(f) together with (b). Restate FS-16.7(2) to cite (f). Either keep L-55 and say D2 is proved only for serial `SysReach`, or give MC-T27 an index-level statement as well.

### 3.6 Further FS-16 attacks

| Attack | Result |
|---|---|
| **Acknowledged-durability loss** | Under FA-1 to FA-6 and the S4 bullet, `sys_ack_durable` together with (f) gives D2 for serial implementations. Without the S4 bullet it fails (§3.4). Under backup restore it fails (S8) |
| **Visibility before durability** | Serial: other responses are released only at quiescence, where `sys_safe` makes the current state recoverable. Exceptions: `install(C′)` (S1) and fault side channels (S6). Pipelined: unmodelled (MC-T27) |
| **`Alloc`/`F` divergence** | Closed by the contract. A backend that writes `F` and `Alloc` in separate blocks without a barrier, or recomputes `Alloc := live(F) ∪ Gen` at recovery, violates SC-1 or SC-4, because `recover` must return the exact state. The converse is an over-constraint, not a defect: a backend whose persistent `Alloc` is a superset, for example a counter bumped on failed commits, is safer, since it also cures S1, but it is non-conforming under D1. [Eng] note |
| **Recovery restartability** | D6 follows from `interrupted_preserves` (F-010, generic). Closed |
| **Ambiguous outcome; acknowledgement lost in transit; retry gives a duplicate** | Real and not resolved by the core. With `S_tk.issue()` or `S_TB.insert`, a retry after a lost acknowledgement creates a second entity; A2 holds for both, and only a keyed (different) presentation avoids this (L-52). The text describes only the crash case (S15). For meta-commits, `Done_K` is impossible because meta-commits write no user facts. The working pattern is a batch that ends with `name("req-key", #(1,1))`: a retry fails MO9 if the first attempt landed, and the client reads `NAME(p, "req-key", r)` to recover `r`. Recommend one sentence in FS-16.3 |
| **Fuel and guards during recovery** | Recovery evaluates no guard in any `Correct` backend of the model (value redo, CoW). A logical redo log must log the allocator choice; `T44.Tx` includes it, and `Correct` rejects a replay with a fresh choice because `recover` must return `apply t s` exactly. Re-evaluation gives the same verdicts on a set-equal state (MC-T2b(b′), MC-T4(d)). Closed |
| **Corruption detected below the core versus invariants above it** | Conditional on FA-6. No Lean model covers FA-6's "detected" branch: `Integrity` (O5) has no instance, and `fmReorder` has no corruption. So everything FS-16 says under detected corruption is [IA]. Row C-16.5-FA must not read "matches" (§5.2) |
| **Availability** | L-50 is honest. But D7's per-request faults let an implementation refuse exactly every MO8 `revoke`, which makes FS-10.2(7) and MC-T9′(c) meaningless at implementation level, and contradicts §1.4/L-56 (S6) |
| **A `Correct` backend that still violates C-4.4 claims** | (i) S4: background writes; (ii) release of `ok` before `ackAt`, or observer answers from the in-flight state: excluded by the serial definition; (iii) S1: independent of the backend; (iv) S8: restore or fallback to an older root; (v) the reverse gap, S7: an FS-16-conforming canonicalising backend is not `Correct` on list states |
| **Gap between F-010's abstract state and C-4.4's** | `T44.State = (F, alloc)` as lists (S7). `regc` is per-commit and needs no persistence. The allocator's history is not state, which is harmless because every guarantee holds ∀A. Principals and authentication are external (L-13). No further hidden state was found |

### 3.7 S6: D7

**Instances.**

(i) An implementation answers every `[revoke g]` by a grantor with a fault, and serves everything else. This satisfies D1–D7 as written. FS-10.2(7) promises the revocation "in one meta-commit … no user constraint can block that commit".

(ii) A pipelined implementation receives an observer call while `σ_{n+1}` is not durable. It computes the answer at both `σ_n` and `σ_{n+1}`, answers when they agree and faults when they differ. "A fault reveals nothing" is a stipulation, not an obligation, so this conforms. Yet the client learns a fact about a non-durable state, which is what D4 exists to prevent.

(iii) §1.4 says "D7 allows store-wide faults only", and L-56 says store-wide unavailability "is the only option D7 names". D7's text names per-request refusal.

**Edit.** D7: "Whether to fault depends only on durable state and on conditions internal to the implementation (resources, detected corruption)."

Then choose one:
- (a) "After a fault on any request, every request faults until the next recovery" (store-wide), which matches §1.4 and L-56; or
- (b) keep per-request faults and correct §1.4 and L-56.

Add to FS-10.2(7): "in the abstract semantics; an implementation may fault (D7)".

### 3.8 S7: lists versus sets

FS-16.4: a backend's "abstract states are the states `(F, Alloc)` of F₄.₄". These are sets (FS-2.1). `T44.State` is the Lean list state, and `Correct` demands `recover = some σ` with list equality.

**Instance.** Let `enc_sort` serialise facts in increasing byte order of an injective per-fact encoding. This is exactly what FS-1.1's new representation-layer clause allows. Then `cow.comap enc_sort dec` recovers the sorted list, not `σ`, so SC-4 fails for `T44`. `correct_comap`'s hypothesis `dec x = some σ → x = enc σ` also fails, because two list orders share one encoding.

Such a backend implements F₄.₄ exactly at the set level, yet FS-16.4 as modelled excludes it. MC-T26(e)'s non-vacuity then holds only for order-preserving encodings, which do not exercise FS-1.1's amendment at all.

**Edit:** either (a) make `T44.State` the quotient by `SetEq`, or a canonical-form subtype produced by a representation-layer normaliser inside `C44.Persist`, with the lemma "`StepR` respects `SetEq`" (from MC-T2b(b′)); or (b) state in FS-16.4 that the list-level contract is a sufficient condition only. Row C-16.4-BACKEND becomes **enc** with that obligation.

### 3.9 S8: integrity placement and rollback

(i) **Older verifying copy.** ZFS selects "the best uberblock" (`spa_ld_select_uberblock`). If txg `n` fails `uberblock_verify` and `n−1` verifies, the pool imports at `n−1`. `-F` rewind discards txgs "irretrievably" (zfs.md lines 222 and 334). Both are "physical repair from a verifying copy". If txg `n` was acknowledged, both violate D2. §1.4's row says such repair "does not change the committed state", which is false in general. FA-6 forbids resuming from the corrupt image but does not say what may be resumed instead.

(ii) **Restore from backup.** Operator replacement of the medium by an older image is not a crash, so FA-2's "no rollback of durable data" does not obviously cover it. The implementation then resumes at `σ_s` with `s < a`. D2 is violated, and FS-16 states no assumption that excludes it.

(iii) **Freshness.** §1.4 N5: "The integrity layer sees the commit stream and can count commits itself." Stage-03 P8, E5 and E9 show that counting gives no freshness against T-ROLL without a trusted monotone anchor (U-4). Clients cannot be the anchor, because the index is not exposed (FS-16.6, L-54). So stage-03's P8 requirement is **assumed, not provided**.

**Edits:**
- §1.4 "physical repair" row: "from a copy of the same `σ_j`, `j ≥ a`; resuming from an older copy is a D2 violation and must be a fault".
- Add an assumption **FA-7 (no rollback)**: the medium is never replaced by an older image, whether by restore, replay or fallback to an older root; under rollback D2 is not claimed.
- Replace N5's reason with "freshness needs an anchor (stage-03 P8, U-4); C-4.4 assumes FA-7 instead".

None of this argues for moving integrity into the core. P-GEN still holds. The defect is in the stated argument and in the missing assumption.

---

## 4. Placement decisions (task 4)

| Decision | A stated requirement it breaks? | Verdict |
|---|---|---|
| Integrity below the core | **Stage-03 P8** (freshness), via the N5 argument and the "verifying copy" row (S8). N1–N4 and N6 are met: N3 and N4 through D1 and SC-1, N6 through FS-2.6 and FS-16.6 | Sound placement; wrong supporting text; a missing FA-7 |
| Restartability at service level | Stage-04 A-CORE is met by D1–D3 for serial implementations, once S4 and S5 are fixed. **Stage-04 §6.2** ("poison inside the core does not exist as a crash") is contradicted by D7 treating resource exhaustion "like a crash" (S19). Meta-commit dedup is not covered by the cited pattern (S15) | Sound; two text repairs |
| Snapshots deferred | No requirement of stage-02, -03 or -04 demands snapshots for C-4.4: O8 applies only "with versions", and U4-2 is open. **The claim that their denotation is already fixed is false** (S13): `read_at(j)` for `j > a` changes across a crash, and index-level durability (L-55) is what any snapshot interface would need | Sound; restate FS-16.8 |
| Commit index not exposed | Not exposed by formulas or responses, but exposable through allocator choices (S14) | Add "an allocator reads no representation datum", or concede it under L-11 |

---

## 5. The faithfulness table (task 5)

### 5.1 Are the counts and the criteria mechanically checkable?

**Counts.** I counted by script (awk over the markdown):
- Part A has **254** data rows; part B has **69**.
- Part A's status families reconcile with the stated split: 144 + 12 + 9 + 2 + 11 + 54 + 22 = 254. "Partial" includes C-6-PH, whose cell reads "matches for argument positions".
- Part B reconciles with 41 + 3 + 2 + 2 + 21 = 69 only by reading prose. B-T8e's cell begins "Yes" but is counted under "no"; B-T3-nv begins "Yes once restated".

**Mechanical checkability.** The *criteria* (spec, cases, vec, audit, thm, enc) are mechanical. The *status* cells are not: they mix a status, a parenthetical and the earlier-model evidence in free text. **Required:** one closed token per row (`matches`, `matches-todo`, `change`, `enc`, `partial`, `absent`, `partB`, `notmodelled`), with prose in a separate column, so that the counts are a `grep`.

**Completeness.**
- Every FS⁗ clause I checked has a row.
- FS-0's history-based allocator has no encoding row (S10).
- FS-16.3's "ambiguity is not resolved" is a non-claim and needs none.

**Is MC-T26 strong enough?**
- It justifies D1 (via (a)), D5 (by construction), D6 (F-010), FS-16.7(1), FS-16.7(2) at value level, and FS-16.7(4).
- It does **not** justify D2 at index level, D3 for early acknowledgement, D4 (no theorem at all), FS-16.7(3) or FS-10.2(8), which are false (S1), or the claim "serial ⇒ D1–D7", which is false without the S4 bullet.
- With MC-T26(f), the S4 bullet and the S1 edit, it suffices for the serial claims.

### 5.2 Per-row verdicts (only rows I find inadequate; every row not listed is accepted as a criterion)

| Row | Verdict | Required change |
|---|---|---|
| C-0-OBJ | Text defect | "F₄.₃" → "F₄.₄" |
| C-0-ALLOC | **Inadequate** | Record E-Alloc as an accepted encoding with obligation `acc_alloc_history`: a ∀A statement over state-based allocators implies it over history-based ones. Alternatively, restate FS-0's allocator as a function of (current state, commit, `k`) (S10) |
| C-6-PH-CODE | **Inadequate** | The obligation named `slotsOK` is the Lean resolvability check, not disjointness. Add `slots_disjoint` (S9) and batch/script slot disjointness (S18). Add vec `Cex.placeholder_dead_in_batch` (a placeholder to an in-batch guard removed by an earlier MO6 gives `unauthorized`) |
| C-6-IC | **Change** | After S1: `install` carries operation indices. New vec: §3.1's instance, showing that the label contains no Ident |
| C-6-RESULT | **Change** | After S2: the released response is `ok(M)`. Audit that no response projection contains `alloc` |
| C-7-LAB | **Change** | As C-6-IC |
| C-14-ACC | **Inadequate** | As C-0-ALLOC |
| C-14-RUNS | **Inadequate** | `opExcluded` must be evaluated on the resolved operations (S17) |
| S-KJUNK | **Inadequate (clause)** | §3.6 must give `K_junk`'s script and placeholders explicitly: `put := ⟨1, 3⟩`, `remove := ⟨1, 4⟩`, `Junk := ⟨1, 2⟩` (S11) |
| C-16.1-DUR | **Inadequate** | Value-level `sys_ack_durable` does not encode "durable at t" (index-level). Cite MC-T26(f) |
| C-16.2-EV | **Inadequate** | "Not modelled" for a definition on which D2 and D4 rest. Make it enc with obligation `resp_idents_alloc`: every Ident in a released payload is in `Alloc` of a revealed state. This is false today (S1) and true after the edit |
| C-16.3-D1 | **Change (clause)** | S3 wording. `state_fields` is a trivial vector; the content is MC-T26(a), which should be cited as the criterion |
| C-16.3-D2 | **Inadequate** | MC-T26(b) is value-level (S5(a)). Cite (f) |
| C-16.3-D3 | **Inadequate** | Early acknowledgement is not covered (S5(b)). Cite (f) |
| C-16.3-D4 | **Inadequate** | "Enc (serial)" with no named theorem. Name it: `persist_quiescent_recoverable` (from `sys_safe`), plus `resp_idents_alloc` |
| C-16.3-D7 | Accepted as a criterion | The clause must be fixed first (S6) |
| C-16.4-BACKEND | **Inadequate** | "Matches" hides the list/set gap. Make it enc with the S7 obligation |
| C-16.4-SERIAL | **Inadequate** | `SysReach` encodes a serial implementation *with no other device actions*. The clause must say so (S4) |
| C-16.5-FA | **Inadequate** | "Matches" overclaims. FA-1 to FA-3 match. FA-4 and FA-5 are built into `Exec`/`SysReach`, but FA-4's "resource exhaustion is a fault" is not modelled. FA-6's detected-corruption branch has no model (`Integrity` has no instance). FA-7 is missing (S8). Make it **partial** |
| C-16.6-NOOBS | **Inadequate** | The audit must also cover meta-commit responses (S2). FS-16.6 should bind allocators (S14) or cite L-11 |
| C-16.7 | **Inadequate** | FS-16.7(3) is not implied by MC-T26(c), and is false (S1) |
| C-10.2 (item 8) | **Inadequate** | FS-10.2(8)'s second sentence is false (S1). Its first sentence needs MC-T26(f) |

| Part-B row | Verdict |
|---|---|
| B-T26b | **Statement inadequate** for D2 and D3, even when proved. Add B-T26f (`persist_crash_event`) as **blocking** |
| B-T26c | Statement adequate for what it says; it must not be cited for FS-16.7(3) |
| B-T26e | Adequate. Note that it exercises only order-preserving encodings (S7) |
| B-T12, B-T13, B-T20, B-T23, B-T24, B-T22, B-T16 | Add the E-Alloc obligation (S10) before any "Yes" |
| B-T2b-a | After S1, the `install` label carries indices. Update the statement of `MResEquiv` for `install` |
| B-PH | Add `slots_disjoint` (S9) to the four new items |
| B-T8e, B-T11 | Agree with the recorded "No" |

### 5.3 Table sign-off verdict

**Not signed.** Part A has the inadequate rows listed in §5.2: 16 FS-16 and placeholder rows, plus 4 others. Part B needs B-T26f and the E-Alloc obligation. The table also states that it is not yet signable: 54 rows are absent and 21 open. I will sign once:
- the §5.2 changes are made;
- status cells use a closed vocabulary;
- every part-A row reads matches or enc with its obligation discharged;
- every part-B row reads Yes on Model-C4.4.

---

## 6. Verdict

**Freezable after the listed minimal edits, clause by clause, given the Lean obligations.** No architectural change is needed. Persistence as a contract, integrity below the core, restartability as a service and deferred snapshots all survive as decisions. The edits:

1. **FS-6 / [Fix] 7 (S1):** `install(C′)` carries operation indices, not guard Idents.
2. **FS-6 Result (S2):** the response is `ok(M)`; `σ′` is the post-state only.
3. **FS-16.3 D1 (S3):** "never at a pair `(F, Alloc)` that is not, as a whole, some `σ_j`".
4. **FS-16.4 (S4):** add the bullet "issues no device action other than `M.prog` of an admitted commit and `M.repair` during recovery".
5. **§4.1 MC-T26 (S5):** add (f) `persist_crash_event`, blocking; cite it for D2, D3, FS-16.7(2) and FS-10.2(8).
6. **FS-16.3 D7, §1.4, L-56, FS-10.2(7) (S6):** fault decisions depend only on durable state and internal conditions; choose store-wide or per-request and make §1.4 and L-56 agree; qualify FS-10.2(7).
7. **FS-16.4 / C44.Persist (S7):** quotient or canonical states, or declare `Correct` on lists a sufficient condition only.
8. **FS-16.5 and §1.4 (S8):** add FA-7 (no rollback); restrict physical repair to copies of `σ_j` with `j ≥ a`; restate N5's reason.
9. **§4.0 (S9, S10, S17, S18):** the obligations `slots_disjoint`, `acc_alloc_history` and resolved `opExcluded`.
10. **§3.6 (S11):** write `K_junk`'s placeholders explicitly.
11. **Header (S12):** one status block, one named signer.
12. **Minor (S13–S16, S19, S20):** restate FS-16.8; bind allocators or cite L-11; extend L-52 to transit loss and the MO9 `NAME` dedup pattern; note that D2 implies D3 and D4; reconcile D7 with stage-04 §6.2; fix "F₄.₃".

---

## 7. Claim index

| Claim | Label |
|---|---|
| S1 (§3.1 instance), S2, S3 (§3.3 instance), S4 (§3.4 instance), S5(a) (§3.5 trace), S6 (i)–(iii), S9 instance, S11, S12, S14, S17 instance | CEx-hand |
| S5(b), S7, S8 (from zfs.md sourced facts and stage-03 P8), S10, S13, S15, S16, S18, S19 | IA |
| Table counts 254 / 69 and status reconciliation | Checked by script (awk over the markdown) |
| §1 statuses; §2.1 "closed" entries; §4 verdicts | IA |
