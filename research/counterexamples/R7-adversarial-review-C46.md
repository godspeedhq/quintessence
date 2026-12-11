# R7: Adversarial review of C-4.6 (and of C-4.5's unreviewed changes)

**Subject:** `foundations/candidates/C-4.6.md` (2026-12-11), FS⁶, §3, §4 and the §4.0 faithfulness table. C-4.5 had no adversarial review, so its changes are in scope too: `install(I)` indices, `ok(M)`, D7 per-request faults and the decision rule, FA-7, set-level `CorrectEq`, allocator alignment, MC-T26(f)/(g)/(h) and MC-T28.
**Role:** independent adversarial reviewer, and the sole designated signer of §4.0. I have no stake in C-4.6.
**Read:** C-4.6 in full; R6; F-012 to F-016. I read the Lean, but did not edit it: `C45/{Persist,Responses,Checks,Alloc,Core,Model}.lean`, `C44/Accommodation2/ThG*.lean`, `TBMain`, `GRAcc`, `GRHist`, `C45Cost/{Defs,RHash,KMap,Slowfail}.lean`, `C43/Phase2/Framework.lean` (A2, A3, `vetoByGrant`), `Persistence/Contract.lean` (`SysReach`) and `scripts/audit_c43.sh`. Uncommitted files (`C44/Accommodation2/TR*`, `C45/Acc/`) are not counted as evidence. Sealed material was not read. Nothing was committed.
**Date:** 2026-12-11.

**Labels.** [CEx-hand] means checked by hand. [Exp] means a Lean `#eval` run in a scratch file outside the repository, which is not a theorem. [IA] means an informal argument. [Script] means a count or check made by a script over the markdown or the tracked Lean tree.

---

## 0. Scoreboard

| Id | Finding | Where | Class | Severity |
|---|---|---|---|---|
| **T1** | **MC-T22(a) is false.** An honest `put` that overwrites a long value pays `cells(v_old)` in FS-12.6 step 7, because `Δ⁻` is charged by cells. `R_hash`'s `put` does not charge `v_old`. So `work_H / time_R` is unbounded at grade 1, under χ = coop and therefore also under nc. The coop half of MC-T22(b) (`K_junk`) fails the same way | §3.6 `R_hash` ([Fix] 34), MC-T22(a), (b); X18; F-016's closed form | CEx-hand + Exp | **Blocking** (one-clause [Fix] edit) |
| **T2** | Index-level D2 (MC-T26(h), `serial_D2`) is proved only for list-level `Correct` backends. FS-16.4 defines an admissible backend as `CorrectEq` and cites (h) for every admissible backend. `Trace`'s crash rule also branches on list equality (`r = T.apply t s`) | FS-16.4 "Serial implementations"; rows C-16.1-DUR, C-16.3-D2, C-16.3-D3 | CEx-hand (adequacy) | **Blocking for sign-off** (narrow the claim, or prove `serial_D2_eq`) |
| **T3** | D4's closing sentence ("every piece of information a client holds about the store comes from durable states") is false. D7's decision rule expressly allows a fault to depend on non-durable content "through the resources consumed", and a fault reveals no state, so D4 does not delay it. L-60 concedes the channel while D4 still denies it | FS-16.3 D4, D7; L-60 | CEx-hand (internal contradiction) | Important (one-sentence edit) |
| **T4** | The meta-commit deduplication pattern `name(s_req, #(i, 1))` works only when `#(i, 1)` is a head registered in the batch, because MO9 needs `owner(r) = p`. A batch that mints only a program, guard or grant always fails. A batch that mints nothing has no `#(i, 1)` | FS-16.3 "Ambiguity"; L-52; §1.6 | CEx-hand | Important (one-line edit) |
| **T5** | The repair rule "resume only from a copy of `σ_j` with `j ≥ a`" depends on `a`, which is volatile and lost at the crash (FA-4). The rule cannot be implemented as stated | §1.5 "Physical repair"; FS-16.3 D7 | IA | Minor |
| **T6** | `accH_acc` (`AccH → Acc`) is unproved. It is needed to read MC-T10b (Th-G), MC-T10c and MC-T11 as statements about FS-14's history-allocator relation. §1.2 states it as a fact, X26 says that only future positive results need correspondence lemmas, and B-T10c's note claims "a fortiori for `AccH`" | §1.2; X26; B-T10c; B-ALLOC | IA (Lean gap) | Important (Lean obligation, mis-scoped) |
| **T7** | `thG_obs` has the extra hypothesis `hΓ : State.ren π Γ = Γ`, which is absent from §4.1 MC-T10b and does not follow for an unreachable Γ. Re-check rule (3) is also misapplied: `metaCommitR_ren` renames the `install` payload as Idents | B-T10b, B-T10c; X25; re-check rule (3) | CEx-hand (statement mismatch) | Important for sign-off |
| **T8** | The [IA] obligation `ram_to_refmodel` is false as worded. A RAM program in `𝓡(S)` whose time grows with `w` is not an annotated reference under [Fix] 39. Least-`w` is in fact defined for every `R ∈ 𝓡(S)` without antitonicity, so L-67 misstates the restriction. "R implements S" does not say at which word sizes | FS-12.1, [Fix] 39, L-67, row C-12.1-RAM | IA | Minor (obligation text) |
| **T9** | X17's remedy, "incremental (de-amortised) resizing", de-amortises time but not `wlive`. FS-12.5 charges every word of a newly live block at the step that allocates it. No deterministic table meets `R_hash`'s per-step `wlive`; a randomised allocation schedule does | §3.6 `R_hash` obligation; X17; L-48 | IA | Minor (obligation text) |
| **T10** | **The faithfulness table's MATCH token is not mechanically applied.** 43 MATCH rows and 1 ENC-DONE row name spec/cases/vec lemmas that do not exist anywhere in the tracked Lean tree. Six more MATCH rows have an unnamed "spec" check, and C-14-STRICT is MATCH "as C-14-ACC", which is ENC-OPEN. `audit_c45.sh`, cited in §4 and in 7 rows, does not exist | §4.0 part A; §4 preamble | Script | **Blocking for sign-off** |
| T11 | The §0.0 convergence table counts each reviewer's *Blocking* severity, not the stated definition ("shown false, ill-defined, or unable to discharge a blocking theorem"). Under the stated definition the C-4.2 and C-4.4 non-core counts are higher. After R7, C-4.5's non-core count is at least 5 | §0.0 | Script + IA | Minor (wording) |
| T12 | Under-reporting, not a defect: `metaCommitR_ren` already proves MC-T2c's meta half on Model-C4.4, failure results included, as an *equality* | B-T2c-meta, X29 | Lean reading | Note |

**Not found.** I found no core defect in C-4.5 or C-4.6. This covers `install(I)`, `ok(M)`, (R1) as narrowed, (R2), FS-7 choice independence, and the up-to-veto argument of X7 (§2.5). C-4.5's core count of 0 survives an adversarial round.

---

## 1. Re-running R6's attacks (task 1)

| R6 | Status under C-4.6 | Evidence / residue |
|---|---|---|
| S1 `install` leaks rolled-back mints | **Closed** | FS-6 indices; `C45.Cex.install_label_indices` (Model-C4.4 gives `install [8]`, Model-C4.5 gives `install [1]`, `idents = []`); `s1_no_remint`. Residue: (R1) is narrowed for observers (L-65), and that is honest |
| S2 meta response carries `Alloc` | **Closed** | `respOf`, `respOf_ok`. Residue: audit `resp-no-alloc` is a manual inspection. No script implements it (T10) |
| S3 D1 pair clause | **Closed** | D1 "as a whole, some `σ_j`" |
| S4 background writes | **Closed** for `SysReach` | Fifth bullet; `sysReach_cases`; `background_loses_ack`. Residue: `Trace`, which models the release bullets and MC-T26(h), has no cases lemma and no projection to `SysReach` (§4.4) |
| S5 value-level vs index-level D2 | **Closed for list-`Correct` backends; relocated** to set-level backends (T2) | `persist_crash_event`, `r6_trace_excluded`, `serial_D2` (hypothesis `Correct fm M`) |
| S6 D7 per-request faults | **Relocated** | Censorship is conceded (L-61, FS-10.2(7) qualified): closed as a limitation. The side channel is conceded in L-60 but **contradicted** by D4's closing sentence, and D7's "except through the resources consumed" exception licenses it (T3) |
| S7 lists vs sets | **Closed** for (a), (c), (f) (`persist_*_eq`) | (h) is not transported (T2). The canonicalising instance is still should (L-64) |
| S8 rollback / older copy | **Closed** (FA-7, `rollback_loses_ack`) | The repair rule depends on volatile `a` (T5) |
| S9 `slotsOK` misnamed | **Closed** (`Tmpl.slotsDisjoint`, `batchSlotsDisjoint`) | — |
| S10 E-Alloc | **Relocated** | `state_alloc_realises` is proved. `acc_alloc_history` is open, and so is `accH_acc`, which Th-G and the negative rows need (T6) |
| S11 `K_junk` ill-posed | **Closed** (explicit mint list) | — |
| S12 two status blocks | **Closed** (one block, sole signer R7) | — |
| S13 FS-16.8 overclaim | **Closed** (durable indices only) | — |
| S14 allocator encodes the index | **Closed by concession** (L-11) | — |
| S15 transit loss; meta dedup | **Relocated**: the meta-commit pattern as stated is wrong in general (T4) | — |
| S16 D3/D4 follow from D2 | **Closed** (stated) | — |
| S17 unresolved `opExcluded` | **Closed** (`opExcludedR`; vec `opExcludedR_slot_literal`) | — |
| S18 batch/script slot clash | **Closed** (`slots_clash_detected`) | — |
| S19 poison vs stage-04 §6.2 | **Closed** (L-62) | — |
| S20 stale label | **Closed** | — |
| R6 §5.1 closed vocabulary | **Adopted, but not mechanically applied: reintroduced in a new form** (T10) | 44 MATCH/ENC-DONE rows cite non-existent lemmas |

---

## 2. Attacks on the C-4.5 and C-4.6 changes (task 2)

### 2.1 T1: MC-T22(a) is false, because an overwriting `put` is charged for the old value [CEx-hand, Exp]

**Text.** FS-12.6 step 7 charges `costQ` of each delta query used, **plus `Σ_{f ∈ Δ} cells_{w_H}(f)`**, where `Δ = Δ⁻ ∪ Δ⁺`. §3.6 `R_hash` charges `put(k, v)` as `time = wlive = 1 + cells_w(k) + cells_w(v)`, with no term for an overwritten value. `remove(k)` *does* charge `cells_w(v_old)`.

**Instance (χ = coop, so also nc; c_w = 1, g ≡ 1).** Take `ρ_L = [put("a", "x"^L), put("a", "z")]`.
- At the second (honest) `put`, `K_map`'s `Dl` query deletes `Map("a", "x"^L)`. So `Δ⁻ = {Map("a", "x"^L)}` and `work_H ≥ cells_{w_H}(Map(a, x^L)) ≥ 8L / w_H`.
- `time_R = 1 + cells_w("a") + cells_w("z") = 3`.
- `w = w_{ρ̂}` is the least `w` with `2 + |ρ|_bits + T_R^{(w)} ≤ 2^w`. Since `|ρ|_bits ≈ 8L`, `w ≈ log₂(8L) + O(1)`.
- So `work_H / (time_R + 1) ≥ 2L / (log₂(8L) + O(1))`, which exceeds every `c` for large `L`.

**Lean evaluation [Exp]** (scratch file importing `Quintessence.C45Cost.KMap`; repository unchanged):

```lean
def ρOv (L : Nat) : SRun := [putS [97] (List.replicate L 120), putS [97] [122]]
#eval [10,100,1000,4000].map fun L => (L, (coopRecords RHash KMapT 1 (ρOv L)).map (fun e => (e.h.work, e.r.time)))
-- [(10, [(54,11),(47,3)]), (100, [(246,75),(111,3)]), (1000, [(1743,574),(610,3)]), (4000, [(6030,2003),(2039,3)])]
#eval [10,100,1000].map fun L => (L, gradeCoop RHash KMapT 1 12 (fun _ => 1) (ρOv L))
-- [(10,true),(100,false),(1000,false)]
```

So the run F-016 used (`c = 12`) already fails at L = 100. `kmap_grade_ρ1` passes only because every value in `ρ₁` is at most 4 bytes. F-016's [IA] closed form "`work_H(put) = O(1 + cells(k) + cells(v))`" leaves out the `Δ⁻` term.

**Same defect elsewhere.**
- The coop half of MC-T22(b) ("`K_junk`: grade 1 holds for χ = coop") has the same overwrite path through `code_putJ`'s `Dl`.
- G4's "map `put` at grade 1" is [IA+Exp] against a different reference and is not affected formally.

**Minimal repair ([Fix] 34).** `R_hash`'s `put(k, v)`: `time := 1 + cells_w(k) + cells_w(v) + [Map(k, ·) present]·cells_w(v_old)`, with `wlive` unchanged. This matches `remove`, which already charges `v_old`.
- Realisability is kept: a realising program may read `v_old` before freeing it (padding).
- Record honestly in L-48 that FS-12's full-tuple indexing ([Fix] 10) makes the host pay for overwritten values, which a real table frees in O(1).
- **Rejected alternative:** restating MC-T22(a) with μ = am. That repairs χ = coop only. Under χ = nc a non-honest `put(k, V_L)` is uncharged on the host side, and the next honest overwrite still pays `cells(V_L)`.

### 2.2 T2: index-level D2 is not proved for admissible (`CorrectEq`) backends [CEx-hand, adequacy]

FS-16.4 says "the backend is **admissible** iff … `CorrectEq fm M`" and "A serial implementation over an admissible backend satisfies D1 to D7 … The evidence is … MC-T26(h), `serial_D2`". But `serial_D2 (hC : Correct fm M) …` (`C45/Persist.lean:291`) needs the **list-level** `Correct`. No `_eq` version exists; `grep` finds only `persist_safe_eq`, `persist_no_reABA_eq` and `persist_crash_event_eq`.

The obstruction is concrete. `Trace.crash` extends the ghost sequence iff `r = T.apply t s` (list equality). For a canonicalising backend, `recover` returns `r ≈ apply t s` with `r ≠ apply t s` as lists. `Trace` then records the resumption at index `n` while the store is at `σ_{n+1}`. After a release of `ok` at `ackAt ≤ k`, this breaks `a ≤ |hist| − 1` (`a = n+1`, `|hist| − 1 = n`). So the model itself needs `≈`, not just the proof.

**Edit (either):**
- (a) Prove `serial_D2_eq`: `Trace` with the branch `StEq r (T.apply t s)` and `CorrectEq` (route: `crash_eventE`, `tsys5_respects`).
- (b) Narrow FS-16.4's evidence sentence, and rows C-16.1-DUR, C-16.3-D2 and C-16.3-D3, to list-`Correct` backends, and add a line to L-64.

### 2.3 T3: D4's closing sentence and D7's resource exception [CEx-hand]

**Text.**
- D7: whether to fault "never depends on the content of a state that is not durable, **except through the resources consumed in evaluating against it**".
- D4: "Every other response is released only once every state it reveals is durable … **With (R1) and (R2), every piece of information a client holds about the store therefore comes from durable states.**"
- D7: a fault "carries no state", so it reveals no state, and D4 never delays it.

**Instance (a serial implementation conforming to FS-16.4).**
1. Commit `κ_{n+1}` = `put(k, v)` with `|v|` large is in flight. Its post-state `σ_{n+1}` has been computed but is not durable (`k < ackAt`).
2. A client submits an observer query whose E₀ cost is at least `|D|⁶`, with `D ⊇` values of `Map` (the `K_slowfail` construction, §3.6).
3. The implementation evaluates it speculatively against `σ_{n+1}`. Nothing in FS-16.4 forbids *evaluation* before quiescence; only *release* is constrained. The evaluation exhausts memory iff `v` is large, and the implementation faults at once.
4. A crash before `ackAt` discards `σ_{n+1}` (D1).

The client has learned a fact about a state that never entered the committed sequence. Every clause of D1 to D7 is met. D4's sentence is false. L-60 already concedes this ("resource consumption while evaluating against a non-durable state may still carry information"), so the text contradicts itself.

**Edit:** delete D4's last sentence, or restrict it to "the content of every non-fault response". Or tighten D7 so that resource-exhaustion faults arise only from evaluation against durable states.

### 2.4 T4: the meta-commit deduplication pattern [CEx-hand]

MO9 `name(s, r)` is authorised iff `owner(r) = p`. FS-2.4 makes `owner(r) = p` false when `r` is not registered.

- **Instance.** A grantor `a` wants exactly-once `grant(b, {h}, state, 1, 0, true)` and submits `[grant(b, {h}, state, 1, 0, true), name("req7", #(1, 1))]`. `#(1, 1)` is the grant Ident `g`, `REL[g]` is undefined, so op 2 fails and the commit returns `unauthorized(2)` on every attempt.
- Without the pattern, a retry after a lost acknowledgement creates a second grant. That doubles `b`'s guard capacity over `H` (Inv-GPG allows one guard per grant), which changes FS-10.2(6)'s exposure sum.
- Batches that mint nothing (`revoke`, `seal`, `removeGuard`, `unname`) have no `#(i, 1)` at all.

**Edit (FS-16.3, L-52, §1.6):** "for meta-commits, include an MO1 that registers a marker head at operation `i`, and end the batch with `name(s_req, #(i, 1))`. A retry then fails MO9. The client recovers the marker head from `NAME(p, s_req, ·)` and finds the batch's other effects by reading the meta facts."

### 2.5 FA-7, repair from an older copy, and the rejected up-to-veto repair

- **T5 [IA].** §1.5 permits repair "only from a copy denoting the same `σ_j` with `j ≥ a`". After a crash, the implementation has lost `a` (FA-4: volatile state is lost).
  - **Instance:** the newest root, for `σ_n`, fails verification (FA-6 detected), and an older root for `σ_{n−1}` verifies. `a = n` iff a response revealing `σ_n` was released before the crash, which the implementation cannot now determine.
  - The implementable rule is "fault unless the copy denotes the newest durable state, or a persisted release high-water mark shows `j ≥ a`". **Edit** §1.5 accordingly.
- **FA-7 necessity vectors.** `rollback_loses_ack` and `background_loses_ack` are correct but nearly definitional: `M.recover d₀ = some genesis` is a *hypothesis*, and the content is `¬ Steps σK genesis`. They show that the events are harmful, not that the assumption is minimal. Accepted as CHECK.
- **X7: the rejected up-to-veto repair, attacked.** I tried to construct a granted guard over `V_K` at `σ₀(A)`, or at a state reached by honest invocations alone.
  - A grant `g` whose `H` meets `V_K` must be issued by `p_K`, since MO7 requires the grantor to own every `h ∈ H`.
  - Its guard must be installed by the grantee `b`: MO5's "under grant" branch needs `GRANT[g] = GRANT(g, a, p, …)` with `p` the installer.
  - MO7 forces `b ≠ p_K`.
  - The script contains only `p_K`'s commits.
  - Γ cannot already hold such a grant or guard: `V_K` is minted by the script, `GRANT` facts are immutable (so `H` cannot grow), and a guard under `g` needs `GRANT[g]` to exist when it is installed.
  - Invocations change no meta fact.
  - Lean's `Tmpl.vetoByGrant` (Framework.lean:441) requires `g ≠ SELF` and a `GRANT(g, …)` fact with `H ∩ V_K ≠ ∅`. That is no weaker.
  - **I could not build such a guard. The argument of X7 stands [IA]**, and with it the MC-T10c-gen route for ν = up-to-veto, for τ = frozen.

### 2.6 FS-12 after the `w_ρ` repair

- **Well-definedness.** `wRep_spec` (hypothesis `Antitone R`), `RHash_antitone`, `wRhoSpec_unique`, `wrho_undefined` and `wRep_ρBad` were checked; each statement matches its row. MC-T16 and MC-T22 are now well-defined on every run.
- **T8 [IA].**
  - `ram_to_refmodel` ("every RAM program in `𝓡(S)` determines an annotated reference") is false under [Fix] 39. **Instance:** `R_slow` is `R_hash` plus `w` no-op word operations per step. Its `T^{(w)}` grows with `w`, yet it is in `𝓡(S_KV)`, because for large `w` the bound `2 + bits + T ≤ 2^w` holds.
  - Least-`w` needs only a non-empty good set, which membership in `𝓡(S)` already guarantees. So L-67 ("defined only for references that are non-increasing in `w`") misstates the restriction.
  - "R implements S" does not say at which word sizes. Since `w_ρ` is read off `T_R^{(w)}` for every `w`, it must mean "at every `w ≥ 1`".
  - **Edit:** require antitonicity of *annotated references only*. Restate the obligation as "every `R ∈ 𝓡(S)` used in a claim is, up to constant factors, an antitone annotated reference". Quantify "implements" over `w`.
  - This is harmless for the current theorems: the negative ones are against `R_hash` itself, and a slower `R` only weakens positive claims.
- **T9 [IA].** FS-12.5 counts "every word of blocks live at `t̂` but not at `t̂−1`". So a step that allocates a `Θ(m)`-word table has `wlive = Θ(m)`, however incrementally entries are then migrated.
  - With only `O(1)`-word blocks, the allocator chooses addresses and one root register survives each boundary. R is then a bounded-fan-out pointer structure, and a lookup needs `Ω(log m)` steps.
  - So **no deterministic table** realises `R_hash`'s per-step `wlive` and `time` within constants.
  - A randomised one does: allocate the `2m` table at a uniformly random step in `[m, 1.5m)`, giving expected new words per step at most `2m / 0.5m = 4`, and migrate `O(1)` entries per step.
  - **Edit X17 / L-48:** replace "incremental (de-amortised) resizing [Known]" with this randomised-allocation obligation, [IA].
- **MC-T16, MC-T22(b), (c)** stay well-posed after the repair. The one-key adversary of X10 is correct: `|ρ|_bits` excludes witnesses, so `w` grows like `log s` while `|Junk|` grows like `2^s`. **MC-T22(a) is false (T1).**

### 2.7 The narrowings: are the headlines overstated?

- **MC-T28.** (a) and (b) are narrowed in FS-16.2, FS-16.7(3), FS-10.2(8) and L-65/L-68. `fail_label_choice_indep` has exactly the hypothesis `Gen ⊆ alloc`. Not overstated.
- **Th-G (G1b).** C-4.6 names `Lit(K)` and the equivariance of `in`/`in_q`. It omits:
  - `hΓ : State.ren π Γ = Γ` (T7), which is implied only when every Ident of Γ is in `Alloc(Γ) ∪ Gen`. **Instance:** Γ = `({REL(50, p, owner, [Int])}, Gen)` and π = (50 51). π fixes `Alloc(Γ) ∪ Gen`, yet `π·Γ ≠ Γ`, so `thG_obs` does not apply.
  - the dependence on `accH_acc` (T6).

  The README says "proved with **one** added hypothesis". The Lean statement has three (`KFix`, `hin`, `ObsResp` in the clean form), plus `hΓ` and τ = frozen. That is a mild overstatement. **Edit:** "with explicit hypotheses, τ = frozen only".
- **MC-T10c.** Narrowed explicitly in FS-15 G1b′ and X6. But §4.2's "The robust separator is proved … (T2c, T10b, T10c)" is false as a present-tense claim: B-T2c-meta and B-T2c-reach are OPEN, and T10b/T10c are on Model-C4.4 pending `port_acc2` and `accH_acc`. **Edit:** "will be proved by".
- **"Accommodation layer three-quarters proved" (§0.0) and the README's "table and graph are accommodated".** `acc_tb` and `acc_gr` are proved on Model-C4.4, but B-T20 and B-T23 read NO and need a port. The wording should carry "on Model-C4.4, side-condition vectors pending".

---

## 3. The §0.0 convergence count (task 3) — T11

**What reconciles.** Script and manual check against the scoreboards:
- R5's Blocking items are P1 to P9, which is 2 (P8, P9) + 7.
- F-008's MC-T2b(a) refutation is R5 P7.
- F-009 gives MC-T8′(g)(ii); F-011 gives K1.
- R6's Blocking items are S1 to S5, which is 2 + 3.
- F-016 D1 and F-014's MC-T28(a) observer clause give 2.

So the table counts **reviewer-severity Blocking** items.

**What does not reconcile.** §0.0 defines a counted defect as text "shown false, ill-defined, or unable to discharge a blocking theorem". By that definition:
- **C-4.4** also has R6 S11 (the subject of a blocking target is ill-posed), S8(ii) (§1.4's "repair from a verifying copy does not change the committed state" is false) and S13 (FS-16.8 false). That makes **at least 6** non-core items, not 3.
- **C-4.2** also has R5 P12 and P14 (`R_hash` "gives bounds only, so `T_R` and `w_ρ` are undefined"). That makes **at least 9**.
- **C-4.5**, after R7, adds at least T1 (a false blocking target), T3 (a false sentence) and T4 (a false remedy). That makes **at least 5**. The core count stays at **0**: R7 found no core defect.

**Verdict on honesty.**
- The direction of every assessment survives: core falling to 0; non-core not falling; defects moving outward into FS-12 and FS-16.
- The numbers are reported under a definition other than the one stated.
- **Edit:** say "counts items the source rated Blocking", or recount under the stated definition.
- C-4.5's "2" was rightly flagged as a lower bound. R7 more than doubles it, and confirms that "the cost layer is still the main source of spec risk".

---

## 4. Faithfulness table sign-off (task 4)

### 4.1 Token counts [Script]

A parser over §4.0 (cells split on unescaped `|`) found:
- **Part A:** 268 rows, each with 6 cells and exactly one status token, in the status column only. MATCH 155; MATCH-PENDING-LEMMA 29; CHANGE 5; ENC-DONE 9; ENC-OPEN 9; PARTIAL 10; PART-B 13; NOT-MODELLED 13; ABSENT 22; ABSENT-SHOULD 3.
- **Part B:** 88 rows. YES 46; YES+ 8; CHECK 10; RECHECK 0; NO 4; OPEN 13; OPEN-SHOULD 7.
- The `grep -c '| TOKEN |'` method gives the same numbers. Claimed signable (180 + 13 PART-B; 64) and not signable (75; 17) reconcile arithmetically. There are no duplicate row ids.
- Every NOT-MODELLED Note begins `reason: X` with X in the allowed set.

**So the counting is mechanical. The token assignment is not:**
- **43 MATCH rows and 1 ENC-DONE row** name spec/cases/vec lemmas that exist nowhere in the tracked Lean tree. I checked by declaration scan plus `grep -r` for a sample.
  - Rows: C-1.2-SORTS, C-1.3-LT, -ARITH, -LEN, C-1.4-CELLS, -TUPLE, -ARGS, -W, -FX, C-2.1-FACT, C-3-FACTS, C-4.1-REFS, -PARAMS, -CTX-C, C-4.2-ATOMS, -FORMS, -QUERY, -WF, C-4.3-WIT, -UARG, -UVAR, -SERR, -SORTED, -OUTD, C-4.5-STATEC, C-5.1-CODE, C-6-MINTS, -H1, -H2, -NOOTHER, -MO7, C-7-2, -3, -4, -5, -7, -9, C-11.1-SPH, C-12.7-TCR, C-13-SIG, C-14-A2, C-14-T2, C-16.2-RESP, C-16.4-BACKEND.
  - Examples: `ltV_int`, `cellsV_int`, `H1_iff`, `firstFail_spec`, `fuel_spec`, `respOf_fail`, `respOfI_ok`, `costE_TC_step1`, `A2_def`, `correct_fields`.
  - Most carry the Note "C-4.4 status: matches": C-4.4's *prose* status was translated to MATCH without checking that the row's checks exist. By §4.0.1 each is **MATCH-PENDING-LEMMA**.
- **C-14-KR, C-14-A0, A3, A4, A5 and T1** read MATCH with a check cell of bare "spec"/"spec each", which names no lemma and gives no statement. I compared the Lean `A2`, `A3`, `A4` and `vetoByGrant` with FS-14 by hand, and they match. But MATCH requires named, existing checks.
- **C-14-STRICT** reads MATCH "as C-14-ACC", but C-14-ACC is ENC-OPEN.
- **`audit_c45.sh` does not exist.** `scripts/` holds only `audit_c43.sh`, which has `no-ident-order`, `defining-readers`, `no-alloc-in-logic` and `adm-only`. `resp-no-alloc` (7 citations) is a manual inspection. C-6-RESULT and C-16.2-RESP read MATCH on it.

**Corrected signable part A today:** at most `180 − 44 − 7 − 3` (T2: C-16.1-DUR, C-16.3-D2, C-16.3-D3) **≈ 126**, not 180.

### 4.2 Lean names cited as proved [Script + reading]

- **All 152 backticked names in part-B YES/YES+/CHECK rows** exist as declarations in *tracked* files. None depends on the uncommitted `TR*` or `C45/Acc/` files. Every name with a namespace prefix (`C45.`, `ThG.`, `Acc2.`, `AccGR.`, `Persist.`) lives in the matching directory.
- **Statements read and compared with the row (34):**
  - persistence: `sysReach_cases`, `serial_D2`, `Trace`, `persist_crash_event`, `persist_crash_event_eq`, `persist_safe`, `correct_correctEq`, `CorrectE`, `rollback_loses_ack`, `background_loses_ack`, `r6_trace_excluded`;
  - responses and core: `fail_label_choice_indep`, `resp_idents_alloc`, `resp_idents_alloc_meta`, `observer_const_not_alloc`, `install_label_indices`, `state_alloc_realises`, `sovereignty` (C45), `meta_setextR`, `no_store_wide_brick`, `frozen_noninterference`, `exposure_bound`, `accR_frozen_iff`;
  - accommodation and genericity: `acc_kv_kmap5`, `acc_tb`, `acc_tb_hist`, `acc_gr`, `gr_absent`, `thG_obs`, `thG_obs_clean`, `thG_op_ok`, `not_acc_cl`, `not_acc_cl_lt`, `kreach_conj`, `metaCommitR_ren`;
  - cost: `wRep_spec`, `RHash_antitone`, `wRhoSpec_unique`, `wrho_undefined`, `wRep_ρBad`, `kmap_grade_ρ1`, `kmap_work_ρ1`, `slow_cost_N1`, `junk_cost_grows`.
- Every one matches its row, **except** `thG_obs` (extra `hΓ`, T7) and the citation of `serial_D2` for `CorrectEq` backends (T2).

### 4.3 Per-row verdicts (inadequate or flagged rows only; every row not listed is accepted as a criterion)

| Row | Verdict | Required change |
|---|---|---|
| The 44 rows of §4.1 | **Inadequate token** | MATCH → MATCH-PENDING-LEMMA (C-16.4-BACKEND: ENC-DONE → ENC-OPEN until `correct_fields` exists) |
| C-14-KR, -A0, -A3, -A4, -A5, -T1 | **Inadequate token** | Name the spec lemmas (`A3_def` …), or mark MATCH-PENDING-LEMMA |
| C-14-STRICT | **Inconsistent** | ENC-OPEN, as C-14-ACC |
| C-6-RESULT, C-16.2-RESP | **Inadequate** | `resp-no-alloc` is not a script. Add it to a real `audit_c45.sh`, or state "manual inspection" and use MATCH-PENDING-LEMMA |
| **C-16.4-SERIAL** | **Accepted for `SysReach`, with exception** | `sysReach_cases` is the inversion of `SysReach`'s four constructors, proved by `cases`, so it fails to compile if a constructor is added. It states exactly the `sysreach-ctors` audit pattern: `M.prog` of an admissible `t`; crash or idle crash with `prog ∈ {[], M.prog …}` followed by `M.repair`. **But** the release bullets and MC-T26(h) live in `Trace` (five constructors), which has no cases lemma and no lemma `Trace … → SysReach …`. Add `trace_cases` or `trace_sysReach` |
| **C-12.1-RAM** | ENC-OPEN is correct; **the [IA] obligation `ram_to_refmodel` is rejected as worded** | Restate as in §2.6 (T8) |
| C-16.1-DUR, C-16.3-D2, C-16.3-D3 | **Inadequate** (T2) | ENC-OPEN, with obligation `serial_D2_eq`, or narrow to list-`Correct` backends |
| C-16.3-D4 | Accepted (ENC-OPEN) | The clause text must be fixed first (T3) |
| C-14-A3 | Accepted as a definition | The X7 note is correct (§2.5). Make it MATCH-PENDING-LEMMA (unnamed spec) |
| C-0-ALLOC-HIST, C-14-ACC | Accepted (ENC-OPEN) | Add `accH_acc` to the obligation, and say that MC-T10b, MC-T10c and MC-T11 need it (T6) |
| S-RHASH | Accepted (ENC-OPEN) | Obligation text per T9; [Fix] 34 per T1 |

| Part-B row | Verdict |
|---|---|
| **B-T10b** | **NO.** Extra hypothesis `hΓ : State.ren π Γ = Γ` is absent from §4.1. Either restate MC-T10b with "π·Γ = Γ" (or Γ reachable plus a lemma), or prove the lemma. Re-check rule (3) is misapplied: `metaCommitR_ren` renames `install` payloads (`MRes.ren`: `.install C ↦ .install (C.map π)`), so `port_acc2` must restate it for index payloads |
| **B-T10c** | YES+ accepted *for the §4 statement on Lean `Acc`*. The note's "a fortiori for `AccH`" is **unproved** (`accH_acc` is open, T6). Strike it or prove `accH_acc` |
| B-T26h | YES accepted, for `Correct` backends only (T2) |
| B-T26f, B-T26g, B-T28a, B-T28b, B-T7, B-ALLOC-core | Accepted (statements read) |
| B-T28c | CHECK accepted for the vectors; the audit is manual |
| B-FA7, B-S4 | CHECK accepted (near-definitional; §2.5) |
| B-T22 | OPEN is correct, but **MC-T22(a) and the coop half of (b) must be restated or [Fix] 34 amended before any proof** (T1) |
| B-T2c-meta | OPEN, but under-reported (T12): `metaCommitR_ren` is an *equality* of `MRes`, so it covers failure results. Only the Model-C4.5 port is left |
| B-T12, B-T20, B-T23, B-T11 | Agree with NO |

### 4.4 Sign-off

**Not signed.**
- The table declares itself unsignable (B-T24, B-T16, B-T22, MC-T28(a) observer, the PARTIAL and ABSENT FS-12 rows).
- In addition, the MATCH token is misapplied on 44 + 7 rows, B-T10b is a NO, and the FS-16 D2/D3 rows overclaim for `CorrectEq` backends.

I will sign once:
1. the §4.1 re-tokenisation is done;
2. `audit_c45.sh` exists with the patterns cited;
3. the T1, T2 and T7 edits are made;
4. the self-declared open rows reach a signable token.

---

## 5. Verdict

**Freezable after the listed minimal edits, given the Lean obligations.** Every defect is a local edit to a [Fix], a sentence, a target statement or a status token. None needs a change of architecture or of the core, and R7 found no core defect.

**The edits:**
1. **[Fix] 34 / §3.6 (T1):** `R_hash`'s `put` charges `cells_w(v_old)` when overwriting. Record in L-48 that FS-12's full-tuple indexing makes overwrites cost the old value.
2. **FS-16.4, rows C-16.1-DUR, C-16.3-D2, C-16.3-D3 (T2):** prove `serial_D2_eq` on a `≈`-branching `Trace`, or narrow to list-`Correct` backends.
3. **FS-16.3 D4 / D7 (T3):** delete or restrict D4's closing sentence, or make resource-exhaustion faults depend only on durable evaluation.
4. **FS-16.3, L-52, §1.6 (T4):** the meta-commit dedup batch must register and name a marker head.
5. **§1.5 (T5):** older-copy repair only with a persisted release mark; otherwise fault.
6. **§1.2, X26, B-T10c, C-14-ACC (T6):** list `accH_acc` as an open obligation needed by MC-T10b, MC-T10c and MC-T11.
7. **§4.1 MC-T10b, B-T10b, rule (3) (T7):** add `π·Γ = Γ` (or Γ reachable); mark B-T10b NO until it matches; restate `metaCommitR_ren` for index payloads under `port_acc2`.
8. **FS-12.1, [Fix] 39, L-67, X17, L-48 (T8, T9):** restate both [IA] obligations.
9. **§4.0 (T10):** re-tokenise the 44 + 7 rows; create `audit_c45.sh`; fix C-14-STRICT.
10. **§0.0, §4.2, README (T11, §2.7):** say what the count counts; "the separator will be proved"; Th-G's hypotheses in full.

**Table sign-off verdict: not signed** (§4.4).

---

## 6. Claim index

| Claim | Label |
|---|---|
| T1 instance and repair | CEx-hand; the numbers are [Exp] (scratch `#eval` on `coopRecords`, `gradeCoop`) |
| T2 (`serial_D2` hypothesis `Correct`; `Trace`'s list-equality branch) | Lean reading + CEx-hand |
| T3, T4, T7 (`hΓ` instance) | CEx-hand |
| T5, T6, T8, T9, §2.5 (X7 upheld) | IA (T6 Lean gap: `git grep` finds no `AccH → Acc` theorem) |
| T10 counts and missing lemmas; §4.2 name existence | Script (declaration scan of tracked `formal/lean`; `grep -c '| TOKEN |'`) |
| T11 recount | Script + IA against R5/R6 scoreboards and F-008/F-009/F-011 |
| T12 | Lean reading (`metaCommitR_ren`, `MRes.ren`) |
