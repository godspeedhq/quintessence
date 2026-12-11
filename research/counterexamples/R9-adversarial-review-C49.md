# R9: adversarial review of candidate C-4.9

Reviewer: R9 (adversarial; aim: invalidate C-4.9; no stake in it). The status block names R9 as the only table signer.
Scope: `foundations/candidates/C-4.9.md` (2298 lines; §0, §1, FS-0, FS-4.3, FS-6, FS-11 to FS-16, §4 and Appendix A read in full, the rest by targeted search), R8, F-022 (`fdad923`, now tracked), `scripts/check_table.py`, `validation/PROTOCOL.md` Stage C, and the tracked Lean tree. Not read: the sealed repository. Untracked files under `formal/lean/Quintessence/C410/` were not used as evidence. Nothing was edited except this report, and nothing was committed.

Tags:
- **[CEx-hand]**: an explicit instance checked by hand.
- **[Lean reading]**: a Lean statement read and compared with its clause.
- **[Script]**: a mechanical check that I ran.
- **[Text]**: an argument from the candidate's own text.
- **[IA]**: my informal argument.

Severity:
- **Major**: blocks freezing.
- **Minor**: needs a local edit before freezing.
- **Note**: no edit is required.

---

## 0. Mechanical baseline [Script]

| Check | Result |
|---|---|
| `python scripts/check_table.py foundations/candidates/C-4.9.md --verbose` | `checked 266 claiming rows; 0 fail (0 vacuous); 0 ambiguous citations`, exit 0. This still holds now that `C49/` is tracked (it was untracked when C-4.9 was written) |
| Same checker on C-4.8 | `274 claiming rows; 23 fail (3 vacuous); 352 ambiguous`. Agrees with C-4.9 §4.0 |
| Part A token recount (`grep -c '\| TOKEN \|'`, lines 1717–1991) | MATCH 167, MPL 14, CHANGE 0, ENC-DONE 18, ENC-OPEN 10, PARTIAL 15, PART-B 13, NOT-MODELLED 13, ABSENT 17, ABSENT-SHOULD 3; 270 rows. **Agrees** |
| Part B token recount | YES 59, YES+ 12, CHECK 10, RECHECK 0, NO 2, OPEN 7, OPEN-SHOULD 7; 97 rows. **Agrees** |
| Signable arithmetic | 201 = MATCH + ENC-DONE + NOT-MODELLED + ABSENT-SHOULD, and 201 + 13 PART-B + 56 = 270. Part B: 59 + 12 + 10 = 81. **Agrees** |
| Claiming rows: 167 + 18 + 59 + 12 + 10 = 266 | Agrees with the checker |
| `[by-def]` rows by scan | exactly the 8 rows of Appendix A, each tagged in a cell before Status |

---

## 1. Scoreboard

| Id | Finding | Class | Severity | Counts (§0.0 rule) |
|---|---|---|---|---|
| V-1 | C-14-TMPL and C-11.2-REP are MATCH `[by-def]`, but Lean `C43.P2.Tmpl` does not encode FS-11.1/FS-14's "installation script by `p_K`": each `SCommit` carries its own principal, independent of `Tmpl.pK`. F-022's `Cex.foreign_script_guard` shows the gap is load-bearing. C-14-ACC (ENC-DONE) does not record that Lean's `∃K` ranges over this larger class | Lean reading | **Minor** (rows) | part of V-4 |
| V-2 | §0.2 item 5 and re-check rule (4) say the completed list covers "every result that M8-1 reaches". It does not. MC-T22(a-coop) and (c) are missing: the cost model's `coopStep` calls `invoke L0`, but the list puts them under M8-3 and M8-4 only. Also missing: MC-T8′(e) and MC-T21(b) (concrete meta-commits whose installation check evaluates a constraint) and MC-T10b′(i) (`thG_op_ok5`, cited as [MC] in G1b) | Text + Lean reading | **Minor** | **1 non-core defect** (shown false; U-12 relocated) |
| V-3 | B-T11-utv's Note calls "every script commit is by `p_K`" "a new template side condition". It is already in FS-11.1 and FS-14 (text). The model omits it | Text | Note | — |
| V-4 | The table still claims checks it lacks, in a form the checker cannot see. (a) C-2.7-GEN cites `genesis_spec : genesis = ⟨[], genesisIds⟩`, but `genesis_spec` states `genesisIds = [...] ∧ genesisIds.Nodup`. (b) §1.1 says `guardUnder` and the other names "no longer" carry **new**, yet six MATCH rows still mark declared names **new**: C-0-ADM, C-2.2-TYPE, C-6-PH, C-6-MO5 (`guardUnder`), C-11.1-INST, S-FA. (c) C-11.1-INST's "**new** `instantiate (Γ) (sc : Script) (A : Allocator) : Option (Theta × State)`" has the wrong signature: the real one is `instantiate (mr) (Γ) (K : Tmpl S) (A)`, and `Script` and `State` are not the types used. (d) The C-0-ADM-META qualification `C44.Cex.q1_blocked_repaired` breaks C-4.9's own rule: its Note names Model-C4.5, and `C45.Cex.q1_blocked_repaired` exists. Plus V-1 | Script + Lean reading | **Minor** | **1 non-core defect** (T10 kind, one per round) |
| V-5 | The checker can still be gamed (§5): statements in backticks are skipped wholesale, namespaces count as declarations, a qualified citation of a superseded model is never flagged, and a **new** on a claiming row is not rejected | Script | Minor (process) | — |
| V-6 | F-022 `Cex.l0c_admission_differs`: §0.0 assessment 1, "the core model needs one evaluator fix", and L-71 ("core theorems about all formulas") understate the gap. The corrected machine admits differently on a reachable state, so every [MC] result about `Step`, `Reachable`, K-reachability or accommodation is about a different admission relation from FS⁹'s. **Not a core text change** (§3.1) | Lean reading | Note (overstatement; new information) | overstatement 1 |
| V-7 | D7's index design. The committed sequence reuses indices after a resumption at `j < n` (D1), so a stale durable copy from a discarded epoch can carry an index `≥ a` without being `σ_j` of the committed sequence. The index is evidence for `j ≥ a` only once the copy is known to be in the current sequence (D1); an epoch-qualified index is needed | CEx-hand | Note | — |
| V-8 | F-022's hand remark that "Γ reachable" is necessary for `utv_sigma0_no_granted_guard` looks false under FS-0's live exclusion (§3.2). F-022's edit (2), narrowing MC-T11 and G1a to reachable Γ, is not justified by it | IA | Note (for C-4.10) | — |
| V-9 | C-12.5 `[by-def]`: `StepCharge` encodes FS-12.1's reference-supplied per-step values, not FS-12.5's block-level definitions of `wlive_R` and `space_R` | Lean reading | Minor (row) | part of V-4 |

**No core-semantics defect was found.** Core: 0. Non-core: ≥ 2 (V-2, V-4). Overstatements: 1 (V-6).

---

## 2. R8's attacks re-run

| R8 item | Status in C-4.9 | Evidence |
|---|---|---|
| E1 / U-1 (D4 sentence) | **Closed** | D4, FS-0, L-11 and L-60 now exempt allocator choices. The exemption is exactly tight [IA from MC]. MC-T2b(a) (`mintRenaming`, `mintRenamingR5`) gives `result(κ, σ, Z′) ≡ ζ·result(κ, σ, Z)`, and an admissible choice avoids `live(F) ∪ lits(κ)`, so no in-core comparison can test a minted Ident against anything. Every non-Ident part of a response is therefore choice-independent, and the only channel is the Ident values themselves. (The Idents may also reappear in failure labels `sealed(H)`, `dead(I)`, `veto(B, V)`. The sentence's "possibly in later observer answers" is illustrative, and the exemption, "the Idents a commit mints", covers these labels too) |
| E2 / U-2 (`m = 0` driver) | **Closed** (text); Lean repaired by F-022 (`driver_zero_fails`, `driverCommit`, `skv_first_event_defined`) | See §4.2 |
| E3 / U-3 (binary IFP) | **Closed** | See §4.3 |
| E4 (table) | **Mostly closed; residue relocated** (V-1, V-4, V-9) | §6, §8 |
| E5 / U-10 (D7 mark) | **Closed**; Note V-7 | §4.4 |
| E6 / U-11 (`CoopT.WK`) | **Closed in text** (M8-3 lists it); Lean still open | — |
| U-4, U-5 (C-13-TOT) | Closed (PARTIAL; `closedA`; `failSame` dropped) | — |
| U-6 (C-13-OBS, C-13-OPS) | Closed (ENC-OPEN) | — |
| U-7 (B-T22a-coop) | Closed by token NO; **now provable at YES** (F-022, §3.3) | — |
| U-8 (B-T24) | Closed (YES, coupled to S-TR) | — |
| U-9 (checker gameable) | **Partly closed** (hardened); gaming routes remain (V-5) | §5 |
| U-12 (re-check rule (4)) | **Relocated** (V-2): the "completed" list still misses results | §4.5 |
| U-13 (G1b, every allocator) | **Closed** | §4.6 |
| U-14, U-15, U-16, U-17, U-18 | Closed. For U-16, I inspected `DepHyp0`/`DepHyp` against FS-9.2 (a)–(g) and they match field by field (§8), so C-9.2-HYP can be raised | — |
| U-19 (C-14-TMPL, C-13-INV) | C-13-INV closed (MPL). **C-14-TMPL reintroduced** for a different reason (V-1) | — |
| R7 T10 (MATCH without checks) | **Partly reintroduced** (V-4), at a much lower rate: about 10 rows against R8's 13, all wording-level, with no missing artefact behind any of them | — |

---

## 3. F-022's consequences for C-4.9

### 3.1 Does `Cex.l0c_admission_differs` make the TC adjudication a core change? **No** [Text + Lean reading]

- FS-4.3's TC clause, "a sequence `ā₀ = val(s̄), …, ā_k = val(t̄)` with `k ≥ 1`, every `āᵢ ∈ D_{s̄}`", is **word-for-word the same** in C-4.5 (l. 487), C-4.6 (l. 491), C-4.7 (l. 505), C-4.8 and C-4.9.
- "Every `āᵢ`" includes `ā₀`. C-4.8 added only explanatory sentences, and C-4.9 corrected one of them (E3).
- So no admission decision of the **text** changed in C-4.8 or C-4.9, and "no core clause changes" stands.

What `l0c_admission_differs` shows:
- At the reachable state `sV`, Model-C4.5 admits the self-guard `[TC_{x,y} y = y](len("ab"), 5) ∧ ¬∃x V(x)`, and the `L0C` machine (FS⁹) rejects it with `install([0])`.
- So **every model since Model-C4.3 has had a different admission relation from the text** on reachable states.
- This is a model divergence (counting rule: not a spec defect). Its consequence is wider than C-4.9 says (V-6). Every [MC] result about `Step`, `Reachable`, `KReachR` or `AccR` is evidence about Model-C4.5's admission, not FS⁹'s, until it is re-run over `L0C`. That covers MC-T1 to MC-T3, MC-T8′, MC-T9′, MC-T21 and the four accommodations, not only "theorems about all formulas".
- Re-check rule (4) and status condition (4) already require these re-runs, so the freeze conditions are correct. The **§0.0 prose and L-71 should say this**, and should not say "one evaluator fix": F-022 sizes the accommodation transfer at several thousand lines.

Spec-side note (F-022 §2): `Σ_S` and T2 evaluate specification sentences with the uncorrected `eval`. FS-13 says `Inv_S` are L₀ sentences, so FS-4.3 applies; the text is unambiguous. M8-1's re-check list should name A1(ii) and T2. `S_TR`'s `Inv_TR` is `safe`, so no current result changes.

### 3.2 Does `ScriptByOwner` need to become a template rule in the text? **No; it is already there.** The table must say the model lacks it.

- FS-11.1: "An installation script is a finite list `κ₁, …, κ_m` of commits **by one principal `p_K`**". FS-14 Template K: "an installation script **by `p_K`**".
- Lean `Tmpl` has `pK` and `script : List SCommit`, and `SCommit.mc p …` and `SCommit.inv p …` carry arbitrary principals [Lean reading]. So the Lean template class is a strict superset of FS-14's.
- Consequences:
  - **Negative results** (`not_acc_cl5`, `thnv_regFI`) are only stronger.
  - **Positive results** transfer to FS-14 only if the witness template satisfies `ScriptByOwner`. F-022 proves this for all four visible templates (`kmap_scriptByOwner`, `ktb_scriptByOwner`, `kgr_scriptByOwner`, `ktr_scriptByOwner`).
  - MC-T11 under ν = up-to-veto is proved on `AccRO` (`thnv_regFI_utv_owner`).
- **Edits:** table rows only (V-1, §8), and B-T11-utv's Note (V-3). No FS⁹ clause changes.

**Γ reachable (V-8) [IA].** F-022 says an unreachable Γ "may already carry a granted guard whose grant names an unallocated Ident that the allocator then mints for `V_K`". That cannot happen under FS-0, because an admissible choice avoids `live(F)`, and `GRANT` facts make every member of `H` live (FS-2.3; Lean `Fact.idents (.grant g _ _ H ..) = GRANT :: g :: H`). Suppose σ₀ holds `GUARD(c, q, g, κ)` and `GRANT(g, a, b, H, …)` with `h ∈ H ∩ V_K`:
- **Both facts in Γ.** `h` is live from Γ onward unless the grant is deleted, and MO8 deletes the guard with it. So `h` cannot be minted for `V_K`.
- **Grant from the script.** The script is by `p_K` (FS-11.1), so the grantor is `p_K` and the grantee is `b ≠ p_K` (MO7).
  - If the guard is from the script, its installer is `p_K`, but CONSENT makes the installer the grantee `b`, which differs from `p_K`. Contradiction.
  - If the guard is in Γ, `g` is live through it, so the script cannot mint `g`.

So the lemma should hold for **every** Γ under ScriptByOwner. Lean's use of `liveA` is a proof artefact: it argues at σ₀ instead of at mint time. C-4.10 should not narrow MC-T11 or G1a to reachable Γ on F-022's remark. It should keep unreachable Γ as [IA], or prove it.

### 3.3 Other F-022 results

| F-022 result | Effect on C-4.9 |
|---|---|
| `kmap_grade_coop_all`, `kmap_grade_coopS_all` | B-T22a-coop can rise from NO. I read the statement: for every `AdmAlloc A` there is a `Gd` choice with `instantiate mrun5 genesis KMap A = some (thK …, σ0 …)` and `gradeCoop` (and `gradeCoopS`) true at `c = 32` for every `c_w ≥ 1` and every `S_KV` run. The allocator's later choices: `coopStep` runs `invoke … zf0`, and `kmap_invoke_zf` shows put/remove are `zf`-independent. **Residue:** `workH`/`wbitsH` are evaluated at `zf0`, and their `zf`-independence is not a stated lemma (F-022 says so). History allocators are reached by `state_alloc_realises` [IA]. Token: **YES**, or YES+ (uniform `c`) once a lemma `workH_zf_indep` is stated |
| `lam_labels`, `acc_lam_corrected`, `*_labelTyped` | M8-3's λ half done. C-11.2-FORB can cite them |
| `gradeCoopS` | M8-4 done; C-12.9-WC can be ENC-DONE |
| `driver_zero_fails`, `driverCommit` | Confirms E2 in Lean. Correction: the general `m ≥ 1` admission is checked on instances only (`driver_pos_ok`, `m = 1, 2`), so C-12.12-DRV is not MATCH yet |
| `AccRL`, `accRL_L0_iff`, `reachC_*` | M8-1: the machine is parameterised and its generic invariants hold. The accommodation transfer is OPEN. Status condition (3) is therefore unmet, and C-4.9 correctly does not claim it is met |

---

## 4. Attacks on C-4.9's new text

### 4.1 D4 allocator exemption: **survives** (see §2, E1).
Instance tried. A guard or `Out` query that tests `z_1 = 999`: 999 is a literal in the code, hence in `live(F)`, so `z_1 ≠ 999` under every admissible choice and the result is choice-independent. A test `z_1 = z_2`: always false, because choices are pairwise distinct. No non-Ident content depends on the choice.

### 4.2 No driver commit at `m = 0`: **survives**.
- `S_KV` (`m = 0`): there is no driver commit, and F-016's `coopStates` is exactly that case (`skv_first_event_defined`).
- `m ≥ 1`: `register([[Bool]] × m, owner)` is MO1 with `k = m ≥ 1`.
- Note: `m` is defined from ρ̂, which is induced from the host run, which contains the driver commit. This circularity dates from C-4.5 and is not new. It is harmless if read as a consistency condition on a given host run.

### 4.3 Binary IFP sentence: **survives** [IA].
- The binary encoding adds no constant and no reference, so `D` is the same.
- Its stages lie in `D_{s̄} × D_{s̄}`, and `∃z̄` ranges over `D_{s̄}`, so every intermediate tuple and both ends are in `D_{s̄}` and free of `⊥`.
- The encoding is positive, so its inflationary fixpoint is the least one.
- Check on `D = {"ab", 5}`: the pair `(2, 5)` is not in `{5} × {5}`, so the atom is false, as in FS-4.3. The unary encoding gives true.

### 4.4 D7 release mark: **survives**; Note V-7.
Instance:
1. σ₀ … σ₅ are committed, with `a = 3` and `σ₅` durable.
2. A crash; the implementation resumes at σ₄ (allowed: `4 ≥ a`). σ₅ is discarded, but its durable copy, tagged index 5, stays on the device.
3. σ₅′ is committed and acknowledged, so `a = 5`.
4. A crash, and the newest copy is corrupt.
5. Repair finds the stale copy tagged 5 ≥ `a` and resumes at a state that is not σ₅′. That violates D1.

Both of D7's designs give evidence for `j ≥ a` only if the copy is known to belong to the current committed sequence. The sentence claims sufficiency only for "durable evidence that `j ≥ a`", and D1 is separate, so nothing in it is false. An implementer could still be misled. Suggest "an index qualified by recovery epoch".
- Reconciliation with the fifth bullet: a mark written for a quiescent release cannot be part of the `M.prog` of the commit whose state is released, because that program finished earlier. Only the index-in-commit design or the "empty commit" option works. The empty commit appends a set-equal state, which changes indices but no state, and is harmless. Acceptable.

### 4.5 Re-check rule (4), completed: **fails** (V-2) [Text + Lean reading]
The rule's criterion: "every theorem whose statement or proof reaches a formula evaluation through `invoke` …, a meta-commit's installation check, `Step` …".
- `C45Cost/KMap.lean:53` `coopStep` calls `invoke L0 σ K.p o …`, and `C45Cost/Defs.lean:199` likewise. So MC-T22(a-coop) and (c) reach `invoke`. The list names them only "after M8-3" and "after M8-4".
- MC-T8′(e) (`C45.Cex.q1_blocked_repaired`: an `installGuard` meta-commit) and MC-T21(b) (`C45.Cex.z4_blocked_R`) are concrete meta-commits through the installation check. They are not listed.
- MC-T10b′(i) (`thG_op_ok5`) goes through `invoke` and `KReach` and is cited as [MC] in G1b. It is not listed.

§0.2 item 5 ("lists every result that M8-1 reaches") is therefore false. **Edit:** add the four items, or say "including" instead of "every". Status condition (4) still subsumes all of them, so nothing about freezing changes.

### 4.6 G1b's "every allocator" through `state_alloc_realises` [IA]: **survives**.
- `thG_obs_H5` concludes for a state-based `A` with `KReachR mrun5 A`.
- Given a history allocator and a K-reachable σ, apply `state_alloc_realises` (`ChRun σ₀ l σf → ∃ A, AdmAlloc A ∧ runA A σ₀ (l.map fst) = some σf`) to the whole admitted run from Γ, script included. That gives one state-based `A` with the same mint lists, hence the same `θ`.
- A state-based allocator cannot realise a run only if the same (state, commit) recurs with different choices. Every admitted minting commit grows `Alloc`, so this cannot happen.
- The [IA] label is right.

---

## 5. Can `check_table.py` still be gamed? [Script] Yes

A scratch copy of C-4.9 with four fabricated rows appended (`…/scratchpad/game.md`). The script caught only Z-1. **Z-2, Z-3 and Z-4 pass**:

| Row | Fabrication | Caught? |
|---|---|---|
| Z-1 | MATCH citing only `totally_fake_def (x : Nat) : Nat` and `totally_fake_lemma x ↔ True` | yes (vacuous). But add one real name and it passes; see Z-4 |
| Z-2 | MATCH citing only `Quintessence.C49` (a namespace) | **no**: namespaces are indexed as declarations |
| Z-3 | YES citing `C3.removal_admitted` (Model-C3, superseded) | **no**: a dotted citation is never checked for ambiguity or model age |
| Z-4 | MATCH with "**new** `invented_name (a) := a`" plus one real name | **no** |

In C-4.9 itself, 87 backticked tokens on claiming rows are skipped because they contain spaces before ` : ` (statements and definitional forms). Undeclared identifiers inside them include `Script` (C-11.1-INST, V-4c). The systematic check of all 414 namespace-qualified citations found 0 dotted ambiguities. It found 7 rows where a newer model also declares the cited name:
- 6 are consistent with the row's Note (Model-C4.4 rows: C-0-ALLOC, C-2.8-TRANS, C-16.1-SEQ, C-16.5-FA3), or are different concepts that are rightly not substituted (`C43.tcFree` vs `C48.tcFree`, a "formula has no TC" predicate; `C43.Fact.idents` vs `C45.Resp.idents`).
- 1 breaks the rule (C-0-ADM-META, V-4d).

Indexer bug: `Quintessence.C49._root_.Quintessence.C43.P2.SCommit.prin` is indexed with a literal `_root_` segment. It is harmless today.

**Minimal hardening:**
- check the head identifier of every skipped token;
- do not index bare namespaces as declarations;
- reject a claiming row whose cells before Status contain `**new**`;
- warn when a qualified citation names a model older than one that also declares the name, unless the Note names that older model;
- cross-check the `[by-def]` set against Appendix A.

---

## 6. Faithfulness audit

### 6.1 Appendix A (every `[by-def]` row inspected) [Lean reading]

| Row | Inspected | Verdict |
|---|---|---|
| C-2.8-TRANS | `C43.Res` (`ok σ' Z outs`; `unknown`, `malformed`, `tooLarge`, `forged`, `fail`, `inadmissible`, `sealed`, `dead`, `veto`) and `C43.MRes` (`ok σ' M`, `unauthorized i`, `install C`, `inadmissible`): only `ok` carries a state | **Signed** |
| C-4.3-EVAL | `C43.eval (φ) (S) (P) : Bool := evalD D (numBound D φ) S P φ env0 ρ0`, with `env0 := fun _ => .bot`. A non-`partial` `def`, so it is total | **Signed** |
| C-11.2-REP | `Tmpl.script : List SCommit`: one script, but commits by any principal (V-1) | **Not signed as MATCH**; ENC-DONE once `ScriptByOwner` and `k*_scriptByOwner` are cited |
| C-12.0 | `C43.costU (u : Nat)`, `C43.cellsV (u : Nat)`. Lean also allows `u = 0`, a harmless superset | **Signed** |
| C-12.5 | `C45Cost.StepCharge {time, wlive, space, absSize}` encodes FS-12.1's reference-supplied values; FS-12.5's block-level definitions are not modelled (V-9) | **Signed with exception**: the row should say "enc: reference-supplied charges; FS-12.5's block definitions per reference [IA]" |
| C-13-ID | `C43.P2.Spec.ents : SSt → List Nat`; identity is membership in `ents` | **Signed** |
| C-13-PRIN | `C43.P2.Spec.prin : Op → Option Nat`, tied to a `.prin p` argument at `Framework.lean:436` | **Signed** |
| C-14-TMPL | `C43.P2.Tmpl`: the row's field list omits `pK`, `slots`, `inpQ`, `eta`, `entCol`. "Script by `p_K`" is not encoded (V-1). `lam`/`LamW : Res → Prop` read whole results (M8-3; now `TmplVL`). `lamDisjoint` matches FS-14's disjointness exactly | **Not signed as MATCH**; ENC-DONE citing `ScriptByOwner`, `k*_scriptByOwner`, `TmplVL`, `lam_labels`, `k*_labelTyped` |

### 6.2 Qualification heuristic (414 qualified citations, all checked mechanically; 25+ by hand)
By hand, each name resolves into the namespace the row means, and the statement fits the row:
- logic and cost: `C43.invoke`, `C43.costE`, `C43.evalD`, `C43.codeOK_iff`, `C43.Formula.progOK`, `C43.L0`, `C43.Logic.cvocab`, `C43.tcFree`, `C43.trig`, `C43.tooBig`, `C43.liveRd`, `C43.findOp`, `C43.storable`, `C43.ltV`, `C43.scope`, `C43.frame`;
- Model-C4.4 and Model-C4.5: `C44.step_iff`, `C44.Step`, `C44.step_good`, `C45.inv_state_holds`, `C45.Cex.s1_no_remint`, `C45.Cex.install_label_indices`;
- generic lemmas and checks: `C43.minted_once_invoke`, `C43.query_locality`, `C43.eval_generic`, `C43.set_extensionality`, `C43.Cex.tc_cost_check`;
- relations and persistence: `C43.P2.Acc`, `C43.P2.Spec.prin`, `C45.Persist.Cex.rollback_loses_ack`, `Persistence.SysReach`.

The one exception is C-0-ADM-META (V-4d). The two `q1_blocked_repaired` statements are identical except `metaCommitR` versus `metaCommitR5`, so the content is unaffected.

### 6.3 Statement sample: 40 part-A and 9 part-B rows outside R8's sample [Lean reading]
**Statement equals the clause:**
- C-0 to C-2: C-0-ADM (`admissible_iff`), C-1.1-GEN, C-1.1-META, C-1.2-BOT, C-1.3-EQ, C-2.2-TYPE, C-2.4-DER (`owns_unreg`), C-2.5-OBJ.
- FS-3 and C-4: C-3-FACTS, C-4.3-QSEM, C-4.3-UARG, C-4.3-UOUT, C-4.3-INVK, C-4.5-HOLDS.
- FS-6: C-6-PH (`metaCommitP_eq`), C-6-MO1 (Lean adds `fresh`, which is admissibility), C-6-MO3, C-6-MO4, C-6-MO5, C-6-MO6 (both branches exactly), C-6-MO8, C-6-MO9, C-6-MO10.
- FS-7 and FS-9: C-7-1, C-7-3, C-7-4, C-7-6 (`∈`-form, equivalent), C-7-8, C-7-10, C-9.2-DEF.
- FS-11, FS-12 and §3: C-11.1-INST (`instantiate_spec`), C-12.6-WIT, C-12.7-F, C-12.7-SENT, C-12.7-FREE (`C43.tcFree` is the [Fix] 29 free side), S-FA (`orb_fA`).
- Part B: B-T2b-b (`invoke_setext`), B-T6 (`outcome_dependence` on `DepHyp`), B-T7, B-T9a, B-T14b, B-T21a, B-T21c, B-T28a, B-T25.

**Paraphrased, not literal (Note):**
- C-4.2-REFS: Lean `scope L0 κ = κ.refs.map Ref.head`, with no `dedup`. The row hedges with "or `SetEq`".
- C-4.3-UZ: Lean states `mintLookup` by `find?`. The `↔` form needs `minted_once_invoke`, which the row cites.
- B-T25: `eval_total_illsorted` is a by-type lemma (`∃ b, eval … = b`), so it is vacuous. It is acceptable because totality holds by type (C-4.3-EVAL).

**Inadequate:** C-2.7-GEN (V-4a) and the **new** wording (V-4b, c). §8 gives the verdicts.

---

## 7. §0.0 count and C-4.9's prediction

- **C-4.8 row:** core 0, non-core ≥ 4 (U-1, U-2, U-3, and U-4 as one T10-kind defect), overstatements 2 (U-7, U-13). This is R8's count; **verified**. Attributing U-2 to C-4.8 follows the stated rule (earliest candidate in the attacking round's scope). Earlier rows are as R8 verified them.
- **This round (R9 on C-4.9):** core **0**; non-core **≥ 2** (V-2: re-check list claimed complete; V-4: table rows claiming checks they lack, counted once under the T10 precedent with V-1 and V-9 inside it); overstatements **1** (V-6).
- **C-4.9's prediction (1 to 3 non-core defects) holds.** Five consecutive rounds have found no core text defect.
- Both C-4.9 defects are in evidence and table text again, not in any FS⁹ requirement.

---

## 8. Per-row verdicts for inadequate or changed rows

| Row | Claimed | R9 verdict | Minimal fix |
|---|---|---|---|
| C-14-TMPL | MATCH `[by-def]` | **ENC-DONE** (not MATCH) | State the encoding: Lean `Tmpl` ⊋ FS-14 templates (script principals free; `lam` reads results). Obligations, now proved: `ScriptByOwner`, `k*_scriptByOwner`, `TmplVL`, `lam_labels`, `k*_labelTyped`. Correct the field list |
| C-11.2-REP | MATCH `[by-def]` | **ENC-DONE** | As C-14-TMPL, for "by `p_K`" |
| C-14-ACC | ENC-DONE | **Signed with exception** | Add: the `∃K` in `AccR` ranges over Lean `Tmpl`; positive results transfer via `k*_scriptByOwner`; MC-T11 utv on `AccRO` |
| C-12.5 | MATCH `[by-def]` | **Signed with exception** | Say the FS-12.5 block definitions are per reference [IA] |
| C-2.7-GEN | MATCH | **MATCH `[by-def]`** | `C43.genesis := ⟨[], genesisIds⟩` (`Core.lean:203`) holds by definition; drop the misattributed `genesis_spec` statement, tag the row and add it to Appendix A |
| C-11.1-INST | MATCH | MATCH after wording fix | Drop **new** and the wrong signature; cite `C43.P2.instantiate (mr) (Γ) (K) (A)` |
| C-0-ADM, C-2.2-TYPE, C-6-PH, C-6-MO5, S-FA | MATCH | MATCH (signed) | Drop the stale **new** (all names are declared) |
| C-0-ADM-META | MATCH | MATCH (signed) | Cite `C45.Cex.q1_blocked_repaired`, per the stated rule |
| C-9.2-HYP | MPL | **Can be raised to MATCH `[by-def]`** | R9 inspected `DepHyp0` (`ha1`/`ha2` (a), `hb` (b), `hc` (c), `hd` (d), `he` (e), `hf` (f)) and `DepHyp.hg` (g) against FS-9.2. All match; (g) is slightly stronger, which is harmless |
| C-12.12-DRV | PARTIAL | PARTIAL (unchanged) | Cite `driver_zero_fails`, `driverCommit`; the general `m ≥ 1` case is still unproved |
| B-T22a-coop | NO | **YES** on `kmap_grade_coop_all`/`kmap_grade_coopS_all` + `kmap_invoke_zf` | YES+ once the `zf`-independence of `workH`/`wbitsH` is stated |
| B-T11-utv | NO | NO for the §4 target as written (every Γ); YES on `AccRO` for reachable Γ (`thnv_regFI_utv_owner`) | Remove "new template side condition" (V-3). Do not narrow the target to reachable Γ on F-022's hand remark (V-8) |
| B-T25 | YES | YES (Note) | `eval_total_illsorted` is by type |

All other part-A MATCH, ENC-DONE and NOT-MODELLED rows and part-B YES, YES+ and CHECK rows are **signed**. That covers the 48 + 27 rows R8 checked, the rows sampled here, and the rest on the strength of the existence check plus the sample's clean rate. Self-declared non-signable rows are out of scope.

---

## 9. Verdict

**Freezable after listed minimal edits, given the listed Lean obligations.**

No core-semantics defect was found. `l0c_admission_differs` is a **model** divergence; the text's TC has been unchanged since C-4.5. The required edits are local:
1. **R9-E1 (V-2):** complete re-check rule (4) with MC-T22(a-coop) and (c) under M8-1, plus MC-T8′(e), MC-T21(b) and MC-T10b′(i), or drop "every" from §0.2 item 5.
2. **R9-E2 (V-1, V-3, V-4, V-9):** the row edits of §8.
3. **R9-E3 (V-6):** in §0.0 assessment 1 and L-71, say that the `L0C` machine admits differently on reachable states (`Cex.l0c_admission_differs`), so every core reachability and accommodation result awaits re-proof. Not "one evaluator fix".
4. **R9-E4 (V-7, optional):** "an index qualified by recovery epoch" in D7.

**Lean obligations (unchanged in kind):**
- M8-1: transfer the four accommodations and every rule-(4) result to `AccRC`/`StepC`. F-022 shows this is a re-proof, not a rewrite.
- M8-3 `CoopT.WK`.
- `STR_prio` and the other MPL rows.
- `workH_zf_indep`, for B-T22a-coop YES+.
- the general `m ≥ 1` driver admission.

Do not adopt F-022's edit (2) (narrowing to reachable Γ) without proof (V-8).

## 10. Table sign-off

**Signed with exceptions.**
- **Not signed:** C-14-TMPL and C-11.2-REP as MATCH (each signable as ENC-DONE with the obligations of §8).
- **Signed with exceptions:** C-14-ACC (template-class note), C-12.5 (block definitions [IA]), C-2.7-GEN (as `[by-def]` only), and C-11.1-INST, C-0-ADM, C-2.2-TYPE, C-6-PH, C-6-MO5, S-FA, C-0-ADM-META (after the wording fixes in §8).
- **Signed:** every other claiming row in parts A and B, including the six other `[by-def]` rows of Appendix A (C-2.8-TRANS, C-4.3-EVAL, C-12.0, C-13-ID, C-13-PRIN, and C-12.5 with its exception). B-T24 is signed only together with S-TR, as C-4.9 states.
- **Offered:** C-9.2-HYP can be raised to MATCH `[by-def]` on R9's inspection.
- The mechanical gate passes. As §5 shows, it is still gameable, so adequacy rests on this review.
