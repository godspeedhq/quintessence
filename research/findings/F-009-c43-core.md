# F-009: Machine-checking C-4.3's core targets (phase 1 of 2)

**Status:** Finding (phase 1, core). Lean 4.36 core, no Mathlib. There is no `sorry`, `admit`, custom `axiom` or `native_decide`.
**Code:** `formal/lean/Quintessence/C43/` (19 files), imported from `formal/lean/Quintessence.lean`. Grep audits: `formal/lean/scripts/audit_c43.sh`.
**Axiom audit:** `formal/lean/Audit.lean` has 172 new `#print axioms` lines for C43. Each audited name depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`:
- 137 depend on all three;
- 10 on `propext` and `Quot.sound`;
- 23 on `propext` only;
- `genesis_spec` and `srt?_bot` depend on no axiom.
**Subject:** `foundations/candidates/C-4.3.md`: FS-0 to FS-10.1, FS-12.7, §4.0 (faithfulness table, parts A and B) and §4.1 (core targets).
**Records:** `C4/`, `C41/` and `C42/` are unchanged. F-008 is not edited.
**Date:** 2026-12-10.

## Verdict

1. **Every C-4.3 change to the core is now in Model-C4.3.** These are part A's 10 "change" rows, plus the new rows C-0-LITS, C-6-PH, C-2.5-OBJ and C-10.1.
2. **Six of the seven part-B "no" rows now read yes.** They are B-T1a, B-T1b, B-T2-fresh, B-T6, B-T14c and B-T14e. Each Lean statement matches §4 with no extra hypothesis.
3. **The seventh "no" row is still open.** B-T2c (MC-T2c) is stated for invocations and meta-commits but not proved.
4. **Several open rows are now proved:**
   - B-T2b-bm and B-T2b-c for meta-commits (`meta_setext`, `same_state_same_result_meta`);
   - B-T3-perm;
   - B-T3-r2;
   - B-T8b;
   - B-T8g, partly (Inv-GPG; the exposure bound for admitted invocations; the P11 check);
   - B-T25.
5. **Still open:** MC-T2c, MC-T2b(a) and MC-T14′(d), the last of which needs MC-T2b(a). Each has a precise Lean statement and passing concrete checks, but no proof.

**New negative result (MC-T8′(g)).** Read "for every invocation", the exposure bound is **false**. The Lean counterexample, `Cex.exposure_every_invocation_false`, is a reachable state with a vetoed invocation. A foreign guard under a grant with fuel 0 is triggered. Its `E₀^{64}` is positive, so it exceeds `Σ_{g ∈ G_K} fuel_g(δ_g) = 0`.
- **Proved repair:** the bound holds for **admitted** invocations (`exposure_bound`). It follows from Inv-GPG and Inv-CON.
- **Alternative repair:** cap the per-guard charge at `fuel_g + 1`. FS-10.2(6) and L-41 claim the bound "per commit". Under C-4.3 that claim needs one of these two repairs.

**Model finding (FS-6 + FS-0).** Placeholders may appear only in Ident argument positions, and every Ident constant of a code or constraint is in `lits(κ)`. So one batch cannot register a head and also install a program or guard that names it: the head's mint would have to avoid the literal. F-006's one-commit setup now needs two commits (`Cex.dep_step1a`, `Cex.dep_step1b`), and the one-commit form is `inadmissible` (`Cex.dep_step1b_literal`). This follows from FS‴ as written. It is worth stating in FS-6, or placeholders should be allowed inside codes.

## 1. Model changes (part A "change" rows)

| Row | Change in `C43/` | File |
|---|---|---|
| C-0-ADM | `admissible L σ ls zs := fresh (σ.alloc ++ live L σ.F ++ ls) zs` | Core |
| C-0-ADM-INV, C-7-6 | `invoke` step 6 tests `admissible L σ (litsI o args w) zs`, with `litsI o args w := o :: argIdents args w` | Core |
| C-0-ADM-META, C-6-PH, C-0-LITS | `PH := lit \| ph i j`; `MetaOpP` (a minting op carries no Ident; Ident arguments are `PH`; codes and constraints hold literals only); `MetaOpP.nMints`, `litsP`, `resolveOne/resolveGo/resolveP` (ill-defined `#(i′,j)` gives `.error i`, the first such `i`); `admissibleMP` (admissible for `litsP`, and length = Σ nMints); `metaCommitP` | Core |
| C-0-ALLOC | `Step.mc` uses `metaCommitP L σ p opsP M = .ok σ′ M` | Core |
| C-2.2-TYPE | `typedFact` via `relOf`; `inv_type'` | Spec, Targets |
| C-6-IC | `WS.newGuards : List (Nat × Nat × Fm)` holds `(c, g, κ)`; `installFails` keeps only guards with `GUARD(c, p, g, κ) ∈ F_ws` | Core |
| C-6-MO5, C-2.4-READ | `guardUnder F g`; `guardAuth`'s grant branch requires `!guardUnder ws.F g` | Core |
| (Inv-GPG) | `Good.gpg` field, preserved by every step (`good_append` gains hypothesis `n8`) | Invariants, Preservation |
| C-9.2-HYP | `DepHyp0` (a)–(f); `DepHyp extends DepHyp0` with `hg`: "admissible at σ₁ iff at σ₂, and at both" | Dependence |
| (MC-T2c) | `Fact.ren` no longer renames principals (FS-1.1: principals are a separate sort) | Equivariance |

Each C42 proof was re-run on the changed model. Proofs about meta-commits go through `metaCommitP_ok`: the commit resolves, `metaCommit` admits the resolved batch, and `M′ = M`. `resolveP_mints` shows that the resolved batch mints exactly `M`.

## 2. Part A (core rows: FS-0 to FS-10.1, FS-12.7)

Phase-2 rows are not listed: C-11 to C-15, §3 subjects S-*, and C-10.2 onward. C-4.3's 231 rows contain 124 core rows:
- 104 match;
- 3 are accepted encodings with the obligation discharged;
- 7 defer to part B;
- 3 are not modelled by design;
- 2 are absent by design (C-9.3 and C-9.4, "should");
- 3 are absent and belong to phase 2 (C-4.1-CTX-Q, C-4.6-ADM, C-4.6-UPG);
- 2 have a lemma not written (C-3-REGC, C-4.5-HOLDS).

Two rows are matched only at the evaluator clause. C-4.3-TC lacks `tcReach_iff`, the path characterisation. C-4.3-IFP lacks the fixed-stage characterisation.

| Row | C-4.3 status | Model-C4.3 status | Lean evidence (namespace `Quintessence.C43`) |
|---|---|---|---|
| C-0-OBJ | matches (lemma to write) | matches | `L0_fields` |
| C-0-LITS | absent | matches (new) | `litsI`, `litsP`, `MetaOpP.litIdents`; `litsI_spec`, `litsP_spec`, `PH.lits_ph` |
| C-0-ADM | **change** (C42 checks `σ.alloc` only) | matches (changed) | `admissible`; `admissible_iff` |
| C-0-ADM-INV | **change** | matches (changed) | `invoke` step 6; `invoke_inadmissible_iff`; vec `Cex.choice_dependence_inadmissible` |
| C-0-ADM-META | **change** | matches (changed) | `admissibleMP`, `metaCommitP`; `admissibleMP_iff`; vec `Cex.n1_meta_literal`, `Cex.dep_step1b_literal` |
| C-0-ALLOC | **change** (meta part uses `MetaOpP`) | matches (changed) | `Step.mc` uses `metaCommitP`; `step_iff`, `step_admissible` |
| C-1.1-GEN | matches (lemma to write) | matches | `genesis_spec` (no axioms) |
| C-1.1-META | matches (lemma to write) | matches | `isMetaHead_iff` |
| C-1.1-ORD | matches (audit to write) | matches (audit) | `scripts/audit_c43.sh` no-ident-order: hits are Nat cell counts/`numBound` only; MC-T2c itself open |
| C-1.2-SORTS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-1.2-BOT | matches (lemma to write) | matches | `srt?_bot` (no axioms), `srt?_some` |
| C-1.3-EQ | matches (lemma to write) | matches | `evalD_eq` |
| C-1.3-LT | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-1.3-ARITH | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-1.3-LEN | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-1.4-CELLS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-1.4-TUPLE | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-1.4-ARGS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-1.4-W | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-1.4-FX | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-2.1-STATE | enc | enc | obligations MC-T2b(b′) (`invoke_setext`, `meta_setext`) and MC-T4(d) discharged |
| C-2.1-FACT | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-2.2-TYPE | **change** (C42 `Typed` uses `∃ REL ∈ F`; part B MC-T1(b)) | matches (changed) | `typedFact`, `typedFact_iff`, `inv_typedFact`, `inv_type' |
| C-2.3-IDENTS | matches (lemmas to write) | matches | `idents_user` … `idents_name` |
| C-2.3-LIVE | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-2.3-LIVEX | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-2.4-UNIQ | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-2.4-DER | matches (one lemma to write) | matches | `owns_unreg` (+ existing `registered_iff`, `owns_iff`, `hasMode_iff`, `findOp_iff`) |
| C-2.4-READ | matches after MO5 change | matches (audit) | `guardUnder`, `guardUnder_iff`; audit defining-readers: every hit in an allowed place |
| C-2.5-OBJ | absent (used by no theorem) | matches (new) | `Obj`, `mem_Obj` |
| C-2.6-OBS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-2.7-GEN | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-2.8-TRANS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-3-FACTS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-3-MODE | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-3-REGC | matches (lemma to write) | **lemma not written** | `regc` behaviour is used inside `guardAuth_spec`/`Sealing`; no standalone `regc_spec` |
| C-4.1-REFS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.1-PARAMS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.1-CTX-P | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.1-CTX-O | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.1-CTX-C | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.1-CTX-Q | absent | **absent** | `obsOK` not defined (observer queries are phase 2, FS-11) |
| C-4.2-TERMS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.2-ATOMS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.2-FORMS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.2-QUERY | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.2-WF | matches (F9 closed by P9) | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.2-REFS | matches (lemma to write) | matches | `scope_spec` (by `rfl`) |
| C-4.3-STRUCT | enc | enc | MC-T4(d) `set_extensionality(Q)` |
| C-4.3-WIT | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.3-UZ | matches (lemma to write) | matches | `mintLookup_spec`, `mintLookup_some` |
| C-4.3-UARG | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.3-UVAR | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.3-UB0 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.3-UOUT | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.3-SERR | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.3-INVK | matches (lemma to write) | matches | `evalD_invk` |
| C-4.3-RDOM | matches (lemma to write) | matches | `mem_dom`, `domOK_bot`, `domOK_num` |
| C-4.3-SORTED | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.3-QUANT | matches (lemmas to write) | matches | `evalD_ex`, `evalD_all` |
| C-4.3-IFP | matches (lemma to write) | matches (clause only) | `evalD_ifp` (clause); the "first fixed stage" characterisation is not proved |
| C-4.3-TC | matches (lemma to write) | matches (clause only) | `evalD_tc` (clause); `tcReach_iff` (path characterisation) **not written** |
| C-4.3-CNT | matches (lemma to write) | matches | `evalD_count` |
| C-4.3-SUM | matches (lemma to write) | matches | `evalD_sum` |
| C-4.3-OUTD | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.3-QSEM | matches (lemma to write) | matches | `mem_evalQ`; set reading MC-T4(d) |
| C-4.3-EVAL | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.4 | see part B | see part B |  |
| C-4.5-STATEC | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-4.5-HOLDS | enc (lemma to write) | **lemma not written** | `holds` is not a separate definition in the model; `inv_state_holds` is stated with `idS` |
| C-4.6-ADM | absent | **absent** | `Admissible L0` not defined (T-UPG, phase 2) |
| C-4.6-UPG | absent | **absent** | MC-T15′ (phase 2) |
| C-5.1-CODE | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-5.2-1 | matches (lemma to write) | matches | `codeOK_iff` (by `rfl`; conjuncts quoted in `Core.lean`) |
| C-5.2-2 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-5.2-3 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-5.2-4 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-5.2-5 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-5.2-6 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-6-MINTS | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-6-PH | absent (C12 obligation; F-008 open item 3) | matches (new) | `PH`, `MetaOpP`, `resolveOne`, `resolveGo`, `resolveP`, `metaCommitP`; `resolveP_spec`, `PH.res_ph`, `resolveP_mints`, `metaCommitP_eq`, `metaCommitP_ok`; vec `Cex.placeholder_ill_defined` |
| C-6-WS | matches (lemma to write) | matches | `applyOps_spec` |
| C-6-H1 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-6-H2 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-6-IC | **change** (F-008 C13: add membership filter) | matches (changed) | `installFails` filters by membership in final `F_ws`; `installFails_spec`; vec `Cex.c13` |
| C-6-NOOTHER | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-6-RESULT | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-6-MO1 | matches (lemma to write) | matches | `applyOp_register_iff` |
| C-6-MO2 | matches (lemma to write) | matches | `applyOp_installOp_iff` |
| C-6-MO3 | matches (lemma to write) | matches | `applyOp_seal_iff` |
| C-6-MO4 | matches | matches | `applyOp_unseal_iff` |
| C-6-MO5 | **change** (add `¬guardUnder`) | matches (changed) | `guardUnder` in `guardAuth`; `guardAuth_iff`; vec `Cex.p11_second_guard` |
| C-6-MO6 | matches (lemma to write) | matches | `removeAuth_iff` |
| C-6-MO7 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-6-MO8 | matches (lemma to write) | matches | `applyOp_revoke_iff` |
| C-6-MO9 | matches (lemma to write) | matches | `applyOp_name_iff` |
| C-6-MO10 | matches (lemma to write) | matches | `applyOp_unname_iff` |
| C-6-PERM | see part B | see part B | B-T3-perm |
| C-7-1 | matches (lemma to write) | matches | `invoke_unknown` |
| C-7-2 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-7-3 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-7-4 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-7-5 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-7-6 | **change** (admissibility) | matches (changed) | `mintReqs_spec`; admissibility as C-0-ADM-INV |
| C-7-7 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-7-7S | matches (lemma to write) | matches | `invoke_sealed_spec` |
| C-7-8 | matches (lemma to write) | matches | `invoke_dead_spec` |
| C-7-9 | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-7-10 | matches (lemma to write) | matches | `invoke_outs` |
| C-7-LAB | matches | matches (unchanged from C42) | definition named in the row; no lemma required |
| C-7-SETS | enc | enc | `ResEquiv`, `LabelEquiv`, `MResEquiv` in every part-B comparison |
| C-7-DET | see part B | see part B |  |
| C-8 | see part B | see part B |  |
| C-9.1 | see part B | see part B |  |
| C-9.2-DEF | matches (lemmas to write) | matches | `mem_depOf`, `meetsW_iff` |
| C-9.2-HYP | **change** (`hg` reads `alloc` only) | matches (changed) | `DepHyp0` (a)–(f) + `DepHyp.hg` (g) "admissible at σ₁ iff at σ₂, and at both"; `depHyp_g` |
| C-9.2-THM | see part B | see part B |  |
| C-9.2-COR | not modelled (IA) | not modelled (IA) | — |
| C-9.2-WR | not modelled (IA) | not modelled (IA) | — |
| C-9.3 | absent | absent (should) | — |
| C-9.4 | absent | absent (should) | — |
| C-9.5 | see part B | see part B |  |
| C-9.6 | not modelled | not modelled | — |
| C-10.1 | absent | matches (new) | `GK`, `CK`, `PK`; `mem_GK`, `mem_CK`, `mem_PK` (`V_K` is a parameter) |

Core rows listed: 124.

## 3. Part B (theorems): does the Lean statement match §4 exactly?

"YES" means the Lean statement is the §4 statement, or implies it, and has no hypothesis absent from §4. Namespace: `Quintessence.C43`.

| Row | §4 target | Lean name(s) | Status on Model-C4.3 | Non-vacuity / notes |
|---|---|---|---|---|
| B-T1a | MC-T1(a) Inv-META | **`inv_meta`** (one conjunction: reachable-state part, meta-commit part, invocation part) | **YES** | The reachable part applies to `Cex.ρE2` (REL, OP, SEAL, GRANT and GUARD facts present) |
| B-T1b | MC-T1(b) Inv-TYPE | **`inv_type'`** (`relOf F h = some (q, m, s) ∧ sortsMatch s vs`); `inv_typedFact` | **YES** | `Cex.σA` (reachable) holds user fact `REF(12)` |
| B-T2-id / ent / uniq | MC-T2 | `inv_id`, `inv_ent`, `inv_uniq` | YES (re-checked) | — |
| B-T2-fresh | MC-T2 Inv-FRESH, every state | **`inv_fresh_invoke`, `inv_fresh_meta`**: no `Reachable` hypothesis | **YES** | Definitional from admissibility, as C-4.3 intends. Mints occur in `Cex.dep_step2` and `Cex.e_step1` |
| B-T2-noaba | MC-T2 Inv-NOABA | `never_reminted`, `minted_once_invoke`, `minted_once_meta` (now: `M′` nodup, outside `Alloc`, inside `Alloc′`) | YES | — |
| B-T2-nores | MC-T2 Inv-NORES | `no_resurrection` | YES (re-checked) | — |
| B-T2-chk | MC-T2 checks | `Cex.inv_id_attack_blocked`, `Cex.nores_attack_blocked`, `Cex.nores_code_constant_blocked` | YES (on resolved `metaCommit`) | — |
| B-T2b-a | MC-T2b(a), every state | statements `MintRenaming`, `MintRenamingMeta` (Equivariance.lean) | **open** | Checks pass. `Cex.choice_dependence_inadmissible`: choice 12 is inadmissible, 13 is ok. `Cex.n1_meta_literal`: colliding `[8]` is inadmissible; `[9]` gives `unauthorized(1)`; the placeholder form is ok for both. `Cex.mint_renaming_check`: ζ = (13 14) fixes σC and maps the result. F-008's counterexample no longer applies. No proof: it needs MC-T2c, or a direct ζ-relational proof of `invoke` and `metaCommitP` |
| B-T2b-b | MC-T2b(b′) invocations | `invoke_setext` (any states; admissibility via `admissible_seteq`) | YES | — |
| B-T2b-bm | MC-T2b(b′) meta-commits | **`meta_setext`** (any states, `metaCommitP`, same `M`), via `applyOp_congr`, `applyOps_congr`, `metaCommit_setext` | **YES** | Closes F-008 open item 2 |
| B-T2b-c | MC-T2b(c) | `same_state_same_result`, **`same_state_same_result_meta`** | **YES** | Reachability hypotheses are §4's "two histories" |
| B-T2c | MC-T2c, invocations and meta-commits | statements `CoreEquivariant` (invocations; `p` is not renamed), `CoreEquivariantMeta` (meta-commits as written, `MetaOpP.ren`, `MRes.ren`) | **open (NO: not proved)** | `Cex.tie_equivariant` passes. A proof needs a π-relational version of `Dependence.lean` and of `MetaSetext.lean`, with `Formula.ren` commuting with `idents`, `progOK`, `refs` and `scope`. Not attempted in this phase |
| B-T3-seal | MC-T3 Inv-SEAL | `inv_seal` | YES (re-checked) | — |
| B-T3-frz | MC-T3 Inv-FROZEN | `inv_frozen`, `frozen_writer_set_fixed` | YES (re-checked after MO5 change) | — |
| B-T3-perm | FS-3/FS-6 permanence | `op_rel_mono`, `meta_rel_mono`; **`perm_op`, `perm_grant_irrev`** (every step, any state), `steps_perm_op`, `steps_perm_grant_irrev` | **YES** | `perm_grant_irrev` needs no Inv-UNIQ. Revocation requires `GRANT[g]` defined with `rev = true`, which excludes a co-existing `rev = false` fact for `g` |
| B-T3-r2 | MC-T3 R2-T1 corollary | **`Cex.r2t1_blocked`** | **YES** | On frozen head 7, install succeeds; `seal` fails MO3, alone or in one batch; `invoke` gives `sealed [7]` |
| B-T4 | MC-T4(a–d) | `locality`, `query_locality`, `set_extensionality`, `set_extensionalityQ` | YES | — |
| B-T5a, B-T5b, B-T5c | MC-T5 | `frame`, `inv_state`, `inv_state_holds`, `Cex.inv_state_attack_blocked` | YES (`holds_idS` not written: `holds` is not a separate definition) | — |
| B-T6 | MC-T6′ FS-9.2 | **`outcome_dependence (H : DepHyp …)`**: hypotheses exactly (a)–(g); conclusion adds `costQU u` equality for every query of `N`, `Dl ++ In` and `Out`, for every `u` | **YES** | (g) "and at both" holds when σ₁ = σ₂ with an admissible choice, so `DepHyp` is satisfiable |
| B-T6-chk | MC-T6′ checks | `Cex.dep_pair_agrees`, `Cex.tie_agrees`, `Cex.fuel_agrees` | YES | `σA` is now reached by two placeholder commits (`Cex.ρ1_reachable`) |
| B-T6b | MC-T6b Th-K | — | open (should; not attempted) | — |
| B-T7 | MC-T7 sovereignty | `sovereignty` (now `metaCommitP σ a [revoke (lit g)] []`) | YES | — |
| B-T8a | MC-T8′(a) | `inv_consent` | YES (re-checked) | — |
| B-T8b | MC-T8′(b) | **`foreign_verdict_dependence_L0`** | **YES** | — |
| B-T8e | MC-T8′(e) | `Cex.q1_blocked` (resolved `metaCommit`) | YES | — |
| B-T8f | MC-T8′(f) | `frozen_noninterference` | YES | — |
| B-T8f-cor | MC-T8′(f) A0(v) corollary | — | open (phase 2: needs C-14-A0) | — |
| B-T8g | MC-T8′(g) | **`inv_gpg`**, **`exposure_bound`** (admitted invocations), **`Cex.p11_second_guard`**; counterexample **`Cex.exposure_every_invocation_false`** | **Inv-GPG and P11: YES. Exposure bound: FALSE for "every invocation"; YES for admitted invocations** | `Cex.exposure_bound_instance`: on a reachable state with a triggered foreign guard, the left side is positive. With `G_K` empty the bound would be trivial, so this shows it is not |
| B-T9a, B-T9b, B-T9c | MC-T9′ | `removal_admitted`, `removal_by_grantor`, `no_store_wide_brick` (now through `metaCommitP`; the brick witness mints outside `Alloc ∪ live(F)`) | YES | — |
| B-T10a | MC-T10a′ | `eval_generic`, `evalQ_generic` | YES | — |
| B-T10b, B-T10c, B-T11 | Th-G, MC-T10c, Th-NV | — | open (phase 2; MC-T10c also needs MC-T2c) | — |
| B-T14a | MC-T14′(a) | as B-T4, B-T10a | YES | — |
| B-T14b | MC-T14′(b) | `fuel_respected` | YES | — |
| B-T14c | MC-T14′(c) | **`fuel_exhaustion`**: `findOp σ.F o = some code`; steps 2–8 pass (shape, size, allocation, `firstFail = none`, admissible, `HOf = []`, `IOf = []`); triggered granted guard with `E₀^{64} > fuel` on `F′ := FpOf code p args w zf σ.F`. Conclusion: `∃ B V, invoke … = .veto B V ∧ c ∈ B` | **YES** | **Not vacuous.** The conclusion states the value of `invoke`. `Cex.fuel_exhaustion_instance` discharges every hypothesis on the reachable `Cex.ρE2` by kernel evaluation and gets `10 ∈ B`. The C42 `∃ F′` form, vacuous by N2, is removed |
| B-T14d | MC-T14′(d) | — | open (from B-T2b-a) | — |
| B-T14e | MC-T14′(e) | `costE_total`; rows `costE_A1` … `costE_SUM`, `costE_TC` + `costE_TC_i` … `costE_TC_iv`, `costU_spec`, `costQU_spec`; `Cex.tc_cost_check` (57/84), **`Cex.p8_instance`** (26-vertex path, `E₀^{64} = 260`, sentence false) | **YES** | `costE_F` is a real check. The `∀` clause equals the cost of `¬∃x:s.¬φ` (proved by unfolding plus `omega`), not just a restated definition |
| B-T15 | MC-T15′ | — | open (phase 2) | — |
| B-T21a, B-T21b, B-T21c | MC-T21 | `state_grant_requires_stateC`, `Cex.z4_blocked`, `inv_state_holds` | YES (re-checked after MO5 change) | — |
| B-T25 | MC-T25 | **`eval_total_illsorted`**, **`atom_illsorted_false`**, `atom_illsorted_false_reachable`, **`Cex.p9_checks`** | **YES** | (a) is trivially true: totality is a property of the definition, which the kernel checks. (b) has content: a typed `S` and a wrong-sort tuple give false, and the reachable form uses Inv-TYPE |
| B-T12, B-T13, B-T20, B-T23, B-T24, B-T16, B-T22, B-T17–19 | accommodation and cost (§4.2) | — | open (phase 2) | — |

**Counts (core rows of part B).**
- 7 "no" rows: 6 now YES (B-T1a, B-T1b, B-T2-fresh, B-T6, B-T14c, B-T14e); 1 open (B-T2c).
- Core "open" rows targeted:
  - YES: B-T2b-bm, B-T2b-c (meta), B-T3-perm, B-T3-r2, B-T8b, B-T25;
  - B-T8g: partial (one conjunct false as stated; repaired form proved);
  - still open: B-T2b-a, B-T14d (and MC-T6b, "should").
- Every row that read "yes" on C42 has been re-checked on Model-C4.3.

## 4. Non-vacuity review (task item 4)

| Theorem | Could the conclusion be met trivially? | Evidence |
|---|---|---|
| `fuel_exhaustion` | No. The conclusion pins `invoke`'s label | `Cex.fuel_exhaustion_instance` (all hypotheses by `rfl`/`decide` on a reachable state) |
| `exposure_bound` | Yes if `G_K = ∅` or no foreign guard is triggered | `Cex.exposure_bound_instance` has a positive left side |
| `outcome_dependence` | Hypotheses must be satisfiable; (g) needs admissibility at both states | σ₁ = σ₂ = `ρ1` with choice 12 satisfies (a)–(g) (`dep_step2` is admitted) |
| `inv_fresh_*` | Only if no commit mints | `dep_step2` and `e_step1` mint |
| `meta_setext`, `invoke_setext` | No. They relate two computed results | — |
| `perm_grant_irrev`, `perm_op` | No. They are preservation statements over every step | `Cex.ρE1` contains an `OP` fact that every later step in `Cex` keeps |
| `eval_total_illsorted` | **Yes (trivial by design)** | Recorded as such. Its content is the totality of the definitions |
| `atom_illsorted_false` | No. The hypotheses are met in `Cex.p9_checks` (`h(5)` on `sorts = [Str]`) | — |
| `costE_*` row lemmas | They restate the definition (by `rfl`). `costE_F`, `costE_A2_*`, `costE_D_*` and `costE_TC_i`–`iv` carry case conditions | `Cex.tc_cost_check`, `Cex.p8_instance` |

## 5. Grep audits (`formal/lean/scripts/audit_c43.sh`)

- **no-ident-order (C-1.1-ORD):** the only `min` and `max` in `Core/Logic/L0` apply to `Nat` cell counts (`cmpC`, TC step 3) or to `numBound` and `cntAr`. No sort is used. `ltV` compares only `Int`, `Str` and `Num` values. Passes.
- **defining-readers (C-2.4-READ):** every match on `Fact.rel/op/guard/grant` over a fact list is in one of `relOf`, `opOf`, `guardOf`, `grantOf`, the `Fact` accessors, `trig`, `applyOp .revoke` or `guardUnder`. The other hits are `MetaOp`/`MetaOpP` constructors. Passes.
- **no-alloc-in-logic:** `Logic`, `LogicInv` and `L0` never mention `alloc`. Passes.
- **adm-only:**
  - The batch-level admissibility test goes through `admissible`, via `admissibleMP` and `invoke` step 6.
  - `applyOp` keeps C42's per-operation `fresh ws.alloc` tests, and `metaCommit` keeps `admissibleM`. Both are implied by `admissibleMP` for a resolved batch, so they never reject an admissible commit (`resolveP_mints`).
  - Noted, not a defect.

## 6. Open items

1. **MC-T2c**, both halves. Statements: `CoreEquivariant`, `CoreEquivariantMeta`.
2. **MC-T2b(a)**, unconditional. Statements: `MintRenaming`, `MintRenamingMeta`. Route: MC-T2c with π := ζ, plus `ren_fix` lemmas (`Formula.ren ζ φ = φ` when ζ fixes `idents φ`). The concrete checks pass.
3. **MC-T14′(d)**: depends on 2.
4. **MC-T8′(g):** the FS-10.2(6) and L-41 wording should read "admitted commits" (proved), or the charge should be capped at the fuel.
5. Remaining part-A spec lemmas:
   - C-3-REGC (`regc_spec`);
   - C-4.5-HOLDS (needs a `holds` definition);
   - C-4.3-TC `tcReach_iff`;
   - the IFP fixed-stage characterisation.
6. The FS-6 placeholder scope (model finding in the Verdict): codes cannot name heads registered in the same batch.

## Addendum: equivariance proofs

**Status:** Finding. Open items 1–3 of §6 are closed. MC-T2c (both halves), MC-T2b(a) (both halves) and MC-T14′(d) are proved on Model-C4.3. Lean 4.36 core, no Mathlib, no `sorry`/`admit`/custom `axiom`/`native_decide`. `lake build` passes (186 jobs).
**Code:** five new files in `formal/lean/Quintessence/C43/`, imported from `Quintessence.lean`:
- `EquivRen.lean`: composition/identity laws and injectivity for `Val`/`Ref`/`Term`/`Formula`/`Query`/`Code`/`Fact` renamings (via a classical left inverse `linv`); congruence and fixed-point lemmas (`*_ren_congr_idents`, `*_ren_fix`: a renaming reads only the Idents listed by `L0.idents`, `Code.idents`, `Fact.idents`); `idents`/`live` commute with π fixing `Gen`; **exact** (list-level) L₀ equivariance `dom_ren`, `tuples_ren`, `evalQ_ren`, plus `eval_ren` (from `eval_generic`).
- `EquivFacts.lean`: every reader of `F` commutes with `F ↦ π·F` (`rows`, `progS`, `conS`, `idS`, `relOf`, `opOf`, `guardOf`, `grantOf`, `owns`, `hasMode`, `sortsOf`, `registered`, `findOp`, `fuel`, `sealedBy`, `guardUnder`, `liveRd`, `vals`).
- `EquivInvoke.lean`: one lemma per FS-7 step on the `Dependence.lean` step functions (`wellShaped_ren`, `tooBig_ren`, `firstFail_ren`, `Tof_ren`, `Zof_ren`, `admissible_ren`, `FpOf_ren`, `HOf_ren`, `IOf_ren`, `trig_ren`, `budgetHit_ren`, `BOf_ren`, `VOf_ren`, `outsOf_ren`, `core9_ren`); **`invoke_ren`**, **`coreEquivariant`**.
- `EquivMeta.lean`: `MetaOp.ren`, `WS.ren`; `codeOK_ren`, `guardAuth_ren`, `removeAuth_ren`, H1/H2; **`applyOp_ren`** (MO1–MO10); `applyOps_ren`, `installFails_ren`, `metaCommit_ren`; placeholders `PH.res_ren`, `resolveGo_ren`, `resolveP_ren`, `litsP_ren`, `admissibleMP_ren`; **`metaCommitP_ren`**, **`coreEquivariantMeta`**.
- `EquivMint.lean`: fixed-point lemmas (`state_fix`, `code_fix_of_findOp`, `args_fix`, `wren_fix`, `MetaOpP.ren_fix`, `mint_requests_fixed`); **`mintRenaming`**, **`mintRenamingMeta`**; the new statement **`FuelMintInvariant`** and its proof **`fuelMintInvariant`**; `swapF`, `swapF_perm`; non-vacuity instances in `Cex`.

No existing C43 file was modified. (`Equivariance.lean`'s module docstring still says "statements only (open)"; the statements themselves are unchanged and are now proved in the files above.)

### Results

| Row | §4 target | Lean name | Status | Form |
|---|---|---|---|---|
| B-T2c | MC-T2c, invocations | `coreEquivariant : CoreEquivariant` | **YES** | Statement of `Equivariance.lean`, unchanged. Proved via `invoke_ren`, which gives **equality** `invoke L0 (π·σ) p (π o) (π·args) (π·w) zf′ = Res.ren π (invoke L0 σ p o args w zf)`; it needs only π injective and fixing `Gen`, and `zf′(π·e) = π(zf e)` only on the step-6 mint requests |
| B-T2c | MC-T2c, meta-commits | `coreEquivariantMeta : CoreEquivariantMeta` | **YES** | Unchanged statement. Via `metaCommitP_ren`: **equality** `metaCommitP L0 (π·σ) p (π·ops) (π·M) = MRes.ren π (metaCommitP L0 σ p ops M)` |
| B-T2b-a | MC-T2b(a), invocations, every state | `mintRenaming : MintRenaming` | **YES** | Unchanged statement, no added hypothesis. Admissibility is not even needed: the hypothesis "ζ fixes `Alloc ∪ live(F) ∪ lits(κ)`" makes ζ·σ = σ and ζ·κ = κ, and makes ζ fix each step-6 mint request pointwise (`mint_requests_fixed`, from the **exact** `Tof_ren`), so `zf′ = ζ ∘ zf` meets `invoke_ren`'s hypothesis. Route as C-4.3 §4.1 |
| B-T2b-a | MC-T2b(a), meta-commits, every state | `mintRenamingMeta : MintRenamingMeta` | **YES** | Unchanged statement. `MetaOpP.ren_fix` (ζ fixes `litsP`) gives ζ·ops = ops |
| B-T14d | MC-T14′(d) | `FuelMintInvariant` (new statement), `fuelMintInvariant` | **YES** | For every σ, `findOp σ.F o = some code`, ζ a `PermFixGen` fixing `Alloc ∪ live(F) ∪ lits`, `zf′ = ζ ∘ zf`, and every `GUARD(c, q, g, κ) ∈ F`: `touches` (triggering), `fuel_c(δ_c)`, `E₀^{64}(κ, S_c, π̄_c)` and `budgetHit` are equal for the two choices (each with its own step-7 `F′`, `Δ⁻`, `Δ⁺`), and `BOf`, `VOf` are equal as lists. No reachability or admissibility hypothesis |

**Statement reading recorded.** §4's "fuel verdicts" is read as: the per-guard budget verdict of step 9 together with the quantities it compares (fuel at `δ_c`, the `E₀^{64}` charge), triggering, and the resulting `B` and `V`. The statement does not mention admissibility because it holds for every choice.

**Why exact equality holds.** `LogicInv.evalQ_costQ_inv` gives `evalQ` equivariance only as sets, because the local domain is a `Perm` of `π·D`. When the structure is renamed exactly (`S′(π·r) = π·S(r)`, as `progS`, `conS`, `idS` of a renamed fact list are), the domain is exactly `π·D` (`dom_ren`), so `evalQ` is exactly `π·evalQ` (`evalQ_ren`). This exactness is what makes the mint requests pointwise fixed under ζ. Set-level equivariance would only show that ζ permutes them.

**Proof-technique note.** π is only required to be injective and to fix `Gen` (`PermFixGen` gives both; surjectivity is not used). `Gen`-fixing is used for meta heads (`Fact.head_ren`, `isMetaHead_ren`), `self` (`self_ren`), and the H1 genesis clause (`mem_gen_ren`).

### Axiom audit

`formal/lean/Audit.lean` has 15 new lines. `lake env lean Audit.lean` reports:
- `swapF_perm`: `propext`, `Quot.sound`;
- the other 14 (`evalQ_ren`, `invoke_ren`, `coreEquivariant`, `applyOp_ren`, `metaCommitP_ren`, `coreEquivariantMeta`, `mintRenaming`, `mintRenamingMeta`, `fuelMintInvariant`, and the five `Cex.*_instance`): `propext`, `Classical.choice`, `Quot.sound`. `Classical.choice` also enters through `linv`, the left inverse used for injectivity.

### Non-vacuity

| Theorem | Instance (namespace `Quintessence.C43.Cex`) | What it shows |
|---|---|---|
| `coreEquivariant` | `core_equivariant_instance` | π = (12 20) **moves** `σC` (`State.ren π σC ≠ σC`, by `decide`). The original invocation is `ok` with mint 13. The theorem applies with `swapF_perm` |
| `coreEquivariantMeta` | `core_equivariant_meta_instance` | π = (7 30) moves the owner-mode head 7 of `ρN`. The batch `[installOp codeN, seal(7, #(0,0))]` with `M = [8]` is `ok` |
| `mintRenaming` | `mint_renaming_instance` | On `σC`, ζ = (13 14). The fixedness hypothesis holds by `decide`; the run with choice 13 is an admitted `ok` with a mint. Relates it to choice 14 |
| `mintRenamingMeta` | `mint_renaming_meta_instance` | §1.6 N1's batch in placeholder form, ζ = (8 9), hypothesis by `decide`. The commit with `M = [8]` is `ok` |
| `fuelMintInvariant` | `fuel_mint_instance` | On the **reachable** `ρE2`, ζ = (11 12), choices 11 and 12. Guard 10 (under grant 9, fuel 0) is triggered and its budget verdict is `true` (exceeded); `BOf = [10]`. The theorem gives equal verdicts and equal `B` under the other choice |

The hypotheses of `CoreEquivariant` and `CoreEquivariantMeta` are only "π is a permutation fixing `Gen`" and choice compatibility, so the instances above, with non-trivial π, suffice. The concrete checks `Cex.tie_equivariant` and `Cex.mint_renaming_check` (F-009 §3) agree with the proved theorems.

### Updated open items (supersedes §6 items 1–3)

1. Closed: MC-T2c (both halves), MC-T2b(a) (both halves), MC-T14′(d).
2. Still open from §6: item 4 (MC-T8′(g) wording), item 5 (part-A spec lemmas), item 6 (FS-6 placeholder scope).
3. Now unblocked: MC-T10c (needs MC-T2c, available as `invoke_ren` / `coreEquivariant`) and "Reachable σ ⇒ Reachable (π·σ)" (MC-T2c's corollary; it follows by induction on `Steps` from `invoke_ren` and `metaCommitP_ren` with `State.ren π genesis = genesis`; not written here).
