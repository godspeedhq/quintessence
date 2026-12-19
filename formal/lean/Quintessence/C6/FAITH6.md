# FAITH6: faithfulness table of the C6 Lean model against C-6 (freeze item C6-FT)

**Target.** F₆ as `foundations/candidates/C-6.6.md` fixes it: frozen C-5.6 v1, the C-6.2 sections that
C-6.3 incorporates, and §1 of C-6.3, C-6.4, C-6.5 and C-6.6, the later file governing (C-6.6 status
block). The row plan is C-6.2 §1.0F6 as amended by the §1.0F6 sections of C-6.3 to C-6.6. The freeze
item is C-6.6 §0.7 **C6-FT**: this table, `check_table.py --strict`, and the `Axioms.lean` audit.
C-6.7 (`98228bd`, committed while this table was written) was read for its §0.7 and §1.0F6 only. Its
plan agrees with the rows here, except that it reads F-78 (delayed D2′) as PARTIAL until the
`TraceC6` → `PTime6` link is proved; here that row is split into F-78.4 (the proved theorem, MATCH,
DEV) and F-88 (the unproved link, PARTIAL).

**Model.** `formal/lean/Quintessence/C6/` (module list and peaks: `RECHECK6.md`). Every Lean name below
is cited with its namespace after `Quintessence.` (`C6.x`, `C6.Coop.x`, `C6.P.x`, `C6.Ix.x`), so no
citation is ambiguous. Nothing under `foundations/`, no C5 file and no earlier table was changed.

**What this is.** One row per C-6 clause that the model claims to cover, and one row (NOT-MODELLED,
with a reason) for each C-6 clause it does not cover. Each row gives the Lean definitions and theorems,
a mechanical status, a fidelity verdict and the deviation, if there is one.

**Columns.**
- **Status** is the closed vocabulary of `scripts/check_table.py` (C-4.12 Part A tokens):
  - `MATCH`: every Lean name cited before the Status cell is declared in the C6 tree and every cited
    theorem is proved (no `sorry`, `admit`, added axiom or `native_decide`; printed by `C6/Axioms.lean`
    within `[propext, Classical.choice, Quot.sound]`). `MATCH` says nothing about fidelity: the Fidelity
    column does.
  - `PARTIAL`: something the row needs is stated but not proved. The Note says what.
  - `NOT-MODELLED`: the clause is outside the model. The Note begins `reason:`.
- **Fidelity** is the C-5.6 §1.0F vocabulary:
  - **EXACT**: the definitions compute what the clause says, up to the conventions below.
  - **DEV**: modelled with a stated deviation. The Note says which way it goes and what it reaches.
  - **NOT-MODELLED** (C-5.6's ABSENT), or **NotInScope (ledger)** for a clause C-6.6 moved to the ledger.
- A row is freeze-acceptable when its Status is `MATCH` or `NOT-MODELLED` and its deviation, if any,
  is stated. A `PARTIAL` row is an open item.

**Conventions that are not deviations** (C-5.6 §1.0F's, unchanged): 0-based indices; finite sets as
lists read up to order and repetition; Idents and principals are `Nat`; `H : Str → Str` a parameter.
For FS-16: a time domain of `Nat`; one store per configuration; a block device as a function from
block numbers to values; crash models as relations on images (C-4.12 `Persistence`).

**Logic after Δ-A1 (global note).** C-6.6 Δ-A1 moves `div`/`mod` to the ledger: Β₆ = Β₅ and E₆ = E₅.
The C6 model was built when Δ-A1 was in force, so its `L6` is L₅ plus `div` and `mod`, which is a strict
superset of F₆'s logic. F₆'s formulas are the image of `Formula6.up`, on which L6 evaluates and costs
exactly as L₅ (row F-L6). The `div`/`mod` lemmas are kept, unchanged and audited, as ledger evidence
(row F-72). No Lean was deleted or moved.

## Table

| Row | Clause (C-6) | Lean definition and checks | Status | Fidelity | Note |
|---|---|---|---|---|---|
| **Inherited clauses** | | | | | |
| F-INH | Frozen C-5.6 clauses that C-6 does not change (frozen §1.0F, F-1 to F-71) | the generic core morphism `C6.Mor.invoke_up`, `C6.Mor.metaCommitP_up`, `C6.Mor.reachable_up`; the instance `C6.mor56` (C-5 core into Core6) | MATCH | inherited | Each such clause keeps its frozen C-5.6 row and status (45 EXACT, 19 DEV, 6 ABSENT per `FREEZE.md`; 71 rows by count, C-6.2 E6). The C6 model reuses the C-5 core functions over L6, and the morphism carries every C-5 step, meta-commit and reachable state to Core6 with equal results. The frozen rows are evidence through C5, not re-proved in C6 |
| **Logic, cost, evaluator (C6-1, C6-E1, Δ-A1)** | | | | | |
| F-L6 | Β₆ = Β₅, E₆ = E₅ (C-6.6 Δ-A1 Consequences): L₆ is L₅ | `C6.Formula6.up`, `C6.Query6.up`, `C6.eval6_up`, `C6.evalQ6_up`, `C6.costE6_up`, `C6.cost6_up`, `C6.Formula6.up_inj` | MATCH | DEV | `L6` is L₅ plus `div` and `mod`. On the image of `up` it evaluates and costs exactly as L₅ (every `u`, every let-bound set). Direction: statements quantified over all L6 formulas or all Core6 runs range over a superset of F₆'s. For formulas they specialise. For runs, a C-5 host run embeds as a Core6 host run through `mor56`, with equal charges (`evCharges6_up`); for nc runs that embedding is [IA] (C-6.6 Δ-A1, M6 note), not a theorem |
| F-72 | Δ-A1: div, mod, their E row (Fixes 63 and 65) | — | NOT-MODELLED | NotInScope (ledger) | reason: C-6.6 Δ-A1 moves Δ-A1 to the ledger ("considered, not forced"; C6-A1′ at `25ef67f` found W2 met and W1, W4 not worse on frozen C-5.6, so the re-entry condition is not triggered). The model's `divV`, `modV`, `modV_range_pos`, `modV_range_neg`, `divV_mod_recompose`, `divV_natAbs_le`, `modV_natAbs_lt`, `divV_ren`, `modV_ren`, `tcost6_div`, `tcost6_mod` and `Vec6` (`qOdd_ans`, `divZero_false`, `divStr_false`, `value_checks`) are ledger evidence about what `div`/`mod` would buy. They are kept, still checked and audited, and cited by no other row as F₆ evidence |
| F-C61 | C6-1 conservativity: every C-5 invocation, meta-commit and reachable state is the same in C-6 | `C6.invoke_up_C56`, `C6.metaCommit_up_C56`, `C6.metaCommitP_up_C56`, `C6.reachable_up_C56`, `C6.invoke_up_L0E6`, `C6.metaCommitR_up_L0E6`, `C6.reachableR_up_L0E6`, `C6.cost6_up_L0E` | MATCH | EXACT | Every `H`, no hypothesis. After Δ-A1 the statement is stronger than needed (F₆'s logic is L₅ itself) |
| F-E1 | Δ-E1: the indexed evaluator equals the evaluator | `C6.Ix.evalQIx6_eq_evalQ6`, `C6.Ix.evalIx6_eq_evalD6`, `C6.Ix.evalIxS6_eq_eval6`, `C6.Ix.letEnvIx6_eq_letEnv6` | MATCH | EXACT | No hypotheses, every L6 constructor (so L₅ in particular) |
| F-T14 | MC-T14′ for E₆: antitone in u, genericity, set-extensionality, locality | `C6.costE6_anti`, `C6.costU6_anti`, `C6.costQU6_anti`, `C6.cost6_le`, `C6.cost6_generic`, `C6.costQU6_generic`, `C6.cost_setext6`, `C6.cost_locality6`, `C6.costQ_locality6` | MATCH | EXACT | On L6, hence on L₅ |
| F-GEN | 𝓛1 genericity, 𝓛6′ set-extensionality, 𝓛6 locality of evaluation | `C6.eval6_generic_set`, `C6.evalQ6_generic_set`, `C6.set_extensionality6`, `C6.set_extensionalityQ6`, `C6.locality6`, `C6.query_locality6`, `C6.build_bot_of_identPrin6`, `C6.ops_ren_invariant6` | MATCH | EXACT | On L6, hence on L₅ |
| F-B | Δ-B: FS-0 declared boundaries (B1 to B5, A3, A4, K7, P7) | — | NOT-MODELLED | NOT-MODELLED | reason: declarations of what F₆ does not claim; they have no model object |
| **Grades (Δ-K3, Δ-K6, Δ-K8, Fixes 98, 99)** | | | | | |
| F-54 | FS-12.9, μ = wc, χ = coop: the graded relation on Core6 (A6-w as C-5.6) | `C6.Coop.gradeCoop6L`, `C6.Coop.gradeCoop6`, `C6.Coop.coopRecords6`, `C6.Coop.gradeCoop6_up`, `C6.Coop.kmap_grade_coop6L`, `C6.Coop.slowfail_grade_false6L` | MATCH | DEV | μ = wc only; the amortised form is not encoded (as frozen F-54 after phase 13). `gradeCoop6L` is the faithful check (row F-85); `gradeCoop6` and `gradeCoop6_up` are the committed check without the run-length test, and their transfer from C-5 is exact |
| F-73 | Δ-K3: χ = nc run class (FS-12.12 host runs, every attempted commit, honest events, `n^H`) | `C6.Coop.NcEv`, `C6.Coop.NcT6`, `C6.Coop.ncStep6`, `C6.Coop.ncInduced6`, `C6.Coop.ncHon6`, `C6.Coop.ncRecords6`, `C6.Coop.gradeNc6L` | MATCH | DEV | μ = wc only. Host runs are over Core6, so foreign principals may also install L6 codes with `div`/`mod` (row F-L6): the run class is a superset of F₆'s. A positive grade over it implies one over F₆'s runs; the embedding is [IA]. `ncRecords6` fills missing reference charges with zeros; `gradeNc6L` adds the length test that makes that default unreachable (row F-85) |
| F-73.n | C6-K3 negative half: MC-T22(c-nc) | `C6.Coop.slowfail_grade_false_nc6L`, `C6.Coop.slowfail_grade_false_nc6`, `C6.Coop.coop_rec_mem_nc` | MATCH | EXACT | A coop run is an nc host run, and its records are nc records. False with and without the length test |
| F-73.p | C6-K3 positive half: MC-T22(a-nc) for K_map, `c = 32`, every `c_w ≥ 1` | `C6.Coop.kmap_grade_nc6L`, `C6.Coop.kmap_grade_nc6`, `C6.Coop.nc_sim`, `C6.Coop.kinv6`, `C6.typed_reachable_L6`, `C6.Coop.evCharges6_cong` | MATCH | EXACT | For K_map. Other templates' positive nc grades are per-template claims (C-6.5 Δ-K3). `kmap_grade_nc6L` carries the length test and the τ-clause |
| F-85 | FS-12.1 run length (Fix 99, C-6.5 Δ-K3): exactly one reference step charge per induced step; a shorter reference fails | `C6.Coop.RunLenOK`, `C6.Coop.runLenOK_iff`, `C6.Coop.gradeCoop6L_sound`, `C6.Coop.gradeNc6L_sound`, `C6.Coop.nilRef`, `C6.Coop.coopRecords6_nilRef`, `C6.Coop.gradeCoop6_nilRef`, `C6.Coop.gradeCoop6L_nilRef`, `C6.Coop.gradeNc6L_nilRef`, `C6.Coop.runLen_rhash7` | MATCH | EXACT | New module `C6/RunLen6.lean`. The test is at the word size R runs with (`wRep`). `nilRef` shows the gap: under the committed checks it has no coop records (truncation by `zip` in `Z6`) and passes `gradeCoop6` whenever the host side has the right length; the new checks reject it on every non-empty induced run. Both positive grades are restated with the test (`kmap_grade_coop6L`, `kmap_grade_nc6L`), and both negative grades stay false. **Residue (DEV, stated):** `gradeCoop6`, `gradeNc6`, and frozen C-5's `coopRecords5`/`gradeCoop5` keep no length test; any theorem stated on those alone (`gradeCoop6_up`, `kmap_grade_coop6`, `kmap_grade_nc6`, `kmap_grade_nc6_tau`) is about the weaker check, and is faithful only for references with `RunLenOK` (as `RHash7` is, `runLen_rhash7`) |
| F-86 | Fix 98 (C-6.4 Δ-K3, C-6.5 V20-N7): an honest invocation contributes rz(σ, κ); under A2's τ-clause that is its own (o, ā) | `C6.Coop.RzTau6`, `C6.Coop.rz_tau6`, `C6.Coop.kmap_grade_nc6_tau`, `C6.Coop.ncStep6` | MATCH | EXACT | `ncStep6` charges an honest event at its own `(o, ā)`. That is Fix 98 exactly when the template satisfies the τ-clause. `RzTau6` states it as a per-template hypothesis (C-6.5 allows a field or a per-template lemma); `rz_tau6` proves it for K_map's nc template on every S_KV step. It is not a field of `NcT6`, so a new template's nc grade must discharge `RzTau6` itself |
| F-84 | Δ-K6, Fix 96: a block live only to hold R's canonical output is not counted in wlive_R | — | NOT-MODELLED | NOT-MODELLED | reason: wlive_R is an input of the reference model (the `wlive` field of `C45Cost.StepCharge`, supplied per step by `RefModel.exec`). FS-12.5's definition of it, and Fix 96's resolution, constrain what a reference reports; the grade checks (`recOK5`) read the supplied value. Every grade theorem holds for the reference's value as supplied; `RHash7`'s values were set under frozen FS-12.5, which Fix 96 leaves unchanged for K_map (no output-only blocks) |
| F-74 | Δ-K8: device heads and probe_𝔅 (Fix 73, Fix 81; restated in full by C-6.7) | — | NOT-MODELLED | NOT-MODELLED | reason: no `probe6` was built (deferred, R17-N8, while Δ-K8 was conditional on C6-G1). C-6.6 §0.7 lists C6-G1 as open; C-6.7 (`98228bd`, §0.7) reports it adopted (`5435105`) and adds C6-G1′ (a validator shows one `probe_𝔅` bound; otherwise Δ-K8 goes to the ledger). Until `probe6` exists, every `probe_𝔅` bound is paper-only [IA]. **Matters for freeze** if Δ-K8 stays in F₆ |
| F-75 | Δ-K9: `wout_R` in A6-w | — | NOT-MODELLED | NotInScope (ledger) | reason: C-6.3 moved Δ-K9 to the ledger. A6-w is C-5.6's (row F-54). Nothing was built |
| **FS-16 (Δ-P1 to Δ-P7, Fixes 101 to 107)** | | | | | |
| F-76 | Δ-P1: crash kinds (power, proc), failure events, FA-EX (one process per store), SC-2p, SC-9 (C-6.3, C-6.4) | `C6.P.Fs`, `C6.P.Ev`, `C6.P.step`, `C6.P.Run`, `C6.P.Kind`, `C6.P.TStep`, `C6.P.rec_index`, `C6.P.procSync_reduces6` | MATCH | EXACT | Per-file devices with errseq, handles and writeback (`PFs6`). In `TraceC6` (`TStep`) a recovery of kind κ has an implementation-owned outcome: proc = all issued writes land; power = a crash-model outcome, mid-commit prefixes included. `rec_index`: a recovery of kind κ resumes at an index at least the κ-durable index. SC-9's flush through a fresh handle is the hypothesis of `procSync_reduces6` |
| F-76.co | Δ-P1 carry-over (C-6.5, Fix 105): an err or power recovery reads an FA-2 outcome; holds for per-write crash models only | `C6.P.errFault_reduces6`, `C6.P.Fate`, `C6.P.fate_iff`, `C6.P.fa1_b6` | MATCH | EXACT | In every run each file's durable image is a `Fate` (= `reorderCrash`, per-write) of the epoch's image and the issued writes. Ordered crash models are not modelled, which is what Fix 105 requires (they need FA-1 or a re-proof) |
| F-77 | Δ-P2: FA-NS (a) to (e), Fixes 77, 83, 84, 97, 104 | `C6.P.NsSt`, `C6.P.nstep`, `C6.P.NDep`, `C6.P.ns_closed6`, `C6.P.ns_sticky6`, `C6.P.ns_remount6`, `C6.P.dsync_err_if6`, `C6.P.dsync_err_only_if6` | MATCH | DEV | Each clause holds in `PNs6`, a namespace-only model; (c) (content and names independent) holds by separation. Deviation: `PNs6` is not composed with `PFs6` or `TraceC6`. No theorem shows that a backend using `create`/`rename` meets SC-1m or D1 under FA-NS; the instances (rows F-87, F-83) use fixed files and no namespace actions. A backend that relies on rename (cow by file swap) has no model evidence |
| F-78.1 | Δ-P3 D1 on TraceC6: the durable image is clean, recovery yields a committed state, the lineage is committed | `C6.P.TInv`, `C6.P.tinv_step`, `C6.P.trace_inv6`, `C6.P.Cfg`, `C6.P.cfg0` | MATCH | EXACT | Every reachable configuration of every `Exe` |
| F-78.2 | Δ-P3: epochs, liveness, κ-durability; D3′, D4′ | `C6.P.live`, `C6.P.cdur`, `C6.P.dIdx`, `C6.P.rec_index`, `C6.P.durable_survives6` | MATCH | EXACT | A κ-durable live state survives every later recovery of kind κ |
| F-78.3 | Δ-P3: D2′ for durable-class components; D4′ release rule | `C6.P.release_durable6`, `C6.P.durable_survives6`, `C6.P.durCP` | MATCH | EXACT | A durable component may be released only when durable; binding then follows from D3′ |
| F-78.4 | Δ-P3(ii) with Fix 106: D2′ for delayed components under strict binding (t_r + γ < t_c, s_r live); FA-8; SC-10 with Fix 100; minimum delay | `C6.P.release_delayed6`, `C6.P.TInvT`, `C6.P.tinvT_step`, `C6.P.TEnabled`, `C6.P.tstep`, `C6.P.TRun`, `C6.P.TLive`, `C6.P.Covered` | MATCH | DEV | Both kinds, power and proc. FA-8 and SC-10 are guards on `tick`; Fix 100's delay is the guard that blocks a commit past a deadline. Deviation: the theorem is on the timed refinement `PTime6`, which works at the level of indices and is a separate model from `TraceC6`. Its recovery rule is exactly `rec_index`'s bound, but the refinement map is not proved (row F-88) |
| F-78.5 | SF-1 (C-6.6 Δ-P3(ii)): closed binding (t_r + γ ≤ t_c) is not met by a compliant implementation | `C6.P.closed_binding_fails6` | MATCH | EXACT | A concrete run obeying SC-10 and FA-8 (λ = δ = 1) with a power recovery at t_c = t_r + γ that resumes below k_r. This is why Fix 106 is needed |
| F-88 | The link from the timed model `PTime6` to TraceC6 | — | PARTIAL | DEV | Stated, not proved. `PTime6` takes `rec_index`'s bound (a recovery of kind ρ resumes at some j with dIdx ρ ≤ j ≤ top) as its recovery rule, and its commits, issues and syncs as index moves. No theorem maps a `TraceC6` execution with times to a `TRun`. Consequence: `release_delayed6` (row F-78.4) is D2′ for the timed model; for `TraceC6` it rests on this unproved map [IA]. Not blocking under C-6.6 §0.7 (C6-P's item is the theorem) but a stated gap |
| F-79 | Δ-P3: D8′ with a recoverable reservation (Fix 94 exemption, Fix 103 named requests) | `C6.P.Al`, `C6.P.AEv`, `C6.P.astep`, `C6.P.ARun`, `C6.P.persist_no_reABA_res6`, `C6.P.reABA_without_res6` | MATCH | DEV | Holds on an Ident-set allocator model with a power-durable reservation record. Deviation: not linked to the C-5 machine's allocator (the `Alloc` of the persistent system) nor to `TraceC6`; linking needs an implementation allocator inside `TraceC6`. Direction: the theorem is about the allocator model; for C-5/C-6 runs D8′ is [IA] through it. `reABA_without_res6` shows the reservation is necessary |
| F-80 | Δ-P4: FA-1′ (a) to (e) per handle (Fixes 82, 92, 104; (e) an explicit assumption, L-124) | `C6.P.fa1_b6`, `C6.P.err_only_if6`, `C6.P.fail_reported6`, `C6.P.RPH6`, `C6.P.rph_needed6`, `C6.P.procSync_reduces6` | MATCH | EXACT | (a) to (d) are rules of `PFs6`. (e)'s first sentence is `fail_reported6` (no parameter). Its second sentence is the parameter `RPH6` ("no `forget` event"), which is how the clause labels it; `rph_needed6` shows it is needed. Fix 101's "covering ok" is `fa1_b6`'s hypothesis (not dirty after an `ok` flush of the block's file) |
| F-80.dr | Δ-P4: SC-8 (reduction to FA-2), SC-DR (convergence over the written extent) | `C6.P.errFault_reduces6`, `C6.P.procSync_reduces6`, `C6.P.vis_out6`, `C6.P.converge6` | MATCH | EXACT | Outside the written extent, visible = durable; design (b) makes them agree |
| F-80.rm | Δ-P4: SC-RM (Fix 90, Fix 101): programs and observers compute on the logical image | `C6.P.wlog_eq_wlogH`, `C6.P.logical6`, `C6.P.stale_vis6`, `C6.P.logical`, `C6.P.segW` | MATCH | EXACT | The logical image depends on the writes only; `stale_vis6` shows the visible image may differ. `TraceC6` gives programs and observers the same `logical` image |
| F-81 | Δ-P5: FA-6′ declared corruption (detectability, PerfectDetection); SC-INT | — | NOT-MODELLED | NOT-MODELLED | reason: C6-P (C-6.5 §0.7 items (i) to (vi)) does not include FA-6′ or SC-INT, and no `CorrDecl6` or `IntegrityCorrect6` was built. SC-INT and the remarks on `cow_admissible_but_lies` and `corrupt_no_atomicity` stay [IA]. A backend that declares no CM claims nothing under corruption, so no instance in rows F-83 and F-87 claims SC-INT |
| F-82 | Δ-P6: FA-2T with TornDetect | — | NOT-MODELLED | NOT-MODELLED | reason: C6-2T is carried (C-6.6 §0.7): needed only if an FA-2T claim is made; otherwise FA-2T is an un-instanced hypothesis (L-127). The model's crash models are per-write (no torn writes): a torn write never lands, as Δ-P1 requires |
| F-83 | Δ-P3(v) SC-1m (Fix 107: pending list ending in a strict prefix of a commit; (a) power, (b) flush, (c) proc); TraceC6 with sync events (Fix 93), the logical image (Fix 90) | `C6.P.PrefixAtomic6`, `C6.P.Issued`, `C6.P.DMech`, `C6.P.segW`, `C6.P.prefixAtomic_durable6`, `C6.P.redoGroup6_correct`, `C6.P.redoGroup6_contract`, `C6.P.TStep` | MATCH | EXACT | `PrefixAtomic6` with `Issued` is Fix 107's clause. `redoGroup6_correct` proves it for a delayed backend (C6-P (vi)); `prefixAtomic_durable6` for every backend when no commit is delayed. In `TStep`, `commitP` requires nothing pending (Fix 93) |
| F-83.m | Fix 102: maintenance outside the programs writes only data that recovery does not read | `C6.P.TStep`, `C6.P.Al` | MATCH | DEV | By omission. `TraceC6` has no maintenance event, so the clause is never exercised; the one maintenance datum in the model, D8′'s reservation record (`PD8_6`), is outside `TraceC6`'s image. Direction: every model theorem holds for an implementation that does no maintenance; for one that does, Fix 102 is an obligation on it, not a checked condition |
| F-87 | Δ-P7 (v): cow and redo instances (durable classes), lifted to indexed states | `C6.P.persist_cow_instance6`, `C6.P.persist_redo_instance6`, `C6.P.cowD6`, `C6.P.redoD6`, `C6.P.cowD6_correct`, `C6.P.redoD6_correct`, `C6.P.trace_reachable_cow6`, `C6.P.trace_reachable_redo6` | MATCH | EXACT | The C-4.12 instances on `SysReach`, and their lift to `DMech` over indexed states (index encoded as one more block, `enc6`/`dec6`, empty `progD`). The lift's theorems give C-4.12 `Correct` and MC-T26(a) on `TraceC6` for Core6 with all classes durable |
| F-T26 | Δ-P7 (iv): MC-T26(a) on Core6 and on TraceC6 | `C6.P.persist_safe6`, `C6.P.trace_reachable6` | MATCH | EXACT | |

## Counts

36 rows. **Status:** 28 MATCH, 1 PARTIAL (F-88), 7 NOT-MODELLED.
**Fidelity:** 20 EXACT, 8 DEV (F-L6, F-54, F-73, F-77, F-78.4, F-79, F-83.m, and F-88, the PARTIAL row),
1 inherited (F-INH), 5 NOT-MODELLED (F-B, F-84, F-74, F-81, F-82), 2 NotInScope (ledger) (F-72, F-75).
F-85 is EXACT for the new checks and carries a stated residue on the committed ones.

## Mechanical check and audit

- `python scripts/check_table.py formal/lean/Quintessence/C6/FAITH6.md --strict`: exit 0 ("checked 28
  claiming rows; 0 fail (0 vacuous); 0 ambiguous and 0 older-model citations (warnings)") with
  `C6/RunLen6.lean` in the index. Until that file is git-tracked, the checker (which reads
  `git ls-files`) reports its names as missing in rows F-54, F-73, F-73.n, F-73.p and F-85.
- `C6/Axioms.lean` (0 errors): every theorem cited on a MATCH row (96 of them) is printed, each within
  `[propext, Classical.choice, Quot.sound]`.
- The checker checks existence, not adequacy. Statements were matched to clauses by reading.
- Details: `RECHECK6.md` §"C6-FT status".
