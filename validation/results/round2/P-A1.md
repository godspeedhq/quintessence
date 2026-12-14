# Stage D result: P-A1, content-addressed commit DAG with refs, CAS, three-way merge and reachability GC

| Item | Value |
|---|---|
| Frozen version used | `foundations/frozen/C-4.12-v1/C-4.12.md` (FS¹¹, object F₄.₉), tag `freeze/C-4.12-v1`, SHA-256 `41f8f085…f743f` |
| Challenge text | `validation/disclosed/withheld/challenges-v2-persistence.md` §0 (binding) and §A1; SHA-256 `f23f5fad…9569`, equal to the committed hash |
| Template | `K_git` (τ = frozen, κ = opaque, ν = strict), **bounded-arity fragment only** |
| Lean | `Quintessence.Validation.PA1.MediumD` (checked); `PA1.Refs` and `PA1.Acyclic` (written, **not checked**) |
| **Outcome** | **Not accommodated (inherent).** There are two independent reasons, and each alone rules out A1 as written. (1) **Structured arguments.** `put(Tree(entries))` takes an unbounded finite map, and `commit` takes an unbounded ordered parent list. FS-13 operations take tuples of atoms only (L-70; round-1 recurring limit 1). (2) **Content-derived identity.** A1 fixes `id(o) = H(enc(o))`. Β₀ has no hash (L-12), so the store cannot compute or check such an id. The only faithful substitute, a hash-consed Ident, is a *store-local* name: after `gc` removes an object, re-putting the same content yields a **new** id (Inv-NORES forbids reviving the old one), whereas A1 requires the same id. On a bounded-arity fragment with store-local ids, everything else is constructible: hash-consing, CAS refs with reflog, `merge_bases` with criss-cross, GC with pins, and crash atomicity through FS-16. That fragment is encoded in Lean but **not checked** (Lean work was stopped, §6) |

**Isolation caveat (PROTOCOL Stage A).** The sealed set v2 was committed by hash on 2026-12-10, before the freeze, and was disclosed only afterwards. Sealing is not an enforced access control, and the model's prior knowledge of git was not removed. The construction uses only FS¹¹. No frozen file or existing file was changed. P-A1 was built on its own. Its `MediumD` lemma is challenge-independent and is also cited by P-A2 and P-A3.

## 1. Subject (FS-13) and interpretation choices

**The literal subject `S_git`.**
- Entities: objects, which are blobs, trees and commits.
- Relations: `Blob(x, bytes)`, `Ent(t, name, kind, x)`, `Cmt(c, tree, meta)`, `Par(c, pos, p)`, `Ref(name, c)`, `L(c)`, `P(x)`.
- Invariants: I1–I4 as L₀ sentences. I3 is acyclicity of `Par`, which is a TC sentence.

The operations are A1's, and the trouble is in their *arguments*:

| Op | A1 argument | FS-13 argument domain | Expressible? |
|---|---|---|---|
| `put(Blob(b))` | a byte string | `(Str)` | yes |
| `put(Tree(entries))` | a finite map `name ↦ (kind, id)` of **any** size | tuples of atoms only | **no** (only for a fixed size `m`) |
| `commit(tree, parents, meta)` | an ordered list of **any** length | tuples of atoms only | **no** (only for a fixed maximum) |
| `update_ref(name, expected, new)` | `expected ∈ CommitId ∪ {absent}` | `(Str, Bool, entity, entity)`, with a flag for `absent` | yes |
| `gc()` | — | `()` | yes |
| `merge(c1, c2)` | two commits | `(entity, entity)` | the arguments, yes; the result: §3.2 |

FS-11.2 M-in mentions "sequences to (position, element) relations; sets to relations". FS-13's `Arg_o`, FS-7's `Asig` (storable sorts) and the Lean model (L-70) give that clause no counterpart, as round 1 found for C4/BI-6. A witness cannot carry the entries either. `W_K(θ, F, arg)` is a function of the S-argument, which would have to contain them already, and under A2 (soundness against non-cooperation) an unverified witness would let any principal store a tree that is not the one named in the argument.

**Identity.** A1 says `id(o) = H(enc(o))`, a fixed function of content, with CR as the only permitted use of `H`. Three readings are possible:
- **Str ids computed by the client** (`id` passed as a `Str` argument or witness): the program cannot check `id = H(enc(o))`, because Β₀ has no hash. A non-honest `put` would bind a wrong id to content, and A2/A3 of FS-14 then fail. Correctness would rest on an unspecified external system (PROTOCOL frozen-core rules).
- **Ident ids by hash-consing** (`put` returns the existing object with equal content, else a minted Ident): this is faithful *while the object is stored*, and it is what FS-13 entities support. After `gc` it diverges from A1. A client that kept `id(o)` and re-puts `o` gets a different Ident, so the old id names nothing (`Refs.reput_new_id`: the re-put commit is 55, not 51; **unchecked**). A1's "two puts of equal objects are the same object" fails across collection, and making ids demonic would widen A1's outcome set (forbidden by G5).
- **Never collect object names**: this contradicts `gc`.

So the literal subject is not accommodated. The analysis below accommodates the **fragment** `S_git^frag`. It has trees with one or two entries (`put_tree1`, `put_tree2`, names sorted, the canonical encoding), commits with at most two parents (`np ∈ {0,1,2}`), and store-local Ident ids. It also adds a session argument `sess` to `put_*`/`commit` and the operation `unpin(sess)`, which make the GC pins `P` part of the interface; A1 leaves `P`'s mechanism to the accommodation.

**Interpretation choices (fragment).**
1. **Reflog policy:** keep every previous value of every ref (`L` grows; A1 allows any declared policy).
2. **Merge policy (A1 requires a declaration):** (i) reject with `AmbiguousBase` when `|merge_bases| > 1`.
3. **`update_ref` conflict is a success outcome returning `Conflict(R(name))`.** FS-13 failure labels carry no values, and A1's conflict carries the current value.

## 2. Template `K_git` (fragment)

**Heads** (one MO1, frozen):
- `Blob(x, b)` 7, `Tree(t)` 8, `Ent(t, name, kind, child)` 9;
- `Cmt(c, tree, meta, np)` 10, `Par(c, pos, p)` 11;
- `Ref(name, c)` 12, `Log(ev, name, old)` 13 (the reflog), `Pin(x, sess)` 14.

**Programs** (15–21), all L₀ with no witnesses:
- **`put_blob(b, s)`** (hash-consing): the invention query mints `z` iff `¬∃x Blob(x, b)`. It inserts `Blob(z, b)`, and pins either the existing object or `z` under `s` *in the same commit*. Out: the object with content `b` on the post-state.
- **`put_tree1` / `put_tree2`**: the same pattern, with "the tree whose entry set is exactly this one". Guards: `Missing` (each child exists with the stated kind) and `Unsorted` (`n1 < n2`).
- **`commit(tree, np, p1, p2, meta, s)`**: guard `Missing` (the tree exists, `0 ≤ np ≤ 2`, the first `np` parents are commits). It hash-conses on `(tree, meta, np, parents)` and inserts `Cmt(z, …)` and `Par(z, i, p_i)` for `i < np`.
- **`update_ref(name, absent, expected, new)`**: guard `NotCommit`. `casOk := (absent ∧ ¬∃c Ref(name, c)) ∨ (¬absent ∧ Ref(name, expected))`. On `casOk` it mints the reflog event `z`, replaces `Ref`, and adds `Log(z, name, expected)` when the old value existed. Out: `[{z}, {R(name)}]`. A non-empty first set means `ok`, otherwise `Conflict(R(name))`. The minted event carries the success bit, because `Out` reads only the post-state (round-1 limit 5).
- **`gc()`**: deletes every `Blob`, `Tree`, `Ent`, `Cmt`, `Par` fact of an object not reachable from `ran(Ref) ∪ ran(Log) ∪ dom(Pin)`. Reachability is L₀ `TC` over the edges `Ent`, `Cmt.tree` and `Par`.
- **`unpin(s)`**: drops the session's pins.

**Observers.** `ref(name)`, `objects()`, `log()`, and `merge_bases(c1, c2)`. The last is the maximal common ancestors: `anc(c, a) := a = c ∨ TC_Par(c, a)`, and maximality is `¬∃b ≠ a` with `b` common and `a ∈ anc(b)`.

## 3. Obligations

### 3.1 FS-14 clauses for the fragment (τ = frozen, ν = strict, κ = opaque)

| Clause | Argument | Status |
|---|---|---|
| A0 | One meta-commit; `α(σ₀)` is empty | IA (`install_ok` written, unchecked) |
| A1 | `α` reads `V_K` and is equivariant (ids are Idents) | IA |
| A2 | Every program effect is one S-outcome. Hash-consing means "no new object" when content exists, which is S's `put` | IA; run written, unchecked |
| A3 | Guards follow S's failures (`Missing` > `Unsorted`; `NotCommit`) | IA |
| A4 | `merge_bases` and `ref` equal S's observers | IA; `Refs.bases` (unchecked) |
| A5 | New entities are exactly the minted objects and reflog events | IA |

### 3.2 A1's obligations

| Obligation | Status |
|---|---|
| I1 closure | IA: `put`/`commit` guards require the children/parents/tree; `gc` deletes only unreachable objects, and refs, reflog and pins are roots, so nothing reachable from `R ∪ L` loses a child |
| I2 immutability | IA: no program deletes or changes an object fact except `gc`, which deletes whole objects |
| I3 acyclicity, *derived* | IA + lemma: a new commit is a minted Ident. Inv-FRESH (FS-8, MC in the core) says it occurs in no pre-state fact. Its `Par` edges go to existing commits. `PA1.Acyclic.acyc_extend` (adding a fresh source preserves a strictly decreasing rank), `acyc_no_cycle` and `acyc_sub` (gc only deletes) close the induction. **Lemma written, not checked**; "every reachable `Par` relation is built this way" is read off the program text (informal) |
| I4 refs point to commits | IA (`NotCommit`); MC-inst written (`Refs.cas`) |
| CAS: exactly one of two equal-`expected` updates succeeds | IA from linearisability (FS-2.8) and atomicity; `Refs.cas` (unchecked) |
| `merge_bases` with more than one element | `Refs.bases`: two bases for the criss-cross merges 53, 54 (unchecked) |
| `merge3` laws M1–M4 | Laws of A1's function itself, true by its definition [IA]. **Not encoded.** Path-wise merge over *full paths* needs path strings, and L₀ cannot concatenate (L-12). A node-wise recursive formulation (one minted node per `(b, x, y)` triple via the invention query) is plausible in one invocation [IA] but unbuilt. Its conflict result, a set of paths (sequences), would be a nested `Out` value |
| `merge` determinism | IA: observers are functions of `F|V_K` |
| Structural sharing: one changed path of depth `d` adds at most `d + 2` objects | Fragment run: a change at depth 2 adds exactly 4 objects; the sibling blob is shared (`Refs.sharing`, unchecked). Space O(s + k(d+2)·maxnode): each new tree node copies its entries |
| `update_ref` writes O(1) blocks | O(1) facts (≤ 3) and O(1) E₀ (ground keys). **Blocks: not expressible in FS-12; Θ(\|σ\|) with the proved backends** (see P-A2 §5; the same analysis applies) |

### 3.3 Persistence obligations (§0 and A1's failure semantics) against FS-16

| Obligation | How | Status |
|---|---|---|
| Medium D | D = FA-2's crash relation, barrier = FA-1 | **MC** (`PA1.MediumD.D_iff_crashSubset`) |
| D_T with SA | Outside FA-2 (no torn blocks) | Open / informal (P-A2 §3.3) |
| `R′(name) ∈ {before, after}` of the last in-flight `update_ref` | `update_ref` is one commit; SC-1 + `crash_event` | Generic lemma MC (existing `Persistence.crash_event`); A1 instance `Refs.update_ref_crash_all` **written, unchecked** |
| Success only after durable | D3 (ack at `ackAt`, MC-T26(f) on L0E) | MC (existing) + IA |
| Orphans allowed | Objects of a committed but unreferenced `put` persist until `gc`; a discarded state's objects vanish whole (D1) | IA |
| I1–I4 after recovery | Recovery resumes at a committed (reachable) state (MC-T26(a), `persist_safeE`); I1–I4 hold in reachable states [IA] | MC + IA |
| `O′ ⊇ closure(ran(R′) ∪ L′)` | I1 in the recovered state | IA |
| **GC race** | `P` = the `Pin` facts. Each `put`/`commit` pins its result *in the same commit* that creates or finds it. So from the moment the client holds an id, that id's closure is a GC root until `unpin(s)`, which the client issues after its `update_ref`. `update_ref` itself rechecks the closure (`NotCommit` + I1). Hence no object reachable from the resulting `R` is ever removed. Correctness of the protocol [IA]; pins surviving `gc` and unpinned side commits removed (`Refs.gc_run`, unchecked). Crashes: pins are durable facts, so they survive with their objects (D1) |
| Concurrent CAS | Linearisable stream (FS-2.8) + FA-5 | IA |
| G3 assumptions | FA-1..FA-7 (FA-4's unbounded address space and FA-5 seriality are extra beyond D; see P-A2 §3.3). CR is **not** used, because the fragment has no hash | Declared |

## 4. Costs (fragment; FS-12, χ = coop; L-96: nc unvalidated)

**`put_*`, `commit`, `update_ref`, `unpin`.** O(entry count) E₀, since every atom has a ground key. Hash-consing a tree as written checks "exactly these entries" with a negated scan of the candidate's entries, so it is O(entries) per candidate. Finding candidates needs an index on `(name, kind, child)`, which FS-12.7's per-column-subset hash indexes provide.

**`gc`.** As written it evaluates the `reach` TC once per object fact, which is O(objects × reachable graph), so it is polynomial. A single mark pass would be O(graph). L₀ has no shared subresult either way (the same `let` problem as P-A2 §4). A1 states no `gc` bound.

**`merge_bases`.** It uses TC over `Par`, and FS-12.7 charges it as the search it is.

**Blocks.** The same as P-A2 §5.

**Storage.** Θ(objects · arity) plus the reflog.

## 5. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information preservation | **Fails for the literal subject**: trees and parent lists of unbounded size cannot be passed in. Complete for the fragment |
| 2 | Identity preservation | **Fails**: identity is a store-local name, not `H(enc(o))`; equal content re-put after `gc` gets a new id (Inv-NORES). Holds while stored (hash-consing) |
| 3 | Relationship preservation | Tree→child, commit→tree and commit→parent (ordered) are stored; ancestry is TC |
| 4 | Operational completeness | `put`/`commit` only at bounded arity; `merge3`/`merge` not encoded |
| 5 | Semantic correctness | Fragment: IA, run written but unchecked |
| 6 | Invariant preservation | I1, I2, I4 IA; I3 derived from Inv-FRESH (lemma unchecked) |
| 7 | Composability | Sealed frozen heads; refs are readable by other extensions |
| 8 | Computational complexity | O(1)/O(entries) per op (coop); `gc` polynomial as written |
| 9 | Storage complexity | Structural sharing holds (d + 2); blocks per commit Θ(\|σ\|) with the proved backends |
| 10 | Failure semantics | FS-16 gives A1's ref atomicity and durability for every admissible backend (generic MC; instance unchecked); GC race closed by pins created atomically with objects; D_T open |

## 6. Machine-checked artefacts

- **Checked:** `formal/lean/Quintessence/Validation/PA1/MediumD.lean` (`D_iff_crashSubset`, `D_is_fmReorder`) with the watchdog (`scripts/leancheck.ps1`, 20 GB cap, 5 GB free-RAM floor): **peak 232 MB, 3 s, 0 errors**. A `set_option linter.unusedSectionVars false` line was added after the check.
- **Written, not checked:** `PA1/Refs.lean` and `PA1/Acyclic.lean`. Lean work was stopped, per the brief, when the watchdog killed `PA3/Log.lean` for low free RAM (`lowfree`, peak 14 588 MB). They contain:
  - `install_ok`, `puts_out`, `sharing` (idempotent `put`, d + 2);
  - `cas`, `bases`, `gc_run`, `reput_new_id` (the identity divergence);
  - `allOk`, `git_reachable12`, `update_ref_crash_all` (backend-generic crash during CAS);
  - `acyc_extend`, `acyc_no_cycle`, `acyc_sub`.

  Each file says "NOT CHECKED" in its header.
- No `sorry`, `admit`, `axiom` or `native_decide` anywhere. Nothing is `#guard`-only.

**Open:**
- unbounded trees and parent lists (inherent);
- content-derived ids (inherent);
- `merge3`/`merge`;
- every fragment theorem above;
- a proved incremental backend;
- D_T;
- χ = nc.

## 7. What this says about the foundation

- **Positive.**
  - Content identity *within* a store is native: hash-consing in one invocation, with minting decided by an L₀ invention query.
  - CAS with a returned current value, the reflog and GC pins are all single-invocation programs.
  - Crash atomicity of ref updates comes from FS-16 for every admissible backend, under a crash model proved equal to the challenge's D.
- **Negative.**
  - FS-13's atom-only arguments (L-70) block the most basic operation of a content-addressed store, `put` of a tree. It joins C4, BI-2, BI-5 and BI-6 (round 1) and P-A3 (this round) among the challenges that fail on structured arguments.
  - Β₀ has no hash (L-12), and Ident identity is store-local and never revived (Inv-NORES). So **location-independent, content-derived names**, the defining property of content addressing, cannot be had. This is a new limitation type, not seen in round 1: Inv-NORES, a core *safety* invariant, is what makes content identity unstable across reclamation.

> **Orchestrator verification (2026-12-14).** Re-checked one file at a time with `scripts/leancheck.ps1` (20 GB cap; stops when free RAM < 5 GB):
> - `PA1/MediumD.lean`: 0 errors (agent run, 232 MB).
> - `PA1/Acyclic.lean`: 0 errors, 251 MB.
> - `PA1/Refs.lean`: **not certified**. Stopped at the free-RAM floor (peak 14.5 GB, 221 s). Its facts remain unverified.
