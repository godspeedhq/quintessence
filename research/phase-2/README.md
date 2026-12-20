# Phase 2: preserving memory-based structures through I/O

*Opened 2026-12-20. **Status: WP1–WP6 done; phase report [`PHASE-2-REPORT.md`](PHASE-2-REPORT.md); independent statement audit [`AUDIT.md`](AUDIT.md).** The directive is in [`DIRECTIVE.md`](DIRECTIVE.md) (verbatim). Phase 1 is closed; see `research/FINAL-REPORT.md`, Addendum B. An earlier framing of phase 2 ("an ordered key-value core plus essences", H-021) is folded in as work package WP5. Its four mapper batches are committed, and its audit was paused at the user's request before it wrote anything.*

## Scope

- Durability, recovery and partial failure are **back in scope**. H-020's amendment A1 does not carry over.
- Lean conventions are unchanged: Lean 4.36 core, no Mathlib, and no `sorry`, `admit`, user `axiom` or `native_decide`. Each file is checked one at a time with `scripts/leancheck.ps1` under the lock.
- **Hard stop:** WP1–WP6, then the phase report. No open-ended continuation without the user's say-so.

## Limitation taxonomy (applied to every negative result)

| Class | Meaning | Example |
|---|---|---|
| **Representational** | No preserved encoding can let the structure's observations be reconstructed | Impossible by WP2 if the encoding is injective on observational classes |
| **Operational** | The semantics cannot be kept under failure or concurrency: atomicity, isolation, durability | Lost writes defeat every mechanism (F-010 `lostFlush_no_durability`) |
| **Computational** | Semantics are kept, but a cost guarantee (I/O, round trips, space) cannot be | Pointer chasing on paged memory |
| **Implementation** | A limit of a particular system, removable without changing the abstraction | FoundationDB's 10 MB / 5 s transaction limits |

## Hypotheses taken from the diagram, to challenge

- **D1.** A *memory abstraction* (state, operations, invariants) is the right middle layer. The alternatives are to preserve the derived structures directly, or to preserve only operation histories.
- **D2.** *Preserve* and *Reconstruct* are the only interfaces needed. The challenge is that if logical memory need not fit in RAM, reconstruction must be partial and on demand (paging), and preservation must be incremental.
- **D3.** Derived structures depend only on the memory abstraction. The challenge is that their cost guarantees may depend on physical layout (locality), so the layering may leak for cost but not for meaning.
- **D4.** Durability, locality and recovery belong to one generic layer. The challenge is that locality may be structure-specific while durability and recovery are generic.

## Work packages

| WP | Question | Method | Builds on |
|---|---|---|---|
| WP1 | Definitions | Lean: memory machine `(S, Op, step, obs)`; invariants; preservation scheme (encode, or a log of operations); reconstruction; faithfulness as observational equivalence | `Spec.lean`, `Persistence/Abstract.lean` |
| WP2 | **Minimum information** | Lean. Sufficiency: preserving the observational-equivalence class (Myhill–Nerode quotient) is enough. Necessity: any faithful scheme determines that class. Equivalence of snapshot, operation-log and checkpoint-plus-log schemes | WP1 |
| WP3 | **Partial failure** | Lean: instantiate F-010's contract for memory machines. The recovered state is the state after a committed prefix, invariants hold after recovery, and acknowledged operations survive | F-010 |
| WP4 | **Bounded memory and I/O** | Lean: logical memory in pages with a k-frame cache and *any* eviction policy gives the same observations as unbounded memory, given write-back. Ordering with the write-ahead log keeps WP3. Cost: the external-memory model (Aggarwal–Vitter), with known lower bounds cited rather than reproved | WP1, WP3 |
| WP5 | **FoundationDB** | Lean: model an ordered transactional KV and implement paged memory on it, with a refinement theorem. Then show that indirection plus one small commit publishes a state of any size atomically, which makes size limits an implementation limit. Then classify H-021's four mapper batches by the taxonomy, and resume the paused audit under these rules | H-021 batches |
| WP6 | **Essences, only if demonstrated** | A candidate is admitted only if WP5 shows a genuine foundational deficiency that is operational, not implementation-level. Established structures are preferred, for example commutative monoids or semilattices for conflict-free merges, and total orders for commit stamps. Each is formalised in Lean | WP5 |
| — | Phase report | Answers to the four questions; verdicts on D1–D4; the smallest sufficient family; the Lean ledger | all |
