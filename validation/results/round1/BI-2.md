# BI-2: Bisimulation-Canonical Store BC(L) (blind invention B2) against C-4.12 v1

| Item | Value |
|---|---|
| Frozen version | C-4.12 v1, `foundations/frozen/C-4.12-v1/C-4.12.md`, tag `freeze/C-4.12-v1` (commit 3b97afc) |
| Challenge | B2 of `validation/disclosed/blind-invention/inventions-v1.md`; family parameter: label set L |
| Lean | `formal/lean/Quintessence/Validation/BI2/`: one module per run step, `Quintessence.Validation.BI2.S*` (18 files: `SInstallOk`, `SMkD`, `SMkE`, `SSameDe`, `SMkCO`, `SMkP`, `SSamePo`, `SMkBound`, `SMkUnbound`, `SLinkDd`, `STr5`, `SSameEo`, `SSat5`, `SUnbindE`, `SNodes6`, `SUnlinkOo`, `SAfter7`, `SLinkUnbound`). This is a concrete run on L0E under the favourable reading. Each file was checked alone with `scripts/leancheck.ps1` (8 GB cap): all 18 pass, **peak 1,433 MB** |
| **Outcome** | **Not accommodated (inherent)**, for every L. The cause is the argument format: B2's `mk`/`mkCyclic` take an unbounded list, and `sat` takes a formula. The **identity core** of B2 (bisimulation normalisation, re-identification on `link`/`mk`, GC) **is** realisable with the frozen mechanisms: concrete run kernel-checked step by step, correctness informal (§3) |

Isolation caveat (PROTOCOL Stage A): the sealed file was outside the repository and its hash was committed before the freeze. That does not prove the file was never read, and it does not remove the model's prior knowledge of AFA and partition refinement.

## 1. B2 as an FS-13 subject, and where it fails to be one

**Choices.**
- Names `Nm = Str`.
- Labels: L is injected into `Str`. When `L ≠ Str`, an argument label outside L fails with the presentation label `BadLabel`, lowest priority.
- **Nodes are not entities.** B2 says no observation returns node identities, and names, not nodes, are what clients hold. So nodes are presented as `Int`, and `ents(s) = ∅`.
- Every operation's outcome set is demonic over node numbering: `s′ ∈ o(s, arg)` iff `s′` is isomorphic, by a name-preserving isomorphism, to `norm(pre(s, arg))`. This is faithful to "there are no stable atomic keys at all".
- `τ_BC = {Node(x : Int), Tr(x : Int, l : Str, y : Int), Bind(a : Str, x : Int)}`.
- `Inv_S` = I1 and I2. Both are L₀ sentences: I1 is `∀x y. x = y ∨ NB(x, y)`, with `NB` the least fixpoint of non-bisimilarity (IFP); I2 uses TC.
- `same(a, b)` is false unless both names are bound.

**Arguments FS-13 cannot carry.**
- `mk(a, [(l₁, b₁), …, (l_k, b_k)])` and `mkCyclic` take a list of unbounded length k.
- `sat(a, φ)` takes a Hennessy–Milner formula.

FS-13 says `Arg_o` and `Arg_q` are **tuples of storable values**. FS-7 gives a program a fixed-length `args` list (its `Asig`). M-op needs one installed program per S-operation, and the installation script is finite (FS-11.1), so a family `mk_k`, k ∈ ℕ, cannot be installed. M-in and L-70 mention sequence- and set-valued arguments, but the frozen text gives them **no delivery channel**: FS-7 has none other than the witness, and M-obs gives observers only `$i`.

**Strict reading (the frozen text as written).** B2 is not an FS-13 subject: `mk`, `mkCyclic` and `sat` have no faithful presentation. Encoding the list or the formula as one atom does not help:
- **`Str` codes cannot be decoded.** Β₀ has only `=`, `<`, `len` on `Str` (L-12).
- **`Int` codes cannot be decoded by an observer [IA].** Fix the state, the query and its constants, and let the code `n` grow. Every atom of a fixed L₀ query that mentions `n` has the form `k·n + c ⋈ 0` with bounded `k` and `c`. So for `n` above a threshold that depends on the state, the query's answer is constant in `n`. `sat` cannot be: at a deadlocked node, the codes of `¬^j ⊤` alternate in truth value with `j` and are unbounded, because the encoding is injective.
- **`Int` codes for `mk` (invocations)** could be decoded only through a witness chain whose partial values grow, which is super-linear in cells. That breaks the linear witness cap (FS-7 step 3, L-27) on long lists [IA; open as a lower bound].

So no template accommodates B2 under the frozen text. This is **inherent**: a limitation of the candidate (FS-13's argument format; L-70), not of the construction.

**Favourable reading (recorded, not used for the outcome).** Suppose collection arguments are delivered as witness relations (`WIT_j`) and `sat` is a family of observers `sat_φ`, one per φ. Then:
- **Infinite L:** still not accommodated. `mk(a, [(l₁, b), …, (l_k, b)])` with k distinct labels and one bound name succeeds in S. Its witness has about k tuples, while the state has one binding. For k large enough, `‖w‖ > β₀ + β₁‖args‖ + β₂‖F|Rd‖` and the core answers `tooLarge`, so A3(a) fails (FS-7 step 3, L-27).
- **Finite L:** accommodated (informal), provided the successor list is taken as a **set**. B2's semantics reads only the set. With a list, duplicates break the witness cap the same way. The construction is §2–§3. Even here the reading strains M-in's "in is injective" and A2's "invocation of τ(o) on in(arg)", because part of `in(arg)` would sit in the witness.

## 2. Template `K_bc` (favourable reading, finite L)

This is the template checked in Lean (L = {"l", "m"}). It is frozen, **opaque** and strict.
- **Heads:** `Node(x : Ident)`, `Tr(x : Ident, l : Str, y : Ident)`, `Bind(a : Str, x : Ident)`. Script: one meta-commit; mint list `[Node, Tr, Bind, mk, mkC, link, unlink, unbind]`.
- **Raw store.** K never quotients. `mk`/`mkCyclic` mint one fresh raw node (invention query `{() : ⊤}`), bind `a` to it, and insert `(z₁(), l, r(b))` for each witness pair, plus `(z₁(), l, z₁())` for each self label.
- **Bisimilarity on demand:** `bis(x, y) := ¬[IFP_{NB,(x,y)} ∃l x′. Tr(x,l,x′) ∧ ∀y′.(¬Tr(y,l,y′) ∨ NB(x′,y′)) ∨ (symmetric)](x, y)`. The body is positive in NB, so the IFP is the least fixpoint, whose complement is the largest bisimulation.
- **`link(a, l, b)`** inserts `(x, l, r(b))` for **every raw x bisimilar to r(a)**.
- **`unlink(a, l, b)`** deletes `(x, l, y)` for every raw `x ~ r(a)` and `y ~ r(b)`.
- **`unbind(a)`** deletes the binding and garbage-collects the raw nodes, and their transitions, that no other binding reaches (TC).
- **Guards:** `Bound` > `Unbound` > `BadLabel`, as B2 orders them.
- **Observers:**
  - `same := {() : ∃x y. Bind($1,x) ∧ Bind($2,y) ∧ bis(x,y)}`, decoded with `bool`;
  - `labels := {l : ∃x y. Bind($1,x) ∧ Tr(x,l,y)}`, decoded with `set`;
  - `sat_φ := {() : ∃x. Bind($1,x) ∧ φ*(x)}`, where `φ*` is the standard modal translation, decoded with `bool`.
- **α(θ, σ) :=** the canonical form of `norm(raw graph of F|V_K, Bind)`, with nodes numbered canonically. α contains no Idents, so A1(iii) equivariance and A1(iv) are trivial. `rz` maps each invocation of `τ(o)` to `(o, args ⊕ witness set)`, and every other commit to `stutter`.

**Lemma R (informal).** Let `q` map each raw node to its class in `S := α(σ)`. Then `q` is a **functional bisimulation** from the raw graph onto S, and K's update of each operation keeps it one onto `pre_S(s, arg)`:
- `link` gives each raw `x` with `q(x) = q(r(a))` exactly the new successor class `q(r(b))`.
- `unlink` removes exactly the successors in class `q(r(b))` from exactly the raw nodes in class `q(r(a))`.
- `mk` extends `q` by mapping the fresh raw node to the fresh S-node.
- GC removes only nodes that no binding reaches.

A functional bisimulation preserves `norm` up to a name-preserving isomorphism. So A2 holds. Because raw bisimilarity equals `q`-equality, A4 holds for `same`; `sat_φ` holds by bisimulation invariance of HML (Hennessy–Milner); `labels` holds because q preserves label sets.

**A finding about B2's own text.** B2's identity paragraph says "`unlink` can separate them again". Under B2's operational definitions this is false. After a merge `r(a) = r(b)`, every operation acts on nodes, so `a` and `b` stay identical until one of them is rebound. K follows the operational definitions, and the concrete run checks the merge side.

## 3. Proof obligations and status

| Obligation | Status |
|---|---|
| Installation admitted on L0E (A0(i), one allocator choice) | **machine-checked** (`install_ok`) |
| Re-identification at creation: two deadlocked `mk` are `same`; `mk(p,[(l,o)])` with `o = Ω` gives `same(p,o)` | **machine-checked** (`same_de`, `same_po`) |
| `link(d,l,d)` acts on the alias `e` too (raw nodes 15 and 16) | **machine-checked** (`link_dd`, `tr5`, `same_eo`) |
| `sat_φ` on modal formulas, `labels` | **machine-checked** on instances (`sat5`) |
| GC on `unbind` | **machine-checked** (`unbind_e`, `nodes6`) |
| `unlink` on a class removes the loop from every raw member | **machine-checked** (`unlink_oo`, `after7`) |
| Failure labels `Bound`, `Unbound` | **machine-checked** (`mk_bound`, `mk_unbound`, `link_unbound`) |
| Reachability of the run on L0E | **by inspection**. Every step is a kernel-checked theorem from an explicitly written pre-state, and each post-state is literally the next pre-state, except `σ5`, which is defined as the result of `link_dd`. The chain is not packaged as one `ReachableL` term, because modules cannot import one another under the no-`lake build` rule |
| A1–A5 for all K-reachable states and all allocators (Lemma R; HML invariance) | informal |
| Obligation 1 (`same` = bisimilarity, including cycles): IFP lfp of NB | informal (standard), instances machine-checked |
| Obligation 2 (confluence): K never merges, so there is no merge order | by construction |
| Obligations 4, 5 (GC unobservable; laziness): K is lazy (raw) and α quotients | informal (Lemma R) |
| Strict reading: no FS-13 presentation; `Int` codes for `sat` eventually constant | informal |

## 4. Evaluation dimensions (favourable reading, finite L)

| # | Dimension | Finding |
|---|---|---|
| 1 | Information | Raw graph plus bindings determine `norm` |
| 2 | Identity | Bisimulation identity is realised **extensionally at query time**; no stable keys, as B2 intends. Merges are observable through `same` immediately after `mk`/`link` (checked) |
| 3 | Relationships | Transitions and bindings stored directly |
| 4 | Operational completeness | Complete under the favourable reading; **incomplete under the frozen text** (§1) |
| 5 | Semantic correctness | Informal (Lemma R) |
| 6 | Invariants | I1 and I2 hold of α by construction (α normalises). K is opaque, so T2 is not required. A transparent variant is sketched under §5 |
| 7 | Composability | V_K is frozen-closed. FS-9.6 vertical composition is conjectural in the spec |
| 8 | Computation | See §5 |
| 9 | Storage | See §5: the raw design is **not** bounded in n |
| 10 | Failure semantics | Labels and priorities as B2; atomic failure is the core's (FS-2.8) |

## 5. Costs (FS-12; χ = coop only, since χ = nc is unvalidated, L-96)

- **Raw design (`K_bc`, the one run in Lean).** It is correct but **has no polynomial grade** [IA, counterexample family]. Repeat `mk(x_i, [])`, `link(y, l, x_i)`, `unbind(x_i)` for i = 1..k. Then `y` has k raw `l`-edges to k bisimilar dead raw nodes, while `α` stays at constant size. `n = size(α)` (or `n^R`) is O(1) while every `same` pays Θ(k²) or more in IFP work. So no `g(n)` bounds `work_H`.
- **Normalising design (informal sketch).** Store nodes as `Int` and mint a fresh node id as `max + 1` with a query. Each delta query computes NB on the pre-state plus the change, maps each node to the **least `Int` in its class** (an order on `Int` exists in Β₀; none exists on Ident), and rewrites `Tr`/`Bind` to representatives, dropping unreachable nodes (TC). The stored graph is then exactly `norm`, which is strictly transparent, with I1 and I2 as state constraints for T2. Every operation is polynomial in n: the IFP has `O(n²)` pairs and `O(n²)` stages. So the grade is poly(n), against references such as Paige–Tarjan-style refinement at `O(m log n)` per operation. This variant was **not** constructed in Lean.
- Client work (FS-12.11): under the favourable reading `W_K` copies the successor set; it is linear.

## 6. Outcome

**Not accommodated (inherent)** for every label set L. The frozen FS-13/FS-7/FS-11 cannot carry B2's list-valued and formula-valued arguments (L-70 records that such arguments are not encoded). Encodings into atoms cannot be decoded: by observers for `sat` [IA], and within the witness cap for `mk` [IA, open lower bound]. **Supplementary:** under a favourable reading of M-in, finite L is accommodated (informal; concrete run kernel-checked step by step, opaque, no grade for the raw design, poly for the sketched normalising design), and infinite L is still not (witness cap, L-27). Stage E classification: **missing primitive** (a structured-argument channel), not insufficient logical expressiveness, because the bisimulation core is L₀-definable.
