# BI-1: Flat Torsor Graph FT(G) (blind invention B1) against C-4.12 v1

| Item | Value |
|---|---|
| Frozen version | C-4.12 v1, `foundations/frozen/C-4.12-v1/C-4.12.md`, tag `freeze/C-4.12-v1` (commit 3b97afc) |
| Challenge | B1 of `validation/disclosed/blind-invention/inventions-v1.md`; family parameter: a group G |
| Lean | `formal/lean/Quintessence/Validation/BI1/`: `Quintessence.Validation.BI1.Group` (group facts and template), one module per run step `Quintessence.Validation.BI1.S*` (29 files: `SInstallOk`, `SAddVA`…`SVerts9`), and `Quintessence.Validation.BI1.GuardPath` (`#guard` only). Template `K_ft` for **G = S₃**; concrete run on L0E. Each file was checked alone with `scripts/leancheck.ps1` (8 GB cap): all 31 pass, **peak 6,937 MB** (`SAssertBc`) |
| **Outcome** | **Accommodated (informal)** for **every finite group G**, with vertex handles presented as `Str` (§1). Frozen, strictly transparent, strict, χ = coop, grade **poly(n)** (informal). For infinite G nothing is claimed (§6). If vertex handles are presented as Idents, the result is **not** accommodated (§1, variant) |

Isolation caveat (PROTOCOL Stage A): the sealed file was outside the repository and its hash was committed before the freeze. That does not prove the file was never read, and it does not remove the model's prior knowledge of weighted union-find and gain graphs.

## 1. B1 as an FS-13 subject `S_FT(G)`, for a finite group G

**Choices made in the presentation**
- **G** of order m, elements encoded as `Int` 0..m−1, with 0 = 1_G. The multiplication and inverse tables are fixed data of the *subject*, and they enter the *template*, never the core.
- **Vertex handles `U = Str`.** B1 says "a countable universe of vertex handles" chosen by the client (`addVertex(v)`, which fails with `Exists`). So handles are storable atoms. The **variant `U = Ident`** (handles as FS-13 entities chosen by the client) is **not accommodated by any K** [IA, from machine-checked invariants]. `addVertex(REL)` succeeds in S, since REL is an allocated genesis Ident. But A1(iv) puts every entity of α at a value position of `F|V_K`, and Inv-ENT (FS-8; `C412.E.*`) forbids genesis Idents and `OP`/`GUARD`/`GRANT` subjects there. Independently, FS-7 step 8 (`dead`) rejects any written Ident that is not live in `Rd` or minted. Client-chosen entity handles are therefore a limitation of the candidate. They are sound only for entities the core itself mints, as in `S_GR`.
- **Edge identifiers are entities** minted by `assert` (B1: "add a fresh edge e"). `assert` **returns e** (interpretation): otherwise no client could ever name an edge to `retract`, because no observer returns edges.
- `τ_FT = {Vert(v : Str), Edge(e : entity, s : Str, t : Str, g : Int)}`; `ents(s) = {e : Edge(e, …)}`.
- `Inv_FT`:
  - (1) `e` is a key of `Edge`;
  - (2) endpoints are vertices;
  - (3) `g ∈ {0..m−1}`;
  - (4) **flatness**, as the L₀ sentence `¬[IFP_{X,(u,y,h)} …](ε, ε, −1)` of §2. For finite G, flatness **is** L₀-expressible: the holonomies of walks from each u form an IFP over `V × V × G`.
- `init` = empty.

| Op | Arg | Ret | Fail (priority) | Outcome |
|---|---|---|---|---|
| `addVertex` | `(v : Str)` | `()` | `Exists` | add `Vert(v)` |
| `assert` | `(u : Str, v : Str, g : Int)` | entity | `Unknown` (u or v ∉ V) > `BadElem` (g ∉ 0..m−1, presentation label) > `Conflict` (conn(u,v) ∧ rel(u,v) ≠ g) | for every `e ∉ ents`: add `Edge(e,u,v,g)`, return e |
| `retract` | `(e : entity)` | `()` | `Unknown` | remove e |
| `removeVertex` | `(v : Str)` | `()` | — (B1 gives no failure; v ∉ V is a no-op) | remove v and its incident edges |

| Observer | Out |
|---|---|
| `rel(u, v)` | set of `Int`, size ≤ 1 (`∅` = ⊥) |
| `conn(u, v)` | `Bool` |
| `verts()` | set of `Str` |

`rel(u, u) = {0}` iff `u ∈ V`.

## 2. Template `K_ft(G)` (τ = frozen; strictly transparent; ν = strict)

**Script.** One meta-commit by `p_K`:

`[register([[Str],[Ident,Str,Str,Int]], frozen), installOp(addV), installOp(assert), installOp(retract), installOp(remV), seal ×5, installGuard(funF), installGuard(endF), installGuard(labF), installGuard(flatF)]`

Mint list `[Vert, Edge, addV, assert, retract, remV, c₁..c₄]`. `V_K = V_S = {Vert, Edge}`, η is the identity, and `j_E = (Edge, 0)`.

- **Group data in formulas only.** `mulF(a,b,c) := ⋁_{i<m} (a = i ∧ ⋁_{j<m} (b = j ∧ c = i·j))` and `mulInvF` likewise. These are template formulas of size O(m²); Β₀ and the core are unchanged.
- **Holonomy on demand, with no stored potential.** `Hol_u(y, h) := [IFP_{X,(y,h)} (y = u ∧ Vert(u) ∧ h = 0) ∨ ∃x h′ e w. X(x,h′) ∧ ((Edge(e,x,y,w) ∧ mulF(h′,w,h)) ∨ (Edge(e,y,x,w) ∧ mulInvF(h′,w,h)))](y, h)`. Products are taken **in walk order** (obligation 4). Because nothing absolute is stored, **gauge blindness** (obligation 5) holds even for clients who read raw facts, which FS-2.6 allows.
- **Programs.**
  - `addV`: guard `Exists := ¬Vert($1)`; inserts `Vert($1)`.
  - `assert`: guards `Unknown := Vert($1) ∧ Vert($2)`, `BadElem := ⋁_i $3 = i`, and `Conflict := ¬∃h. Hol_{$1}($2,h) ∧ h ≠ $3`. One invention clause; inserts `Edge(z₁(), $1, $2, $3)`; `Out = {z₁()}`, with `dec := single ∘ out₀`.
  - `retract`: guard `Unknown := ∃s t g. Edge($1,s,t,g)`; deletes that tuple.
  - `remV`: deletes `Vert($1)` and every edge with `$1` as an endpoint.
- **Own state constraints (T2, each `η(I)^post`).** `funF`, `endF`, `labF`, and `flatF := ¬[IFP_{X,(u,y,h)} base ∨ step ∨ (u = "" ∧ y = "" ∧ h = −1 ∧ ∃u′ y′ h₁ h₂. X(u′,y′,h₁) ∧ X(u′,y′,h₂) ∧ h₁ ≠ h₂)]("", "", −1)`.
  - The marker tuple `("", "", −1)` cannot arise from base or step, since `−1 ∉ G` and `mulF` yields only elements of G. So it enters the fixpoint iff two walks with equal endpoints have different holonomy, that is, iff (F) fails.
  - Each constraint holds on empty heads, so the installation check passes.
- **Observers.**
  - `Q_rel := {h : Hol_{$1}($2,h)}`, decoded with `proj₁`;
  - `Q_conn := {() : ∃h. Hol_{$1}($2,h)}`, decoded with `bool`;
  - `Q_verts := {v : Vert(v)}`, decoded with `proj₁`.
- **Remaining template parts.**
  - `in` is the identity, and `W_K ≡ ∅`. B1 needs no witness, so `wit_H = 0` and A6-w is trivial.
  - `α(θ,σ) := (F|Vert, F|Edge)`.
  - `rz` maps each invocation of `τ(o)` to `(o, args)`, and every other commit to `stutter`.
  - `λ(Exists) = {fail "E"}`, `λ(Unknown) = {fail "U"}`, `λ(BadElem) = {fail "B"}`, `λ(Conflict) = {fail "C"}`; `Λ_w = {malformed}`.

## 3. FS-14 clauses

| Clause | Argument | Status |
|---|---|---|
| A0 | The script is one meta-commit from genesis; seals and guards are all by the script; frozen, so no grant can ever meet V_K (Inv-FROZEN) | **machine-checked for one allocator choice** on L0E (`SInstallOk.install_ok`, by `rfl`); all allocators: informal, by the same transport argument as `C44.AccGR.scriptG_run` (only the mint list varies) |
| A1 | α reads `F\|V_K` only; it is defined everywhere; it is equivariant because Idents occur only as edge ids and are carried through; ents ⊆ value positions | informal (immediate) |
| A2 | Only `K_ft`'s sealed programs write V_K (Inv-SEAL; frozen). Each admitted invocation's Δ is exactly S's outcome; the minted edge is fresh (FS-0), which matches S's demonic `e ∉ ents`. Admitted `assert` keeps (F) because the guard rejects every case where (F) would fail, and the state constraint `flatF` enforces it independently (Inv-STATE, `C413.inv_stateE`) | informal; instances machine-checked |
| A3(a) | No guard fires on S-success. `Conflict` is exact: `Hol_u(v,·)` is the set of walk holonomies, a singleton by (F) when connected, empty otherwise. So the consistent redundant `assert` is admitted (obligation 2). The four constraints hold on every post-state of an S-success | informal; instances machine-checked (`assert_redundant_par`, `assert_disc_0`…`assert_disc_5`); the walk case (`assert(a,c,g₁·g₂)` over `a→b→c`) only by `#guard` (`GuardPath`) |
| A3(b) | Guard order equals S's priority; labels as λ | instances machine-checked (`addV_exists`, `assert_unknown`, `assert_bad`, `assert_conflict`, `retract_unknown`) |
| A4 | `Q_rel` returns the set of holonomies, equal to `rel` by Lemma 1 (path independence, obligation 1); `Q_conn`; `Q_verts` | instances machine-checked (`rel_ac`, `rel_ca`, `rel_aa`, `conn_ac`, `verts5`, `rel_ab_7b`, `rel_ab_8b`, `verts9`) |
| A5 | New entities are only the minted edge, which the outcome allows | informal |
| T1 | η is the identity on `{Vert, Edge}`, with `j_E = (Edge, 0)` | by construction |
| T2 | Each of (1)–(4) is enforced by an own state constraint equal to `η(I)^post`; the obligation `c ⇒ η(I)^post` is the identity | by construction |
| Obligation 3 (deletion) | rel is recomputed from the current edges; there is no union-find | instance machine-checked (`retract_17b`, `rel_ab_7b`, `retract_19b`, `rel_ab_8b`: with two parallel a→b edges, retracting one keeps `rel(a,b) = {g₁}`, retracting both gives `rel = ∅`, `conn` false); the same on the a→b→c / a→c walk only by `#guard` |
| Obligation 4 (non-commutativity) | Holonomy multiplies in walk order | machine-checked on S₃: `rel(a,c) = {g₁·g₂}` with `g₁·g₂ ≠ g₂·g₁` (`rel_ac`, `g12_ne_g21`, `s3_nonabelian`); `assert(a,c,g₂·g₁)` → `Conflict` |

**The concrete run.** Every step is a separate kernel-checked theorem (`decide +kernel`) about one `invoke L0E` or `metaCommitRL L0E` commit from an **explicitly written** state:
1. install;
2. `addVertex` a, b, c, and the repeated `addVertex(a)` fails `Exists`;
3. `assert(a,b,g₁)` mints edge 17, and `assert(b,c,g₂)` mints edge 18;
4. `rel(a,c) = {g₁·g₂}`, `rel(c,a)`, `rel(a,a)`, `conn`, `verts`;
5. `assert(a,c,g₂·g₁)` fails `Conflict`; the `BadElem` and `Unknown` cases fail;
6. branch from step 3's first edge: a redundant parallel `assert(a,b,g₁)` mints edge 19; `retract 17` keeps `rel(a,b)`; `retract 19` disconnects; `assert(a,b,g)` is admitted for all six g; `retract` of a dead edge fails `Unknown`; `removeVertex b` removes edge 19.

**Two caveats on what this run shows.**
- **Reachability.** That the steps chain into one run is immediate: each theorem's post-state is, syntactically, the next theorem's pre-state. That chain is **not** packaged as one `ReachableL` term. A single file holding all steps exceeded the 8 GB cap, because each `σₖ` was defined by recomputing the run, and modules are not imported across files under the no-`lake build` rule.
- **Three-edge steps.** The steps on a three-edge state are checked only by `#guard` (Lean's evaluator, not the kernel; `GuardPath`). These are: the redundant assert across the walk a→b→c, followed by retracting 18 and then 19. A kernel `decide` of the first of them exceeded 8 GB. This is weaker evidence than the kernel proofs.

**What is not machine-checked:** A1–A5 universally (every K-reachable state, every allocator) and every G other than S₃. The universal proofs would follow the pattern of `C412/AccEGR.lean` (~900 lines for the simpler `S_GR`). They were not written.

## 4. Evaluation dimensions

| # | Dimension | Finding |
|---|---|---|
| 1 | Information | `(V, E, λ)` is stored verbatim; nothing is lost |
| 2 | Identity | Edge ids are minted Idents, so parallel equal edges are distinct, as B1's multiset semantics requires. Vertex handles are Str atoms. Positions are torsor elements and are never stored |
| 3 | Relationships | Incidence and labels are stored as Edge facts |
| 4 | Operational completeness | All 4 operations and 3 observers |
| 5 | Semantic correctness | Informal; instances machine-checked |
| 6 | Invariants | All four Inv_S clauses are core-enforced state constraints (Inv-STATE), including the global flatness coupling |
| 7 | Composability | K is frozen-closed (`Rd ∪ scope ⊆ V_K`), so FS-10.2(2) gives behavioural fixity. Vertical composition is FS-9.6 [Conj] |
| 8 | Computation | Poly(n), see §5 |
| 9 | Storage | `space_H = O(Σ_f (cells(f) + 2^arity))` = O(n); no auxiliary heads |
| 10 | Failure semantics | Labels and priority as in §1; failure is atomic (FS-2.8) |

## 5. Costs (FS-12)

Let `V = |V|`, `E = |E|`, `m = |G|` (a constant of the family member), and `n = size(α)`.
- **`work_H`.**
  - `assert`'s `Conflict` guard evaluates `Hol` once per `h ∈ D_Int` (`O(m)` values). Each IFP has `O(V·m)` candidates per stage and `O(V·m)` stages, and its body enumerates `x, h′, e, w`, with `mulF` costing `O(m)`. That is roughly `O(V³·E·m⁴)` E₀-steps per `assert`.
  - Step 9 then evaluates `flatF`, an IFP over `V²·m` triples, in `O(V⁴·E·m⁴)` or so.
  - So `work_H = O(n^c)` for a small constant c, [IA] from FS-12.7 rows (IFP), (E), (C), (A1).
- **Reference.** A weighted union-find with potentials handles insert-only workloads in near-constant amortised time. With `retract`, dynamic-connectivity structures carrying group labels (for example Euler-tour trees with lazy left-multiplication) give polylog per operation.
- **Grade.**
  - `A^{frozen,strictly-transparent,strict}_{poly,wc,coop}` holds [IA]. A grade of polylog or 1 is **not** claimed and is unlikely: `flatF` and `Hol` recompute from scratch, and FS-12 has no incremental IFP.
  - Under χ = nc (the default), the claim is **unvalidated** (L-96). Expensive public guards are also a resource-DoS surface (L-15).
- **Observed cost of the formulas.** Kernel evaluation of one `assert` takes 3.5 GB and 34 s with one edge, 6.9 GB and 68 s with two, and exceeds 8 GB with three, on a 3-vertex graph. This is not an FS-12 measurement, but it agrees with the high-degree polynomial above: `flatF` and `Hol` recompute fixpoints from scratch on every commit.
- `wbits_H = O(cells(Δ⁺))`, which is grade 1 against any reference that writes the new edge. `wit_H = 0`. Client work: none.
- Template size is O(m²) (the Cayley table in `mulF`/`mulInvF`). This is per family member and is not charged by FS-12.

## 6. Family coverage

| Parameter G | Status | Reason |
|---|---|---|
| Every finite G (any order, non-abelian included) | **Accommodated (informal)**; machine-checked concrete run for S₃ | §2; the template depends on G only through `mulF`, `mulInvF`, `isElem` |
| G = ℤ, ℤᵏ | not constructed; believed accommodatable [IA sketch] | Maintain a potential head `Pot(v, φ)`. `rel = φ(v) − φ(u)` is an output *term* (Β₀ has `+`/`−`). A disconnected `assert` shifts v's component by a term. `retract` keeps potentials valid. The query cannot compute holonomy directly, because walk sums leave the local domain. This variant stores the gauge, which raw readers can see (B1's obligation 5 is about observers, and FS-14 has no read confidentiality) |
| Other infinite G (free groups, ℚ_{>0}^×, matrix groups) | **open / not claimed** | Β₀ has no multiplication or concatenation (L-12). The magnitude bound of `Quintessence.Validation.BI3.Magnitude` shows that an observer query cannot form products of query-time values with stored ones. Stored pairwise relations would need witness-verified products, beyond the linear witness cap (L-27) |
| Uncountable G | not presentable | FS-13 values must be storable |

## 7. Outcome

**Accommodated (informal)** for the family restricted to finite G, with string vertex handles. It is frozen, strictly transparent and strict, at coop grade poly(n) [IA]. The obligations universally quantified over reachable states and allocators are informal. The installation and every step of a run exercising every operation, every failure label and B1's obligations 1–5 are kernel-checked on L0E for G = S₃, one commit per file (peak 6.9 GB). The chaining is by inspection. The three-edge walk case is checked by `#guard` only. The variant with Ident-valued client-chosen handles is not accommodated (Inv-ENT and FS-7 step 8: client-chosen entities). This is a limitation of the candidate shared by every subject whose operations take a client-chosen entity to be created.
