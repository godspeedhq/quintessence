# R2-P-A1: content-addressed commit DAG, regression on C-5.6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (validation/regression/README.md): a disclosed round-2 case, re-run against a revised candidate. Passing it does **not** count as independent validation |
| Frozen version | C-5.6 v1, `foundations/frozen/C-5.6-v1/C-5.6.md`, tag `freeze/C-5.6-v1` (045c877); SHA-256 of the committed blob `31b3bc1d…cad72a`. Not modified |
| Case text | §0 and §A1 of `validation/disclosed/withheld/challenges-v2-persistence.md` (SHA-256 `f23f5fad…c9569`) |
| Prior result | `validation/results/round2/P-A1.md` (against C-4.12 v1): **Not accommodated (inherent)** |
| Lean | `Quintessence.Validation.RegC5.R2.PA1.Id` (`formal/lean/Quintessence/Validation/RegC5/R2/PA1/Id.lean`): **checked**: errors 0, peak 387 MB, 6 s, not killed; axioms `propext` only (7 theorems), none (`collide`) |
| **Outcome on C-5.6** | **Accommodated (informal), in the collision-explicit presentation, conditional on U-8 (accepted here, §1)** |

## 1. What changed

Round 2 had two independent reasons.
- **(1) L-70.** `put(Tree(entries))` takes a map of any size, and `commit` takes an ordered parent list of any length.
- **(2) L-12.** Β₀ had no hash. The only faithful id was a hash-consed Ident, which is store-local: after `gc`, a re-put got a new id (`Refs.reput_new_id`, never certified; `PA1/Refs.lean` was stopped at the free-RAM floor).

On C-5.6 [Text, C-5.6 §4 P-A1 row; Def, Δ1–Δ9]:
- `put_tree(entries : Map(Str; Str, Str))` (name ↦ kind, child id) and `commit(tree : Str, parents : Seq(Str), meta : Str)` are argument types (R-ARG). Each carries a linear `¬∃` shape guard (Δ5).
- Ids are `Str` **values**: `id = H(tag ++ y)` with `[y := CAT_{n,k,c; n}[ser n ++ ser k ++ ser c : ARG_0(n,k,c)]]`. CAT is ordered by name, so the encoding is A1's sorted canonical form. `ser` makes it injective [IA, C-5.6 A-ALG-3]. A commit's encoding is `tag ++ ser(tree) ++ CAT_p[ser(parent_p)] ++ ser(meta)`, which keeps the parent order.
- Because the id is a function of the argument alone, **a re-put after `gc` returns the same id**. Round 2's identity failure is gone.

**Presentation (U-8).** With a real `H`, A1's `O(id(o)) = o` is consistent only under CR. The template stores `Obj(id, enc)`. Its S's `put` fails with `collision` when `id` is already stored with a different encoding. The guard is `¬∃c. Obj(H(y), c) ∧ ¬(c = y)` inside the let.
- A1's CR is execution-relative. In this S it reads "no step of this execution fails with `collision`", an S-level statement.
- This grader accepts the presentation as faithful **under A1's own declared assumption CR**. Under CR the `collision` outcome never occurs, so it does not widen A1's outcome set (G5) on any CR execution.
- This is a judgement, recorded as U-8 asks. A grader who reads the extra label as widening would grade the case **Not accommodated (inherent)**: F₅ cannot state "the template behaves like the ideal S on collision-free runs" (L-106).

## 2. Machine-checked (kernel evaluation of L₅ queries, toy `H`)

`Id.lean` evaluates the C5 model's `evalQ`/`eval` with a toy stand-in `Ht`. `Ht` is 32 bytes long, injective below 32 input bytes, and colliding above. It is not `H_dep` (FA-H-impl, L-108). Theorems:
- `id_order`: the id does not depend on how the map is listed (CAT is a function of the set, Fix 52).
- `id_state_indep`: the id is the same before a `put` and after a `gc` that removed the object. On C-4.12 this was the failing step.
- `enc_one`: the exact encoding.
- `ser_needed`: `{a ↦ (b, bc)}` and `{ab ↦ (b, c)}` get different ids. Plain `++` would give them the same encoding.
- `collide`, `reput_ok`, `collision_detected`, `fresh_ok`: on a real collision of `Ht`, the guard returns S's `collision` outcome and never merges silently. Re-putting the stored content passes.

Nothing is installed or invoked, and A0–A5 are not checked.

## 3. Obligations

| Obligation | Round-2 status | C-5.6 status |
|---|---|---|
| `put`/`commit` for unbounded trees and parent lists | not expressible (L-70) | expressible (Map/Seq arguments) [IA]; id and guard queries machine-checked on instances (§2) |
| identity = content, stable across `gc` | **fails** (store-local Ident) | holds (`id_state_indep`) |
| I1, I2, I4, CAS, reflog, pins, GC race | IA on the fragment (atom-only parts) | unchanged: `update_ref`, `gc`, `unpin`, `merge_bases` are atom-only and transfer by the embedding theorems (SUMMARY-round2.md §2) [IA instantiation] |
| I3 derived, not assumed | IA + lemma `PA1.Acyclic.acyc_extend` (checked by the round-2 orchestrator, 251 MB) | holds **in the collision-explicit S without CR** [IA, C-5.6 §4]. A successful `put` either finds its id already stored with the same encoding (no change), or inserts a new id. Its parents were already in `dom(O)`, and they differ from it: a parent id equal to the new id would be a stored id with a different encoding, so `collision`. The `acyc_extend` induction applies. `gc` only deletes (`acyc_sub`) |
| `merge3`, M1–M4, `merge` | not encoded (no path strings) | **constructible as an operation [IA, weak, not built]**. Path-corresponding triples `(b, x, y)` are an IFP from the three roots over the stored `Ent` facts. Result nodes and conflict path strings `p ++ "/" ++ name` cannot be computed bottom-up in one evaluation (L-105). The client supplies them as a witness, and guards check every triple locally, including `H(enc)` of each result tree. M1–M4 are laws of A1's function [IA] |
| structural sharing (`d + 2`) | fragment run, uncertified | holds by content addressing: unchanged subtrees keep their id [IA] |
| `update_ref` writes O(1) blocks | not expressible in FS-12; Θ(\|σ\|) with the proved backends | **unchanged** (no FS-12 or FS-16 change bears on it). Holds only for an incremental backend that is argued, not proved, as in P-A2 |
| crash, D, D_T | MC `MediumD`; generic MC-T26; D_T open | unchanged: FS-16 has no text change except FS-16.5's disclaimer (C-5.6 §3.1(j)) |
| CR | not used (no hash) | used **only** as A1's declared assumption, to read away the `collision` label (U-8). No FS statement relies on it (L-106) |

**Cost [IA].** `put_tree` costs O(m log m) E₅ for LET-CAT's ordering charge (Fix 55), plus `hc_u` per hash block (Fix 54). The reference sorts and hashes too, so this is grade O(1) for χ = coop. L-96 (χ = nc) is unencoded, as before.

## 4. Regression?

None: the round-2 fragment results survive by the embedding theorems [IA instantiation], and the literal subject is now stated.

**Limits that still bite:**
- U-8, the collision-explicit presentation, is a grader's judgement.
- L-105: `merge3` must be a witnessed operation.
- Device-block cost is outside FS-12, and the only proved backends rewrite the whole state (R-INT and R-COST are not met).
- D_T is outside FA-2.
