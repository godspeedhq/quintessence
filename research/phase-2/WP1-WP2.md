# Phase 2, WP1–WP2: memory machines and the minimum information

*2026-12-20. Lean 4.36 core only. No Mathlib, `sorry`, `admit`, user `axiom` or `native_decide`.*

Files:
- `formal/lean/Quintessence/Phase2/Memory.lean` (WP1)
- `formal/lean/Quintessence/Phase2/MinInfo.lean` (WP2)
- `formal/lean/Quintessence/Phase2/AxiomsWP12.lean` (axiom audit)

None of them imports `Spec.lean` or `Persistence/Abstract.lean`. They follow the same style: a structure plus `namespace`, `Reachable`, inductive invariants and `Chain`-like folds. `Spec.step` is partial (`Option`). Here `step` is total, which keeps the fold and congruence lemmas clean. A partial operation can be modelled with a total step that leaves the state unchanged on rejection. `Quintessence.lean` is not edited, so these files are not in the default build target.

## Definitions (WP1)

| Name | Meaning | Established notion |
|---|---|---|
| `MemM` | `State, Op, Obs, step : Op → State → State, obs, init` | Moore machine / deterministic transition system |
| `run` | left fold of `step` over an op list (`run_eq_foldl`) | event sourcing: state = fold of the log |
| `Reachable s` | `∃ ops, run ops init = s` | reachability |
| `behaviour s` | `fun ops => obs (run ops s)` | the state's future-observation function |
| `ObsEq s t` | `∀ ops, obs (run ops s) = obs (run ops t)` | Myhill–Nerode right congruence; observational equivalence |
| `IsBisim R` | related states give equal `obs`, and their successors stay related | bisimulation (deterministic case) |
| `Inductive Inv`, `Observational Inv` | preserved by every op; closed under `ObsEq` | inductive invariant |
| `Scheme D` (`encode`, `decode`), `Faithful` | `ObsEq (decode (encode s)) s` on reachable `s` | snapshot / checkpoint |
| `BScheme D` (`encode`, `recon`), `Faithful` | `recon (encode s) ops = obs (run ops s)` on reachable `s` | behaviour-level reconstruction |
| `HScheme D` (`record : List Op → D`, `restore`), `Faithful` | `ObsEq (restore (record h)) (run h init)` | history-level scheme |
| `logScheme` | `record = id`, `restore h = run h init` | redo log from the beginning / event store |
| `checkpointScheme σ cut` | snapshot the prefix `take (cut h) h` with `σ`, keep `drop (cut h) h` | checkpoint + suffix log (ARIES-style, abstractly) |

## Theorem table

All theorems are labelled **MC** (machine-checked, 0 errors). Axioms are listed as `#print axioms` reports them.

| Name | Statement in words | Label | Axioms |
|---|---|---|---|
| `run_eq_foldl` | `run` is `List.foldl` of `step` | MC | none |
| `run_append` | `run (l1 ++ l2) s = run l2 (run l1 s)` | MC | none |
| `obsEq_equivalence` | `ObsEq` is an equivalence relation | MC | none |
| `obsEq_step`, `obsEq_run` | `ObsEq` is a congruence for every op and every op list | MC | none |
| `bisim_obsEq` | every bisimulation is contained in `ObsEq` (coinduction) | MC | none |
| `obsEq_isBisim` | `ObsEq` is a bisimulation, so it is the greatest one | MC | none |
| `inv_reachable` | an inductive invariant that holds at `init` holds on every reachable state | MC | none |
| `logScheme_faithful` | the op-log-from-init scheme is faithful (and exact: `logScheme_exact`) | MC | none |
| `Scheme.toH_faithful`, `Scheme.toB_faithful` | a faithful snapshot gives a faithful history scheme and a faithful behaviour scheme | MC | none |
| `Scheme.inv_of_reachableDecode` | if decode lands in reachable states, every initially true inductive invariant holds after reconstruction | MC | none |
| `Scheme.inv_of_observational` | a faithful scheme preserves every `ObsEq`-closed invariant | MC | none |
| `faithful_not_preserves_inv` | **limit:** there is a faithful scheme that breaks an inductive, initially true invariant on hidden state | MC | none |
| `sufficiency_state` | any `f` that refines `ObsEq` on reachable states has a decoder that is faithful and lands in reachable states | MC | propext, Classical.choice, Quot.sound |
| `sufficiency` | the same, behaviour form: all future observations are a function of `f s` | MC | propext, Classical.choice, Quot.sound |
| `sufficiency_inv` | that scheme also preserves every inductive invariant that holds initially | MC | propext, Classical.choice, Quot.sound |
| `necessity`, `necessity_behaviour` | every faithful scheme's `encode` refines `ObsEq` on reachable states | MC | none |
| `faithful_iff_refines` (+`_state`) | `f` admits a faithful reconstruction ⇔ `f s = f t → ObsEq s t` on reachable states | MC | propext, Classical.choice, Quot.sound |
| `behaviour_kernel` | `behaviour s = behaviour t ⇔ ObsEq s t` | MC | not printed (uses funext, hence Quot.sound) |
| `minimum_information` | the class encoding `behaviour` is faithful; `f` is faithful ⇔ the class factors through `f` on reachable states | MC | propext, Classical.choice, Quot.sound |
| `coarser_not_faithful` | an encoding that merges two reachable, inequivalent states has no faithful reconstruction | MC | propext, Classical.choice, Quot.sound |
| `nodup_of_refines` | under a faithful encoding, pairwise inequivalent reachable states get pairwise distinct codes | MC | propext, Quot.sound |
| `card_classes_le`, `card_classes_le_fin` | #codes ≥ #pairwise inequivalent reachable states (list form, and `Fin n` form) | MC | propext, Classical.choice, Quot.sound |
| `checkpoint_faithful` | faithful checkpoint ⇒ checkpoint + suffix log is faithful, for **any** cut policy | MC | none |
| `schemes_agree` | snapshot, full log and checkpoint + log reconstruct the same behaviour for every history | MC | Quot.sound |
| `checkpoint_cut_zero` | with cut 0, the checkpoint scheme replays the whole log from `decode (encode init)` | MC | none |
| `parity_separation` | `parity` machine (`Bool × Nat`): one reachable raw state per counter value, two distinct reachable raw states are `ObsEq`, `Prod.fst` (1 bit) is faithful, a constant encoding is not | MC | none |
| `parity_needs_two` | any faithful `Fin n` code for `parity` has `n ≥ 2` | MC | propext, Classical.choice, Quot.sound |

Classical choice enters only through `reconState`, which builds a decoder for an arbitrary refining `f`. Wherever an explicit decoder exists, as in `parityDecode_spec` and `checkpoint_faithful`, no choice is used. The `propext` and `Quot.sound` dependencies come from core `List` and `funext` lemmas.

## What "minimum information" was shown to mean

The order is the order on kernels (the partitions an encoding induces), restricted to reachable states. "Faithful" means that every future observation can be reconstructed.

1. **Characterization** (`faithful_iff_refines`): an encoding is faithful exactly when its kernel is contained in `ObsEq`.
2. **The class is faithful, and it is the least faithful encoding** (`minimum_information`): `behaviour` has kernel exactly `ObsEq` (`behaviour_kernel`), and it factors through every faithful encoding. So every faithful encoding determines the observational class, and nothing coarser is faithful (`coarser_not_faithful`). This is the Myhill–Nerode / minimal-Moore-machine theorem, restated for preservation. It is not a new notion.
3. **Counting** (`card_classes_le`): the number of codes is at least the number of classes. For a finite class count `k`, about ⌈log₂ k⌉ bits is a lower bound on preserved information per state. The information-theoretic reading is informal; only the cardinality inequality is machine-checked.
4. **Separation** (`parity_separation`): the minimum can be strictly smaller than the raw state. In the example the raw state is infinite and the class is one bit, so representation ≠ state.

## Limits (not shown here)

- **Invariants are not observations.** Faithfulness alone does not preserve invariants on hidden state (`faithful_not_preserves_inv`). They are preserved when the invariant is observational, or when decode lands in reachable states. The scheme from `sufficiency_inv` does the latter.
- **No computability or cost.** `reconState` uses choice. Nothing says the class has a small or computable representation, or that decode is efficient. That is computational and belongs to WP4. The log scheme needs no knowledge of the machine but grows without bound. The class snapshot is minimal but may need an expensive canonicalization.
- **Reachable states only.** Faithfulness says nothing about unreachable states.
- **Model restrictions.** The model is deterministic and total, with one observation function. There is no concurrency, crash, partial failure or bounded memory (WP3 and WP4). Nothing here is durable. "Durably preserve" is reduced to "a value of `D` is kept". Whether it survives a crash is WP3.
- **No quotient types.** The class is represented by `behaviour s`, a function. Its kernel equals `ObsEq`, so this is equivalent to the quotient up to kernel.
- **Counting needs an explicit list.** It is stated over an explicit list of codes or `Fin n`. There is no `Fintype`, since that would need Mathlib.

## Relation to D1 / D2

- **D1** (a memory abstraction is the right middle layer). Partly supported. The minimum information is defined purely in terms of `(State, Op, Obs)`, so a memory abstraction is enough to state it. But the minimum is the observational quotient, not the raw memory state. Preserving raw memory (`idScheme`) is faithful but generally not minimal (`parity_separation`). Preserving only operation histories (`logScheme`) is also faithful (`schemes_agree`). So D1's alternatives (raw state, derived structure, op history) are all faithful. They differ in size and cost, not in meaning.
- **D2** (Preserve and Reconstruct are the only interfaces needed). Supported at the level of meaning: one `encode`/`decode` pair, or `record`/`restore`, is enough, and `checkpoint_faithful` shows incremental preservation (checkpoint + suffix) is sound for any cut policy. The challenge that reconstruction must be partial and on demand when memory does not fit in RAM is **not** addressed here. That is WP4.

## Checking

Each file was checked alone with `scripts/leancheck.ps1 -CapMB 8000` under `formal/lean/.leanlock`.

| File | Errors | Peak MB | Time |
|---|---|---|---|
| `Phase2/Memory.lean` | 0 | 59 | 3 s |
| `Phase2/MinInfo.lean` | 0 | 234 | 3 s |
| `Phase2/AxiomsWP12.lean` | 0 | 232 | 3 s |

The importing files needed `.olean`s, so `lake build Quintessence.Phase2.Memory` and `lake build Quintessence.Phase2.MinInfo` were run one module at a time, under the lock. They built with no warnings. A grep for `sorry|admit|axiom|native_decide` finds only the word "admits" in prose doc comments; there are no tactic or declaration uses.
