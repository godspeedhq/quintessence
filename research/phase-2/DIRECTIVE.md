# Quintessence: next research phase (user directive, 2026-12-20, verbatim)

The preceding investigation suggests that memory is the fundamental representational essence of state. Rather than searching for another universal representation, investigate how arbitrary memory-based structures can be efficiently and durably preserved through I/O.

Consider the following conceptual architecture:

```
┌─────────────────────────────────────┐
│         Derived Structures          │
│  KV · Graph · Queue · FS · SQL ...  │
└──────────────────┬──────────────────┘
                   ↕
┌─────────────────────────────────────┐
│         Memory Abstraction          │
│   State · Operations · Invariants   │
└──────────┬───────────────▲──────────┘
           │               │
        Preserve       Reconstruct
           │               │
┌──────────▼───────────────┴──────────┐
│          Persistence / I/O          │
│ Durability · Locality · Recovery    │
└─────────────────────────────────────┘
```

Investigate the following:

* What is the minimum information necessary to durably preserve and faithfully reconstruct arbitrary memory-based structures?
* Can their operational semantics, invariants and computational guarantees be preserved under bounded memory, I/O constraints and partial failure?
* Using FoundationDB's ordered transactional key-value abstraction as an established starting point, identify which requirements it adequately satisfies and which it cannot.
* Derive additional complementary essences only where genuine foundational deficiencies are demonstrated.

Distinguish representational limitations from operational, computational and implementation limitations.

Do not assume that additional essences are necessary, nor that the entire logical memory must reside in physical RAM.

Seek the smallest sufficient family of abstractions and persistence mechanisms. Prefer established mathematical and computational structures over novelty.

Treat the diagram as a hypothesis to challenge, not a predetermined architecture. Formalise and verify the resulting foundational properties in Lean.
