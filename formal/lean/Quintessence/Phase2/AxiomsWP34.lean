import Quintessence.Phase2.Failure
import Quintessence.Phase2.Paging

/-! Axiom audit for phase-2 WP3/WP4 (Failure.lean, Paging.lean). -/

open Quintessence.Phase2 Quintessence.Phase2.MemM Quintessence.Phase2.Paging

-- WP3: bridge and mechanisms
#print axioms toTSys_preserves
#print axioms chain_run
#print axioms committed_iff_run
#print axioms Quintessence.Persistence.Correct.comap
#print axioms memCow_correct
#print axioms memRedo_correct
-- WP3: committed prefix
#print axioms hreach_safe
#print axioms sys_to_hist
#print axioms hist_to_sys
#print axioms mem_crash_event
#print axioms ack_prefix
#print axioms hreach_trans
#print axioms ack_is_prefix
#print axioms recovered_inv
#print axioms recovered_reachable
#print axioms recovered_faithful
-- WP3: operational limits
#print axioms lostWrites_trivializes
#print axioms lostWrites_operational
#print axioms corrupt_operational
#print axioms counter_separation

-- WP4: refinement and boundedness
#print axioms step_rel
#print axioms paging_correct
#print axioms fetch_resident
#print axioms paging_bounded
#print axioms Client.client_same
-- WP4: durability interaction
#print axioms steal_forced
#print axioms steal_breaks_atomicity
#print axioms wal_recover
#print axioms wal_contract
#print axioms nowal_not_atomic
-- WP4: cost
#print axioms lru_scan_k2
#print axioms lru_scan_k3
#print axioms mru_scan_k2
#print axioms semantics_same_cost_differs
