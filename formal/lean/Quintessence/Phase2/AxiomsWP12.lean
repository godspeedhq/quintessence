import Quintessence.Phase2.MinInfo

/-! Axiom audit for phase-2 WP1/WP2 (Memory.lean, MinInfo.lean). -/

open Quintessence.Phase2 Quintessence.Phase2.MemM

-- WP1
#print axioms run_eq_foldl
#print axioms run_append
#print axioms obsEq_equivalence
#print axioms obsEq_step
#print axioms obsEq_run
#print axioms bisim_obsEq
#print axioms obsEq_isBisim
#print axioms inv_reachable
#print axioms logScheme_faithful
#print axioms Scheme.toH_faithful
#print axioms Scheme.inv_of_reachableDecode
#print axioms Scheme.inv_of_observational
#print axioms faithful_not_preserves_inv
-- WP2
#print axioms sufficiency_state
#print axioms sufficiency
#print axioms sufficiency_inv
#print axioms necessity
#print axioms necessity_behaviour
#print axioms faithful_iff_refines
#print axioms faithful_iff_refines_state
#print axioms minimum_information
#print axioms coarser_not_faithful
#print axioms nodup_of_refines
#print axioms card_classes_le
#print axioms card_classes_le_fin
#print axioms checkpoint_faithful
#print axioms schemes_agree
#print axioms checkpoint_cut_zero
#print axioms parity_separation
#print axioms parity_needs_two
