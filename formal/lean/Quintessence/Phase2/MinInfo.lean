import Quintessence.Phase2.Memory

/-!
# Phase 2, WP2: the minimum information for faithful reconstruction

Status: machine-checked theorems. Lean 4 core only.

Question (directive): what is the minimum information necessary to durably
preserve and faithfully reconstruct an arbitrary memory-based structure?

Answer, in the established form of the Myhill–Nerode theorem / minimal Moore
machine: the **observational-equivalence class** (`ObsEq` class) of the
current state. Precisely, for an encoding `f : State → D`:

* `faithful_iff_refines` — `f` admits a reconstruction of all future
  observations (on reachable states) **iff** `f` refines `ObsEq` on reachable
  states (`f s = f t → ObsEq s t`). Sufficiency (`sufficiency`,
  `sufficiency_state`) and necessity (`necessity`, `necessity_behaviour`).
* `minimum_information` — "minimum" in the partition (kernel) order: the
  canonical encoding `behaviour` (the class, represented by the state's
  behaviour function) is faithful, its kernel is exactly `ObsEq`, and an
  encoding is faithful iff the class factors through it. So every faithful
  encoding determines the class, and nothing coarser than the class is
  faithful (`coarser_not_faithful`).
* `nodup_of_refines`, `card_classes_le` — counting form: pairwise
  inequivalent reachable states receive pairwise distinct encodings, so the
  number of codes is at least the number of classes.
* Snapshot, log and checkpoint-plus-suffix-log schemes reconstruct the same
  observations (`checkpoint_faithful`, `schemes_agree`).
* `parity` example: raw state `Bool × Nat` with infinitely many reachable
  states, two classes; one bit is faithful, nothing smaller is, and the raw
  state is strictly finer than needed (representation ≠ state).

Classical choice is used only to build a reconstruction from an arbitrary
refining `f` (`reconState`); it is not needed when an explicit decoder exists.
-/

namespace Quintessence.Phase2

namespace MemM

variable {M : MemM} {D : Type}

/-- `f` refines observational equivalence on reachable states. -/
def Refines (f : M.State → D) : Prop :=
  ∀ s t, M.Reachable s → M.Reachable t → f s = f t → M.ObsEq s t

/-! ## Sufficiency -/

/-- Reconstruction from a code: pick some reachable state with that code
(classical choice), else `init`. -/
noncomputable def reconState (f : M.State → D) (d : D) : M.State := by
  classical
  exact if h : ∃ s, M.Reachable s ∧ f s = d then Classical.choose h else M.init

theorem reconState_spec (f : M.State → D) {s : M.State} (hs : M.Reachable s) :
    M.Reachable (reconState f (f s)) ∧ f (reconState f (f s)) = f s := by
  classical
  have h : ∃ t, M.Reachable t ∧ f t = f s := ⟨s, hs, rfl⟩
  unfold reconState
  split
  next hh => exact Classical.choose_spec hh
  next hh => exact absurd h hh

/-- **Sufficiency (state form).** Any encoding that refines `ObsEq` on
reachable states admits a decoder that is faithful *and* lands in reachable
states (so it also preserves inductive invariants, see `sufficiency_inv`). -/
theorem sufficiency_state {f : M.State → D} (hf : Refines f) :
    ∃ decode : D → M.State, ∀ s, M.Reachable s →
      M.ObsEq (decode (f s)) s ∧ M.Reachable (decode (f s)) :=
  ⟨reconState f, fun _ hs =>
    let ⟨hr, he⟩ := reconState_spec f hs
    ⟨hf _ _ hr hs he, hr⟩⟩

/-- **Sufficiency (behaviour form).** All future observations are a function
of any refining code. -/
theorem sufficiency {f : M.State → D} (hf : Refines f) :
    ∃ recon : D → List M.Op → M.Obs, ∀ s, M.Reachable s → ∀ ops,
      recon (f s) ops = M.obs (M.run ops s) :=
  let ⟨dec, h⟩ := sufficiency_state hf
  ⟨fun d ops => M.obs (M.run ops (dec d)), fun s hs ops => (h s hs).1 ops⟩

/-- The scheme built by sufficiency is faithful and reachability-preserving,
hence preserves every inductive invariant that holds initially. -/
theorem sufficiency_inv {f : M.State → D} (hf : Refines f) {Inv : M.State → Prop}
    (h0 : Inv M.init) (hI : M.Inductive Inv) :
    ∃ σ : M.Scheme D, σ.encode = f ∧ σ.Faithful ∧
      ∀ s, M.Reachable s → Inv (σ.decode (σ.encode s)) :=
  let ⟨dec, h⟩ := sufficiency_state hf
  ⟨⟨f, dec⟩, rfl, fun s hs => (h s hs).1,
    fun s hs => inv_reachable h0 hI (h s hs).2⟩

/-! ## Necessity -/

/-- **Necessity (behaviour form).** If all future observations can be
reconstructed from the code, the code refines `ObsEq`. -/
theorem necessity_behaviour {β : M.BScheme D} (h : β.Faithful) : Refines β.encode := by
  intro s t hs ht he ops
  rw [← h s hs ops, ← h t ht ops, he]

/-- **Necessity (state form).** Every faithful snapshot scheme's encoding
refines `ObsEq`. -/
theorem necessity {σ : M.Scheme D} (h : σ.Faithful) : Refines σ.encode := by
  intro s t hs ht he
  have h1 : M.ObsEq s (σ.decode (σ.encode t)) := he ▸ obsEq_symm (h s hs)
  exact obsEq_trans h1 (h t ht)

/-- **Characterization.** An encoding admits a reconstruction of all future
observations iff it refines `ObsEq` on reachable states. -/
theorem faithful_iff_refines (f : M.State → D) :
    (∃ recon : D → List M.Op → M.Obs, ∀ s, M.Reachable s → ∀ ops,
      recon (f s) ops = M.obs (M.run ops s)) ↔ Refines f :=
  ⟨fun ⟨recon, h⟩ => necessity_behaviour (β := ⟨f, recon⟩) h, sufficiency⟩

/-- Same, state form. -/
theorem faithful_iff_refines_state (f : M.State → D) :
    (∃ decode : D → M.State, ∀ s, M.Reachable s → M.ObsEq (decode (f s)) s) ↔ Refines f :=
  ⟨fun ⟨dec, h⟩ => necessity (σ := ⟨f, dec⟩) h,
   fun hf => let ⟨dec, h⟩ := sufficiency_state hf; ⟨dec, fun s hs => (h s hs).1⟩⟩

/-! ## Minimality: the class is the least faithful information -/

/-- Kernel of the canonical encoding is exactly `ObsEq`. -/
theorem behaviour_kernel (s t : M.State) : M.behaviour s = M.behaviour t ↔ M.ObsEq s t :=
  obsEq_iff_behaviour.symm

/-- **Minimum information.** (1) the canonical class encoding `behaviour` is
faithful; (2) an encoding is faithful iff the class factors through it on
reachable states. Hence every faithful encoding determines the class, and the
class itself is faithful: it is the least element (coarsest partition) among
faithful encodings. -/
theorem minimum_information :
    Refines M.behaviour ∧
    ∀ {D : Type} (f : M.State → D),
      Refines f ↔ ∃ g : D → (List M.Op → M.Obs), ∀ s, M.Reachable s → g (f s) = M.behaviour s := by
  refine ⟨fun s t _ _ he => (behaviour_kernel s t).1 he, ?_⟩
  intro D f
  constructor
  · intro hf
    obtain ⟨recon, h⟩ := sufficiency hf
    exact ⟨recon, fun s hs => funext (h s hs)⟩
  · rintro ⟨g, hg⟩ s t hs ht he
    rw [← behaviour_kernel, ← hg s hs, ← hg t ht, he]

/-- Nothing coarser than the class is faithful: an encoding that merges two
reachable inequivalent states has no faithful reconstruction. -/
theorem coarser_not_faithful {f : M.State → D} {s t : M.State} (hs : M.Reachable s)
    (ht : M.Reachable t) (he : f s = f t) (hne : ¬ M.ObsEq s t) :
    ¬ ∃ recon : D → List M.Op → M.Obs, ∀ u, M.Reachable u → ∀ ops,
      recon (f u) ops = M.obs (M.run ops u) :=
  fun hr => hne ((faithful_iff_refines f).1 hr s t hs ht he)

/-! ## Counting form -/

/-- Pairwise inequivalent reachable states get pairwise distinct codes under
any refining (= faithful) encoding. -/
theorem nodup_of_refines {f : M.State → D} (hf : Refines f) :
    ∀ (ss : List M.State), (∀ s ∈ ss, M.Reachable s) →
      ss.Pairwise (fun s t => ¬ M.ObsEq s t) → (ss.map f).Nodup := by
  intro ss
  induction ss with
  | nil => intro _ _; exact List.nodup_nil
  | cons a l ih =>
    intro hr hp
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun s hs => hr s (List.mem_cons.2 (Or.inr hs))) hp.2⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hmem
    exact hp.1 b hb (hf a b (hr a (List.mem_cons.2 (Or.inl rfl)))
      (hr b (List.mem_cons.2 (Or.inr hb))) hfb.symm)

/-- **Counting.** If the codes range over a list `ds` (e.g. all of a finite
type), then `ds` has at least as many entries as any list of pairwise
inequivalent reachable states: #codes ≥ #classes. -/
theorem card_classes_le {f : M.State → D} (hf : Refines f) (ds : List D)
    (hds : ∀ s, M.Reachable s → f s ∈ ds) (ss : List M.State) (hr : ∀ s ∈ ss, M.Reachable s)
    (hp : ss.Pairwise (fun s t => ¬ M.ObsEq s t)) : ss.length ≤ ds.length := by
  have h := List.Nodup.length_le_of_subset (nodup_of_refines hf ss hr hp)
    (l₂ := ds) (by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact hds s (hr s hs))
  rwa [List.length_map] at h

/-- Counting into `Fin n`: a faithful `n`-valued code needs `n ≥` the number of
pairwise inequivalent reachable states. -/
theorem card_classes_le_fin {n : Nat} {f : M.State → Fin n} (hf : Refines f)
    (ss : List M.State) (hr : ∀ s ∈ ss, M.Reachable s)
    (hp : ss.Pairwise (fun s t => ¬ M.ObsEq s t)) : ss.length ≤ n := by
  have := card_classes_le hf (List.finRange n) (fun s _ => List.mem_finRange (f s)) ss hr hp
  rwa [List.length_finRange] at this

/-! ## Equivalence of snapshot, log and checkpoint-plus-log schemes -/

/-- Checkpoint plus suffix log: at a cut point chosen by any policy `cut`,
snapshot the prefix state with `σ` and keep the suffix of the history. -/
def checkpointScheme (σ : M.Scheme D) (cut : List M.Op → Nat) : M.HScheme (D × List M.Op) :=
  ⟨fun h => (σ.encode (M.run (h.take (cut h)) M.init), h.drop (cut h)),
   fun p => M.run p.2 (σ.decode p.1)⟩

/-- Checkpoint faithful ⇒ checkpoint + suffix log faithful (for any cut policy). -/
theorem checkpoint_faithful {σ : M.Scheme D} (hσ : σ.Faithful) (cut : List M.Op → Nat) :
    (checkpointScheme σ cut).Faithful := by
  intro h
  show M.ObsEq (M.run (h.drop (cut h)) (σ.decode (σ.encode (M.run (h.take (cut h)) M.init))))
    (M.run h M.init)
  have e : M.run h M.init = M.run (h.drop (cut h)) (M.run (h.take (cut h)) M.init) := by
    rw [← run_append, List.take_append_drop]
  rw [e]
  exact obsEq_run _ (hσ _ ⟨_, rfl⟩)

/-- **Schemes agree.** For a faithful snapshot scheme `σ`, the snapshot, the
full log, and every checkpoint-plus-suffix-log record of the same history
reconstruct the same behaviour (all future observations). -/
theorem schemes_agree {σ : M.Scheme D} (hσ : σ.Faithful) (cut : List M.Op → Nat)
    (h : List M.Op) :
    M.behaviour (σ.toH.restore (σ.toH.record h)) = M.behaviour (M.run h M.init) ∧
    M.behaviour ((logScheme : M.HScheme (List M.Op)).restore
      ((logScheme : M.HScheme (List M.Op)).record h)) = M.behaviour (M.run h M.init) ∧
    M.behaviour ((checkpointScheme σ cut).restore ((checkpointScheme σ cut).record h)) =
      M.behaviour (M.run h M.init) :=
  ⟨obsEq_iff_behaviour.1 (Scheme.toH_faithful hσ h),
   obsEq_iff_behaviour.1 (logScheme_faithful h),
   obsEq_iff_behaviour.1 (checkpoint_faithful hσ cut h)⟩

/-- The log scheme records strictly more than the class in general but needs
no knowledge of `σ`; the checkpoint with `cut = length` is the snapshot, with
`cut = 0` it is the log replayed from `decode (encode init)`. -/
theorem checkpoint_cut_zero (σ : M.Scheme D) (h : List M.Op) :
    (checkpointScheme σ (fun _ => 0)).restore ((checkpointScheme σ (fun _ => 0)).record h) =
      M.run h (σ.decode (σ.encode M.init)) := by
  show M.run (h.drop 0) (σ.decode (σ.encode (M.run (h.take 0) M.init))) = _
  rw [List.drop_zero, List.take_zero]; rfl

/-! ## Concrete separation: representation ≠ state -/

/-- Parity bit plus a hidden operation counter (an unobservable history
field). -/
abbrev parity : MemM where
  State := Bool × Nat
  Op := Unit
  Obs := Bool
  step := fun _ s => (!s.1, s.2 + 1)
  obs := Prod.fst
  init := (false, 0)

theorem parity_obsEq_iff (s t : parity.State) : parity.ObsEq s t ↔ s.1 = t.1 := by
  constructor
  · intro h; exact obsEq_obs h
  · intro h
    refine bisim_obsEq (R := fun s t : parity.State => s.1 = t.1) ⟨fun _ _ h => h, ?_⟩ h
    intro s t _ hst
    show (!s.1) = (!t.1)
    rw [hst]

theorem parity_reachable_all : ∀ n : Nat, ∃ b, parity.Reachable (b, n)
  | 0 => ⟨false, reachable_init⟩
  | n + 1 =>
    let ⟨b, hb⟩ := parity_reachable_all n
    ⟨!b, reachable_step hb ()⟩

/-- One bit (the parity) is a faithful encoding. -/
theorem parity_fst_refines : Refines (M := parity) Prod.fst :=
  fun s t _ _ he => (parity_obsEq_iff s t).2 he

/-- An explicit, computable decoder for the one-bit encoding: faithful and
landing in reachable states. -/
def parityDecode (b : Bool) : parity.State := (b, if b then 1 else 0)

theorem parityDecode_spec (s : parity.State) :
    parity.ObsEq (parityDecode s.1) s ∧ parity.Reachable (parityDecode s.1) := by
  refine ⟨(parity_obsEq_iff _ _).2 rfl, ?_⟩
  cases s.1
  · exact reachable_init
  · exact reachable_step reachable_init ()

/-- **Separation.** In `parity`: reachable raw states are infinite (one per
counter value), yet two distinct reachable raw states are equivalent; one bit
is faithful; no constant (zero-bit) encoding is faithful. So the minimum
preserved information (the class) is strictly smaller than the raw state. -/
theorem parity_separation :
    (∀ n : Nat, ∃ b, parity.Reachable (b, n)) ∧
    ((false, 0) : parity.State) ≠ (false, 2) ∧
    parity.Reachable (false, 0) ∧ parity.Reachable (false, 2) ∧
    parity.ObsEq (false, 0) (false, 2) ∧
    Refines (M := parity) Prod.fst ∧
    ¬ Refines (M := parity) (fun _ => ()) := by
  refine ⟨parity_reachable_all, by decide, reachable_init,
    reachable_step (reachable_step reachable_init ()) (), (parity_obsEq_iff _ _).2 rfl,
    parity_fst_refines, ?_⟩
  intro h
  have h1 : parity.ObsEq (false, 0) (true, 1) :=
    h _ _ reachable_init (reachable_step reachable_init ()) rfl
  exact Bool.noConfusion ((parity_obsEq_iff _ _).1 h1)

/-- Counting on the example: any faithful `Fin n` code has `n ≥ 2`. -/
theorem parity_needs_two {n : Nat} {f : parity.State → Fin n} (hf : Refines f) : 2 ≤ n := by
  have := card_classes_le_fin hf [(false, 0), (true, 1)]
    (by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact reachable_init
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact reachable_step reachable_init ()
        · cases hs)
    (by
      refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      intro t ht h
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Bool.noConfusion ((parity_obsEq_iff _ _).1 h)
      · cases ht)
  exact this

end MemM

end Quintessence.Phase2
