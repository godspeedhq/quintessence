import Quintessence.C6.PTr6Inv

/-!
# M6-6 (C6-P(ii)), piece 7: κ-durability, D3′/D4′ and the durable part of D2′ on `TraceC6`

Status: **Machine-checked.** Spec: C-6.3 Δ-P3 (epochs, lineage, liveness, κ-durability, binding,
D2′–D4′), C-6.2 Δ-P1 (kind order, recovery kind), and C-6.4 Δ-P3 (SC-10, Fix 100).

**Names and liveness.** State `(e, i)` is live in configuration `c` iff `c.born[i] = e`. Each
≡-class of C-6.3 has one canonical name (see `PTr6.lean`), so this is C-6.3's liveness of a name
at the lineage `h(R)`.

**Durability.** The model's by-construction durability is `i ≤ dIdx c κ`: synced for κ = power,
issued for κ = proc. A recovery of kind ρ constrains the states that are κ-durable for every
`κ ≥ ρ`. The semantic definition of C-6.3 says that `(e, i)` is κ-durable at `t` iff every later
recovery of kind `≤ κ` in which `(e, i)` is still live resumes at an index `≥ i`.

* **`durable_survives6`** (**D3′/D4′**): if `(e, i)` is live and κ-durable by construction in a
  reachable configuration, then at every later recovery of kind `ρ ≤ κ`, if `(e, i)` is live just
  before it, recovery resumes at `j ≥ i` and `(e, i)` stays live. So construction-durability
  implies semantic κ-durability.
* **`release_durable6`** (**D2′, durable components**): a response that reveals `k` was released only
  if every state `i ≤ k` whose class is `durable` for κ was κ-durable at release. With
  `durable_survives6`, no later recovery of kind `≤ κ` in which the state is live goes back past it.
  So D2′ holds for every binding response whose binding states are durable-class.
* The delayed components of D2′ rest on SC-10 (the grace deadline) and FA-8. The *strict* form holds
  as proved here, because a response with `t_r + γ < t_c` meets a `sync`/`issue` first. The spec's
  closed form (`t_r + γ ≤ t_c`) admits a counterexample. See the report (**spec finding SF-1**);
  it is not formalised as a theorem.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

open Quintessence.Persistence

variable {T : TSys} {V : Type} {fm : FailureModel V} {M : DMech T.State V} {cls : T.Tx → CP}

/-- `(e, i)` is live in `c`. -/
def live (c : Cfg T.State V) (e i : Nat) : Prop := c.born[i]? = some e

/-- κ-durable by construction. -/
def cdur (c : Cfg T.State V) (κ : Kind) (i : Nat) : Prop := i ≤ dIdx c κ

theorem dIdx_le (c : Cfg T.State V) {ρ κ : Kind} (h : ρ.le κ) : dIdx c κ ≤ dIdx c ρ := by
  cases ρ <;> cases κ <;> simp [Kind.le, dIdx] at h ⊢

/-- The last log entry. -/
def lastEnt (c : Cfg T.State V) : Option Ent := c.log.getLast?

/-- Every step either keeps the epoch, extends the lineage and raises every `dIdx`, or is a recovery
to the new base. -/
theorem step_shape {c c1 : Cfg T.State V} (hs : TStep fm M cls c c1) :
    (c1.ep = c.ep ∧ (c1.born = c.born ∨ c1.born = c.born ++ [c.ep]) ∧ (∀ κ, dIdx c κ ≤ dIdx c1 κ) ∧
      ∀ t ρ lin j, lastEnt c1 ≠ some (.rcv t ρ lin j)) ∨
    (c1.ep = c.ep + 1 ∧ c1.born <+: c.born ++ [c.ep] ∧ c1.born.length ≤ c1.base + 1 ∧
      (∀ κ, dIdx c1 κ = c1.base)) := by
  cases hs with
  | commitP hi hb _ _ _ =>
    refine Or.inl ⟨rfl, Or.inr rfl, fun κ => ?_, fun t ρ lin j => by simp [lastEnt]⟩
    cases κ <;> simp [dIdx, top, hi, hb]
  | commitD _ _ _ =>
    refine Or.inl ⟨rfl, Or.inr rfl, fun κ => ?_, fun t ρ lin j => by simp [lastEnt]⟩
    cases κ
    · simp only [dIdx]; split <;> simp
    · exact Nat.le_refl _
  | issue =>
    refine Or.inl ⟨rfl, Or.inl rfl, fun κ => ?_, fun t ρ lin j => by simp [lastEnt]⟩
    cases κ <;> simp [dIdx]
  | sync =>
    refine Or.inl ⟨rfl, Or.inl rfl, fun κ => ?_, fun t ρ lin j => by simp [lastEnt]⟩
    cases κ <;> simp [dIdx, top] <;> omega
  | release _ _ =>
    exact Or.inl ⟨rfl, Or.inl rfl, fun κ => Nat.le_refl _, fun t ρ lin j => by simp [lastEnt]⟩
  | recover =>
    refine Or.inr ⟨rfl, ?_, by simp [List.length_take] <;> omega, fun κ => by cases κ <;> simp [dIdx]⟩
    exact (List.take_prefix _ _).trans (List.prefix_append _ _)
  | crashP =>
    exact Or.inr ⟨rfl, List.take_prefix _ _, by simp [List.length_take] <;> omega, fun κ => by cases κ <;> simp [dIdx]⟩

theorem lt_of_getElem?_some {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length := by
  apply Classical.byContradiction; intro hc
  rw [List.getElem?_eq_none (by omega)] at h; cases h

/-- Epochs in the lineage never exceed the current epoch. -/
def EpI (c : Cfg T.State V) : Prop := ∀ x ∈ c.born, x ≤ c.ep

theorem epI_step {c c1 : Cfg T.State V} (h : EpI c) (hs : TStep fm M cls c c1) : EpI c1 := by
  rcases step_shape hs with ⟨he, hb | hb, _, _⟩ | ⟨he, hp, _, _⟩
  · intro x hx; rw [hb] at hx; rw [he]; exact h x hx
  · intro x hx; rw [hb] at hx; rw [he]
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · simp at hx; omega
  · intro x hx; rw [he]
    rcases List.mem_append.1 (hp.subset hx) with hx | hx
    · have := h x hx; omega
    · simp at hx; omega

/-- The recovery index: a recovery of kind ρ resumes at or above `dIdx c ρ`. -/
theorem rec_index (hC : Correct fm M.toMechanism) (hP : PrefixAtomic6 fm M (DelOk cls))
    (hfull : ∀ d p, fm.crashes d p (applyW d p)) {s₀ : T.State} {c c1 : Cfg T.State V}
    (h : TInv M cls s₀ c) (hs : TStep fm M cls c c1) {t : Nat} {ρ : Kind} {lin : List Nat} {j : Nat}
    (hl : lastEnt c1 = some (.rcv t ρ lin j)) : dIdx c ρ ≤ c1.base ∧ c1.base = j := by
  cases hs with
  | commitP => simp [lastEnt] at hl
  | commitD => simp [lastEnt] at hl
  | issue => simp [lastEnt] at hl
  | sync => simp [lastEnt] at hl
  | release => simp [lastEnt] at hl
  | @recover κ ip m q img e dev j' s hip hI hm1 hm2 hproc hpow hi hx hr =>
    simp [lastEnt] at hl
    obtain ⟨-, hρ, -, rfl⟩ := hl
    subst hρ
    refine ⟨?_, rfl⟩
    have hch : SChain (DelOk cls) (c.hist.getD c.base c.cur) (c.iss ++ c.buf ++ ip) := by
      apply schain_append _ _ _ h.chain
      rcases hip with rfl | ⟨s', rfl, _, hd⟩
      · trivial
      · exact ⟨by rw [tinv_cur_last h]; exact hd, trivial⟩
    have hmle : m ≤ (c.iss ++ c.buf).length := by simp; omega
    cases κ with
    | proc =>
      have := hP.proc _ _ _ _ h.clean h.recov hch m q hI
      rw [← hproc rfl] at this
      obtain ⟨hj, _⟩ := rec_core hC hP hfull h m hmle (by rw [this, tinv_seg_getD h m ip hmle]) hi hx hr
      simp [dIdx]; omega
    | power =>
      obtain ⟨j'', hj'', hrec, _⟩ := hP.power _ _ _ _ h.clean h.recov hch m q hI img (hpow rfl)
      obtain ⟨hj, _⟩ := rec_core hC hP hfull h j'' (by omega)
        (by rw [hrec, tinv_seg_getD h j'' ip (by omega)]) hi hx hr
      simp [dIdx]; omega
  | @crashP κ tx k img e dev j' s hi0 hb0 ha hct hpow hproc hi hx hr =>
    simp [lastEnt] at hl
    obtain ⟨-, hρ, -, rfl⟩ := hl
    subst hρ
    refine ⟨?_, rfl⟩
    have hca : CrashAfter fm c.dur (M.prog c.dur (top c + 1, T.apply tx c.cur)) k img := by
      cases κ with
      | power => exact hpow rfl
      | proc => obtain ⟨dv, hdv, himg⟩ := hproc rfl; exact ⟨dv, hdv, himg ▸ hfull _ _⟩
    rcases hC.atomic _ _ _ _ _ h.clean h.recov hca with hc' | hc'
    all_goals
      have h1 := interrupted_preserves hC.repairSafe hi hc'
      obtain ⟨_, _, h3⟩ := hC.repairCompletes _ _ _ h1 hx
      rw [hr] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      cases κ <;> simp [dIdx, top, hi0, hb0]

section Main
variable (hC : Correct fm M.toMechanism) (hP : PrefixAtomic6 fm M (DelOk cls))
  (hfull : ∀ d p, fm.crashes d p (applyW d p))
include hC hP hfull

/-- The tracking invariant for one durable name. -/
def Trk (κ : Kind) (e i : Nat) (c : Cfg T.State V) : Prop :=
  (live c e i → i ≤ dIdx c κ) ∧ (e < c.ep ∨ live c e i)

theorem trk_step {κ : Kind} {e i : Nat} {c c1 : Cfg T.State V} (hE : EpI c) (h : Trk κ e i c)
    (hs : TStep fm M cls c c1) : Trk κ e i c1 := by
  obtain ⟨h1, h2⟩ := h
  rcases step_shape hs with ⟨he, hb, hd, _⟩ | ⟨he, hp, hlen, hd⟩
  · have hlive : live c e i → live c1 e i := by
      intro hl; unfold live at *
      rcases hb with hb | hb <;> rw [hb]
      · exact hl
      · rw [List.getElem?_append_left (lt_of_getElem?_some hl)]; exact hl
    have hback : live c1 e i → live c e i := by
      intro hl; unfold live at *
      rcases hb with hb | hb
      · rw [hb] at hl; exact hl
      · rw [hb] at hl
        by_cases hi : i < c.born.length
        · rwa [List.getElem?_append_left hi] at hl
        · rw [List.getElem?_append_right (by omega)] at hl
          rcases Nat.eq_zero_or_pos (i - c.born.length) with h0 | hpos
          · rw [h0] at hl; simp at hl
            rcases h2 with h2 | h2
            · omega
            · exact absurd (lt_of_getElem?_some h2) hi
          · rw [List.getElem?_eq_none (by simp; omega)] at hl; cases hl
    refine ⟨fun hl => Nat.le_trans (h1 (hback hl)) (hd κ), ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl (he ▸ h2)
    · exact Or.inr (hlive h2)
  · refine ⟨fun hl => ?_, ?_⟩
    · rw [hd κ]
      have : i < c1.born.length := lt_of_getElem?_some hl
      omega
    · rw [he]
      rcases h2 with h2 | h2
      · exact Or.inl (by omega)
      · have := hE e (List.mem_of_getElem? h2); exact Or.inl (by omega)

/-- **D3′/D4′.** A live name that is κ-durable by construction in a reachable configuration survives
every later recovery of kind `ρ ≤ κ` in which it is live: recovery resumes at `j ≥ i`, and the name
stays live. -/
theorem durable_survives6 {s₀ : T.State} {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some (0, s₀))
    {c c' c'' : Cfg T.State V} {κ ρ : Kind} {e i t j : Nat} {lin : List Nat}
    (hr : Exe fm M cls (cfg0 d₀ s₀) c) (hlv : live c e i) (hd : cdur c κ i)
    (hr' : Exe fm M cls c c') (hs : TStep fm M cls c' c'') (hl : lastEnt c'' = some (.rcv t ρ lin j))
    (hk : ρ.le κ) (hlv' : live c' e i) : i ≤ j ∧ live c'' e i := by
  have hE0 : EpI (cfg0 d₀ s₀ : Cfg T.State V) := by intro x hx; simp [cfg0] at hx; simp [cfg0, hx]
  have key : ∀ a b, Exe fm M cls a b → TInv M cls s₀ a → EpI a → Trk κ e i a →
      TInv M cls s₀ b ∧ EpI b ∧ Trk κ e i b := by
    intro a b hab
    induction hab with
    | refl => exact fun h1 h2 h3 => ⟨h1, h2, h3⟩
    | step hs1 _ ih => exact fun h1 h2 h3 => ih (tinv_step hC hP hfull h1 hs1) (epI_step h2 hs1) (trk_step hC hP hfull h2 h3 hs1)
  have epAll : ∀ a b, Exe fm M cls a b → EpI a → EpI b := by
    intro a b hab; induction hab with
    | refl => exact id
    | step hs1 _ ih => exact fun h => ih (epI_step h hs1)
  have hI := trace_inv6 hC hP hfull h0c h0r hr
  obtain ⟨hI', _, hT⟩ := key _ _ hr' hI (epAll _ _ hr hE0) ⟨fun _ => hd, Or.inr hlv⟩
  obtain ⟨hidx, rfl⟩ := rec_index hC hP hfull hI' hs hl
  have hij : i ≤ c''.base := Nat.le_trans (hT.1 hlv') (Nat.le_trans (dIdx_le c' hk) hidx)
  refine ⟨hij, ?_⟩
  rcases step_shape hs with ⟨_, _, _, hn⟩ | ⟨_, hp, _, _⟩
  · exact absurd hl (hn _ _ _ _)
  · -- the recovered lineage is a prefix of the old one, of length `base + 1`
    have hlen : c''.born.length = c''.base + 1 := by
      have := (tinv_step hC hP hfull hI' hs).blen; simp only [top] at this
      rw [this]; have := (tinv_step hC hP hfull hI' hs).len
      have h0 : c''.iss = [] ∧ c''.buf = [] := by
        cases hs <;> simp [lastEnt] at hl ⊢
      simp [h0]
    unfold live at hlv' ⊢
    obtain ⟨r, hr2⟩ := hp
    have : (c''.born ++ r)[i]? = c''.born[i]? := List.getElem?_append_left (by omega)
    rw [← this, hr2, List.getElem?_append_left (lt_of_getElem?_some hlv')]
    exact hlv'

end Main

/-- **D2′, durable components.** A response revealing `k` is released only if every state `i ≤ k`
whose class component for κ is `durable` was κ-durable by construction at release. -/
theorem release_durable6 {c c1 : Cfg T.State V} (hs : TStep fm M cls c c1) {t : Nat} {lin : List Nat}
    {ok : Bool} (hl : lastEnt c1 = some (.rel t lin ok)) :
    ∃ k, lin = c.born.take (k + 1) ∧ k ≤ top c ∧
      ∀ κ i, 1 ≤ i → i ≤ k → (c.cl.getD i durCP).get κ = .dur → cdur c κ i := by
  cases hs with
  | @release k ok' hk hrule =>
    simp [lastEnt] at hl
    obtain ⟨rfl, rfl, rfl⟩ := hl
    exact ⟨k, rfl, hk, hrule⟩
  | commitP => simp [lastEnt] at hl
  | commitD => simp [lastEnt] at hl
  | issue => simp [lastEnt] at hl
  | sync => simp [lastEnt] at hl
  | recover => simp [lastEnt] at hl
  | crashP => simp [lastEnt] at hl

end Quintessence.C6.P
