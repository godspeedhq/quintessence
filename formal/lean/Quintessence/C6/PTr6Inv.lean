import Quintessence.C6.PTr6

/-!
# M6-6 (C6-P(ii), (iv)), piece 6: the configuration invariant of `TraceC6` (D1, MC-T26(a))

Status: **Machine-checked.** Spec: as `PTr6.lean`.

* **`trace_inv6`** (**D1**, generic). Take any backend that is C-4.12-`Correct` and meets SC-1m
  (`PrefixAtomic6`) for the delayed steps, under a crash model in which full landing is an outcome
  (`hfull`, which SC-9's flush needs for kind proc). Then in every configuration reached from a
  clean start:
  - the durable image is clean and recovers exactly `(base, σ_base)`;
  - the logical image recovers `(top, σ_top)` (SC-1m(b)), which is what observers read (SC-RM);
  - every state of the current lineage is committed from genesis.

  Every recovery therefore resumes at a state of the lineage, restored as a whole, which is D1.
* A recovery step resumes at the index `j ≤ top` that the backend returns, with exactly `σ_j`
  (`rec_core`). For kind proc, `j` is the index of the last commit whose writes were all issued
  (SC-1m(c), SC-2p). For kind power, `j ≥ base` (SC-1m(a)).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Quintessence.C6.P

open Quintessence.Persistence

variable {T : TSys} {V : Type} {fm : FailureModel V} {M : DMech T.State V} {cls : T.Tx → CP}

/-! ## List lemmas -/

/-- The last element, with a fallback (structural, unlike `List.getLastD`). -/
def lastOr {α : Type} : List α → α → α
  | [], a => a
  | b :: l, _ => lastOr l b

theorem getLastD_cons_getD {α : Type} (a : α) (l : List α) (d : α) : (a :: l).getD l.length d = lastOr l a := by
  induction l generalizing a with
  | nil => simp [lastOr]
  | cons b l ih => simp only [List.length_cons, List.getD_cons_succ, lastOr]; exact ih b

theorem schain_snoc {S : Type} {Ok : S → S → Prop} (a : S) (l : List S) (x : S) (h : SChain Ok a l)
    (hx : Ok (lastOr l a) x) : SChain Ok a (l ++ [x]) := by
  induction l generalizing a with
  | nil => exact ⟨hx, trivial⟩
  | cons b l ih => exact ⟨h.1, ih b h.2 hx⟩

theorem schain_append {S : Type} {Ok : S → S → Prop} (a : S) (l r : List S) (h : SChain Ok a l)
    (hr : SChain Ok (lastOr l a) r) : SChain Ok a (l ++ r) := by
  induction l generalizing a with
  | nil => exact hr
  | cons b l ih => exact ⟨h.1, ih b h.2 hr⟩

theorem getD_irrel {α : Type} (l : List α) (i : Nat) (d d' : α) (hi : i < l.length) : l.getD i d = l.getD i d' := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_snoc_len {α : Type} (l : List α) (x d : α) (n : Nat) (h : l.length = n) : (l ++ [x]).getD n d = x := by
  subst h; simp [List.getD_eq_getElem?_getD]

theorem getD_lt_of_prefix {α : Type} (l r : List α) (i : Nat) (d : α) (hi : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_take {α : Type} (l : List α) (n i : Nat) (d : α) (hi : i < n) : (l.take n).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

/-! ## The invariant -/

/-- The configuration invariant (D1's content). -/
structure TInv (M : DMech T.State V) (cls : T.Tx → CP) (s₀ : T.State) (c : Cfg T.State V) : Prop where
  len : c.hist.length = top c + 1
  blen : c.born.length = top c + 1
  clen : c.cl.length = top c + 1
  tail : c.hist.drop (c.base + 1) = c.iss ++ c.buf
  last : c.hist.getD (top c) c.cur = c.cur
  clean : M.clean c.dur
  recov : M.recover c.dur = some (c.base, c.hist.getD c.base c.cur)
  chain : SChain (DelOk cls) (c.hist.getD c.base c.cur) (c.iss ++ c.buf)
  comm : ∀ x ∈ c.hist, T.Committed s₀ x

theorem tinv_split {s₀ : T.State} {c : Cfg T.State V} (h : TInv M cls s₀ c) :
    c.hist = c.hist.take (c.base + 1) ++ (c.iss ++ c.buf) := by
  rw [← h.tail, List.take_append_drop]

theorem tinv_seg_getD {s₀ : T.State} {c : Cfg T.State V} (h : TInv M cls s₀ c) (j : Nat) (r : List T.State)
    (hj : j ≤ (c.iss ++ c.buf).length) :
    (c.hist.getD c.base c.cur :: (c.iss ++ c.buf ++ r)).getD j (c.hist.getD c.base c.cur) =
      c.hist.getD (c.base + j) c.cur := by
  have hlen := h.len
  have hl : (c.hist.take (c.base + 1)).length = c.base + 1 := by
    simp only [List.length_take, top] at hlen ⊢; omega
  conv => rhs; rw [tinv_split h]
  rw [getD_app_of_len _ _ _ _ _ hl, getD_take _ _ _ _ (Nat.lt_succ_self _)]
  cases j with
  | zero => rfl
  | succ j =>
    simp only [List.getD_cons_succ]
    rw [getD_lt_of_prefix _ _ _ _ (by omega), getD_irrel _ _ _ _ (by omega)]

theorem tinv_cur_last {s₀ : T.State} {c : Cfg T.State V} (h : TInv M cls s₀ c) :
    lastOr (c.iss ++ c.buf) (c.hist.getD c.base c.cur) = c.cur := by
  rw [← getLastD_cons_getD _ _ (c.hist.getD c.base c.cur)]
  have := tinv_seg_getD h (c.iss ++ c.buf).length [] (Nat.le_refl _)
  rw [List.append_nil] at this
  rw [this]
  have e : c.base + (c.iss ++ c.buf).length = top c := by simp [top]; omega
  rw [e, h.last]

theorem tinv_cur_mem {s₀ : T.State} {c : Cfg T.State V} (h : TInv M cls s₀ c) : c.cur ∈ c.hist := by
  have := h.last
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.len]; omega)] at this
  rw [← this]; exact List.getElem_mem _

theorem tinv_init (s₀ : T.State) (d₀ : Img V) (hc : M.clean d₀) (hr : M.recover d₀ = some (0, s₀)) :
    TInv M cls s₀ (cfg0 d₀ s₀) :=
  ⟨rfl, rfl, rfl, rfl, rfl, hc, hr, trivial, fun x hx => by simp [cfg0] at hx; subst hx; exact TSys.committed_refl _⟩

/-! ## Preservation -/

section Step
variable (hC : Correct fm M.toMechanism) (hP : PrefixAtomic6 fm M (DelOk cls))
  (hfull : ∀ d p, fm.crashes d p (applyW d p))
include hC hP hfull

/-- The recovery steps resume at a state of the lineage: the common core. -/
theorem rec_core {s₀ : T.State} {c : Cfg T.State V} (h : TInv M cls s₀ c) {img e : Img V} {dev : Dev V}
    {j : Nat} {s : T.State} (j' : Nat) (hj' : j' ≤ (c.iss ++ c.buf).length)
    (himg : M.recover img = some (c.base + j', c.hist.getD (c.base + j') c.cur))
    (hi : Interrupted fm M.toMechanism img e) (hx : Exec fm ⟨e, []⟩ (M.repair e) dev)
    (hr : M.recover dev.dur = some (j, s)) :
    j = c.base + j' ∧ s = c.hist.getD j c.cur ∧ M.clean dev.dur ∧ j ≤ top c := by
  have h1 := interrupted_preserves hC.repairSafe hi himg
  obtain ⟨_, h2, h3⟩ := hC.repairCompletes _ _ _ h1 hx
  rw [hr] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  refine ⟨rfl, rfl, h2, ?_⟩
  simp [top] at hj' ⊢; omega

/-- The invariant after resuming at `j` with `σ_j`, from any lineage lists long enough. -/
theorem tinv_resume {s₀ : T.State} (hist : List T.State) (born : List Nat) (cl : List CP) (cur0 : T.State)
    {d : Img V} {j : Nat} (hl : j + 1 ≤ hist.length) (hbl : j + 1 ≤ born.length) (hcl' : j + 1 ≤ cl.length)
    (hcomm : ∀ x ∈ hist, T.Committed s₀ x)
    (hcl : M.clean d) (hr : M.recover d = some (j, hist.getD j cur0)) (ep now : Nat) (log : List Ent) :
    TInv M cls s₀ {
      hist := hist.take (j + 1), cur := hist.getD j cur0, born := born.take (j + 1),
      cl := cl.take (j + 1), ep := ep, now := now, dur := d, base := j, iss := [], buf := [], log := log } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hcl, ?_, trivial, fun x hx => hcomm x (List.mem_of_mem_take hx)⟩
  · simp [top, List.length_take]; omega
  · simp [top, List.length_take]; omega
  · simp [top, List.length_take]; omega
  · simp [List.drop_eq_nil_of_le, List.length_take]
  · simp only [top, List.length_nil, Nat.add_zero]
    rw [getD_take _ _ _ _ (Nat.lt_succ_self _), getD_irrel _ _ _ cur0 (by omega)]
  · simp only; rw [hr, getD_take _ _ _ _ (Nat.lt_succ_self _), getD_irrel hist j (hist.getD j cur0) cur0 (by omega)]

theorem tinv_step {s₀ : T.State} {c c1 : Cfg T.State V} (h : TInv M cls s₀ c) (hs : TStep fm M cls c c1) :
    TInv M cls s₀ c1 := by
  have hl := h.len; have hbl := h.blen; have hcl := h.clen
  cases hs with
  | @commitP t dev hi hb ha hct hx =>
    obtain ⟨_, h2, h3⟩ := hC.complete _ _ _ _ h.clean h.recov hx
    have htop : top c = c.base := by simp [top, hi, hb]
    refine ⟨?_, ?_, ?_, ?_, ?_, h2, ?_, by simp [hi, hb]; trivial, fun x hx => ?_⟩
    · simp [top, hi, hb] at hl ⊢; omega
    · simp [top, hi, hb] at hbl ⊢; omega
    · simp [top, hi, hb] at hcl ⊢; omega
    · simp only [hi, hb, List.append_nil]; apply List.drop_eq_nil_of_le; simp; omega
    · exact getD_snoc_len _ _ _ _ (by simp [top, hi, hb] at hl ⊢; omega)
    · simp only; rw [h3, getD_snoc_len _ _ _ _ (by simp [top, hi, hb] at hl ⊢; omega)]
    · rcases List.mem_append.1 hx with hx | hx
      · exact h.comm x hx
      · simp at hx; subst hx; exact TSys.committed_step (h.comm _ (tinv_cur_mem h)) ha
  | @commitD t ha hct hb =>
    have hdel : DelOk cls c.cur (T.apply t c.cur) := ⟨t, ha, rfl, hct⟩
    have hlast := tinv_cur_last h
    have hdrop : (c.hist ++ [T.apply t c.cur]).drop (c.base + 1) = c.iss ++ c.buf ++ [T.apply t c.cur] := by
      rw [List.drop_append_of_le_length (by simp [top] at hl; omega), h.tail]
    have hgb : (c.hist ++ [T.apply t c.cur]).getD c.base (T.apply t c.cur) = c.hist.getD c.base c.cur := by
      rw [getD_lt_of_prefix _ _ _ _ (by simp [top] at hl; omega), getD_irrel _ _ _ _ (by simp [top] at hl; omega)]
    have hch : SChain (DelOk cls) (c.hist.getD c.base c.cur) (c.iss ++ c.buf ++ [T.apply t c.cur]) :=
      schain_snoc _ _ _ h.chain (by rw [hlast]; exact hdel)
    by_cases hpr : (cls t).pr = .dur
    · have hb0 := hb hpr
      simp only [hpr, if_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, h.clean, ?_, ?_, fun x hx => ?_⟩
      · simp [top, hb0] at hl ⊢; omega
      · simp [top, hb0] at hbl ⊢; omega
      · simp [top, hb0] at hcl ⊢; omega
      · simp only; rw [hdrop, hb0]; simp
      · exact getD_snoc_len _ _ _ _ (by simp [top, hb0] at hl ⊢; omega)
      · simp only; rw [hgb]; exact h.recov
      · simp only; rw [hgb]; simpa [hb0] using hch
      · rcases List.mem_append.1 hx with hx | hx
        · exact h.comm x hx
        · simp at hx; subst hx; exact TSys.committed_step (h.comm _ (tinv_cur_mem h)) ha
    · simp only [hpr, if_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, h.clean, ?_, ?_, fun x hx => ?_⟩
      · simp [top] at hl ⊢; omega
      · simp [top] at hbl ⊢; omega
      · simp [top] at hcl ⊢; omega
      · simp only; rw [hdrop]; simp
      · exact getD_snoc_len _ _ _ _ (by simp [top] at hl ⊢; omega)
      · simp only; rw [hgb]; exact h.recov
      · simp only; rw [hgb]; simpa using hch
      · rcases List.mem_append.1 hx with hx | hx
        · exact h.comm x hx
        · simp at hx; subst hx; exact TSys.committed_step (h.comm _ (tinv_cur_mem h)) ha
  | issue =>
    refine ⟨?_, ?_, ?_, ?_, ?_, h.clean, h.recov, by simpa using h.chain, h.comm⟩
    · simp [top] at hl ⊢; omega
    · simp [top] at hbl ⊢; omega
    · simp [top] at hcl ⊢; omega
    · simpa using h.tail
    · have := h.last; simp only [top, List.length_append, List.length_nil, Nat.add_zero] at this ⊢
      rwa [Nat.add_assoc] at this
  | sync =>
    obtain ⟨f1, f2⟩ := hP.flush _ _ _ _ h.clean h.recov h.chain (c.iss ++ c.buf).length (Nat.le_refl _)
    rw [List.take_of_length_le (by rw [segW_length]; exact Nat.le_refl _)] at f1 f2
    have hm : (c.hist.getD c.base c.cur :: (c.iss ++ c.buf)).getD (c.iss ++ c.buf).length (c.hist.getD c.base c.cur)
        = c.cur := by rw [getLastD_cons_getD, tinv_cur_last h]
    have htop : c.base + (c.iss ++ c.buf).length = top c := by simp [top]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, f1, ?_, trivial, h.comm⟩
    · simp [top] at hl ⊢; omega
    · simp [top] at hbl ⊢; omega
    · simp [top] at hcl ⊢; omega
    · simp only [List.append_nil]; apply List.drop_eq_nil_of_le; omega
    · simp only [top, List.length_nil, Nat.add_zero]; exact h.last
    · simp only [logical, segOf]; rw [f2, hm, htop, h.last]
  | @release k ok hk hrule => exact ⟨h.len, h.blen, h.clen, h.tail, h.last, h.clean, h.recov, h.chain, h.comm⟩
  | @recover κ ip m q img e dev j s hip hI hm1 hm2 hproc hpow hi hx hr =>
    have hch : SChain (DelOk cls) (c.hist.getD c.base c.cur) (c.iss ++ c.buf ++ ip) := by
      apply schain_append _ _ _ h.chain
      rcases hip with rfl | ⟨s', rfl, _, hd⟩
      · trivial
      · exact ⟨by rw [tinv_cur_last h]; exact hd, trivial⟩
    have hmle : m ≤ (c.iss ++ c.buf).length := by simp; omega
    obtain ⟨j', hj', himg⟩ : ∃ j', j' ≤ m ∧
        M.recover img = some (c.base + j', c.hist.getD (c.base + j') c.cur) := by
      cases κ with
      | proc =>
        have := hP.proc _ _ _ _ h.clean h.recov hch m q hI
        rw [← hproc rfl] at this
        exact ⟨m, Nat.le_refl _, by rw [this, tinv_seg_getD h m ip hmle]⟩
      | power =>
        obtain ⟨j', hj', hrec, _⟩ := hP.power _ _ _ _ h.clean h.recov hch m q hI img (hpow rfl)
        exact ⟨j', hj', by rw [hrec, tinv_seg_getD h j' ip (by omega)]⟩
    obtain ⟨rfl, rfl, hcl2, hjt⟩ := rec_core hC hP hfull h j' (by omega) himg hi hx hr
    have hg : (c.iss ++ c.buf).length = c.iss.length + c.buf.length := by simp
    simp only [top] at hl hbl hcl
    exact tinv_resume hC hP hfull c.hist c.born c.cl c.cur (by omega) (by omega) (by omega) h.comm hcl2
      (by rw [hr]) _ _ _
  | @crashP κ t k img e dev j s hi0 hb0 ha hct hpow hproc hi hx hr =>
    have htop : top c = c.base := by simp [top, hi0, hb0]
    have hca : CrashAfter fm c.dur (M.prog c.dur (top c + 1, T.apply t c.cur)) k img := by
      cases κ with
      | power => exact hpow rfl
      | proc => obtain ⟨dv, hdv, himg⟩ := hproc rfl; exact ⟨dv, hdv, himg ▸ hfull _ _⟩
    have hc' := hC.atomic _ _ _ _ _ h.clean h.recov hca
    have hext : ∀ x ∈ c.hist ++ [T.apply t c.cur], T.Committed s₀ x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.comm x hx
      · simp at hx; subst hx; exact TSys.committed_step (h.comm _ (tinv_cur_mem h)) ha
    have hl' : (c.hist ++ [T.apply t c.cur]).length = top c + 2 := by simp; omega
    rcases hc' with hc' | hc'
    · have h1 := interrupted_preserves hC.repairSafe hi hc'
      obtain ⟨_, h2, h3⟩ := hC.repairCompletes _ _ _ h1 hx
      rw [hr] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      have hs : c.hist.getD c.base c.cur = (c.hist ++ [T.apply t c.cur]).getD c.base c.cur := by
        rw [getD_lt_of_prefix _ _ _ _ (by omega)]
      rw [hs]
      exact tinv_resume hC hP hfull _ _ _ c.cur (by omega) (by simp; omega) (by simp; omega) hext h2 (by rw [hr, hs]) _ _ _
    · have h1 := interrupted_preserves hC.repairSafe hi hc'
      obtain ⟨_, h2, h3⟩ := hC.repairCompletes _ _ _ h1 hx
      rw [hr] at h3; simp only [Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      have hs : T.apply t c.cur = (c.hist ++ [T.apply t c.cur]).getD (top c + 1) c.cur := by
        exact (getD_snoc_len _ _ _ _ hl).symm
      have := tinv_resume hC hP hfull (c.hist ++ [T.apply t c.cur]) (c.born ++ [c.ep]) (c.cl ++ [cls t]) c.cur
        (j := top c + 1) (by omega) (by simp; omega) (by simp; omega) hext h2 (by rw [hr, ← hs]) (c.ep + 1) (c.now + 1)
        (c.log ++ [.com c.now c.ep (top c + 1) (cls t), .rcv c.now κ (c.born ++ [c.ep]) (top c + 1)])
      rw [← hs] at this
      exact this

/-- **D1 on `TraceC6`.** Every configuration reached from a clean start satisfies the invariant. -/
theorem trace_inv6 {s₀ : T.State} {d₀ : Img V} (h0c : M.clean d₀) (h0r : M.recover d₀ = some (0, s₀))
    {c : Cfg T.State V} (hr : Exe fm M cls (cfg0 d₀ s₀) c) : TInv M cls s₀ c := by
  have key : ∀ a b, Exe fm M cls a b → TInv M cls s₀ a → TInv M cls s₀ b := by
    intro a b hab
    induction hab with
    | refl => exact id
    | step hs _ ih => exact fun ha => ih (tinv_step hC hP hfull ha hs)
  exact key _ _ hr (tinv_init s₀ d₀ h0c h0r)

end Step

end Quintessence.C6.P
